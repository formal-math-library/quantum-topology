/-
Cylinder functions of marked bifold connections and their gradients.
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Order.Filter.Germ.Basic
import Canon.InstantonFloer.Webs.BifoldConnection

/-!
# Holonomy perturbations on a bifold

A cylinder function of a marked connection is the mean, over a disc of parallel loops in the
regular part, of a conjugation invariant function of holonomies: in `SO(3)` for the loops, and in
`SU(2)` for those loops that lie in the marked region, where the marking lifts the bundle.  A
perturbation is a finite linear combination of cylinder functions.

## Main definitions

* `InstantonWeb.CylinderDatum`: the data of a cylinder function.
* `InstantonWeb.Perturbation`: finite combinations of cylinder functions, with
  `InstantonWeb.Perturbation.eval` and `InstantonWeb.Perturbation.gradient`.
-/

open scoped Manifold ContDiff Quaternion
open Set MeasureTheory

noncomputable section

namespace InstantonWeb

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S U w : Set M}

/-- The data of a cylinder function: solid tori in the regular part, given as `2π`-periodic smooth
immersions of `ℝ × D²` which agree near the base disc `{0} × D²`, some of them marked as lying in
the marked region off `w`; a smooth function of as many unit quaternions and rotations that is
invariant under simultaneous conjugation; and a smooth non-negative density of integral `1` with
support inside the open unit disc.  The quaternion of an unmarked loop is `1`.  Without agreement
of the tori near the base disc the gradient would jump across the disc and not be the smooth vector
field of the construction.

See more: kronheimer-mrowka-tait-colorings-instanton p.16 ; kronheimer-mrowka-tait-colorings-instanton p.17
Convention: in the setting of a marking by a set `w` dual to `w₂`, with determinant connection trivial off `w`: marked loops avoid `w` and take the page's `U(2)` holonomy in `SU(2)` through the lift off `w`; marked loops need not come first; the tori agree near the base disc, not only on it. -/
structure CylinderDatum (A : BifoldAtlas n I M S) (U w : Set M) where
  /-- The number of solid tori. -/
  l : ℕ
  /-- The solid tori, a loop for each point of the disc. -/
  q : Fin l → ℝ → EuclideanSpace ℝ (Fin 2) → M
  /-- Which loops take their holonomy in the lift. -/
  marked : Fin l → Bool
  /-- The function of the holonomies. -/
  h : (Fin l → ℍ[ℝ]) × (Fin l → End3) → ℝ
  /-- The density. -/
  μ : EuclideanSpace ℝ (Fin 2) → ℝ
  /-- The solid tori are smooth. -/
  contMDiff_q : ∀ k, ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) I ∞
    fun p : ℝ × EuclideanSpace ℝ (Fin 2) => q k p.1 p.2
  /-- The loops close up. -/
  periodic_q : ∀ k y, Function.Periodic (fun t => q k t y) (2 * Real.pi)
  /-- The solid tori are immersed. -/
  immersion_q : ∀ k t y, ‖y‖ ≤ 1 → Function.Injective
    (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) I
      (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => q k p.1 p.2) (t, y))
  /-- They lie in the regular part. -/
  regular_q : ∀ k t y, ‖y‖ ≤ 1 → q k t y ∉ S
  /-- The marked ones lie in the marked region off `w`. -/
  marked_q : ∀ k t y, marked k = true → ‖y‖ ≤ 1 → q k t y ∈ U \ w
  /-- They agree near the base disc: at each point of `{0} × D²` they have the same germ, so by
  compactness they agree on some `[-η, η] × D²`. -/
  base_q : ∀ k k' y, ‖y‖ ≤ 1 →
    Filter.Germ.ofFun (l := nhdsWithin ((0 : ℝ), y) {p : ℝ × EuclideanSpace ℝ (Fin 2) | ‖p.2‖ ≤ 1})
        (fun p => q k p.1 p.2) =
      Filter.Germ.ofFun fun p => q k' p.1 p.2
  /-- The function is smooth. -/
  contDiff_h : ContDiff ℝ ∞ h
  /-- It is invariant under conjugation. -/
  invariant_h : ∀ (g : ℍ[ℝ]) (R : End3), LiftsRotation g R → ∀ u v,
    h (fun k => g * u k * star g, fun k => R * v k * star R) = h (u, v)
  /-- The density is smooth. -/
  contDiff_μ : ContDiff ℝ ∞ μ
  /-- The density is non-negative. -/
  nonneg_μ : ∀ y, 0 ≤ μ y
  /-- The density is supported inside the disc. -/
  support_μ : ∃ r < 1, ∀ y, r ≤ ‖y‖ → μ y = 0
  /-- The density has integral `1`. -/
  integral_μ : ∫ y, μ y = 1

variable {A : BifoldAtlas n I M S}

/-- The holonomy of the connection `B` on `P` around the loop `c` in the frame at the point `x` of
the chart `i` over `c 0` is `v`: parallel transport, a rotation for each time and each frame over
that point of the loop, starts at `1` and arrives at `v`. -/
def IsHolonomy (P : BifoldBundle A) (B : FrameOneForm A) (c : ℝ → M) (i : A.Index) (x : Coord n)
    (v : End3) : Prop :=
  ∃ u : ℝ → A.Index → Coord n → End3, u 0 i x = 1 ∧ u (2 * Real.pi) i x = v ∧
    (∀ t ∈ Icc 0 (2 * Real.pi), ∀ j k y z, A.IsRegularPoint j y → A.IsRegularPoint k z →
      A.chart j y = c t → A.chart k z = c t → u t k z = P.transition j k y z * u t j y) ∧
    ∀ (a b : ℝ) (j : A.Index) (γ : ℝ → Coord n), 0 ≤ a → b ≤ 2 * Real.pi →
      ContDiffOn ℝ 1 γ (Icc a b) →
      (∀ t ∈ Icc a b, A.IsRegularPoint j (γ t) ∧ A.chart j (γ t) = c t) →
        ContinuousOn (fun s => u s j (γ s)) (Icc a b) ∧ ∀ t ∈ Ioo a b,
          HasDerivAt (fun s => u s j (γ s))
            (-(∑ μ, deriv γ t μ • B j (γ t) μ) * u t j (γ t)) t

/-- The holonomy in the lift `L` around the loop `c`, in the frame of the piece `p` at the point
`x` over `c 0`, is `v`. -/
def IsSpinHolonomy {P : BifoldBundle A} {R : Set M} (L : SpinLift P R) (B : FrameOneForm A)
    (c : ℝ → M) (p : A.Index × Set (Coord n)) (x : Coord n) (v : ℍ[ℝ]) : Prop :=
  ∃ u : ℝ → A.Index × Set (Coord n) → Coord n → ℍ[ℝ], u 0 p x = 1 ∧ u (2 * Real.pi) p x = v ∧
    (∀ t ∈ Icc 0 (2 * Real.pi), ∀ q ∈ L.pieces, ∀ o ∈ L.pieces, ∀ y ∈ q.2, ∀ z ∈ o.2,
      A.chart q.1 y = c t → A.chart o.1 z = c t → u t o z = L.lift q o y z * u t q y) ∧
    ∀ (a b : ℝ) (q : A.Index × Set (Coord n)) (γ : ℝ → Coord n), q ∈ L.pieces → 0 ≤ a →
      b ≤ 2 * Real.pi → ContDiffOn ℝ 1 γ (Icc a b) →
      (∀ t ∈ Icc a b, γ t ∈ q.2 ∧ A.chart q.1 (γ t) = c t) →
        ContinuousOn (fun s => u s q (γ s)) (Icc a b) ∧ ∀ t ∈ Ioo a b,
          HasDerivAt (fun s => u s q (γ s))
            (-(∑ μ, deriv γ t μ • spinValue (B q.1 (γ t) μ)) * u t q (γ t)) t

namespace CylinderDatum

variable (D : CylinderDatum A U w)

/-- The number `v` is the value of `h` on the holonomies around the loops through the point `y` of
the disc, all read in one frame at their common base point. -/
def IsValue {P : BifoldBundle A} (L : SpinLift P (U \ (S ∪ w))) (B : FrameOneForm A)
    (y : EuclideanSpace ℝ (Fin 2)) (v : ℝ) : Prop :=
  ∃ (p : A.Index × Set (Coord n)) (x : Coord n) (g : Fin D.l → ℍ[ℝ]) (R : Fin D.l → End3),
    A.IsRegularPoint p.1 x ∧ ((∃ k, D.marked k = true) → p ∈ L.pieces ∧ x ∈ p.2) ∧
      (∀ k, A.chart p.1 x = D.q k 0 y ∧ IsHolonomy P B (fun t => D.q k t y) p.1 x (R k) ∧
        (D.marked k = true → IsSpinHolonomy L B (fun t => D.q k t y) p x (g k)) ∧
        (D.marked k = false → g k = 1)) ∧
      v = D.h (g, R)

open Classical in
/-- The value at a point of the disc; it does not depend on the frame, and is `0` where parallel
transport does not exist, which smooth connections never meet. -/
def value {P : BifoldBundle A} (L : SpinLift P (U \ (S ∪ w))) (B : FrameOneForm A)
    (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if h : ∃! v, D.IsValue L B y v then h.choose else 0

/-- The cylinder function of the data. -/
def eval {P : BifoldBundle A} (L : SpinLift P (U \ (S ∪ w))) (B : FrameOneForm A) : ℝ :=
  ∫ y, D.value L B y * D.μ y

end CylinderDatum

/-- A holonomy perturbation that is a finite sum of cylinder functions: the list of its real
coefficients, each with the data of its cylinder function.

See more: kronheimer-mrowka-tait-colorings-instanton p.19
Convention: a holonomy perturbation `f_π` that is a finite sum of cylinder functions, the special case for which the page proves that 2-good perturbations exist and `d² = 0`, not all elements of the Banach space of series; a list, so one function has many descriptions, with one value and one gradient. -/
def Perturbation (A : BifoldAtlas n I M S) (U w : Set M) : Type _ :=
  List (ℝ × CylinderDatum A U w)

namespace Perturbation

variable (π : Perturbation A U w)

/-- The function of connections of a perturbation. -/
def eval {P : BifoldBundle A} (L : SpinLift P (U \ (S ∪ w))) (B : FrameOneForm A) : ℝ :=
  (List.map (fun t : ℝ × CylinderDatum A U w => t.1 * t.2.eval L B) π).sum

/-- The pointwise inner product of two 1-forms in the chart `i`, times the volume density. -/
def innerDensity (g : BifoldMetric A) (i : A.Index) (a b : FrameOneForm A) (x : Coord n) : ℝ :=
  Real.sqrt (g.gram i x).det * ∑ μ, ∑ ν, (g.gram i x)⁻¹ μ ν * innerEnd (a i x μ) (b i x ν)

/-- The 1-form `ν` is the `L²` gradient of the perturbation at the connection `B`: the derivative
in the direction of each 1-form with support over a compact set of free points, on which a chart
is injective, is the inner product with `ν`. -/
def IsGradient (g : BifoldMetric A) {P : BifoldBundle A} (L : SpinLift P (U \ (S ∪ w)))
    (B ν : FrameOneForm A) : Prop :=
  P.IsOneForm ν ∧ ∀ (i : A.Index) (K : Set (Coord n)), IsCompact K →
    (∀ x ∈ K, A.IsRegularPoint i x) → InjOn (A.chart i) K → ∀ b, P.IsOneForm b →
      (∀ j y, y ∈ A.domain j → A.chart j y ∉ A.chart i '' K → b j y = 0) →
        HasDerivAt (fun s : ℝ => π.eval L (B + s • b)) (∫ x in K, innerDensity g i ν b x) 0

open Classical in
/-- The formal `L²` gradient of a finite sum of cylinder functions at a connection: the 1-form of
`IsGradient`, and `0` where there is not exactly one.

See more: kronheimer-mrowka-tait-colorings-instanton p.18 ; kronheimer-mrowka-tait-colorings-instanton p.19 ; kronheimer-mrowka-tait-colorings-instanton p.17
Convention: the inner product of `so(3)` is `-tr (ab) / 2`; smooth 1-forms, not a completion; a finite sum of cylinder functions, as on p.19, not a series of the Banach space; `0` where there is not exactly one gradient, a default outside smooth connections on 3-dimensional bifolds, where there is exactly one. -/
def gradient (g : BifoldMetric A) {P : BifoldBundle A} (L : SpinLift P (U \ (S ∪ w)))
    (B : FrameOneForm A) : FrameOneForm A :=
  if h : ∃! ν, π.IsGradient g L B ν then h.choose else 0

/-- The derivative of the gradient at `B` in the direction `b`. -/
def gradientDeriv (g : BifoldMetric A) {P : BifoldBundle A} (L : SpinLift P (U \ (S ∪ w)))
    (B b : FrameOneForm A) : FrameOneForm A :=
  fun i x μ => deriv (fun s : ℝ => π.gradient g L (B + s • b) i x μ) 0

end Perturbation

end InstantonWeb
