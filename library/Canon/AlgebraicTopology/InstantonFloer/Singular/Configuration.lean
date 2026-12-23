import Canon.AlgebraicTopology.InstantonFloer.Singular.Bundle
import Canon.Topology.FiberBundle.Principal
import Canon.TopManifold.ROrientation
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Singular bundle data along a link

Bundles with structure group `SO(3)` on the doubled space of a 3-manifold along a link, with a
reduction along the link, and the non-integral condition on such data.
-/

open Topology MulOpposite

namespace InstantonFloer

/-- `SO(3) = PU(2)`, Mathlib's special orthogonal group of `3 × 3` real matrices: the structure
group of the bundles of singular bundle data. The data themselves (double cover, bundle,
`O(2)`-reduction, local form) are `SingularBundleData`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.1, p. 27, unnumbered.
Catalogue: qt-def-singular-bundle-data-for-a-knot-or-link-in-a-3-manifold. -/
abbrev SO3 := Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- The rotation `diag(1, -1, -1)` by `π` about the axis `ξ = ℝe₀`: the image in `SO(3)` of the
meridional holonomy `i = diag(i, -i) ∈ SU(2)`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.1, p. 27, unnumbered.
Catalogue: qt-def-singular-bundle-data-for-a-knot-or-link-in-a-3-manifold. -/
def rotationPi : SO3 :=
  ⟨Matrix.diagonal ![1, -1, -1], Matrix.mem_specialUnitaryGroup_iff.2
    ⟨Matrix.mem_unitaryGroup_iff.2 (by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
          Matrix.mul_apply, Matrix.star_apply, star_trivial, Fin.sum_univ_three,
          Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, mul_one, mul_zero, mul_neg, neg_zero, neg_neg,
          zero_add, add_zero, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
          Matrix.one_apply_eq, Matrix.one_apply_ne]),
      by simp only [Matrix.det_diagonal, Fin.prod_univ_three, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_neg, mul_one, Matrix.cons_val, neg_neg]⟩⟩

/-- `O(2) ⊂ SO(3)`: the centraliser of `rotationPi`, i.e. the rotations preserving the line `ξ`
(and so its orthogonal plane). `O(2)`-reductions of `SO(3)` bundles take frames in it.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.1, p. 27, unnumbered.
Catalogue: qt-def-singular-bundle-data-for-a-knot-or-link-in-a-3-manifold. -/
abbrev lineStabilizer : Subgroup SO3 := Subgroup.centralizer {rotationPi}

/-- The **standard local clutching** of singular bundle data, an auxiliary map for the local form
in `SingularBundleData`: the identification `ρ(s₁)` of the two lifts of `Q̃` over a point off
`K_Δ`, written in coordinates.  Frames make both lifts and the normal plane copies of `ℂ`.  An
orientation-preserving isometry `ρ` from the normal plane to the orientation-reversing
similarities, with `ρ(v) ρ(τ v) = 1` on unit vectors, is then `v ↦ (w ↦ v w̄)`.  On `ℝ³ = ξ ⊕ ℂ`
this reflection extends to a rotation by `-1` on the line `ξ = ℝe₀`, so its matrix at the normal
coordinate `z` is `[[-1,0,0],[0,c,s],[0,s,-c]]` with `c + is = z/|z|`.

See more: kronheimer-mrowka-unknot-detector p.27
See more: kronheimer-mrowka-unknot-detector p.50
See more: kronheimer-mrowka-unknot-detector p.8
See more: kronheimer-mrowka-unknot-detector p.9
Convention: The clutching is used only off `K_Δ`, where `z ≠ 0`; at `z = 0`, outside the domain
of `ρ(s₁)`, the formula takes the value of the argument `0`. -/
noncomputable def clutchingMap (z : ℂ) : SO3 :=
  ⟨!![-1, 0, 0; 0, Real.cos z.arg, Real.sin z.arg; 0, Real.sin z.arg, -Real.cos z.arg],
    Matrix.mem_specialUnitaryGroup_iff.2
    ⟨Matrix.mem_unitaryGroup_iff.2 (by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Fin.isValue, Fin.mk_one, Fin.reduceEq, Fin.reduceFinMk, Fin.zero_eta,
          Fin.sum_univ_three, Matrix.cons_val, Matrix.cons_val', Matrix.cons_val_fin_one,
          Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.mul_apply, Matrix.of_apply,
          Matrix.one_apply_eq, Matrix.one_apply_ne, Matrix.star_apply, star_trivial, add_zero,
          zero_add, mul_neg, neg_mul, mul_one, mul_zero, zero_mul, neg_neg, neg_zero,
          ne_eq, not_false_eq_true, one_ne_zero, zero_ne_one] <;>
        nlinarith [Real.cos_sq_add_sin_sq z.arg]),
      by simp only [Matrix.det_fin_three, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, neg_mul, one_mul,
          Matrix.cons_val, mul_neg, neg_neg, sub_neg_eq_add, mul_zero, zero_mul, neg_zero,
          sub_zero, add_zero]
         nlinarith [Real.cos_sq_add_sin_sq z.arg]⟩⟩

variable (B : Type) [TopologicalSpace B] in
/-- An `SO(3)` bundle over `B`: Canon's principal bundle `PrincipalBundle SO3 B`, a total space `E`
with a continuous right `SO(3)`-action, an invariant projection `E → B`, and `SO(3)`-equivariant
local trivializations `E|_W ≅ W × SO(3)`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.1, p. 27, unnumbered.
Catalogue: qt-def-singular-bundle-data-for-a-knot-or-link-in-a-3-manifold. -/
abbrev SO3Bundle := PrincipalBundle.{0} SO3 B

variable {Y E : Type} [TopologicalSpace Y] {K : Set Y}

/-- The chart `ℝ × ℂ → Y_Δ` through the sheet `s` of `K_Δ`: the chart `φ` off `K = φ(ℝ × 0)`,
and `s` on it.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.1, p. 27, unnumbered.
Catalogue: qt-def-singular-bundle-data-for-a-knot-or-link-in-a-3-manifold. -/
noncomputable def sheetChart (p : E → K) (φ : ℝ × ℂ → Y) (hφ : ∀ q, φ q ∈ K ↔ q.2 = 0)
    (s : ℝ → E) (q : ℝ × ℂ) : NonHausdorffDouble K p := by
  classical
  exact if h : q.2 = 0 then ⟨.inr (s q.1), fun _ hy => absurd hy Sum.inr_ne_inl⟩
    else ⟨.inl (φ q), fun _ hy => Sum.inl_injective hy ▸ mt (hφ q).1 h⟩

variable (Y K) in
/-- **Singular bundle data** on `(Y, K)`: a double cover `K_Δ → K`, a principal `SO(3)` bundle
`P_Δ` on the non-Hausdorff space `Y_Δ` that it determines, and a reduction `Q` of `P_Δ` to `O(2)`
over an open neighbourhood of `K_Δ`, of the standard form along `K_Δ`.  The reduction is a set of
frames meeting each fibre over that neighbourhood in one coset of `O(2)`, with local frames in it.
Standard form: each point of `K` has a chart `φ : ℝ × ℂ → Y` with `K = φ(ℝ × 0)`, over whose two
lifts through the sheets `s_b` there are frames `τ_b` adapted to `Q` which differ off `K` by the
clutching `ρ(s₁)` (`clutchingMap`).

See more: kronheimer-mrowka-unknot-detector p.27
See more: kronheimer-mrowka-unknot-detector p.50
Convention: The bundles are topological.  `Y` may be any space and `K` any subset with such
charts about its points, so neither the closedness, connectedness and orientability of `Y` nor
the compactness of `K` is required; no orientation of `K` is chosen. -/
structure SingularBundleData where
  /-- The double cover `K_Δ`. -/
  E : Type
  [topE : TopologicalSpace E]
  /-- The covering map `K_Δ → K`. -/
  cover : E → K
  isDoubleCover : IsDoubleCover cover
  /-- The `SO(3)` bundle `P_Δ → Y_Δ`. -/
  bundle : SO3Bundle (NonHausdorffDouble K cover)
  /-- The `O(2)`-reduction `Q`. -/
  reduction : Set bundle.E
  isOpen_proj_reduction : IsOpen (bundle.proj '' reduction)
  smul_mem_reduction_iff : ∀ x ∈ reduction, ∀ k : SO3, op k • x ∈ reduction ↔ k ∈ lineStabilizer
  locallyTrivial_reduction : ∀ x ∈ reduction, ∃ W ∈ 𝓝 (bundle.proj x),
    ∃ τ : W × SO3 → bundle.E, IsOpenEmbedding τ ∧ (∀ w g, bundle.proj (τ (w, g)) = w) ∧
      (∀ w g k, τ (w, g * k) = op k • τ (w, g)) ∧ (∀ y, bundle.proj y ∈ W → y ∈ Set.range τ) ∧
      ∀ w g, τ (w, g) ∈ reduction ↔ g ∈ lineStabilizer
  localForm : ∀ x ∈ K, ∃ φ : ℝ × ℂ → Y, IsOpenEmbedding φ ∧ φ 0 = x ∧
    ∃ hφ : ∀ q, φ q ∈ K ↔ q.2 = 0, ∃ s : Bool → ℝ → E, (∀ b, Continuous (s b)) ∧
      (∀ t, s true t ≠ s false t) ∧ (∀ b t, (cover (s b t) : Y) = φ (t, 0)) ∧
      ∃ τ : Bool → (ℝ × ℂ) × SO3 → bundle.E, (∀ b, IsOpenEmbedding (τ b)) ∧
        (∀ b q g, bundle.proj (τ b (q, g)) = sheetChart cover φ hφ (s b) q) ∧
        (∀ b q g k, τ b (q, g * k) = op k • τ b (q, g)) ∧
        (∀ b q g, τ b (q, g) ∈ reduction ↔ g ∈ lineStabilizer) ∧
        ∀ q g, q.2 ≠ 0 → τ false (q, g) = τ true (q, clutchingMap q.2 * g)

attribute [instance] SingularBundleData.topE

namespace HausdorffDouble

open Classical in
/-- The map from the Hausdorff doubled space `Y_Δ^h` to the doubled space `Y_Δ` that bundle data
live on: on each of the two copies of a normal disc it keeps the points off the centre, and it
sends the centre to the point of the double cover that the copy belongs to. -/
noncomputable def collapse (N : TubularNbhd K) (p : E → K) :
    HausdorffDouble N p → NonHausdorffDouble K p :=
  Quot.lift (Sum.elim
    (fun n => if h : (n.1.2 : Y) ∈ K then ⟨.inr n.1.1, fun _ hy => absurd hy Sum.inr_ne_inl⟩
      else ⟨.inl n.1.2, fun _ hy => Sum.inl_injective hy ▸ h⟩)
    fun x => ⟨.inl x, fun _ hy => Sum.inl_injective hy ▸ fun h => x.2 (N.subset_interior h)⟩) <| by
    rintro (n | x) (m | y) h <;> simp only [HausdorffDouble.Rel] at h
    have hy : (n.1.2 : Y) ∉ K := fun h0 => y.2 (N.subset_interior (h ▸ h0))
    simp only [Sum.elim_inl, Sum.elim_inr, h]
    exact dif_neg (h ▸ hy)

variable [TopologicalSpace E] {N : TubularNbhd K} {p : E → K}

/-- The fibre sphere `S²_x ⊆ D ⊆ Y_Δ^h` over `x ∈ K`: the normal discs over the two points of
`p⁻¹(x)`, glued along their boundary circle. -/
def fibreSphere (x : K) : Set (HausdorffDouble N p) :=
  {b | ∃ n : DiskPullback N p, p n.1.1 = x ∧ b = Quot.mk _ (.inl n)}

/-- The `SO(3)` bundle `Q` over `Y_Δ^h` has non-zero second Stiefel–Whitney class on the two-sphere
fibres over `K`: the map `p` is a double cover of `K`, and `Q` has no continuous section over any of
the spheres that the two normal discs over a point form.  An `SO(3)` bundle over a two-sphere has a
section exactly when this class is zero.

See more: standard; kronheimer-mrowka-unknot-detector p.27
Convention: the bundle lives on the Hausdorff space; for singular bundle data it is the pull-back of `P_Δ` along the weak equivalence `collapse` of the two doubled spaces. -/
def IsOddOnFibreSpheres (Q : SO3Bundle (HausdorffDouble N p)) : Prop :=
  IsDoubleCover p ∧
    ∀ x : K, ¬ ∃ σ : fibreSphere (N := N) x → Q.E, Continuous σ ∧ ∀ y, Q.proj (σ y) = y.1

end HausdorffDouble

/-- `S ⊆ Y` is a **closed oriented surface transverse to** `K`, meeting it in the finite set `F`:
`S` is compact, is locally a plane, is orientable (it has a `ℤ`-orientation in local homology), and
has a collar `c : S × ℝ → Y` in which `K` consists of the lines through the points of `F`. For `F =
∅` the surface is disjoint from `K`; in general the parity of `K · S` is that of the number of
points of `F`, which no choice of orientation changes.  For a smooth link in a closed oriented
3-manifold, smoothly embedded closed oriented surfaces transverse to the link give the same numbers
of points, in every open set (`InstantonFloer.exists_isTransverseSurface_iff`); for a smooth curve
whose ends may lie on a link they do so in every open set that misses the link
(`InstantonFloer.exists_isTransverseSurface_iff_of_isLinkLocus`).

See more: kronheimer-mrowka-unknot-detector p.29
Convention: The surface is in the topological category: embedded means bicollared, and transverse
means that `K` runs along collar lines.  An orientation is only required to exist, the notions
using the surface depending on it modulo 2. -/
def IsTransverseSurface (K S : Set Y) (F : Finset S) : Prop :=
  IsCompact S ∧ Nonempty (TopManifold.ROrientation ℤ 2 S) ∧
    (∀ x : S, ∃ φ : EuclideanSpace ℝ (Fin 2) → S, IsOpenEmbedding φ ∧ x ∈ Set.range φ) ∧
    ∃ c : S × ℝ → Y, IsOpenEmbedding c ∧ (∀ x, c (x, 0) = x) ∧ c ⁻¹' K = (F : Set S) ×ˢ Set.univ

/-- Definition 3.1: `S` is a non-integral surface for `P` if either (a) `S` misses `K` and `w₂(P)`
is non-zero on `S` (an odd number of the connected components of `S` carry no continuous section
of `P_Δ`), or (b) `S` is transverse to `K` with `K · S` odd.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, Definition 3.1.
Catalogue: qt-def-non-integral-surface-and-the-non-integral-condition. -/
def IsNonIntegralSurface (P : SingularBundleData Y K) (S : Set Y) : Prop :=
  ∃ F, IsTransverseSurface K S F ∧
    ((F = ∅ ∧ Odd {c : ConnectedComponents S | ¬ ∃ σ : ConnectedComponents.mk ⁻¹' {c} → P.bundle.E,
      Continuous σ ∧ ∀ x, (P.bundle.proj (σ x)).proj = (x.1 : Y)}.ncard) ∨ Odd F.card)

/-- Definition 3.1: `P` satisfies the non-integral condition if some surface is non-integral.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, Definition 3.1.
Catalogue: qt-def-non-integral-surface-and-the-non-integral-condition. -/
def NonIntegralCondition (P : SingularBundleData Y K) : Prop := ∃ S, IsNonIntegralSurface P S

/-- A connection `A = B + c dt` on `ℝ × Y` is in temporal gauge when `c = 0`. Here `A` is a
1-form with values in the adjoint bundle `g_P` (fibre `𝔤 y` at `y`, pulled back to `ℝ × Y`),
relative to a product reference connection, `A t y (s, v)` its value on `s ∂_t + v`, so
`c(t, y) = A t y (1, 0)`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §3.5, unnumbered (prose).
Catalogue: qt-def-temporal-gauge. -/
def IsTemporalGauge {EY HY M : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
    [TopologicalSpace HY] (I : ModelWithCorners ℝ EY HY) [TopologicalSpace M] [ChartedSpace HY M]
    {𝔤 : M → Type} [∀ y, NormedAddCommGroup (𝔤 y)] [∀ y, NormedSpace ℝ (𝔤 y)]
    (A : ℝ → ∀ y : M, ℝ × TangentSpace I y →L[ℝ] 𝔤 y) : Prop :=
  ∀ t y, A t y (1, 0) = 0

end InstantonFloer
