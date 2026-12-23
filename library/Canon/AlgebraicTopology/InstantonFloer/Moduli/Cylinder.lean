import Canon.Manifold.FrameSobolev
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Quaternion
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Gauge theory on the cylinder over a three-manifold

Let `(Y, K)` be a three-manifold with a link and `P` singular bundle data on it.  Gauge theory for
`(Y, K, P)` takes place on an open manifold `M`, the complement in `Y` of the link and of the
cycle representing the second Stiefel-Whitney class, on which `P` is trivial: connections are
one-forms with values in `su(2)`, the imaginary quaternions, and gauge transformations of
determinant one are maps to the unit quaternions.  An oriented three-manifold is parallelisable,
so the metric and the orientation of `M` are given by a frame `e`, orthonormal and positive.

The cylinder `ℝ × M` has the frame `∂/∂t, e 0, e 1, e 2`.  A one-form is the family of its four
components in this frame; the component `0` is the coefficient of `dt`.

## Main definitions

* `InstantonFloer.InterpolatingCylinderConnection`: connections joining two connections on `M`.
* `InstantonFloer.cylinderGaugeGroup`: the gauge group `G_{k+1}` of the cylinder.
* `InstantonFloer.CylinderConfigurationSpace`: connections modulo gauge in a class.
* `InstantonFloer.cylinderCurvature`, `InstantonFloer.selfDualComponent`: curvature and its
  self-dual part.
-/

open scoped Manifold ContDiff Quaternion
open Set MeasureTheory

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → (x : M) → TangentSpace I x}

/-- The tensor field `S` of rank `j + 1` is the weak covariant derivative of the tensor field `T`
of rank `j`, with values in the quaternions, for the connection one-form `A`, acting by the
commutator, and the Levi-Civita connection of the metric for which `e` is orthonormal: along
`e a` the component `T J` has the weak derivative `S (a, J) - [A a, T J]` corrected by the
Christoffel terms.  The first index of `S` is the direction of differentiation. -/
def IsWeakCovariantDeriv (he : IsLocalFrameOn I E ∞ e univ) (A : ι → M → ℍ[ℝ]) {j : ℕ}
    (T : (Fin j → ι) → M → ℍ[ℝ]) (S : (Fin (j + 1) → ι) → M → ℍ[ℝ]) : Prop :=
  ∀ a J, IsWeakFrameDeriv he a (T J) fun x =>
    S (Fin.cons a J) x - ⁅A a x, T J x⁆ +
      ∑ r, ∑ l, frameLeviCivitaCoeff he a (J r) l x • T (Function.update J r l) x

/-- The Sobolev class `L²_{k,A}` of tensor fields: the field and its weak covariant derivatives
of order at most `k` are square integrable for the volume of the frame. -/
def MemCovariantL2Sobolev (he : IsLocalFrameOn I E ∞ e univ) (A : ι → M → ℍ[ℝ]) :
    ℕ → {j : ℕ} → ((Fin j → ι) → M → ℍ[ℝ]) → Prop
  | 0, _, T => ∀ J, MemLp (T J) 2 (frameVolume e)
  | k + 1, j, T => (∀ J, MemLp (T J) 2 (frameVolume e)) ∧
      ∃ S : (Fin (j + 1) → ι) → M → ℍ[ℝ],
        IsWeakCovariantDeriv he A T S ∧ MemCovariantL2Sobolev he A k S

end Manifold

namespace InstantonFloer

open Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The frame `∂/∂t, e 0, e 1, e 2` of the cylinder `ℝ × M`, which fixes the product metric and
the orientation with `dt` first. -/
def cylinderFrame (e : Fin 3 → (x : M) → TangentSpace I x) :
    Fin 4 → (p : ℝ × M) → TangentSpace (𝓘(ℝ, ℝ).prod I) p :=
  Fin.cons (α := fun _ => (p : ℝ × M) → TangentSpace (𝓘(ℝ, ℝ).prod I) p)
    (fun _ => ((1 : ℝ), (0 : E))) fun i p => ((0 : ℝ), (e i p.2 : E))

theorem cylinderFrame_zero (p : ℝ × M) : cylinderFrame e 0 p = ((1 : ℝ), (0 : E)) := rfl

theorem cylinderFrame_succ (i : Fin 3) (p : ℝ × M) :
    cylinderFrame e i.succ p = ((0 : ℝ), (e i p.2 : E)) := rfl

variable [IsManifold I ∞ M]

theorem contMDiff_cylinderFrame (he : IsLocalFrameOn I E ∞ e univ) (i : Fin 4) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I).tangent ∞
      fun p => (⟨p, cylinderFrame e i p⟩ : TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M)) := by
  refine Fin.cases ?_ (fun i => ?_) i
  · have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞
        fun t : ℝ => (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) := by
      exact contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
    exact contMDiff_equivTangentBundleProd_symm.comp
      ((h1.comp contMDiff_fst).prodMk
        ((Bundle.contMDiff_zeroSection ℝ (TangentSpace I (M := M))).comp contMDiff_snd))
  · have h2 : ContMDiff I I.tangent ∞
        fun x => (⟨x, e i x⟩ : TangentBundle I M) := by
      rw [← contMDiffOn_univ]
      exact he.contMDiffOn i
    exact contMDiff_equivTangentBundleProd_symm.comp
      (((Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ) (M := ℝ))).comp contMDiff_fst).prodMk
        (h2.comp contMDiff_snd))

theorem sum_smul_cons (v : Fin 3 → E) (c : Fin 4 → ℝ) :
    ∑ a, c a • (Fin.cons (α := fun _ => ℝ × E) ((1 : ℝ), (0 : E)) fun i => (0, v i) :
      Fin 4 → ℝ × E) a = (c 0, ∑ i, c i.succ • v i) := by
  rw [Fin.sum_univ_succ]
  simp [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]

theorem isLocalFrameOn_cylinderFrame (he : IsLocalFrameOn I E ∞ e univ) :
    IsLocalFrameOn (𝓘(ℝ, ℝ).prod I) (ℝ × E) ∞ (cylinderFrame e) univ where
  linearIndependent {p} _ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' := (sum_smul_cons (E := E) (fun i => e i p.2) c).symm.trans hc
    exact Fin.cases (congrArg Prod.fst hc') (Fintype.linearIndependent_iff.1
      (he.linearIndependent (mem_univ p.2)) _ (congrArg Prod.snd hc'))
  generating {p} _ := by
    rintro ⟨s, v⟩ -
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
      (he.generating (mem_univ p.2) (Submodule.mem_top (x := (v : TangentSpace I p.2))))
    exact (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨Fin.cons s c,
      (sum_smul_cons (E := E) (fun i => e i p.2) (Fin.cons s c)).trans (Prod.ext rfl hc)⟩
  contMDiffOn i := (contMDiff_cylinderFrame he i).contMDiffOn

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M]

/-- A connection on the cylinder over `M` which interpolates from the connection `B₁` to the
connection `B₀`: a locally integrable one-form with values in the imaginary quaternions which
for all sufficiently negative times is the pull-back of `B₁` and for all sufficiently positive
times the pull-back of `B₀`.  No smoothness is asked, so the ends may be representatives of any
classes of Sobolev connections on `M`.  It is the reference connection which determines the class
of paths from `B₁` to `B₀`.  The component `0` is the coefficient of `dt` and the component
`i + 1` the value on `e i`. -/
abbrev InterpolatingCylinderConnection (e : Fin 3 → (x : M) → TangentSpace I x)
    (B₁ B₀ : Fin 3 → M → ℍ[ℝ]) : Type _ :=
  {form : Fin 4 → ℝ × M → ℍ[ℝ] //
    (∀ a, LocallyIntegrable (form a) (frameVolume (cylinderFrame e))) ∧
    (∀ a p, (form a p).re = 0) ∧
    (∃ T : ℝ, ∀ t ≤ T, ∀ x, form 0 (t, x) = 0 ∧ ∀ i, form i.succ (t, x) = B₁ i x) ∧
    ∃ T : ℝ, ∀ t, T ≤ t → ∀ x, form 0 (t, x) = 0 ∧ ∀ i, form i.succ (t, x) = B₀ i x}

namespace InterpolatingCylinderConnection

variable {B₁ B₀ : Fin 3 → M → ℍ[ℝ]}

/-- The components of the one-form of an interpolating connection. -/
abbrev form (A : InterpolatingCylinderConnection e B₁ B₀) : Fin 4 → ℝ × M → ℍ[ℝ] := A.1

end InterpolatingCylinderConnection

variable [BoundarylessManifold I M] {B₁ B₀ : Fin 3 → M → ℍ[ℝ]}

/-- The map `g` takes values in the unit quaternions, has `G` as weak covariant derivative for
the reference connection, and the weak covariant derivatives of `G` up to order `k` are square
integrable. -/
def IsGaugeTransformationWithDeriv (he : IsLocalFrameOn I E ∞ e univ)
    (A₀ : InterpolatingCylinderConnection e B₁ B₀) (k : ℕ) (g : ℝ × M → ℍ[ℝ])
    (G : Fin 4 → ℝ × M → ℍ[ℝ]) : Prop :=
  (∀ᵐ p ∂frameVolume (cylinderFrame e), ‖g p‖ = 1) ∧
    IsWeakCovariantDeriv (isLocalFrameOn_cylinderFrame he) A₀.form
      (fun _ : Fin 0 → Fin 4 => g) (fun J => G (J 0)) ∧
    MemCovariantL2Sobolev (isLocalFrameOn_cylinderFrame he) A₀.form k
      (fun J : Fin 1 → Fin 4 => G (J 0))

/-- The gauge group `G_{k+1}` of the cylinder: the sections of the bundle of groups with fibre
the unit quaternions that are locally of class `L²_{k+1}` and whose covariant derivatives of the
orders `1` to `k + 1` for the reference connection are square integrable for the product metric.
The section itself need not be square integrable.

The link `K` and the bundle `P` are no arguments.  They enter through the framed manifold `M`, the
complement of `K` and of the cycle dual to `w₂`, whose frame is orthonormal for the orbifold metric.

See more: kronheimer-mrowka-unknot-detector p.33
Convention: off the link and the cycle dual to w₂, G(P) is trivial, so a section is a map to the unit quaternions up to null sets, with ∇ = d + [A₀, ·]; it is locally of class L²_{k+1} if its products with test functions are of this class; k is any natural number. -/
def cylinderGaugeGroup (he : IsLocalFrameOn I E ∞ e univ)
    (A₀ : InterpolatingCylinderConnection e B₁ B₀) (k : ℕ) : Set (ℝ × M → ℍ[ℝ]) :=
  {g | (∀ w : ℝ × M → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ w → HasCompactSupport w →
      MemFrameL2Sobolev (isLocalFrameOn_cylinderFrame he) (k + 1) fun p => w p • g p) ∧
    ∃ G, IsGaugeTransformationWithDeriv he A₀ k g G}

/-- The affine space `C_{k,γ}` of connections `A` on the cylinder with `A - A₀` of class
`L²_{k,A₀}`. -/
def IsCylinderConnection (he : IsLocalFrameOn I E ∞ e univ)
    (A₀ : InterpolatingCylinderConnection e B₁ B₀) (k : ℕ) (A : Fin 4 → ℝ × M → ℍ[ℝ]) : Prop :=
  (∀ a, ∀ᵐ p ∂frameVolume (cylinderFrame e), (A a p).re = 0) ∧
    MemCovariantL2Sobolev (isLocalFrameOn_cylinderFrame he) A₀.form k
      (fun J : Fin 1 → Fin 4 => A (J 0) - A₀.form (J 0))

/-- The connection `A'` is, almost everywhere, the transform `g⁻¹ A g + g⁻¹ dg` of `A` by a
gauge transformation `g` in `G_{k+1}`. -/
def IsGaugeTransform (he : IsLocalFrameOn I E ∞ e univ)
    (A₀ : InterpolatingCylinderConnection e B₁ B₀) (k : ℕ)
    (A A' : Fin 4 → ℝ × M → ℍ[ℝ]) : Prop :=
  ∃ g ∈ cylinderGaugeGroup he A₀ k, ∃ G, IsGaugeTransformationWithDeriv he A₀ k g G ∧
    ∀ a, A' a =ᵐ[frameVolume (cylinderFrame e)] fun p =>
      (g p)⁻¹ * A a p * g p + (g p)⁻¹ * (G a p - ⁅A₀.form a p, g p⁆)

/-- The configuration space `B_{k,z}` of the cylinder over `M`, in the class `z` of the path
defined by the interpolating connection `A₀`: the connections which differ from `A₀` by a form
of class `L²_{k,A₀}`, modulo the gauge group `G_{k+1}`.

The link and the bundle enter through `M` and its frame, as in `InstantonFloer.cylinderGaugeGroup`.
The ends of `A₀` are not required to lie in the configuration space of the three-manifold.

See more: kronheimer-mrowka-unknot-detector p.33
Convention: connections are forms up to null sets, P trivialised off the link and the cycle dual to w₂; the quotient is by the relation generated by g⁻¹Ag + g⁻¹dg, g in G_{k+1}; A₀ is any locally integrable form with ends pulled back from any triples B₁, B₀, and fixes z; k is any natural number. -/
def CylinderConfigurationSpace (he : IsLocalFrameOn I E ∞ e univ)
    (A₀ : InterpolatingCylinderConnection e B₁ B₀) (k : ℕ) : Type _ :=
  Quot fun A A' : {A // IsCylinderConnection he A₀ k A} => IsGaugeTransform he A₀ k A.1 A'.1

/-- The electric components of the self-dual part `(ω + *ω) / 2` of a two-form on the cylinder,
which determine it: `ω⁺(∂/∂t, e k) = (ω(∂/∂t, e k) + ω(e (k+1), e (k+2))) / 2`. -/
def selfDualComponent (θ : Fin 4 → Fin 4 → ℍ[ℝ]) (k : Fin 3) : ℍ[ℝ] :=
  (2⁻¹ : ℝ) • (θ 0 k.succ + θ (k + 1).succ (k + 2).succ)

/-- The components of the two-form `dt ∧ v`, for the one-form `v` on `M` extended to the cylinder
by zero on `∂/∂t`. -/
def dtWedge (v : Fin 3 → ℍ[ℝ]) : Fin 4 → Fin 4 → ℍ[ℝ] :=
  Fin.cons (Fin.cons 0 v) fun i => Fin.cons (-v i) 0

/-- The curvature `dA + [A ∧ A] / 2` in the frame of the cylinder, for the first derivatives
`D a b` of `A b` along the field `a`. -/
def cylinderCurvature (he : IsLocalFrameOn I E ∞ e univ) (A : Fin 4 → ℝ × M → ℍ[ℝ])
    (D : Fin 4 → Fin 4 → ℝ × M → ℍ[ℝ]) (p : ℝ × M) (a b : Fin 4) : ℍ[ℝ] :=
  D a b p - D b a p
    - ∑ c, structureFunction (isLocalFrameOn_cylinderFrame he) a b c p • A c p
    + ⁅A a p, A b p⁆

end InstantonFloer

end
