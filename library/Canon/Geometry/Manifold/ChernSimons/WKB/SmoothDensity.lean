/-
Densities of any weight on a manifold.
-/
import Canon.Topology.VectorBundle.Framing
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-!
# Densities on a manifold

A density of weight `r` on a manifold is a function on the frames of its tangent bundle which
scales by `|det g| ^ r` when a frame is changed by the matrix `g`. Half-densities, of weight `1/2`,
are the amplitudes of semi-classical wave functions.

## Main definitions

* `PrincipalBundle.densities`, `PrincipalBundle.halfDensities`: densities as functions on frames.
* `Manifold.IsSmoothDensity`: the density is smooth.
* `Manifold.IsInvariantDensity`: the Lie derivative of the density along a vector field vanishes.
-/

open Bundle Bundle.FrameBundle Set MulOpposite
open scoped Manifold ContDiff

noncomputable section

namespace PrincipalBundle

variable {B : Type*} [TopologicalSpace B] {n : ℕ}

/-- The densities of weight `r` on a manifold `B`, as functions `f` on its frames: `f` scales by
`|det g| ^ r` when a frame is changed by the matrix `g`. -/
def densities (P : PrincipalBundle (GL (Fin n) ℝ) B) (r : ℝ) : Submodule ℂ C(P.E, ℂ) where
  carrier := {f | ∀ (g : GL (Fin n) ℝ) (p : P.E),
    f (op g • p) = ((|(g : Matrix (Fin n) (Fin n) ℝ).det| ^ r : ℝ) : ℂ) * f p}
  add_mem' ha hb g p := by simp only [ContinuousMap.add_apply, ha g p, hb g p, mul_add]
  zero_mem' g p := by simp only [ContinuousMap.zero_apply, mul_zero]
  smul_mem' c f hf g p := by
    simp only [ContinuousMap.coe_smul, Pi.smul_apply, hf g p, smul_eq_mul, mul_left_comm]

/-- The half-densities: densities of weight `1/2`. -/
abbrev halfDensities (P : PrincipalBundle (GL (Fin n) ℝ) B) : Submodule ℂ C(P.E, ℂ) :=
  P.densities (1 / 2)

@[simp] theorem mem_densities (P : PrincipalBundle (GL (Fin n) ℝ) B) (r : ℝ) (f : C(P.E, ℂ)) :
    f ∈ P.densities r ↔ ∀ (g : GL (Fin n) ℝ) (p : P.E),
      f (op g • p) = ((|(g : Matrix (Fin n) (Fin n) ℝ).det| ^ r : ℝ) : ℂ) * f p :=
  Iff.rfl

end PrincipalBundle

namespace Manifold

variable {E' H : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H] (I : ModelWithCorners ℝ E' H) {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} (h : Module.finrank ℝ E' = n)

open scoped Classical in
/-- The coordinate frame at the point `x` for the chart at `x₀`: the partial derivatives along the
coordinates of this chart. Outside the domain of the chart it is some frame. -/
def coordFrame (x₀ x : M) : Frame n (TangentSpace I : M → Type _) x :=
  if hx : x ∈ (trivializationAt E' (TangentSpace I : M → Type _) x₀).baseSet then
    (((trivializationAt E' (TangentSpace I : M → Type _) x₀).linearEquivAt ℝ x hx).trans
      (modelEquiv E' h)).symm
  else Frame.default (modelEquiv E' h) _ x

/-- The function `f` on frames is a smooth density of weight `r`: its values on every smooth local
frame are smooth. -/
def IsSmoothDensity (r : ℝ)
    (f : C((Bundle.frameBundle E' (TangentSpace I : M → Type _) h).E, ℂ)) : Prop :=
  f ∈ (Bundle.frameBundle E' (TangentSpace I : M → Type _) h).densities r ∧
    ∀ (U : Set M) (s : (x : M) → Frame n (TangentSpace I : M → Type _) x), IsOpen U →
      IsLocalFrameOn I E' ∞ (fun i x => s x (Pi.single i 1)) U →
      ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (fun x => f ⟨x, s x⟩) U

variable {I h} in
/-- The density `f` is invariant under the vector field `Y`: its value on a smooth local frame is
constant along `Y` as soon as the frame is carried along by `Y`, which means that the Lie brackets
of `Y` with the vector fields of the frame vanish. For a smooth density and a smooth vector field
this says that the Lie derivative of `f` along `Y` is zero. -/
def IsInvariantDensity (f : C((Bundle.frameBundle E' (TangentSpace I : M → Type _) h).E, ℂ))
    (Y : (x : M) → TangentSpace I x) : Prop :=
  ∀ (U : Set M) (s : (x : M) → Frame n (TangentSpace I : M → Type _) x), IsOpen U →
    IsLocalFrameOn I E' ∞ (fun i x => s x (Pi.single i 1)) U →
    (∀ x ∈ U, ∀ i, VectorField.mlieBracket I Y (fun x => s x (Pi.single i 1)) x = 0) →
    ∀ x ∈ U, mfderiv I 𝓘(ℝ, ℂ) (fun x => f ⟨x, s x⟩) x (Y x) = 0

omit [FiniteDimensional ℝ E'] in
theorem coordFrame_apply_single [FiniteDimensional ℝ E'] (x₀ x : M)
    (hx : x ∈ (trivializationAt E' (TangentSpace I : M → Type _) x₀).baseSet) (i : Fin n) :
    coordFrame I h x₀ x (Pi.single i 1) =
      (trivializationAt E' (TangentSpace I : M → Type _) x₀).localFrame
        (Module.finBasisOfFinrankEq ℝ E' h) i x := by
  rw [Trivialization.localFrame_apply_of_mem_baseSet _ _ hx]
  simp only [coordFrame, dif_pos hx, Trivialization.basisAt, Module.Basis.map_apply, modelEquiv,
    LinearEquiv.symm_trans_apply, Module.Basis.equivFun_symm_apply]
  simp

theorem isLocalFrameOn_coordFrame (x₀ : M) :
    IsLocalFrameOn I E' ∞ (fun i x => coordFrame I h x₀ x (Pi.single i 1))
      (trivializationAt E' (TangentSpace I : M → Type _) x₀).baseSet :=
  ((trivializationAt E' (TangentSpace I : M → Type _) x₀).isLocalFrameOn_localFrame_baseSet I ∞
    (Module.finBasisOfFinrankEq ℝ E' h)).congr fun i x hx =>
      (coordFrame_apply_single I h x₀ x hx i).symm

theorem mk_eq_smul_coordFrame (x₀ x : M)
    (hx : x ∈ (trivializationAt E' (TangentSpace I : M → Type _) x₀).baseSet)
    (φ : Frame n (TangentSpace I : M → Type _) x) :
    (⟨x, φ⟩ : TotalSpace (GL (Fin n) ℝ) (Frame n (TangentSpace I : M → Type _))) =
      op (chart (modelEquiv E' h) _ hx φ) • ⟨x, coordFrame I h x₀ x⟩ := by
  rw [smul_def]
  simp only [unop_op, chart, MulEquiv.symm_apply_apply, coordFrame, dif_pos hx]
  congr 1
  rw [LinearEquiv.trans_assoc, LinearEquiv.self_trans_symm, LinearEquiv.trans_refl]

theorem det_chart_eq (x₀ x : M)
    (hx : x ∈ (trivializationAt E' (TangentSpace I : M → Type _) x₀).baseSet)
    (φ : Frame n (TangentSpace I : M → Type _) x) :
    ((chart (modelEquiv E' h) _ hx φ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det =
      (Matrix.of fun j i => modelEquiv E' h
        ((trivializationAt E' (TangentSpace I : M → Type _) x₀
          ⟨x, φ (Pi.single i 1)⟩).2) j).det := by
  congr 1

theorem apply_eq_abs_det_rpow_mul (r : ℝ)
    {f : C((Bundle.frameBundle E' (TangentSpace I : M → Type _) h).E, ℂ)}
    (hf : f ∈ (Bundle.frameBundle E' (TangentSpace I : M → Type _) h).densities r) (x₀ x : M)
    (hx : x ∈ (trivializationAt E' (TangentSpace I : M → Type _) x₀).baseSet)
    (φ : Frame n (TangentSpace I : M → Type _) x) :
    f ⟨x, φ⟩ = ((|((chart (modelEquiv E' h) _ hx φ : GL (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ).det| ^ r : ℝ) : ℂ) * f ⟨x, coordFrame I h x₀ x⟩ := by
  have e := mk_eq_smul_coordFrame I h x₀ x hx φ
  exact (congrArg f e).trans (hf _ _)

theorem contDiff_det_of {m : ℕ} :
    ContDiff ℝ ∞ fun a : Fin m → Fin m → ℝ => (Matrix.of a).det := by
  simp only [Matrix.det_apply']
  refine ContDiff.sum fun σ _ => contDiff_const.mul ?_
  exact contDiff_prod fun i _ => contDiff_apply_apply ℝ ℝ (σ i) i

theorem isSmoothDensity_iff_coordFrame (r : ℝ)
    (f : C((Bundle.frameBundle E' (TangentSpace I : M → Type _) h).E, ℂ))
    (hf : f ∈ (Bundle.frameBundle E' (TangentSpace I : M → Type _) h).densities r) :
    IsSmoothDensity I h r f ↔ ∀ x₀ : M,
      ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (fun x => f ⟨x, coordFrame I h x₀ x⟩)
        (trivializationAt E' (TangentSpace I : M → Type _) x₀).baseSet := by
  refine ⟨fun hs x₀ => hs.2 _ _ (trivializationAt _ _ x₀).open_baseSet
    (isLocalFrameOn_coordFrame I h x₀), fun hc => ⟨hf, fun U s hU hs x hxU => ?_⟩⟩
  set e := trivializationAt E' (TangentSpace I : M → Type _) x with he
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt E' _ x
  set σ := modelEquiv E' h
  let L : E' →L[ℝ] (Fin n → ℝ) := LinearMap.toContinuousLinearMap σ.toLinearMap
  let D : M → ℝ := fun y =>
    (Matrix.of fun j i => σ ((e ⟨y, s y (Pi.single i 1)⟩).2) j).det
  have hW : IsOpen (U ∩ e.baseSet) := hU.inter e.open_baseSet
  have hD : ContMDiffWithinAt I 𝓘(ℝ, ℝ) ∞ D (U ∩ e.baseSet) x := by
    have hv : ContMDiffWithinAt I 𝓘(ℝ, Fin n → Fin n → ℝ) ∞
        (fun y j i => σ ((e ⟨y, s y (Pi.single i 1)⟩).2) j) (U ∩ e.baseSet) x := by
      refine contMDiffWithinAt_pi_space.2 fun j => contMDiffWithinAt_pi_space.2 fun i => ?_
      have hsi : ContMDiffOn I (I.prod 𝓘(ℝ, E')) ∞
          (fun y => TotalSpace.mk' E' y (s y (Pi.single i 1))) (U ∩ e.baseSet) :=
        (hs.contMDiffOn i).mono inter_subset_left
      have hi : ContMDiffWithinAt I 𝓘(ℝ, E') ∞
          (fun y => (e ⟨y, s y (Pi.single i 1)⟩).2) (U ∩ e.baseSet) x :=
        (e.contMDiffOn_section_iff hW inter_subset_right).mp hsi x ⟨hxU, hx⟩
      exact ((ContinuousLinearMap.proj j).comp L).contDiff.comp_contMDiffWithinAt hi
    exact contDiff_det_of.comp_contMDiffWithinAt hv
  have hD0 : D x ≠ 0 := by
    have := det_chart_eq I h x x hx (s x)
    simp only [← he] at this
    change _ = D x at this
    rw [← this, ← Matrix.GeneralLinearGroup.val_det_apply]
    exact Units.ne_zero _
  have hg : ContDiffAt ℝ ∞ (fun t : ℝ => |t| ^ r) (D x) :=
    (Real.contDiffAt_rpow_const_of_ne (abs_pos.2 hD0).ne').comp _ (contDiffAt_abs hD0)
  have hprod : ContMDiffWithinAt I 𝓘(ℝ, ℂ) ∞
      (fun y => (|D y| ^ r) • f ⟨y, coordFrame I h x y⟩) (U ∩ e.baseSet) x :=
    (hg.comp_contMDiffWithinAt hD).smul ((hc x x hx).mono inter_subset_right)
  have heq : ∀ y ∈ U ∩ e.baseSet,
      f ⟨y, s y⟩ = (|D y| ^ r) • f ⟨y, coordFrame I h x y⟩ := by
    intro y hy
    rw [apply_eq_abs_det_rpow_mul I h r hf x y hy.2 (s y), det_chart_eq I h x y hy.2 (s y),
      Complex.real_smul]
  exact (contMDiffWithinAt_inter' (mem_nhdsWithin_of_mem_nhds
    (e.open_baseSet.mem_nhds hx))).mp (hprod.congr heq (heq x ⟨hxU, hx⟩))

end Manifold
