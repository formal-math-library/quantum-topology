import Canon.AlgebraicGeometry.CharacterVariety.InvariantFunction
import Canon.AlgebraicTopology.CharacteristicClass.ChernWeil.Universal
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Quaternion
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Complex
import Mathlib.Topology.Algebra.Module.FiniteDimension

open scoped Manifold ContDiff Quaternion
open LieGroup CharacterVariety

noncomputable section

namespace LieGroup.Sanity

section UnitsCalculus

variable {R F : Type*} [NormedRing R] [CompleteSpace R] [NormedAlgebra ℝ R]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- On `Rˣ`, whose chart is `val`, the map `u ↦ g u` has the derivative of `g` at `u`. -/
theorem hasMFDerivAt_comp_val {g : R → F} {g' : R →L[ℝ] F} (x : Rˣ)
    (hg : HasFDerivAt g g' (x : R)) : HasMFDerivAt 𝓘(ℝ, R) 𝓘(ℝ, F) (fun y : Rˣ => g y) x g' := by
  refine ⟨hg.continuousAt.comp Units.continuous_val.continuousAt, ?_⟩
  have hsymm : ∀ u : Rˣ, (extChartAt 𝓘(ℝ, R) x).symm (u : R) = u := fun u => by
    rw [extChartAt_coe_symm, Function.comp_apply, modelWithCornersSelf_coe_symm, id]
    exact (chartAt R x).left_inv (by rw [Units.chartAt_source]; trivial)
  have key : HasFDerivAt (writtenInExtChartAt 𝓘(ℝ, R) 𝓘(ℝ, F) x fun y : Rˣ => g y) g' (x : R) := by
    refine hg.congr_of_eventuallyEq ?_
    filter_upwards [Units.isOpenEmbedding_val.isOpen_range.mem_nhds ⟨x, rfl⟩] with y hy
    obtain ⟨u, rfl⟩ := hy
    show extChartAt 𝓘(ℝ, F) _ (g ((extChartAt 𝓘(ℝ, R) x).symm u : R)) = g u
    rw [hsymm, extChartAt_model_space_eq_id]
    rfl
  exact key.hasFDerivWithinAt

/-- On `Rˣ`, a self-map `f` with `f u = g u` in `R` has the derivative of `g` at `u`. -/
theorem hasMFDerivAt_units {f : Rˣ → Rˣ} {g : R → R} {g' : R →L[ℝ] R} (x : Rˣ)
    (hf : ∀ u, (f u : R) = g u) (hg : HasFDerivAt g g' (x : R)) :
    HasMFDerivAt 𝓘(ℝ, R) 𝓘(ℝ, R) f x g' := by
  have hfg : (Units.val ∘ f) = g ∘ Units.val := funext hf
  refine ⟨?_, ?_⟩
  · rw [Units.isOpenEmbedding_val.isInducing.continuousAt_iff, hfg]
    exact hg.continuousAt.comp Units.continuous_val.continuousAt
  have hsymm : ∀ u : Rˣ, (extChartAt 𝓘(ℝ, R) x).symm (u : R) = u := fun u => by
    rw [extChartAt_coe_symm, Function.comp_apply, modelWithCornersSelf_coe_symm, id]
    exact (chartAt R x).left_inv (by rw [Units.chartAt_source]; trivial)
  have key : HasFDerivAt (writtenInExtChartAt 𝓘(ℝ, R) 𝓘(ℝ, R) x f) g' (x : R) := by
    refine hg.congr_of_eventuallyEq ?_
    filter_upwards [Units.isOpenEmbedding_val.isOpen_range.mem_nhds ⟨x, rfl⟩] with y hy
    obtain ⟨u, rfl⟩ := hy
    show extChartAt 𝓘(ℝ, R) (f x) (f ((extChartAt 𝓘(ℝ, R) x).symm u)) = g u
    rw [hsymm]
    exact hf u
  exact key.hasFDerivWithinAt

/-- Conversely, a map `u ↦ g u` on `Rˣ` differentiable in the manifold sense at `x` is
differentiable at `x` as a map on `R`. -/
theorem differentiableAt_of_mdifferentiableAt_val {g : R → F} (x : Rˣ)
    (h : MDifferentiableAt 𝓘(ℝ, R) 𝓘(ℝ, F) (fun y : Rˣ => g y) x) :
    DifferentiableAt ℝ g (x : R) := by
  have hsymm : ∀ u : Rˣ, (extChartAt 𝓘(ℝ, R) x).symm (u : R) = u := fun u => by
    rw [extChartAt_coe_symm, Function.comp_apply, modelWithCornersSelf_coe_symm, id]
    exact (chartAt R x).left_inv (by rw [Units.chartAt_source]; trivial)
  have hw :
      DifferentiableAt ℝ (writtenInExtChartAt 𝓘(ℝ, R) 𝓘(ℝ, F) x fun y : Rˣ => g y) (x : R) := by
    have := ((mdifferentiableAt_iff _ _).1 h).2
    rwa [modelWithCornersSelf_coe, Set.range_id, differentiableWithinAt_univ] at this
  refine hw.congr_of_eventuallyEq ?_
  filter_upwards [Units.isOpenEmbedding_val.isOpen_range.mem_nhds ⟨x, rfl⟩] with y hy
  obtain ⟨u, rfl⟩ := hy
  show g u = extChartAt 𝓘(ℝ, F) _ (g ((extChartAt 𝓘(ℝ, R) x).symm u : R))
  rw [hsymm, extChartAt_model_space_eq_id]
  rfl

/-- On `Rˣ`, `Ad P X = P X P⁻¹`. -/
theorem adjointRep_units (P : Rˣ) (X : R) :
    @id R (adjointRep 𝓘(ℝ, R) P X) = (P : R) * X * (↑P⁻¹ : R) := by
  have h := hasMFDerivAt_units (1 : Rˣ) (f := fun A : Rˣ => P * A * P⁻¹)
    (fun u => by rw [ContinuousLinearMap.mulLeftRight_apply]; rfl)
    (ContinuousLinearMap.mulLeftRight ℝ R (P : R) (↑P⁻¹ : R)).hasFDerivAt
  rw [adjointRep, h.mfderiv]
  exact ContinuousLinearMap.mulLeftRight_apply ℝ R _ _ X

end UnitsCalculus

/-- The character `A ↦ A` of `GL(1, ℝ) = ℝˣ`. -/
def unitsVal : InvariantFunction 𝓘(ℝ, ℝ) ℝˣ where
  toFun A := A
  contMDiff_toFun := Units.contMDiff_val
  apply_conj P A := by rw [mul_inv_cancel_comm]

/-- In the abelian Lie group `ℝˣ`, `Ad P = id`. -/
theorem adjointRep_eq_id_of_comm (P : ℝˣ) : adjointRep 𝓘(ℝ, ℝ) P = ContinuousLinearMap.id ℝ _ := by
  have : (fun A : ℝˣ => P * A * P⁻¹) = id := funext fun A => mul_inv_cancel_comm P A
  rw [adjointRep, this, mfderiv_id]

/-- The trace form `m(X, Y) = X Y` of `GL(1, ℝ)` as an orthogonal structure. -/
def realOrth : OrthogonalStructure 𝓘(ℝ, ℝ) ℝˣ where
  form := LinearMap.mul ℝ ℝ
  nondegenerate := ⟨fun x h => (mul_one (@id ℝ x)).symm.trans (h (1 : ℝ)),
    fun y h => (one_mul (@id ℝ y)).symm.trans (h (1 : ℝ))⟩
  isSymm := ⟨fun x y => mul_comm (@id ℝ x) (@id ℝ y)⟩
  adjoint_invariant P X Y := by rw [adjointRep_eq_id_of_comm]; rfl

/-- The character `A ↦ 4 Re A` of the left-multiplication representation `ℍˣ → GL(4, ℝ)`. -/
def quatTrace : InvariantFunction 𝓘(ℝ, ℍ) ℍˣ where
  toFun A := 4 * (A : ℍ).re
  contMDiff_toFun :=
    (contDiff_const.mul (⟨QuaternionAlgebra.reₗ _ _ _, Quaternion.continuous_re⟩ :
      ℍ →L[ℝ] ℝ).contDiff).comp_contMDiff Units.contMDiff_val
  apply_conj P A := by
    have hc : ∀ a b : ℍ, (a * b).re = (b * a).re := fun a b => by
      simp only [Quaternion.re_mul]; ring
    simp only [Units.val_mul]
    rw [hc ((P : ℍ) * A) _, ← mul_assoc, Units.inv_mul, one_mul]

/-- Test (the character of a representation is invariant), on the non-abelian `ℍˣ`:
`A ↦ 4 Re A` is an invariant function. -/
theorem quatTrace_invariant :
    ∃ f : InvariantFunction 𝓘(ℝ, ℍ) ℍˣ, ∀ A : ℍˣ, f A = 4 * (A : ℍ).re :=
  ⟨quatTrace, fun _ => rfl⟩

/-- The unit `j ∈ ℍˣ`. -/
def unitJ : ℍˣ :=
  Units.mk0 ⟨0, 0, 1, 0⟩ fun h => by simpa using congrArg (fun q : ℍ => q.imJ) h

/-- The unit `i ∈ ℍˣ`. -/
def unitI : ℍˣ :=
  Units.mk0 ⟨0, 1, 0, 0⟩ fun h => by simpa using congrArg (fun q : ℍ => q.imI) h

/-- Non-instance: the `k`-coordinate `A ↦ Im_k A` on `ℍˣ` is not an invariant function
(invariance would force `Im_k(j i) = Im_k(i j)`, but `j i = -k`, `i j = k`). -/
theorem imK_not_invariant :
    ¬ ∃ f : InvariantFunction 𝓘(ℝ, ℍ) ℍˣ, ∀ A : ℍˣ, f A = (A : ℍ).imK := by
  rintro ⟨f, hf⟩
  have h := f.apply_conj unitJ (unitI * unitJ)
  rw [← mul_assoc, mul_inv_cancel_right] at h
  change f (unitJ * unitI) = f (unitI * unitJ) at h
  rw [hf, hf] at h
  change ((unitJ : ℍ) * unitI).imK = ((unitI : ℍ) * unitJ).imK at h
  rw [Quaternion.imK_mul, Quaternion.imK_mul] at h
  change (0 : ℝ) * 0 + 0 * 0 - 1 * 1 + 0 * 0 = 0 * 0 + 1 * 1 - 0 * 0 + 0 * 0 at h
  norm_num at h

/-- Degenerate case (abelian `G`): on `ℝˣ` every `C¹` function is an invariant function. -/
theorem exists_invariantFunction_of_contMDiff (g : ℝˣ → ℝ)
    (hg : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) 1 g) : ∃ f : InvariantFunction 𝓘(ℝ, ℝ) ℝˣ, ⇑f = g :=
  ⟨⟨g, hg, fun P A => by rw [mul_inv_cancel_comm]⟩, rfl⟩

/-- Non-instance failing only the `C¹` field: `A ↦ |A - 2|` on the abelian `ℝˣ` is
conjugation invariant but not differentiable at `A = 2`, so it is not an invariant function. -/
theorem abs_sub_two_not_invariant :
    ¬ ∃ f : InvariantFunction 𝓘(ℝ, ℝ) ℝˣ, ∀ A : ℝˣ, f A = |(A : ℝ) - 2| := by
  rintro ⟨f, hf⟩
  have hd := f.contMDiff_toFun.mdifferentiable one_ne_zero (Units.mk0 (2 : ℝ) two_ne_zero)
  have hfun : f.toFun = fun A : ℝˣ => (fun a : ℝ => |a - 2|) A := funext hf
  rw [hfun] at hd
  have h2 := differentiableAt_of_mdifferentiableAt_val (g := fun a : ℝ => |a - 2|)
    (Units.mk0 (2 : ℝ) two_ne_zero) hd
  rw [Units.val_mk0] at h2
  refine not_differentiableAt_abs_zero ?_
  have hs : DifferentiableAt ℝ (fun v : ℝ => v + 2) 0 := differentiableAt_id.add_const 2
  have h3 : DifferentiableAt ℝ ((fun a : ℝ => |a - 2|) ∘ fun v : ℝ => v + 2) 0 :=
    DifferentiableAt.comp (0 : ℝ) (by rwa [zero_add]) hs
  refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => ?_)
  simp

/-- Degenerate case: the adjoint representation of the abelian Lie group `ℝˣ` is trivial. -/
theorem adjointRep_realUnits (P : ℝˣ) (X : ℝ) : (adjointRep 𝓘(ℝ, ℝ) P X : ℝ) = X := by
  rw [adjointRep_eq_id_of_comm]; rfl

/-- Test (the trace form of a reductive matrix group is an orthogonal structure), for
`GL(1, ℝ)`: `m(X, Y) = X Y` is one. -/
theorem traceForm_orthogonal :
    ∃ m : OrthogonalStructure 𝓘(ℝ, ℝ) ℝˣ, ∀ X Y : ℝ, m.form X Y = X * Y :=
  ⟨realOrth, fun _ _ => rfl⟩

/-- Non-instance: the zero form on `𝔤 = ℝ` is not an orthogonal structure. -/
theorem zero_not_orthogonal : ¬ ∃ m : OrthogonalStructure 𝓘(ℝ, ℝ) ℝˣ, m.form = 0 := by
  rintro ⟨m, hm⟩
  have h := m.nondegenerate.1 (1 : ℝ) fun y => by rw [hm]; rfl
  exact one_ne_zero (α := ℝ) h

/-- `Re(a b) = Re(b a)` in `ℍ`. -/
theorem quat_re_mul_comm (a b : ℍ) : (a * b).re = (b * a).re := by
  simp only [Quaternion.re_mul]; ring

/-- The trace form `m(X, Y) = Re(X Y)` of `ℍ` (a quarter of the trace form of the
left-multiplication representation `ℍˣ → GL(4, ℝ)`) as an orthogonal structure on `ℍˣ`. -/
def quatOrth : OrthogonalStructure 𝓘(ℝ, ℍ) ℍˣ where
  form := (LinearMap.mul ℝ ℍ).compr₂ (QuaternionAlgebra.reₗ _ _ _)
  nondegenerate := by
    have key : ∀ x : ℍ, (∀ y : ℍ, (x * y).re = 0) → x = 0 := fun x h => by
      have hx := h (star x)
      rw [Quaternion.self_mul_star, Quaternion.re_coe] at hx
      exact Quaternion.normSq_eq_zero.1 hx
    exact ⟨fun x h => key x h, fun y h => key y fun x => (quat_re_mul_comm y x).trans (h x)⟩
  isSymm := ⟨fun x y => quat_re_mul_comm x y⟩
  adjoint_invariant P X Y := by
    have key : ∀ X Y : ℍ, ((P : ℍ) * X * ↑P⁻¹ * (P * Y * ↑P⁻¹)).re = (X * Y).re := fun X Y => by
      have h : (P : ℍ) * X * ↑P⁻¹ * (P * Y * ↑P⁻¹) = P * (X * Y) * ↑P⁻¹ := by
        simp only [mul_assoc, Units.inv_mul_cancel_left]
      rw [h, quat_re_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]
    exact (congrArg₂ (fun a b : ℍ => (a * b).re) (adjointRep_units P X)
      (adjointRep_units P Y)).trans (key X Y)

/-- Test (the trace form of a reductive matrix group is an orthogonal structure), on the
non-abelian `ℍˣ`, where `Ad P X = P X P⁻¹` is not the identity: `m(X, Y) = Re(X Y)` is one. -/
theorem quatTraceForm_orthogonal :
    ∃ m : OrthogonalStructure 𝓘(ℝ, ℍ) ℍˣ, ∀ X Y : ℍ, m.form X Y = (X * Y).re :=
  ⟨quatOrth, fun _ _ => rfl⟩

/-- `(1 + i) (1 - i) / 2 = 1`. -/
theorem onePlusI_mul_inv : (⟨1, 1, 0, 0⟩ : ℍ) * ⟨1 / 2, -1 / 2, 0, 0⟩ = 1 := by
  ext <;> norm_num [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

/-- `(1 - i) / 2 · (1 + i) = 1`. -/
theorem inv_mul_onePlusI : (⟨1 / 2, -1 / 2, 0, 0⟩ : ℍ) * ⟨1, 1, 0, 0⟩ = 1 := by
  ext <;> norm_num [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

/-- The unit `1 + i ∈ ℍˣ`, with inverse `(1 - i) / 2`. -/
def unitOnePlusI : ℍˣ :=
  ⟨⟨1, 1, 0, 0⟩, ⟨1 / 2, -1 / 2, 0, 0⟩, onePlusI_mul_inv, inv_mul_onePlusI⟩

/-- `(1 + i) j (1 - i) / 2 = k`. -/
theorem onePlusI_conj_j :
    (⟨1, 1, 0, 0⟩ : ℍ) * ⟨0, 0, 1, 0⟩ * ⟨1 / 2, -1 / 2, 0, 0⟩ = ⟨0, 0, 0, 1⟩ := by
  ext <;> norm_num [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

/-- `Ad(1 + i) j = k`. -/
theorem adjointRep_unitOnePlusI_j :
    @id ℍ (adjointRep 𝓘(ℝ, ℍ) unitOnePlusI (⟨0, 0, 1, 0⟩ : ℍ)) = ⟨0, 0, 0, 1⟩ :=
  (adjointRep_units unitOnePlusI _).trans onePlusI_conj_j

/-- Non-instance failing only `Ad`-invariance: the form `x₀y₀ + x₁y₁ + x₂y₂ + 2x₃y₃` on `ℍ` is
symmetric and nondegenerate but not an orthogonal structure on `ℍˣ`, since `Ad(1 + i) j = k`
while `j` and `k` have different lengths for it. -/
theorem weightedForm_not_orthogonal : ¬ ∃ m : OrthogonalStructure 𝓘(ℝ, ℍ) ℍˣ, ∀ X Y : ℍ,
    m.form X Y = X.re * Y.re + X.imI * Y.imI + X.imJ * Y.imJ + 2 * (X.imK * Y.imK) := by
  rintro ⟨m, hm⟩
  have h := m.adjoint_invariant unitOnePlusI (⟨0, 0, 1, 0⟩ : ℍ) (⟨0, 0, 1, 0⟩ : ℍ)
  have key : ∀ v w : ℍ, v = ⟨0, 0, 0, 1⟩ → w = ⟨0, 0, 1, 0⟩ → m.form v v = m.form w w →
      False := fun v w hv hw h => by
    rw [hm, hm, hv, hw] at h
    norm_num at h
  exact key _ _ adjointRep_unitOnePlusI_j rfl h

/-- Non-instance failing only symmetry: on the abelian group `ℂˣ`, where `Ad` is trivial, the
area form `m(X, Y) = Re X Im Y - Im X Re Y` is nondegenerate and invariant but alternating. -/
theorem areaForm_not_orthogonal : ¬ ∃ m : OrthogonalStructure 𝓘(ℝ, ℂ) ℂˣ, ∀ X Y : ℂ,
    m.form X Y = X.re * Y.im - X.im * Y.re := by
  rintro ⟨m, hm⟩
  have h : m.form (1 : ℂ) Complex.I = m.form Complex.I (1 : ℂ) := m.isSymm.eq _ _
  rw [hm, hm] at h
  norm_num at h

/-- `F̃(A) X = A X` for the character `A ↦ A` of `GL(1, ℝ)`: the differential at `A`,
translated back to `1`. -/
theorem equivariantDifferential_unitsVal (A : ℝˣ) (X : ℝ) :
    unitsVal.equivariantDifferential A X = A * X := by
  have h := hasMFDerivAt_comp_val (1 : ℝˣ) ((hasDerivAt_id' (1 : ℝ)).const_mul (A : ℝ)).hasFDerivAt
  show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun B : ℝˣ => (A : ℝ) * (B : ℝ)) 1 X = _
  rw [h.mfderiv]
  exact (ContinuousLinearMap.toSpanSingleton_apply (R₁ := ℝ) ((A : ℝ) * 1) X).trans
    (by rw [smul_eq_mul]; ring)

/-- Degenerate case: a constant invariant function has zero equivariant differential. -/
theorem equivariantDifferential_const {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G]
    [ChartedSpace H G] [Group G] [LieGroup I ∞ G] (c : ℝ) (A : G) :
    (⟨fun _ => c, contMDiff_const, fun _ _ => rfl⟩ : InvariantFunction I G).equivariantDifferential
      A = 0 :=
  mfderiv_const

/-- Characterisation: `m (F A) X = F̃(A) X`. -/
theorem form_variation {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type*}
    [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    (m : OrthogonalStructure I G) (f : InvariantFunction I G) (A : G) (X : GroupLieAlgebra I G) :
    m.form (m.variation f A) X = f.equivariantDifferential A X := by
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  exact LinearMap.BilinForm.apply_toDual_symm_apply _ X

/-- Goldman's `F(A) = A` for the trace on `GL(n, ℝ)` and the trace form, for `n = 1`. -/
theorem variation_unitsVal (A : ℝˣ) : @id ℝ (realOrth.variation unitsVal A) = A := by
  have h := form_variation realOrth unitsVal A (1 : ℝ)
  rw [equivariantDifferential_unitsVal, mul_one] at h
  exact (mul_one (@id ℝ (realOrth.variation unitsVal A))).symm.trans h

/-- `F_α(φ) = F(φ α)`: on `ℝˣ`, `F_α(φ) = φ α`. -/
theorem variationMap_unitsVal {π : Type*} [Group π] (α : π) (φ : π →* ℝˣ) :
    @id ℝ (realOrth.variationMap unitsVal α φ) = φ α :=
  variation_unitsVal (φ α)

/-- Degenerate case `α = 1`: `F_1(φ) = F(1) = 1` for every `φ`. -/
theorem variationMap_one {π : Type*} [Group π] (φ : π →* ℝˣ) :
    @id ℝ (realOrth.variationMap unitsVal (1 : π) φ) = 1 := by
  rw [variationMap_unitsVal, map_one, Units.val_one]

/-- Degenerate case: for any orthogonal structure (`E` finite-dimensional), the variation of a
constant invariant function is `0`. -/
theorem variation_const {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type*}
    [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    (m : OrthogonalStructure I G) (c : ℝ) (A : G) :
    m.variation (⟨fun _ => c, contMDiff_const, fun _ _ => rfl⟩ : InvariantFunction I G) A = 0 :=
  m.nondegenerate.1 _ fun X => by
    rw [form_variation, equivariantDifferential_const]
    rfl

/-- For abelian `G`, `Hom(π, G) → Hom(π, G)/G` is injective (`Hom(π, G)/G = Hom(π, G)`). -/
theorem repClass_injective_of_comm (π G : Type*) [Group π] [CommGroup G] :
    Function.Injective (repClass : (π →* G) → HomQuotient π G) := fun φ ψ h => by
  obtain ⟨g, hg⟩ := Quotient.exact h
  exact (MonoidHom.ext fun γ => by rw [hg γ, mul_inv_cancel_comm]).symm

/-- `φ ↦ [φ]` is continuous for the compact-open topology. -/
theorem continuous_repClass (π G : Type*) [Group π] [Group G] [TopologicalSpace G] :
    @Continuous _ _ (homTopology π G) inferInstance (repClass : (π →* G) → HomQuotient π G) :=
  continuous_coinduced_rng

/-- Test, topologically: for abelian `G`, `φ ↦ [φ]` is open, so `Hom(π, G)/G ≅ Hom(π, G)`. -/
theorem isOpenMap_repClass_of_comm (π G : Type*) [Group π] [CommGroup G] [TopologicalSpace G] :
    @IsOpenMap _ _ (homTopology π G) inferInstance (repClass : (π →* G) → HomQuotient π G) :=
  fun U hU => by
    show @IsOpen _ (homTopology π G) (repClass ⁻¹' (repClass '' U))
    rwa [Set.preimage_image_eq U (repClass_injective_of_comm π G)]

/-- Evaluation `φ ↦ φ γ` is continuous on `Hom(π, G)`. -/
theorem continuous_eval (π G : Type*) [Group π] [Group G] [TopologicalSpace G] (γ : π) :
    @Continuous _ _ (homTopology π G) inferInstance fun φ : π →* G => φ γ := by
  let _ := homTopology π G
  exact (continuous_apply γ).comp continuous_induced_dom

/-- The relation variety `{(A, B) ∈ G^g × G^g | ∏ᵢ [Aᵢ, Bᵢ] = 1}`. -/
abbrev RelationVariety (g : ℕ) (G : Type*) [Group G] : Type _ :=
  {AB : (Fin g → G) × (Fin g → G) //
    FreeGroup.lift (Sum.elim AB.1 AB.2) (SurfaceGroup.relator g) = 1}

/-- `φ ↦ (φ aᵢ, φ bᵢ)ᵢ : Hom(π₁ Σ_g, G) ≃ {(A, B) | ∏ᵢ [Aᵢ, Bᵢ] = 1}`, inverse to
`PresentedGroup.toGroup`. -/
def surfaceGroupHomEquiv (g : ℕ) (G : Type*) [Group G] :
    (SurfaceGroup g →* G) ≃ RelationVariety g G where
  toFun φ := ⟨(fun i => φ (.of (Sum.inl i)), fun i => φ (.of (Sum.inr i))), by
    have h : FreeGroup.lift (Sum.elim (fun i => φ (.of (Sum.inl i))) fun i => φ (.of (Sum.inr i)))
        = φ.comp (PresentedGroup.mk _) :=
      FreeGroup.ext_hom _ _ fun x => by cases x <;> simp [PresentedGroup.of]
    change FreeGroup.lift (Sum.elim (fun i => φ (.of (Sum.inl i))) fun i => φ (.of (Sum.inr i)))
      (SurfaceGroup.relator g) = 1
    rw [h, MonoidHom.comp_apply, PresentedGroup.one_of_mem (Set.mem_singleton _), map_one]⟩
  invFun AB := PresentedGroup.toGroup (f := Sum.elim AB.1.1 AB.1.2) fun r hr => by
    rw [Set.mem_singleton_iff.1 hr]; exact AB.2
  left_inv φ := PresentedGroup.ext fun x => by cases x <;> simp
  right_inv AB := Subtype.ext (Prod.ext (funext fun i => by simp) (funext fun i => by simp))

/-- Test (relation variety), set-theoretically: `Hom(π₁ Σ_g, G)` is in bijection with
`{(A, B) ∈ G^{2g} | ∏ᵢ [Aᵢ, Bᵢ] = 1}` by evaluation at the generators. -/
theorem exists_surfaceGroupHom_equiv (g : ℕ) (G : Type*) [Group G] :
    ∃ e : (SurfaceGroup g →* G) ≃ RelationVariety g G, ∀ φ,
      (e φ : (Fin g → G) × (Fin g → G)) =
        (fun i => φ (.of (Sum.inl i)), fun i => φ (.of (Sum.inr i))) :=
  ⟨surfaceGroupHomEquiv g G, fun _ => rfl⟩

/-- Test (relation variety), topologically: for a topological group `G`, evaluation at the
generators is a homeomorphism from `Hom(π₁ Σ_g, G)` with `homTopology` onto the relation
variety with the subspace topology of `G^{2g}`. This fails for the discrete topology on `Hom`
(for `g = 1`, `G = ℝˣ` the relation variety is `ℝˣ × ℝˣ`, which is not discrete). -/
theorem exists_surfaceGroupHom_homeomorph (g : ℕ) (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    ∃ e : @Homeomorph (SurfaceGroup g →* G) (RelationVariety g G) (homTopology _ G) _, ∀ φ,
      (e φ : (Fin g → G) × (Fin g → G)) =
        (fun i => φ (.of (Sum.inl i)), fun i => φ (.of (Sum.inr i))) := by
  let _ := homTopology (SurfaceGroup g) G
  refine ⟨{ surfaceGroupHomEquiv g G with
    continuous_toFun := ?_
    continuous_invFun := ?_ }, fun _ => rfl⟩
  · exact ((continuous_pi fun i => continuous_eval _ G _).prodMk
      (continuous_pi fun i => continuous_eval _ G _)).subtype_mk _
  · refine continuous_induced_rng.2 (continuous_pi fun x => ?_)
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ x
    change Continuous fun AB : RelationVariety g G => FreeGroup.lift (Sum.elim AB.1.1 AB.1.2) w
    induction w using FreeGroup.induction_on with
    | C1 => simp only [map_one]; exact continuous_const
    | of a =>
      simp only [FreeGroup.lift_apply_of]
      cases a with
      | inl i => exact (continuous_apply i).comp (continuous_fst.comp continuous_subtype_val)
      | inr i => exact (continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)
    | inv_of a h => simp only [map_inv]; exact h.inv
    | mul x y hx hy => simp only [map_mul]; exact hx.mul hy

/-- Degenerate case `α = 1`: `f_1 = f(1)` is constant on `Hom(π, G)/G`. -/
theorem invariantFunction_one {π G : Type*} [Group π] [Group G] (f : G → ℝ)
    (hf : ∀ g x, f (g * x * g⁻¹) = f x) (x : HomQuotient π G) :
    invariantFunction f hf (1 : π) x = f 1 := by
  induction x using Quotient.inductionOn with
  | h φ => exact congrArg f (map_one φ)

/-- `f_α([j φ j⁻¹]) = f_α([φ]) = 4 Re φ(α)` for the character of `ℍˣ`. -/
theorem invariantFunction_quat_conj {π : Type*} [Group π] (α : π) (φ : π →* ℍˣ) :
    invariantFunction quatTrace quatTrace.apply_conj α
      (repClass ((MulAut.conj unitJ).toMonoidHom.comp φ)) = 4 * (φ α : ℍ).re :=
  quatTrace.apply_conj unitJ (φ α)

section GLTwo

local notation "E₂" => (Fin 2 → ℝ)
local notation "L₂" => (E₂ →L[ℝ] E₂)

/-- `GL(ℝ²) = End(ℝ²)ˣ` is a Lie group modelled on `End(ℝ²)`. -/
example : LieGroup 𝓘(ℝ, L₂) ∞ L₂ˣ := inferInstance

/-- The trace `End(ℝ²) → ℝ` as a continuous linear map. -/
def traceCLM : L₂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((LinearMap.trace ℝ E₂).comp (ContinuousLinearMap.coeLM ℝ))

/-- `traceCLM T = tr T`. -/
theorem traceCLM_apply (T : L₂) : traceCLM T = LinearMap.trace ℝ E₂ (T : E₂ →ₗ[ℝ] E₂) := rfl

/-- The trace of an endomorphism of `ℝ²` is the trace of its matrix in the standard basis. -/
theorem traceCLM_eq_matrix (T : L₂) :
    traceCLM T = Matrix.trace (LinearMap.toMatrix' (T : E₂ →ₗ[ℝ] E₂)) :=
  LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin 2)) _

/-- The matrix of a product of endomorphisms of `ℝ²`. -/
theorem toMatrix'_coe_mul (T S : L₂) :
    LinearMap.toMatrix' ((T * S : L₂) : E₂ →ₗ[ℝ] E₂) =
      LinearMap.toMatrix' (T : E₂ →ₗ[ℝ] E₂) * LinearMap.toMatrix' (S : E₂ →ₗ[ℝ] E₂) := by
  have h : ((T * S : L₂) : E₂ →ₗ[ℝ] E₂) = (T : E₂ →ₗ[ℝ] E₂) * (S : E₂ →ₗ[ℝ] E₂) := rfl
  rw [h, LinearMap.toMatrix'_mul]

/-- `tr(T S) = tr(S T)` on `End(ℝ²)`. -/
theorem traceCLM_mul_comm (T S : L₂) : traceCLM (T * S) = traceCLM (S * T) := by
  rw [traceCLM_eq_matrix, traceCLM_eq_matrix, toMatrix'_coe_mul, toMatrix'_coe_mul,
    Matrix.trace_mul_comm]

/-- `tr(P T P⁻¹) = tr T` for `P ∈ GL(ℝ²)`. -/
theorem traceCLM_conj (P : L₂ˣ) (T : L₂) : traceCLM (P * T * ↑P⁻¹) = traceCLM T := by
  rw [traceCLM_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]

/-- The character `A ↦ tr A` of the standard representation of `GL(2, ℝ)`: Goldman's prototype
of an invariant function (1.1). -/
def gl2Trace : InvariantFunction 𝓘(ℝ, L₂) L₂ˣ where
  toFun A := LinearMap.trace ℝ E₂ ((A : L₂) : E₂ →ₗ[ℝ] E₂)
  contMDiff_toFun := traceCLM.contDiff.comp_contMDiff Units.contMDiff_val
  apply_conj P A := traceCLM_conj P A

/-- Test (the character of a representation is invariant) on the rank-2 group `GL(2, ℝ)`. -/
theorem gl2Trace_invariant : ∃ f : InvariantFunction 𝓘(ℝ, L₂) L₂ˣ,
    ∀ A : L₂ˣ, f A = LinearMap.trace ℝ E₂ ((A : L₂) : E₂ →ₗ[ℝ] E₂) :=
  ⟨gl2Trace, fun _ => rfl⟩

/-- The trace form on `M₂(ℝ)` separates: `tr(X Y) = 0` for all `Y` forces `X = 0` (test against
the matrix units `E_{ji}`, since `tr(X E_{ji}) = X_{ij}`). -/
theorem eq_zero_of_trace_mul_eq_zero (X : Matrix (Fin 2) (Fin 2) ℝ)
    (h : ∀ Y : Matrix (Fin 2) (Fin 2) ℝ, Matrix.trace (X * Y) = 0) : X = 0 := by
  ext i j
  have hij := h (Matrix.single j i 1)
  rw [Matrix.trace_mul_single] at hij
  simpa using hij

/-- The trace form on `End(ℝ²)` separates: `tr(T S) = 0` for all `S` forces `T = 0`. -/
theorem eq_zero_of_traceCLM_mul_eq_zero (T : L₂) (h : ∀ S : L₂, traceCLM (T * S) = 0) :
    T = 0 := by
  have hm : LinearMap.toMatrix' (T : E₂ →ₗ[ℝ] E₂) = 0 := by
    refine eq_zero_of_trace_mul_eq_zero _ fun N => ?_
    have hN := h (LinearMap.toContinuousLinearMap (Matrix.toLin' N))
    rwa [traceCLM_eq_matrix, toMatrix'_coe_mul, LinearMap.coe_toContinuousLinearMap,
      LinearMap.toMatrix'_toLin'] at hN
  exact ContinuousLinearMap.coe_injective
    (LinearMap.toMatrix'.injective (by rw [hm, ContinuousLinearMap.toLinearMap_zero, map_zero]))

/-- The trace form `m(X, Y) = tr(X Y)` on `gl(2, ℝ) = End(ℝ²)` as an orthogonal structure on
`GL(2, ℝ)`: Goldman's trace form of a reductive matrix group (1.3, 1.4). -/
def gl2TraceForm : OrthogonalStructure 𝓘(ℝ, L₂) L₂ˣ where
  form := (LinearMap.mul ℝ L₂).compr₂ (traceCLM : L₂ →ₗ[ℝ] ℝ)
  nondegenerate :=
    ⟨fun X h => eq_zero_of_traceCLM_mul_eq_zero X h,
      fun Y h => eq_zero_of_traceCLM_mul_eq_zero Y fun X => (traceCLM_mul_comm Y X).trans (h X)⟩
  isSymm := ⟨fun X Y => traceCLM_mul_comm X Y⟩
  adjoint_invariant P X Y := by
    have key : ∀ X Y : L₂, traceCLM ((P : L₂) * X * ↑P⁻¹ * (P * Y * ↑P⁻¹)) = traceCLM (X * Y) :=
      fun X Y => by
        have h : (P : L₂) * X * ↑P⁻¹ * (P * Y * ↑P⁻¹) = P * (X * Y) * ↑P⁻¹ := by
          simp only [mul_assoc, Units.inv_mul_cancel_left]
        rw [h, traceCLM_conj]
    exact (congrArg₂ (fun a b : L₂ => traceCLM (a * b)) (adjointRep_units P X)
      (adjointRep_units P Y)).trans (key X Y)

/-- Test (the trace form of a reductive matrix group is an orthogonal structure) on the rank-2
group `GL(2, ℝ)`, where `Ad P X = P X P⁻¹` is not the identity. -/
theorem gl2TraceForm_orthogonal :
    ∃ m : OrthogonalStructure 𝓘(ℝ, L₂) L₂ˣ, ∀ X Y : L₂, m.form X Y = traceCLM (X * Y) :=
  ⟨gl2TraceForm, fun _ _ => rfl⟩

/-- The endomorphism of `ℝ²` with matrix `E_{ij}`. -/
def matrixUnit (i j : Fin 2) : L₂ :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' (Matrix.single i j 1))

/-- The trace form is indefinite, not an inner product: `m(E₀₁, E₀₁) = 0` (the Frobenius form
`tr(X Yᵀ)` would give `1`). -/
theorem gl2TraceForm_matrixUnit_self : gl2TraceForm.form (matrixUnit 0 1) (matrixUnit 0 1) = 0 := by
  change traceCLM (matrixUnit 0 1 * matrixUnit 0 1) = 0
  rw [traceCLM_eq_matrix, toMatrix'_coe_mul, matrixUnit, LinearMap.coe_toContinuousLinearMap,
    LinearMap.toMatrix'_toLin', Matrix.trace_mul_single]
  simp [Matrix.single]

/-- `m(E₀₁, E₁₀) = 1`: the matrix units `E₀₁`, `E₁₀` are dual for the trace form. -/
theorem gl2TraceForm_matrixUnit_matrixUnit :
    gl2TraceForm.form (matrixUnit 0 1) (matrixUnit 1 0) = 1 := by
  change traceCLM (matrixUnit 0 1 * matrixUnit 1 0) = 1
  rw [traceCLM_eq_matrix, toMatrix'_coe_mul, matrixUnit, matrixUnit,
    LinearMap.coe_toContinuousLinearMap, LinearMap.coe_toContinuousLinearMap,
    LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_toLin', Matrix.trace_mul_single]
  simp [Matrix.single]

/-- `F̃(A) X = tr(A X)` for the trace of `GL(2, ℝ)`: the differential of `B ↦ tr(A B)` at `1`. -/
theorem equivariantDifferential_gl2Trace (A : L₂ˣ) (X : L₂) :
    gl2Trace.equivariantDifferential A X = traceCLM ((A : L₂) * X) := by
  have hg : HasFDerivAt (fun B : L₂ => traceCLM ((A : L₂) * B))
      (traceCLM.comp (ContinuousLinearMap.mul ℝ L₂ (A : L₂))) (1 : L₂) :=
    traceCLM.hasFDerivAt.comp _ (ContinuousLinearMap.mul ℝ L₂ (A : L₂)).hasFDerivAt
  have h := hasMFDerivAt_comp_val (1 : L₂ˣ) hg
  show mfderiv 𝓘(ℝ, L₂) 𝓘(ℝ, ℝ) (fun B : L₂ˣ => traceCLM ((A : L₂) * (B : L₂))) 1 X = _
  rw [h.mfderiv]
  rfl

/-- Goldman's Proposition 1.4 for `GL(2, ℝ)`: the variation of the trace with respect to the
trace form is `F(A) = A` (the composite `G → GL(n, ℝ) → gl(n, ℝ) → 𝔤` is the inclusion). -/
theorem variation_gl2Trace (A : L₂ˣ) : @id L₂ (gl2TraceForm.variation gl2Trace A) = A := by
  have key : ∀ X : L₂,
      traceCLM ((@id L₂ (gl2TraceForm.variation gl2Trace A) - (A : L₂)) * X) = 0 := fun X => by
    have h := form_variation gl2TraceForm gl2Trace A X
    rw [equivariantDifferential_gl2Trace] at h
    change traceCLM (@id L₂ (gl2TraceForm.variation gl2Trace A) * X) = _ at h
    rw [sub_mul, map_sub, h, sub_self]
  exact sub_eq_zero.1 (eq_zero_of_traceCLM_mul_eq_zero _ key)

/-- `F_α(φ) = F(φ α) = φ α` on `Hom(π, GL(2, ℝ))` for the trace and the trace form. -/
theorem variationMap_gl2Trace {π : Type*} [Group π] (α : π) (φ : π →* L₂ˣ) :
    @id L₂ (gl2TraceForm.variationMap gl2Trace α φ) = φ α :=
  variation_gl2Trace (φ α)

end GLTwo

section QuadraticForm

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]

/-- The invariant quadratic form `X ↦ m (X, X)` of an orthogonal structure `m`. -/
def orthQuadraticForm (m : OrthogonalStructure I G) : InvariantQuadraticForm I G :=
  ⟨{ toFun := fun v => m.form (v 0) (v 1)
     map_update_add' := fun v i a b => by fin_cases i <;> simp [map_add]
     map_update_smul' := fun v i c a => by fin_cases i <;> simp [map_smul] },
    fun σ v => by
      rcases (by decide : ∀ σ : Equiv.Perm (Fin 2), σ = 1 ∨ σ = Equiv.swap 0 1) σ with rfl | rfl
      · rfl
      · exact m.isSymm.eq _ _,
    fun g v => m.adjoint_invariant g (v 0) (v 1)⟩

/-- The symmetric bilinear form of the invariant quadratic form of an orthogonal structure is the
form of the orthogonal structure. -/
theorem tr_orthQuadraticForm (m : OrthogonalStructure I G) (X Y : GroupLieAlgebra I G) :
    (orthQuadraticForm m).tr X Y = m.form X Y :=
  rfl

/-- **The orthogonal structures are the nondegenerate invariant quadratic forms**: an invariant
quadratic form is that of an orthogonal structure exactly when only the zero vector is orthogonal
to the whole Lie algebra for its bilinear form, and then the orthogonal structure is unique. -/
theorem existsUnique_orthQuadraticForm_iff (P : InvariantQuadraticForm I G) :
    (∃! m : OrthogonalStructure I G, orthQuadraticForm m = P) ↔
      ∀ X, (∀ Y, P.tr X Y = 0) → X = 0 := by
  have hP : ∀ v : Fin 2 → GroupLieAlgebra I G, P.tr (v 0) (v 1) = P.1 v := fun v =>
    congrArg P.1 (List.ofFn_inj.1 (by simp))
  have hsymm : ∀ X Y, P.tr X Y = P.tr Y X := fun X Y => by
    have h := P.2.1 (Equiv.swap 0 1) ![X, Y]
    rw [← hP, ← hP] at h
    exact h.symm
  have hadd : ∀ X X' Y, P.tr (X + X') Y = P.tr X Y + P.tr X' Y := fun X X' Y =>
    P.1.cons_add ![Y] X X'
  have hsmul : ∀ (c : ℝ) X Y, P.tr (c • X) Y = c • P.tr X Y := fun c X Y =>
    P.1.cons_smul ![Y] c X
  constructor
  · rintro ⟨m, rfl, -⟩ X hX
    exact m.nondegenerate.1 X hX
  · intro h
    refine ⟨⟨LinearMap.mk₂ ℝ P.tr hadd hsmul (fun X Y Y' => ?_) (fun c X Y => ?_),
      ⟨h, fun Y hY => h Y fun X => (hsymm Y X).trans (hY X)⟩, ⟨hsymm⟩, fun g X Y => ?_⟩,
      Subtype.ext (MultilinearMap.ext hP), ?_⟩
    · rw [hsymm, hadd, hsymm Y, hsymm Y']
    · rw [hsymm, hsmul, hsymm Y]
    · have h1 := P.2.2 g ![X, Y]
      rw [← hP, ← hP] at h1
      exact h1
    · rintro m rfl
      rfl

end QuadraticForm

end LieGroup.Sanity

namespace Matrix.Sanity

open GeneralLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Test (`f` is the character of the real embedding): `f(A) = Tr_{ℂ/ℝ}(tr A)`. -/
theorem realTraceFunction_eq_algebraTrace (A : GL n ℂ) :
    realTraceFunction A = Algebra.trace ℝ ℂ (Matrix.trace (A : Matrix n n ℂ)) := by
  rw [Algebra.trace_complex_apply]; rfl

/-- `f(1) = 2n`, the real dimension of `ℂⁿ`. -/
theorem realTraceFunction_one : realTraceFunction (1 : GL n ℂ) = 2 * Fintype.card n := by
  simp [realTraceFunction, trace_one]

/-- `f` is a class function on `GL(n, ℂ)`. -/
theorem realTraceFunction_conj (P A : GL n ℂ) :
    realTraceFunction (P * A * P⁻¹) = realTraceFunction A := by
  simp only [realTraceFunction, Units.val_mul]
  rw [trace_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

/-- The unit `i · 1 ∈ GL(n, ℂ)`. -/
def iUnit : GL n ℂ := ⟨Complex.I • 1, (-Complex.I) • 1, by simp [smul_smul], by simp [smul_smul]⟩

/-- `l(i · 1) = 2n` (the sign and the imaginary part). -/
theorem imTraceFunction_iUnit : imTraceFunction (iUnit : GL n ℂ) = 2 * Fintype.card n := by
  simp [imTraceFunction, iUnit, trace_smul, trace_one]

/-- `m(1, 1) = 2n`, and `m` is symmetric. -/
theorem realTraceForm_one_isSymm :
    realTraceForm (1 : Matrix n n ℂ) 1 = 2 * Fintype.card n ∧
      (realTraceForm : LinearMap.BilinForm ℝ (Matrix n n ℂ)).IsSymm :=
  ⟨show (2 : ℝ) * (Matrix.trace ((1 : Matrix n n ℂ) * 1)).re = _ by simp [trace_one],
    ⟨fun X Y => show (2 : ℝ) * (Matrix.trace (X * Y)).re = 2 * (Matrix.trace (Y * X)).re by
      rw [trace_mul_comm]⟩⟩

/-- Example on `gl(1, ℂ)`: `m(i, i) = 2 Re(i · i) = -2`; fails for the Hermitian form
`2 Re tr(X Y*)` (which gives `2`) and for a missing or doubled factor `2`. -/
theorem realTraceForm_I_I :
    realTraceForm (Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ))
      (Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ)) = -2 := by
  simp [realTraceForm]

end Matrix.Sanity

namespace CharacterVariety.Sanity

/-- Agreement (Goldman's `f_α`): the library's `invariantFunction f hf α` is the function
`[φ] ↦ f(φ(α))` on `Hom(π, G)/G`, and it is the unique function on `Hom(π, G)/G` whose value at
the class of every representation `φ` is `f(φ(α))` (well defined because `f` is a class function).
Catalogue: qt-def-trace-coordinate-function-on-a-representation-variety. -/
theorem invariantFunction_agreement {π G R : Type*} [Group π] [Group G] (f : G → R)
    (hf : ∀ g x, f (g * x * g⁻¹) = f x) (α : π) :
    (∀ φ : π →* G, invariantFunction f hf α (repClass φ) = f (φ α)) ∧
      ∀ F : HomQuotient π G → R, (∀ φ, F (repClass φ) = f (φ α)) →
        F = invariantFunction f hf α :=
  ⟨fun _ => rfl, fun _ hF => funext fun x => Quotient.inductionOn x fun φ => hF φ⟩

end CharacterVariety.Sanity

namespace Matrix.GeneralLinearGroup.Sanity

open Matrix.GeneralLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n] {k : Type*} [Field k]

/-- Agreement (the character variety as the set of characters): every character
`ρ ↦ tr ρ(γ)` is a coordinate of `X_G(Γ)`, i.e. lies in `characterRing Γ G`, and the point
`characterVariety.ofRep ρ` of `X_G(Γ)` is exactly the character-ring evaluation `f ↦ f(ρ)` at `ρ`:
two representations give the same point iff every invariant regular function takes the same
value on them. In particular `[ρ] ↦ (γ ↦ tr ρ(γ))` factors through `X_G(Γ)`. (The converse,
that the trace functions generate `characterRing Γ G`, is Procesi's theorem and is not stated
here.)
Catalogue: qt-def-character-variety-2. -/
theorem characterRing_agreement (Γ : Type*) [Group Γ] (G : Subgroup (GL n k)) :
    (∀ γ : Γ, (fun ρ : Γ →* G => Matrix.trace ((ρ γ : GL n k) : Matrix n n k)) ∈ characterRing Γ G) ∧
      ∀ ρ ρ' : Γ →* G, characterVariety.ofRep ρ = characterVariety.ofRep ρ' ↔
        ∀ f ∈ characterRing Γ G, f ρ = f ρ' := by
  refine ⟨fun γ => ⟨?_, fun g ρ => ?_⟩, fun ρ ρ' => ⟨fun h f hf => ?_, fun h => ?_⟩⟩
  · have : (fun ρ : Γ →* G => Matrix.trace ((ρ γ : GL n k) : Matrix n n k)) =
        ∑ i, repCoord γ i i := by
      funext ρ
      simp [Matrix.trace, repCoord, Finset.sum_apply]
    rw [this]
    exact Subalgebra.sum_mem _ fun i _ => Algebra.subset_adjoin ⟨(γ, i, i), rfl⟩
  · simp only [repConj_apply, Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul]
    rw [trace_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  · have hx : (⟨f, hf⟩ - algebraMap k _ (f ρ) : characterRing Γ G) ∈
        (characterVariety.ofRep ρ).asIdeal := by
      simp [characterVariety.ofRep, RingHom.mem_ker]
    rw [h] at hx
    simp [characterVariety.ofRep, RingHom.mem_ker, sub_eq_zero] at hx
    exact hx.symm
  · ext x
    simp [characterVariety.ofRep, RingHom.mem_ker, h x x.2]

end Matrix.GeneralLinearGroup.Sanity
