import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.Finiteness.Projective

/-!
# The determinant of an endomorphism of a finite projective module

For a retraction `f` of `g : M → F` onto a finite free module the determinant of
`1 + g ∘ (E - 1) ∘ f` does not depend on the retraction, by the Weinstein–Aronszajn identity. It is
multiplicative, commutes with every change of base and is a unit exactly for bijective `E`.

## Main definitions

* `ClassicalLanglands.Picard.projectiveDet`.
-/

open scoped TensorProduct

namespace ClassicalLanglands.Picard

variable {R : Type*} [CommRing R]

/-- The Weinstein–Aronszajn identity for maps of finite free modules. -/
theorem det_one_add_comp_comm {M N : Type*} [AddCommGroup M] [Module R M] [Module.Free R M]
    [Module.Finite R M] [AddCommGroup N] [Module R N] [Module.Free R N] [Module.Finite R N]
    (a : N →ₗ[R] M) (b : M →ₗ[R] N) :
    LinearMap.det (1 + a ∘ₗ b) = LinearMap.det (1 + b ∘ₗ a) := by
  classical
  let bM := Module.Free.chooseBasis R M
  let bN := Module.Free.chooseBasis R N
  rw [← LinearMap.det_toMatrix bM, ← LinearMap.det_toMatrix bN, map_add, map_add,
    LinearMap.toMatrix_one, LinearMap.toMatrix_one, LinearMap.toMatrix_comp bM bN bM,
    LinearMap.toMatrix_comp bN bM bN, Matrix.det_one_add_mul_comm]

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- The determinant computed on a free module retracting onto the module. -/
noncomputable def retractDet {F : Type*} [AddCommGroup F] [Module R F] (g : M →ₗ[R] F)
    (f : F →ₗ[R] M) (E : M →ₗ[R] M) : R :=
  LinearMap.det (1 + g ∘ₗ (E - 1) ∘ₗ f)

/-- Any two retractions compute the same determinant. -/
theorem retractDet_eq {F F' : Type*} [AddCommGroup F] [Module R F] [Module.Free R F]
    [Module.Finite R F] [AddCommGroup F'] [Module R F'] [Module.Free R F'] [Module.Finite R F']
    {g : M →ₗ[R] F} {f : F →ₗ[R] M} (hfg : f ∘ₗ g = LinearMap.id) {g' : M →ₗ[R] F'}
    {f' : F' →ₗ[R] M} (hfg' : f' ∘ₗ g' = LinearMap.id) (E : M →ₗ[R] M) :
    retractDet g f E = retractDet g' f' E := by
  have h : g ∘ₗ (E - 1) ∘ₗ f = (g ∘ₗ f') ∘ₗ (g' ∘ₗ (E - 1) ∘ₗ f) := by
    rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc _ g' f', hfg', LinearMap.id_comp]
  rw [retractDet, retractDet, h, det_one_add_comp_comm]
  congr 2
  rw [LinearMap.comp_assoc, LinearMap.comp_assoc, ← LinearMap.comp_assoc f' g f, hfg,
    LinearMap.id_comp]

variable [Module.Finite R M] [Module.Projective R M]

/-- The determinant of an endomorphism of a finite projective module. -/
noncomputable def projectiveDet (E : M →ₗ[R] M) : R :=
  retractDet (Module.Finite.exists_comp_eq_id_of_projective R M).choose_spec.choose_spec.choose
    (Module.Finite.exists_comp_eq_id_of_projective R M).choose_spec.choose E

/-- Every retraction from a finite free module computes the determinant. -/
theorem projectiveDet_eq {F : Type*} [AddCommGroup F] [Module R F] [Module.Free R F]
    [Module.Finite R F] {g : M →ₗ[R] F} {f : F →ₗ[R] M} (hfg : f ∘ₗ g = LinearMap.id)
    (E : M →ₗ[R] M) : projectiveDet E = retractDet g f E :=
  retractDet_eq
    (Module.Finite.exists_comp_eq_id_of_projective R M).choose_spec.choose_spec.choose_spec.2.2
    hfg E

/-- On a free module it is the determinant. -/
theorem projectiveDet_eq_det [Module.Free R M] (E : M →ₗ[R] M) :
    projectiveDet E = LinearMap.det E := by
  rw [projectiveDet_eq (F := M) (g := LinearMap.id) (f := LinearMap.id) rfl, retractDet,
    LinearMap.comp_id, LinearMap.id_comp, add_sub_cancel]

@[simp]
theorem projectiveDet_one : projectiveDet (1 : M →ₗ[R] M) = 1 := by
  rw [projectiveDet, retractDet, sub_self, LinearMap.zero_comp, LinearMap.comp_zero, add_zero]
  exact LinearMap.det.map_one

/-- The determinant is multiplicative. -/
theorem projectiveDet_comp (E E' : M →ₗ[R] M) :
    projectiveDet (E ∘ₗ E') = projectiveDet E * projectiveDet E' := by
  obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  simp only [projectiveDet_eq hfg, retractDet]
  rw [← LinearMap.det_comp]
  refine congrArg LinearMap.det (LinearMap.ext fun x ↦ ?_)
  have hfg' : ∀ y, f (g y) = y := LinearMap.congr_fun hfg
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
    Module.End.one_apply, map_add, map_sub, hfg']
  abel

/-- The determinant is a unit exactly for bijective endomorphisms. -/
theorem isUnit_projectiveDet_iff (E : M →ₗ[R] M) :
    IsUnit (projectiveDet E) ↔ Function.Bijective E := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨n, f, g, hf, hg, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
    rw [projectiveDet_eq hfg, retractDet, ← LinearMap.isUnit_iff_isUnit_det,
      Module.End.isUnit_iff] at h
    have hfg' : ∀ y, f (g y) = y := LinearMap.congr_fun hfg
    refine ⟨fun x y hxy ↦ hg (h.1 ?_), fun y ↦ ?_⟩
    · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
        Module.End.one_apply, map_sub, hfg', hxy, add_sub_cancel]
    · obtain ⟨z, rfl⟩ := hf y
      obtain ⟨w, hw⟩ := h.2 z
      refine ⟨f w, ?_⟩
      rw [← hw]
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
        Module.End.one_apply, map_add, hfg', add_sub_cancel]
  · let e := LinearEquiv.ofBijective E h
    refine IsUnit.of_mul_eq_one (projectiveDet (e.symm : M →ₗ[R] M)) ?_
    rw [← projectiveDet_comp,
      show E ∘ₗ (e.symm : M →ₗ[R] M) = 1 from LinearMap.ext e.apply_symm_apply,
      projectiveDet_one]

/-- Conjugate endomorphisms have equal determinants. -/
theorem projectiveDet_conj {N : Type*} [AddCommGroup N] [Module R N] [Module.Finite R N]
    [Module.Projective R N] (e : M ≃ₗ[R] N) (E : M →ₗ[R] M) :
    projectiveDet (e.toLinearMap ∘ₗ E ∘ₗ e.symm.toLinearMap) = projectiveDet E := by
  obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  rw [projectiveDet_eq hfg, projectiveDet_eq (g := g ∘ₗ e.symm.toLinearMap)
    (f := e.toLinearMap ∘ₗ f) (LinearMap.ext fun y ↦ by simp [← LinearMap.comp_apply f g, hfg])]
  simp only [retractDet]
  refine congrArg LinearMap.det (LinearMap.ext fun x ↦ ?_)
  simp

/-- The determinant commutes with change of base. -/
theorem projectiveDet_baseChange (S : Type*) [CommRing S] [Algebra R S] (E : M →ₗ[R] M) :
    projectiveDet (E.baseChange S) = algebraMap R S (projectiveDet E) := by
  obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  rw [projectiveDet_eq hfg, retractDet, ← LinearMap.det_baseChange,
    projectiveDet_eq (g := g.baseChange S) (f := f.baseChange S)
      (by rw [← LinearMap.baseChange_comp, hfg, LinearMap.baseChange_id]), retractDet]
  congr 1
  rw [LinearMap.baseChange_add, LinearMap.baseChange_comp, LinearMap.baseChange_comp,
    LinearMap.baseChange_sub, LinearMap.baseChange_one, LinearMap.baseChange_one]

end ClassicalLanglands.Picard
