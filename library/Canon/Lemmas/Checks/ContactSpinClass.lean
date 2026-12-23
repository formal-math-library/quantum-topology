/-
The planes of a contact structure are the planes across the fields of its spin-c structure.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Manifold3.ContactSpinClass
import Mathlib.Tactic

/-!
# The Chern class of the spin-c structure of a contact structure

The determinant of the spin-c structure of a field `u` is the bundle of planes across `u`, oriented
so that a positive basis of the plane after `u` is a positive basis of the tangent space. For the
fields in the class of a contact form `α` this is the bundle `ker α`, oriented by `dα`.

## Main results

* `Checks.ContactSpinClass.existsUnique_sub_smul`
* `Checks.ContactSpinClass.orientation_eq_iff`
-/

open scoped Manifold ContDiff
open Module

namespace Checks.ContactSpinClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- A vector on which the form is positive spans a complement of the plane of the form. -/
theorem existsUnique_sub_smul {x : M} {u : TangentSpace (𝓡 3) x} (hu : 0 < α x ![u])
    (v : TangentSpace (𝓡 3) x) : ∃! c : ℝ, α x ![v - c • u] = 0 := by
  let L := (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace (𝓡 3) x) ℝ (0 : Fin 1)).symm
    (α x)
  have e : ∀ w, α x ![w] = L w := fun w => congrArg (α x) (funext fun i => by fin_cases i; rfl)
  simp only [e, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hu ⊢
  exact ⟨L v / L u, (div_mul_cancel₀ _ hu.ne').symm, fun c hc => (eq_div_iff hu.ne').2 hc.symm⟩

/-- After a vector on which the contact form `α` is positive, two vectors in the plane of `α` make
a positive basis of the tangent space exactly when `dα` is positive on them. -/
theorem orientation_eq_iff (hα : Manifold3.IsContactForm o α) {x : M}
    (b : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x)) (h0 : 0 < α x ![b 0]) (h1 : α x ![b 1] = 0)
    (h2 : α x ![b 2] = 0) :
    (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x ↔
      0 < Manifold.extDeriv (𝓡 3) α x ![b 1, b 2] := by
  let e : Fin 3 ≃ Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))) :=
    finCongr finrank_euclideanSpace_fin.symm
  have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) := ⟨e 0⟩
  let c := (b.reindex e).adjustToOrientation (o.toFun x)
  have hc : c.orientation = o.toFun x := (b.reindex e).orientation_adjustToOrientation _
  let Ω := (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α
    (Manifold.extDeriv (𝓡 3) α) x).toAlternatingMap.domDomCongr e
  have hΩc : 0 < Ω c := hα.2 x c hc
  have hΩb : Ω (b.reindex e) = α x ![b 0] * Manifold.extDeriv (𝓡 3) α x ![b 1, b 2] := by
    show Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α
      (Manifold.extDeriv (𝓡 3) α) x (fun i => b.reindex e (e i)) = _
    rw [show (fun i => b.reindex e (e i)) = ![b 0, b 1, b 2] by funext i; fin_cases i <;> simp,
      Manifold.wedgeOne_apply_two, h1, h2]
    simp
  refine Iff.trans ?_ (mul_pos_iff_of_pos_left h0)
  rw [← hc, eq_comm, c.orientation_eq_iff_det_pos, ← mul_pos_iff_of_pos_left hΩc, ← hΩb]
  exact iff_of_eq (congrArg (0 < ·) (congrArg (· (b.reindex e)) (Ω.eq_smul_basis_det c)).symm)

end Checks.ContactSpinClass
