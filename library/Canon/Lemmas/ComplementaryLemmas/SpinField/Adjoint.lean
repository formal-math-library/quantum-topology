import Canon.Lemmas.ComplementaryLemmas.SpinField.Form

/-!
# Adjoints of maps from the Neveu-Schwarz sector

The invariant form on the Neveu-Schwarz sector is not degenerate. A family of functionals of which
each sees finitely many of the orthonormal states is given by vectors.

## Main results

* `ComplementaryLemmas.SpinField.eq_zero_of_form`: the form is not degenerate.
* `ComplementaryLemmas.SpinField.represent`: the vectors of a family of functionals.
-/

open Finset MajoranaFermion FermionSector

noncomputable section

namespace ComplementaryLemmas.SpinField

open Majorana

/-- The form on a combination of orthonormal states. -/
theorem form_linearCombination_occupied (c : Finset ℕ →₀ ℂ) (S : Finset ℕ) :
    form neveuSchwarz (Finsupp.linearCombination ℂ occupied c) (occupied S) = c S := by
  rw [Finsupp.linearCombination_apply, map_finsuppSum, Finsupp.sum, LinearMap.sum_apply,
    sum_eq_single S]
  · rw [(form neveuSchwarz).map_smul, LinearMap.smul_apply, form_occupied, if_pos rfl, smul_eq_mul,
      mul_one]
  · intro S' _ h
    rw [(form neveuSchwarz).map_smul, LinearMap.smul_apply, form_occupied, if_neg h, smul_zero]
  · intro h
    rw [(form neveuSchwarz).map_smul, Finsupp.notMem_support_iff.1 h, zero_smul,
      LinearMap.zero_apply]

/-- **The form on the Neveu-Schwarz sector is not degenerate.** -/
theorem eq_zero_of_form {v : SectorSpace neveuSchwarz} (h : ∀ w, form neveuSchwarz v w = 0) :
    v = 0 := by
  have hv : v ∈ Submodule.span ℂ (Set.range occupied) := span_occupied ▸ Submodule.mem_top
  obtain ⟨c, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hv
  have h1 : c = 0 := Finsupp.ext fun S => (form_linearCombination_occupied c S).symm.trans (h _)
  rw [h1, Finsupp.sum_zero_index]

variable {W : Type*} [AddCommGroup W] [Module ℂ W]
  (F : W →ₗ[ℂ] Module.Dual ℂ (SectorSpace neveuSchwarz))
  (hF : ∀ u, {S | F u (occupied S) ≠ 0}.Finite)

/-- The vectors that represent a family of functionals. -/
def represent : W →ₗ[ℂ] SectorSpace neveuSchwarz :=
  Finsupp.linearCombination ℂ occupied ∘ₗ
    { toFun := fun u => Finsupp.ofSupportFinite (fun S => F u (occupied S)) (hF u)
      map_add' := fun u v => Finsupp.ext fun S => by
        rw [Finsupp.add_apply]
        exact congrArg (fun f => f (occupied S)) (map_add F u v)
      map_smul' := fun c u => Finsupp.ext fun S => by
        rw [Finsupp.smul_apply]
        exact congrArg (fun f => f (occupied S)) (map_smul F c u) }

/-- The vectors represent the functionals. -/
theorem form_represent (u : W) (v : SectorSpace neveuSchwarz) :
    form neveuSchwarz (represent F hF u) v = F u v :=
  LinearMap.congr_fun (LinearMap.ext_on_range span_occupied fun S =>
    form_linearCombination_occupied _ S) v

end ComplementaryLemmas.SpinField
