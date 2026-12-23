/-
Diffeomorphic fillings of a decorated surface have the same vector.
-/
import Canon.CGP.StateSpace

/-!
# Equal vectors of the universal construction

Every pairing takes the same number on diffeomorphic fillings, so their vectors are equal.

## Main results

* `CGP.DecoratedCobordism.IsDiffeomorphic.mk_eq_mk`: the vector of a diffeomorphism class.
-/

noncomputable section

namespace CGP

variable {r : ℕ} [NeZero r] {S : DecoratedSurface r}

/-- Diffeomorphic fillings have the same vector. -/
theorem DecoratedCobordism.IsDiffeomorphic.mk_eq_mk {E : DecoratedSurface r}
    [hE : IsEmpty E.surface.carrier] {M M' : DecoratedCobordism E S} (h : M.IsDiffeomorphic M') :
    StateSpace.of M = StateSpace.of M' := by
  refine (Submodule.Quotient.eq (stateKernel S) (x := Finsupp.single (⟨⟨E, hE⟩, M⟩ : Filling S) 1)
    (y := Finsupp.single (⟨⟨E, hE⟩, M'⟩ : Filling S) 1)).2 ?_
  simp only [stateKernel, Submodule.mem_iInf, LinearMap.mem_ker]
  intro E' N z
  have e : ∀ W : Filling S, Finsupp.linearCombination ℂ z.1 (Finsupp.single W 1) = z.1 W :=
    fun W => by rw [Finsupp.linearCombination_single, one_smul]
  rw [map_sub]
  exact sub_eq_zero.2 ((e _).trans ((((z.2 ⟨⟨E, hE⟩, M⟩).2 M' h).symm).trans (e _).symm))

end CGP
