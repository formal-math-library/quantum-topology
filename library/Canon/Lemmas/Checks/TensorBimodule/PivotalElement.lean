/-
Pivotal elements of a Hopf algebra and pivotal structures on its modules.
-/
import Canon.Hopf.QuantumTrace
import Canon.Lemmas.Hopf.Representation

/-!
# Pivotal elements of a Hopf algebra and pivotal structures on its modules

`Hopf.IsPivotalElem R g` asks that `g` be group-like, the counit included, and writes the inverse
of `g` as its antipode. In the literature a pivotal element is an invertible `g` with
`Δ g = g ⊗ g` and inverse `S g` whose conjugation is `S²`. The two agree. For a Hopf algebra over a
field, a group-like element is pivotal exactly when acting by it gives a morphism of modules from
the regular module to its double dual.

## Main results

* `Checks.PivotalElement.isPivotalElem_iff_exists_unit`: the two definitions agree;
* `Checks.PivotalElement.isPivotalElem_iff_isRepHom`: the morphism to the double dual.
-/

namespace Checks.PivotalElement

open Hopf HopfAlgebra TensorProduct

variable (R : Type*) {A : Type*} [CommSemiring R] [Semiring A] [HopfAlgebra R A]

/-- An element `g` of a Hopf algebra is pivotal exactly when it is invertible with
`Δ g = g ⊗ g` and `S g = g⁻¹`, and the square of the antipode is conjugation by `g`. -/
theorem isPivotalElem_iff_exists_unit (g : A) :
    IsPivotalElem R g ↔ ∃ u : Aˣ, (u : A) = g ∧
      Coalgebra.comul (R := R) g = g ⊗ₜ[R] g ∧ antipode R g = ↑u⁻¹ ∧
      ∀ x : A, antipode R (antipode R x) = ↑u * x * ↑u⁻¹ := by
  refine ⟨fun h => ⟨⟨g, antipode R g, h.isGroupLikeElem.mul_antipode_cancel,
    h.isGroupLikeElem.antipode_mul_cancel⟩, rfl, h.isGroupLikeElem.comul_eq_tmul_self, rfl,
    h.antipode_antipode⟩, ?_⟩
  rintro ⟨u, rfl, hu, hS, hc⟩
  have h1 : (Coalgebra.counit (R := R) (u : A)) • (u : A) = u := by
    have := Coalgebra.rTensor_counit_comul (R := R) (u : A)
    rw [hu, LinearMap.rTensor_tmul] at this
    simpa using congrArg (TensorProduct.lid R A) this
  have h2 : Coalgebra.counit (R := R) (u : A) = 1 := by
    have h3 : (Coalgebra.counit (R := R) (u : A)) • (1 : A) = 1 := by
      rw [← u.mul_inv, ← smul_mul_assoc, h1]
    have := congrArg (Coalgebra.counit (R := R)) h3
    simpa using this
  exact ⟨⟨h2, hu⟩, fun x => by rw [hc, hS]⟩

/-- In a Hopf algebra that is a projective module, over a field say, a group-like element `g` is
pivotal exactly when the map that sends `v` to the evaluation at `g * v` is a morphism of modules
from the regular module to its double dual. -/
theorem isPivotalElem_iff_isRepHom [Module.Projective R A] {g : A} (hg : IsGroupLikeElem R g) :
    IsPivotalElem R g ↔ IsRepHom (Algebra.lmul R A) (dualRep (dualRep (Algebra.lmul R A)))
      (Module.Dual.eval R A ∘ₗ Algebra.lmul R A g) := by
  refine ⟨fun h => h.isRepHom_dualEval _, fun h => ⟨hg, fun x => ?_⟩⟩
  have h1 : g * x = antipode R (antipode R x) * g := by
    refine Module.eval_apply_injective R (LinearMap.ext fun φ => ?_)
    simpa using LinearMap.congr_fun (LinearMap.congr_fun (h x) 1) φ
  rw [h1, mul_assoc, hg.mul_antipode_cancel, mul_one]

end Checks.PivotalElement
