/-
The canonical unitary of standard forms over an isomorphism of algebras.
-/
import Canon.Lemmas.ConformalNet.Coercions
import Canon.FieldTheoryResults.ConformalNets.Composition
import Canon.Lemmas.VonNeumann.FiniteFactor.TracialForm
import Canon.Lemmas.VonNeumann.StandardForm.Uniqueness

/-!
# The canonical unitary over an isomorphism of algebras

An isomorphism of algebras has exactly one canonical unitary between given standard forms, which
carries the right action to the right action; the canonical unitaries compose.

## Main results

* `FieldTheoryResults.ConformalNets.IsCanonicalUnitary.right`: it carries right actions to right actions.
* `FieldTheoryResults.ConformalNets.IsCanonicalUnitary.unique`,
  `FieldTheoryResults.ConformalNets.exists_isCanonicalUnitary`: uniqueness and existence.
-/

open VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

variable {M M' M'' : VonNeumannAlgCat.{0}} {S : StandardForm M.alg} {S' : StandardForm M'.alg}
  {S'' : StandardForm M''.alg} {σ : NormalStarAlgHom M.alg M'.alg}
  {U V : S.space ≃ₗᵢ[ℂ] S'.space}

/-- A canonical unitary intertwines the modular conjugations. -/
theorem IsCanonicalUnitary.map_J (h : IsCanonicalUnitary S S' σ U) (v : S.space) :
    U (S.J v) = S'.J (U v) :=
  S.cone_induction (P := fun v => U (S.J v) = S'.J (U v))
    (isClosed_eq (U.continuous.comp S.J.continuous) (S'.J.continuous.comp U.continuous))
    (fun a b ha hb => by simp only [map_add, ha, hb])
    (fun c a ha => by simp only [map_smulₛₗ, RingHom.id_apply, ha])
    (fun ξ hξ => by rw [S.J_of_mem_cone ξ hξ, S'.J_of_mem_cone _ ((h.2 ξ).1 hξ)]) v

/-- A canonical unitary carries the right action to the right action. -/
theorem IsCanonicalUnitary.right (h : IsCanonicalUnitary S S' σ U) (y : M.Elements)
    (v : S.space) : U ((S.right y).unop v) = (S'.right (σ y)).unop (U v) := by
  rw [S.right_apply, h.map_J, h.1, h.map_J, S'.right_apply,
    StarHomClass.map_star σ.toStarAlgHom]

/-- **A canonical unitary is unique.** -/
theorem IsCanonicalUnitary.unique (hσ : Function.Bijective σ.toStarAlgHom)
    (hU : IsCanonicalUnitary S S' σ U) (hV : IsCanonicalUnitary S S' σ V) : U = V :=
  S.unitary_unique (S' := S'.pullback σ hσ) (U := U) (V := V) hU.1 (fun ξ => (hU.2 ξ).1) hV.1 hV.2

/-- **An isomorphism of algebras has a canonical unitary.** -/
theorem exists_isCanonicalUnitary (S : StandardForm M.alg) (S' : StandardForm M'.alg)
    (σ : NormalStarAlgHom M.alg M'.alg) (hσ : Function.Bijective σ.toStarAlgHom) :
    ∃ U, IsCanonicalUnitary S S' σ U := by
  obtain ⟨U, hl, -, -, hc⟩ := S.exists_unitary (S'.pullback σ hσ)
  exact ⟨U, hl, hc⟩

/-- Canonical unitaries compose. -/
theorem IsCanonicalUnitary.trans {σ' : NormalStarAlgHom M'.alg M''.alg}
    {W : S'.space ≃ₗᵢ[ℂ] S''.space} (h : IsCanonicalUnitary S S' σ U)
    (h' : IsCanonicalUnitary S' S'' σ' W) :
    IsCanonicalUnitary S S'' (σ'.comp σ) (U.trans W) :=
  ⟨fun x v => (congrArg W (h.1 x v)).trans (h'.1 _ _), fun ξ => (h.2 ξ).trans (h'.2 _)⟩

/-- The identity is canonical over the identity. -/
theorem isCanonicalUnitary_id (S : StandardForm M.alg) :
    IsCanonicalUnitary S S (NormalStarAlgHom.id M.alg) (LinearIsometryEquiv.refl ℂ _) :=
  ⟨fun _ _ => rfl, fun _ => Iff.rfl⟩

end FieldTheoryResults.ConformalNets

end
