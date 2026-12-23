/-
The twisted product is another cobordism than the product.
-/
import Canon.Lemmas.FiniteTypeFoundations.CobordismClasses
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.TwistedProduct

/-!
# Cobordisms which are not equivalent to the identity

An equivalence commutes with both ends.  If the product with its top parametrised by the twist of
a handle were equivalent to the product, the twist would fix the first homology.

## Main results

* `FiniteTypeFoundations.exists_twisted_not_equivalent`: the same manifold, not equivalent.
* `FiniteTypeFoundations.exists_not_equivalent_identity`.
-/

open SingularHomology

noncomputable section

namespace FiniteTypeFoundations

/-- The product with a twisted top has the manifold of the product and is not equivalent to it. -/
theorem exists_twisted_not_equivalent {g : ℕ} (i : Fin g) :
    ∃ (N : Cobordism g g) (_ : (Cobordism.identity g).carrier ≃ₜ N.carrier),
      ¬ N.Equivalent (Cobordism.identity g) := by
  obtain ⟨N, e, ht, hb⟩ := exists_reparametrised (Cobordism.identity g) (handleTwist i)
    fun x hx => handleTwist_of_eq_zero i (apply_two_of_rim x.2 hx)
  refine ⟨N, e, fun h => HandleTwist.angleMap_moves i (congrArg _ ?_)⟩
  obtain ⟨F, hF, -⟩ := h
  let G : C((Cobordism.identity g).carrier, (Cobordism.identity g).carrier) :=
    ⟨fun x => F (e x), F.continuous.comp e.continuous⟩
  let φ : C(standardSurface g, standardSurface g) := ⟨handleTwist i, (handleTwist i).continuous⟩
  have h1 : (G.comp (Cobordism.identity g).top).comp φ = (Cobordism.identity g).top :=
    ContinuousMap.ext fun x => by
      show F (e ((Cobordism.identity g).top (handleTwist i x))) = _
      rw [← ht]; exact hF _
  have h2 : G.comp (Cobordism.identity g).bottom = (Cobordism.identity g).bottom :=
    ContinuousMap.ext fun x => by
      show F (e ((Cobordism.identity g).bottom x)) = _
      rw [← hb]; exact hF _
  obtain ⟨hbij, -, he⟩ := Cobordism.firstHomologyMap_identity_ends g
  have h0 : integralH1.map (Cobordism.identity g).top =
      integralH1.map (Cobordism.identity g).bottom := he
  have h3 : ∀ a, integralH1.map G (integralH1.map (Cobordism.identity g).top a) =
      integralH1.map (Cobordism.identity g).top a := fun a => by
    rw [h0, ← integralH1.map_comp_apply, h2]
  have h4 : ∀ a, integralH1.map (Cobordism.identity g).top (integralH1.map φ a) =
      integralH1.map (Cobordism.identity g).top a := fun a => by
    rw [← h3, ← integralH1.map_comp_apply, ← integralH1.map_comp_apply, h1]
  exact hbij.1 (h4 (parallelClass i))

/-- The twisted product is not equivalent to the identity. -/
theorem exists_not_equivalent_identity {g : ℕ} (i : Fin g) :
    ∃ N : Cobordism g g, ¬ N.Equivalent (Cobordism.identity g) :=
  let ⟨N, _, hN⟩ := exists_twisted_not_equivalent i
  ⟨N, hN⟩

end FiniteTypeFoundations

end
