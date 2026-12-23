import Canon.GaussDiagram.BasedState
import Canon.GaussDiagram.Based.Sanity
import Canon.GaussDiagram.SubdiagramMap
import Mathlib.Data.Fintype.Powerset
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for the states of based Gauss diagrams

The number of states, the states of small diagrams, and the comparison with the sets of arrows
that index the subdiagram map and with the sets of points closed under partners.
-/

namespace BasedGaussDiagram.Tests

/-- A diagram with `n` arrows has `2 ^ n` states. -/
theorem card_state (D : BasedGaussDiagram) : Fintype.card D.State = 2 ^ D.arrows := by
  rw [Fintype.card_finset, Fintype.card_subtype, card_isHead]

/-- The count of the states does not depend on how the set of arrows is enumerated. -/
theorem natCard_state (D : BasedGaussDiagram) : Nat.card D.State = 2 ^ D.arrows := by
  rw [Nat.card_eq_fintype_card, card_state]

/-- A diagram without arrows has one state. -/
theorem card_state_of_arrows_eq_zero (D : BasedGaussDiagram) (h : D.arrows = 0) :
    Fintype.card D.State = 1 := by
  rw [card_state, h, pow_zero]

/-- The based diagram of the trefoil has eight states. -/
theorem card_state_trefoil : Fintype.card trefoil.State = 8 := by
  rw [card_state]
  rfl

/-- A diagram with one arrow has two states, whichever way the arrow points and whatever its
sign. -/
theorem card_state_oneArrow (h : Bool) (s : ℤˣ) : Fintype.card (oneArrow h s).State = 2 := by
  rw [card_state]
  rfl

/-- States are the sets of heads over which the subdiagram map is summed. -/
def stateEquivPowerset (D : BasedGaussDiagram) : D.State ≃ D.heads.powerset where
  toFun S := ⟨S.map (Function.Embedding.subtype _), by
    simp only [Finset.mem_powerset, Finset.subset_iff, Finset.mem_map,
      Function.Embedding.coe_subtype, heads, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro x ⟨y, -, rfl⟩
    exact y.2⟩
  invFun T := T.1.subtype _
  left_inv S := by
    ext x
    simp [Finset.mem_subtype, x.2]
  right_inv T := Subtype.ext <| by
    ext x
    have hT := Finset.mem_powerset.1 T.2
    simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.coe_subtype]
    exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy,
      fun hx => ⟨⟨x, (Finset.mem_filter.1 (hT hx)).2⟩, hx, rfl⟩⟩

/-- The subdiagram map is the sum over the states. -/
theorem subdiagramMap_eq_sum_state (D : BasedGaussDiagram) :
    subdiagramMap (Finsupp.single D 1) =
      ∑ S : D.State, Finsupp.single (D.restrict (S.map (Function.Embedding.subtype _))) (1 : ℤ) := by
  rw [subdiagramMap, Finsupp.linearCombination_single, one_smul, ← Finset.sum_coe_sort]
  exact ((stateEquivPowerset D).sum_comp fun T => Finsupp.single (D.restrict T.1) (1 : ℤ)).symm

/-- Naming arrows by their heads is harmless: a state determines, and is determined by, the set
of all end points of its arrows. -/
theorem state_ends_injective (D : BasedGaussDiagram) :
    Function.Injective fun S : D.State => D.ends (S.map (Function.Embedding.subtype _)) := by
  intro S T h
  ext ⟨x, hx⟩
  have h1 := Finset.ext_iff.1 h x
  simp only [mem_ends, headOf, hx, if_true, Finset.mem_map, Function.Embedding.coe_subtype] at h1
  constructor
  · intro hS
    obtain ⟨y, hy, hyx⟩ := h1.1 ⟨_, hS, rfl⟩
    exact (Subtype.ext hyx : y = ⟨x, hx⟩) ▸ hy
  · intro hT
    obtain ⟨y, hy, hyx⟩ := h1.2 ⟨_, hT, rfl⟩
    exact (Subtype.ext hyx : y = ⟨x, hx⟩) ▸ hy

/-- Every set of points that is closed under passing to the other end of an arrow is the set of
end points of a state. -/
theorem exists_state_ends (D : BasedGaussDiagram) (E : Finset (Fin (2 * D.arrows)))
    (hE : ∀ i ∈ E, D.partner i ∈ E) :
    ∃ S : D.State, D.ends (S.map (Function.Embedding.subtype _)) = E := by
  refine ⟨E.subtype _, ?_⟩
  ext i
  simp only [mem_ends, Finset.mem_map, Finset.mem_subtype, Function.Embedding.coe_subtype, headOf]
  by_cases h : D.isHead i = true
  · rw [if_pos h]
    exact ⟨fun ⟨y, hy, hyi⟩ => hyi ▸ hy, fun hi => ⟨⟨i, h⟩, hi, rfl⟩⟩
  · rw [if_neg h]
    refine ⟨fun ⟨y, hy, hyi⟩ => ?_, fun hi => ⟨⟨D.partner i, ?_⟩, hE i hi, rfl⟩⟩
    · have := hE _ (hyi ▸ hy)
      rwa [D.partner_partner] at this
    · rw [D.isHead_partner]
      simpa using h

/-- The empty set of arrows and the set of all arrows are states, different when there is an
arrow. -/
theorem empty_ne_univ (D : BasedGaussDiagram) (h : 0 < D.arrows) :
    (∅ : D.State) ≠ Finset.univ := by
  intro e
  have hc := congrArg Finset.card e
  rw [Finset.card_empty, Finset.card_univ, Fintype.card_subtype, card_isHead] at hc
  omega

end BasedGaussDiagram.Tests
