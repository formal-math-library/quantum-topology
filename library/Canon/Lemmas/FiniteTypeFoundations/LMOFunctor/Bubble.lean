import Canon.FiniteTypeFoundations.JacobiCategory.Gluing
import Canon.Lemmas.FiniteTypeFoundations.JacobiCategory.Eval
import Canon.Lemmas.FiniteTypeFoundations.JacobiCategory.PairingValues

/-!
# A bubble with two legs glued to a strut

The graph of two vertices joined by two edges, each vertex with one leg, glued at both legs to a
strut gives, in both ways, a graph with two vertices joined by three edges.

## Main definitions

* `LMOExamples.bubble`: the graph with two legs.
-/

noncomputable section

namespace FiniteTypeFoundations.LMOExamples

open Jacobi DiagramSpace

/-- The partners in the bubble. -/
def bubbleFun : HalfEdge (Fin 2) (Fin 2) → HalfEdge (Fin 2) (Fin 2)
  | Sum.inl (v, i) => if v = 0 then ![Sum.inl (1, 1), Sum.inr 1, Sum.inl (1, 2)] i
      else ![Sum.inr 0, Sum.inl (0, 0), Sum.inl (0, 2)] i
  | Sum.inr l => ![Sum.inl (1, 0), Sum.inl (0, 1)] l

theorem bubbleFun_involutive : Function.Involutive bubbleFun := by unfold Function.Involutive; decide

/-- The bubble: the slots `0`, `2` of the vertex `0` are joined to the slots `1`, `2` of the vertex
`1`; the other slots carry the legs `1` and `0`. -/
def bubble : Jacobi.Diagram (Fin 2) (Fin 2) where
  pair := bubbleFun_involutive.toPerm
  pair_pair := bubbleFun_involutive
  pair_ne := by decide

/-- The partners in the closed bubble. -/
def closedBubbleFun : HalfEdge (Fin 2) Empty → HalfEdge (Fin 2) Empty
  | Sum.inl (v, i) => if v = 0 then ![Sum.inl (1, 1), Sum.inl (1, 0), Sum.inl (1, 2)] i
      else ![Sum.inl (0, 1), Sum.inl (0, 0), Sum.inl (0, 2)] i
  | Sum.inr e => Sum.inr e

theorem closedBubbleFun_involutive : Function.Involutive closedBubbleFun := by
  unfold Function.Involutive; decide

/-- The bubble with its two legs joined. -/
def closedBubble : Jacobi.Diagram (Fin 2) Empty where
  pair := closedBubbleFun_involutive.toPerm
  pair_pair := closedBubbleFun_involutive
  pair_ne := by decide

/-- The edge through a half-edge of the closed bubble. -/
def closedBubbleEdge : HalfEdge (Fin 2) Empty → Fin 3
  | Sum.inl (v, i) => if v = 0 then i else ![1, 0, 2] i
  | Sum.inr e => e.elim

theorem stateSum_closedBubble (c : Empty → Fin 3) :
    closedBubble.stateSum epsilonInt c = -6 := by
  rw [Jacobi.Diagram.stateSum_eq_sum_comp epsilonInt closedBubble c closedBubbleEdge (by decide)
    (by decide)]
  simp only [Jacobi.Diagram.sum_fin_succ_fun, Jacobi.Diagram.sum_fin_zero_fun, IsEmpty.forall_iff, if_true]
  decide

/-- The ways of gluing both legs of the bubble to a strut. -/
def bubbleMatching (σ : Equiv.Perm (Fin 2)) : Fin 2 ⊕ Fin 2 → Fin 2 ⊕ Fin 2 :=
  Sum.elim (fun i => Sum.inr (σ i)) fun i => Sum.inl (σ.symm i)

/-- **The pairing of the bubble with a strut, under the cross product.** -/
theorem crossEval_pairing_bubble {C C' S : Type} (s : S) (v : C ⊕ C' → Fin 3 → ℚ) :
    crossEval ℚ v (DiagramSpace.pairing ℚ C C' S
      (DiagramSpace.of ℚ bubble fun _ : Fin 2 => Sum.inr s)
      (DiagramSpace.strut ℚ (Sum.inr s) (Sum.inr s))) = -12 := by
  classical
  set c : Fin 2 → C ⊕ S := fun _ => Sum.inr s with hc
  set d : Fin 2 → C' ⊕ S := ![Sum.inr s, Sum.inr s] with hd
  rw [strut_eq_of_strutGraph]
  let e : GlueLeg d ≃ Fin 2 :=
    { toFun := Subtype.val
      invFun := fun i => ⟨i, by fin_cases i <;> rfl⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e' : GlueLeg c ≃ Fin 2 :=
    { toFun := Subtype.val
      invFun := fun i => ⟨i, rfl⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcol : ∀ (φ : GlueLeg c ≃ GlueLeg d) (x : GlueLeg c),
      (d (φ x).1).getRight? = (c x.1).getRight? := fun φ x => by
    generalize (φ x).1 = i
    fin_cases i <;> rfl
  let F : Equiv.Perm (Fin 2) ≃ ColourBijection c d :=
    ((e'.equivCongr e).symm.trans (Equiv.subtypeUnivEquiv hcol).symm)
  let : Fintype (ColourBijection c d) := Fintype.ofEquiv _ F
  rw [pairing_of_of bubble strutGraph, map_sum, ← F.sum_comp]
  have hval : ∀ σ : Equiv.Perm (Fin 2), crossEval ℚ v ((0 : ℚ) ^
      (bubble.sum strutGraph).glueLoops (F σ).matching •
        of ℚ ((bubble.sum strutGraph).glue (F σ).matching
          ((bubble.sum strutGraph).glueValid_of_involutive (F σ).matching_matching))
          (F σ).colour) = -6 := by
    intro σ
    have hm : (F σ).matching = bubbleMatching σ := by
      funext z
      rcases z with l | l
      · rfl
      · have hl : (d l).isRight = true := by fin_cases l <;> rfl
        show (F σ).matching (Sum.inr l) = _
        simp only [ColourBijection.matching, hl, dite_true]
        rfl
    have hloop : (bubble.sum strutGraph).glueLoops (F σ).matching = 0 := by
      rw [hm]
      clear hm
      revert σ
      decide
    rw [hloop, pow_zero, one_smul]
    have : IsEmpty {z : Fin 2 ⊕ Fin 2 // (F σ).matching z = z} :=
      ⟨fun ⟨z, hz⟩ => by rcases z with l | l <;> simp [hm, bubbleMatching] at hz⟩
    rw [← of_map ((bubble.sum strutGraph).glue (F σ).matching _) (Equiv.sumEmpty (Fin 2) Empty)
      (Equiv.equivEmpty _) (F σ).colour Empty.elim fun l => isEmptyElim l, crossEval_of]
    rw [show ((bubble.sum strutGraph).glue (F σ).matching _).map
      (Equiv.sumCongr (Equiv.prodCongr (Equiv.sumEmpty (Fin 2) Empty) (Equiv.refl (Fin 3)))
        (Equiv.equivEmpty _)) = closedBubble from ?_]
    · rw [Fintype.sum_unique, stateSum_closedBubble]
      simp
    refine Jacobi.Diagram.ext fun z => ?_
    rcases z with ⟨w, i⟩ | e
    swap
    · exact e.elim
    obtain ⟨w, rfl⟩ := (Equiv.sumEmpty (Fin 2) Empty).surjective w
    rcases hw : ((bubble.sum strutGraph).glue (F σ).matching
      ((bubble.sum strutGraph).glueValid_of_involutive (F σ).matching_matching)).pair
        (Sum.inl (w, i)) with ⟨w', i'⟩ | l
    swap
    · exact isEmptyElim l
    have hend : (bubble.sum strutGraph).glueEnd (bubbleMatching σ) (Sum.inl (w, i)) =
        Sum.inl (w', i') := by
      rw [← hm]
      have h := congrArg (Jacobi.Diagram.glueIncl (F σ).matching) hw
      rwa [Jacobi.Diagram.glueIncl_glue_pair] at h
    simp [hw]
    clear hw hm hloop this
    revert σ w i w' i'
    decide
  rw [Finset.sum_congr rfl fun σ _ => hval σ, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin]
  norm_num

end FiniteTypeFoundations.LMOExamples

end
