/-
The composite of two nodal surfaces does not depend on the order in which discs are contracted.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.Composite
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.Final
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.Swap

/-!
# The order of contractions does not matter

Unstable discs can be contracted in any order: the surfaces that are left are isomorphic.  The
proof is an induction on the number of components.

## Main results

* `matching_or_exists_contracts`: two contractions of one stage.
* `agree_of_matching`: matching stages have isomorphic results.
-/

open Filter Function Set Topology

noncomputable section

namespace ComplementaryLemmas.GluingStage

variable {Λ : Type*} {α β γ : OpenClosedBoundary Λ} {S : BorderedNodalSurface α β}
  {T : BorderedNodalSurface β γ}

/-- Two contractions of one stage match, or lead on to one stage. -/
theorem matching_or_exists_contracts {G : GluingStage S T} (L : Listing G)
    {q r q' r' : (Fin S.holes ⊕ Fin T.holes) × Circle} (h : G.CanContract q r)
    (h' : G.CanContract q' r') : Nonempty (Matching (G.contract q r) (G.contract q' r')) ∨
      ∃ K, (G.contract q r).Contracts K ∧ (G.contract q' r').Contracts K := by
  by_cases hqq : q.1 = q'.1
  · by_cases hne : q = q'
    · subst hne
      have := L.node_eq_of_mem h.mem h'.mem (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
      rw [Sym2.congr_right.1 this]
      exact .inl ⟨.refl _⟩
    · rw [contract_eq_contract L h h' hqq hne]
      exact .inl ⟨.refl _⟩
  · by_cases hr : r'.1 = q.1
    · by_cases hr' : r.1 = q'.1
      · have hrq : G.CanContract r q :=
          ⟨Sym2.eq_swap ▸ h.mem, h.ne.symm, hr' ▸ h'.isDisc, hr' ▸ h'.le_two⟩
        by_cases hne : r = q'
        · subst hne
          have := L.node_eq_of_mem hrq.mem h'.mem (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
          rw [← Sym2.congr_right.1 this]
          exact .inl (nonempty_matching_swap L h hrq)
        · rw [← contract_eq_contract L hrq h' hr' hne]
          exact .inl (nonempty_matching_swap L h hrq)
      · obtain ⟨K, h1, h2⟩ := exists_common_contraction L h' h (Ne.symm hqq) hr'
        exact .inr ⟨K, h2, h1⟩
    · exact .inr (exists_common_contraction L h h' hqq hr)

/-- **Matching stages have matching results**, in whatever order discs are contracted. -/
theorem agree_of_matching (n : ℕ) : ∀ (S S' : BorderedNodalSurface α β)
    (T T' : BorderedNodalSurface β γ) (G : GluingStage S T) (G' : GluingStage S' T'),
    Relation.ReflTransGen Contracts (nodal S T) G →
    Relation.ReflTransGen Contracts (nodal S' T') G' → Nonempty (Matching G G') →
    (G.contractedᶜ).ncard = n → ∀ A, Relation.ReflTransGen Contracts G A → (∀ H, ¬ A.Contracts H) →
    ∀ B, Relation.ReflTransGen Contracts G' B → (∀ H, ¬ B.Contracts H) → Agree A B := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S S' T T' G G' hG hG' M hn A hA hAl B hB hBl
  obtain ⟨M⟩ := M
  obtain ⟨L⟩ := nonempty_listing hG
  have hlt : ∀ {q r}, G.CanContract q r → ((G.contract q r).contractedᶜ).ncard < n := by
    intro q r h
    rw [← hn]
    refine ncard_lt_ncard ⟨compl_subset_compl.2 (subset_insert _ _), fun h1 => ?_⟩
    exact h1 (L.notMem_contracted_of_mem_node h.mem (Sym2.mem_mk_left _ _)) (mem_insert _ _)
  rcases hA.cases_head with rfl | ⟨G₁, hG₁, hA⟩
  · rcases hB.cases_head with rfl | ⟨H', hH', -⟩
    · exact M.agree hG hG'
    · obtain ⟨q, r, h, -⟩ := M.exists_canContract L hH'
      exact absurd h.contracts (hAl _)
  rcases hB.cases_head with rfl | ⟨G'₁, hG'₁, hB⟩
  · obtain ⟨q, r, h, -⟩ := contracts_iff.1 hG₁
    have hq := L.notMem_contracted_of_mem_node h.mem (Sym2.mem_mk_left _ _)
    have hr := L.notMem_contracted_of_mem_node h.mem (Sym2.mem_mk_right _ _)
    exact absurd ((M.canContract_iff L hq hr).2 h).contracts (hBl _)
  obtain ⟨q, r, h, rfl⟩ := contracts_iff.1 hG₁
  obtain ⟨q', r', h', rfl⟩ := M.exists_canContract L hG'₁
  have hr₁ := hG.tail h.contracts
  have hr₂ := hG.tail h'.contracts
  have key : ∀ C : GluingStage S T, Relation.ReflTransGen Contracts (G.contract q' r') C →
      (∀ H, ¬ C.Contracts H) → Agree C B := fun C hC hCl =>
    ih _ (hlt h') S S' T T' _ _ hr₂ (hG'.tail hG'₁) ⟨M.contract L h'⟩ rfl C hC hCl B hB hBl
  rcases matching_or_exists_contracts L h h' with hM | ⟨K, hK, hK'⟩
  · obtain ⟨C, hC, hCl⟩ := exists_last hr₂
    exact (ih _ (hlt h) S S T T _ _ hr₁ hr₂ hM rfl A hA hAl C hC hCl).trans (key C hC hCl)
      (exists_presents (hr₂.trans hC) hCl)
  · obtain ⟨C, hC, hCl⟩ := exists_last (hr₁.tail hK)
    exact (ih _ (hlt h) S S T T _ _ hr₁ hr₁ ⟨.refl _⟩ rfl A hA hAl C (.head hK hC) hCl).trans
      (key C (.head hK' hC) hCl) (exists_presents ((hr₁.tail hK).trans hC) hCl)

end ComplementaryLemmas.GluingStage
