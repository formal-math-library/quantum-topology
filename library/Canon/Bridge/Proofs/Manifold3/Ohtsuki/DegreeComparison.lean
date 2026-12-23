import Canon.Bridge.Proofs.Manifold3.Ohtsuki.AsBound
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.CrudeConverse
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.MatchingReduction
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.SchurBrackets

/-!
# The degree `3 n` by split links and the degree `2 n` by Y-graphs

The step `2 n` of the Y-graph filtration is spanned modulo the next one by the configurations of
matchings of its slots.  Such a configuration is a multiple of the alternating sum of boxes on
`3 n` strands, one for each pair, and that is the bracket of an algebraically split link with
`3 n` components.  With the odd steps trivial the steps can be climbed two at a time up to a step
that the crude converse puts in the filtration by split links.

## Main results

* `Canon.yGraphFiltration_two_mul_add_one_eq`
* `Canon.yGraphFiltration_two_mul_le_sup`
* `Canon.algebraicallySplitFiltration_three_mul_eq`
-/

noncomputable section

open Function MonoidAlgebra
open scoped commutatorElement

namespace Canon

namespace BraidGroup

variable {M : ℕ}

/-- The alternating sum over the deleted strands of a commutator, all framed `1`, is a bracket of
as many components. -/
theorem classMap_forgetSum_mem_algebraicallySplitFiltration (β : pureBraidGroup M)
    (hβ : (β : BraidGroup M) ∈ ⁅pureBraidGroup M, pureBraidGroup M⁆) :
    classMap M (fun _ => 1) (forgetSum Finset.univ β) ∈ algebraicallySplitFiltration ℚ M := by
  have hcount : ∀ p q : Fin M, p ≠ q →
      crossingCount (β : BraidGroup M) id s(p, q) = 2 * (1 : Matrix (Fin M) (Fin M) ℤ) p q := by
    intro p q hpq
    rw [Matrix.one_apply_ne hpq, mul_zero]
    have hcomm : β ∈ commutator (pureBraidGroup M) := by
      rw [← Subgroup.map_subtype_commutator] at hβ
      obtain ⟨g, hg, e⟩ := hβ
      rwa [← Subtype.ext e]
    exact congrArg Multiplicative.toAdd (MonoidHom.mem_ker.1
      (Abelianization.commutator_subset_ker (pureCrossingCount id s(p, q)) hcomm))
  have h := cutSum_mem β (φ := fun _ => 1) (A₀ := 1) Finset.univ (fun p => Matrix.one_apply_eq p)
    hcount (by simp) fun p _ => ⟨0, fun _ _ => rfl, 1, Or.inl rfl,
      by rw [sub_zero, Matrix.one_mulVec]⟩
  rw [Finset.card_univ, Fintype.card_fin] at h
  have hf : ∀ U : Finset (Fin M), cutFraming (fun _ => (1 : ℤ)) U = fun _ => 1 := fun U =>
    funext fun p => ite_self _
  simpa only [cutSum, forgetSum, map_sum, map_smul, classMap_of, hf] using h

variable {n : ℕ}

/-- The configuration of a matching of `2 n` boxes is, modulo the next step, a combination of
brackets of `3 n` components. -/
theorem matchingBracket_mem_sup {τ : Equiv.Perm (Fin (2 * n) × Fin 3)} (hτ : Involutive τ)
    (hne : ∀ a, τ a ≠ a) : matchingBracket τ ∈
      algebraicallySplitFiltration ℚ (3 * n) ⊔ yGraphFiltration ℚ (2 * n + 1) := by
  have hF : RespectsWeight :=
    respectsWeight YGraphModel.insertionBrackets_subset_yGraphFiltration
  by_cases hloop : ∀ a, (τ a).1 ≠ a.1
  swap
  · push Not at hloop
    obtain ⟨a, ha⟩ := hloop
    exact Submodule.mem_sup_right (matchingBracket_mem_of_loop hF hτ hne ha)
  obtain ⟨t, ht, hsurj⟩ := exists_strands_of_matching hτ hne
  let box : Fin (2 * n) → pureBraidGroup (3 * n) := fun v =>
    ⁅chosenBand (t v 0) (t v 1), chosenBand (t v 1) (t v 2)⁆
  let x : Fin (2 * n) → Bool → pureBraidGroup (3 * n) := fun v b => cond b (box v) (box v)⁻¹
  have hbox : ∀ v, (box v : BraidGroup (3 * n)) = tripleBox (t v 0) (t v 1) (t v 2) := fun v =>
    coe_commutator_chosenBand _ _ _
  obtain ⟨c, hc, hdiff⟩ := exists_smul_matchingBracket_sub_mem hF hτ hne hloop t ht hsurj x
    fun v => ⟨by simp [x, hbox, one_mem], by simp [x, hbox, one_mem]⟩
  have hmem : ∀ ε : Fin (2 * n) → Bool,
      classMap (3 * n) (fun _ => 1) (forgetSum Finset.univ (List.ofFn fun v => x v (ε v)).prod) ∈
        algebraicallySplitFiltration ℚ (3 * n) := fun ε => by
    refine classMap_forgetSum_mem_algebraicallySplitFiltration _ ?_
    rw [← Subgroup.map_subtype_commutator]
    refine Subgroup.mem_map_of_mem _ (Subgroup.list_prod_mem _ fun y hy => ?_)
    obtain ⟨v, rfl⟩ := List.mem_ofFn.1 hy
    have hb : box v ∈ commutator (pureBraidGroup (3 * n)) :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    cases ε v
    exacts [inv_mem hb, hb]
  have hsum : classMap (3 * n) (fun _ => 1) (∑ ε : Fin (2 * n) → Bool,
      (∏ v, cond (ε v) (1 : ℚ) (-1)) •
        forgetSum Finset.univ (List.ofFn fun v => x v (ε v)).prod) ∈
      algebraicallySplitFiltration ℚ (3 * n) := by
    rw [map_sum]
    exact sum_mem fun ε _ => by rw [map_smul]; exact Submodule.smul_mem _ _ (hmem ε)
  have h := Submodule.smul_mem _ c⁻¹ (sub_mem
    (Submodule.mem_sup_left (T := yGraphFiltration ℚ (2 * n + 1)) hsum)
    (Submodule.mem_sup_right hdiff))
  rwa [sub_sub_cancel, smul_smul, inv_mul_cancel₀ hc, one_smul] at h

end BraidGroup

open BraidGroup

/-- The odd steps of the Y-graph filtration are trivial. -/
theorem yGraphFiltration_two_mul_add_one_eq (n : ℕ) :
    yGraphFiltration ℚ (2 * n + 1) = yGraphFiltration ℚ (2 * n + 2) :=
  le_antisymm
    (yGraphFiltration_odd_le
      (respectsWeight YGraphModel.insertionBrackets_subset_yGraphFiltration)
      (odd_two_mul_add_one n) (yGraphFiltration_le_span_insertionBrackets _))
    (antitone_yGraphFiltration (Nat.le_succ _))

/-- Modulo the next even step, the step `2 n` by Y-graphs comes from the step `3 n` by split
links. -/
theorem yGraphFiltration_two_mul_le_sup (n : ℕ) : yGraphFiltration ℚ (2 * n) ≤
    algebraicallySplitFiltration ℚ (3 * n) ⊔ yGraphFiltration ℚ (2 * (n + 1)) := by
  rw [show 2 * (n + 1) = 2 * n + 2 by ring, ← yGraphFiltration_two_mul_add_one_eq]
  refine (yGraphFiltration_le_span_matchingBracket
    (respectsWeight YGraphModel.insertionBrackets_subset_yGraphFiltration)
    (yGraphFiltration_le_span_insertionBrackets _)).trans (sup_le ?_ le_sup_right)
  refine Submodule.span_le.2 ?_
  rintro _ ⟨τ, ⟨hτ, hne⟩, rfl⟩
  exact matchingBracket_mem_sup hτ hne

/-- **The degree `3 n` by split links is the degree `2 n` by Y-graphs.** -/
theorem algebraicallySplitFiltration_three_mul_eq (n : ℕ) :
    algebraicallySplitFiltration ℚ (3 * n) = yGraphFiltration ℚ (2 * n) := by
  refine le_antisymm (algebraicallySplitFiltration_le_yGraphFiltration (by omega)) ?_
  have climb : ∀ i, yGraphFiltration ℚ (2 * n) ≤
      algebraicallySplitFiltration ℚ (3 * n) ⊔ yGraphFiltration ℚ (2 * (n + i)) := by
    intro i
    induction i with
    | zero => exact le_sup_right
    | succ i ih =>
      exact ih.trans (sup_le le_sup_left ((yGraphFiltration_two_mul_le_sup (n + i)).trans
        (sup_le_sup_right (antitone_algebraicallySplitFiltration (by omega)) _)))
  exact (climb (2 * n)).trans (sup_le le_rfl
    ((yGraphFiltration_two_mul_le_algebraicallySplitFiltration _).trans
      (antitone_algebraicallySplitFiltration (by omega))))

end Canon

end
