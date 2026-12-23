/-
The layer-cake decomposition of a non-negative function on a finite type.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Positivity

/-!
# The layer-cake decomposition

A non-negative real function `f` on a finite type is, in exactly one way, a sum of positive
multiples of indicator functions of the members of a chain of non-empty sets: the sets are the
superlevel sets `{f ≥ t}` for the positive values `t` of `f`.

## Main definitions

* `LayerCake.layerSum c`: the function with layers `c`, for a weight `c` on the finite sets.
* `LayerCake.IsChainWeight c`: the weight `c` is non-negative and the sets of non-zero weight
  are non-empty and form a chain.

## Main results

* `LayerCake.exists_isChainWeight`, `LayerCake.IsChainWeight.eq_of_layerSum_eq`: existence and
  uniqueness of the decomposition.
* `LayerCake.IsChainWeight.forall_inter_nonempty_iff`: all layers meet a set `P` exactly when
  the function is at some point of `P` at least as large as off `P`.
-/

namespace LayerCake

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The function with layers `c`: its value at `i` is the sum of the weights `c S` of the sets
`S` that contain `i`. -/
def layerSum (c : Finset ι → ℝ) (i : ι) : ℝ :=
  ∑ S : Finset ι, if i ∈ S then c S else 0

/-- A chain weight: a non-negative weight on the finite subsets of `ι` whose support consists
of non-empty sets and is totally ordered by inclusion. -/
structure IsChainWeight (c : Finset ι → ℝ) : Prop where
  /-- The weights are non-negative. -/
  nonneg : ∀ S, 0 ≤ c S
  /-- The sets of non-zero weight are non-empty. -/
  nonempty : ∀ S, c S ≠ 0 → S.Nonempty
  /-- The sets of non-zero weight form a chain. -/
  chain : ∀ S T, c S ≠ 0 → c T ≠ 0 → S ⊆ T ∨ T ⊆ S

omit [Fintype ι] in
/-- The indicator functions of the members of a chain of nonempty finite sets are linearly
independent. -/
theorem eq_zero_of_sum_chain_eq_zero (C : Finset (Finset ι))
    (hchain : ∀ σ ∈ C, ∀ τ ∈ C, σ ⊆ τ ∨ τ ⊆ σ) (hne : ∀ σ ∈ C, σ.Nonempty) (δ : Finset ι → ℝ)
    (h : ∀ v, ∑ σ ∈ C, (if v ∈ σ then δ σ else 0) = 0) : ∀ σ ∈ C, δ σ = 0 := by
  induction C using Finset.strongInduction with
  | H C ih =>
    intro σ hσ
    -- the largest member
    obtain ⟨τ, hτ, hmax⟩ := C.exists_maximal ⟨σ, hσ⟩
    have hall : ∀ ρ ∈ C, ρ ⊆ τ := fun ρ hρ =>
      (hchain ρ hρ τ hτ).elim id fun h1 => hmax hρ h1
    -- a point of the largest member outside the others
    have hv : ∃ v ∈ τ, ∀ ρ ∈ C.erase τ, v ∉ ρ := by
      by_cases hC' : (C.erase τ).Nonempty
      · obtain ⟨σ₂, hσ₂, hmax₂⟩ := (C.erase τ).exists_maximal hC'
        have hσ₂C := Finset.mem_of_mem_erase hσ₂
        have hall₂ : ∀ ρ ∈ C.erase τ, ρ ⊆ σ₂ := fun ρ hρ =>
          (hchain ρ (Finset.mem_of_mem_erase hρ) σ₂ hσ₂C).elim id fun h1 => hmax₂ hρ h1
        have hss : σ₂ ⊂ τ :=
          lt_of_le_of_ne (hall σ₂ hσ₂C) (Finset.ne_of_mem_erase hσ₂)
        obtain ⟨v, hvτ, hvσ₂⟩ := Finset.exists_of_ssubset hss
        exact ⟨v, hvτ, fun ρ hρ hvρ => hvσ₂ (hall₂ ρ hρ hvρ)⟩
      · obtain ⟨v, hvτ⟩ := hne τ hτ
        exact ⟨v, hvτ, fun ρ hρ => absurd ⟨ρ, hρ⟩ hC'⟩
    obtain ⟨v, hvτ, hvout⟩ := hv
    have hτ0 : δ τ = 0 := by
      have := h v
      rw [Finset.sum_eq_single τ (fun ρ hρ hne' => if_neg (hvout ρ (Finset.mem_erase.2 ⟨hne', hρ⟩)))
        (fun hn => absurd hτ hn), if_pos hvτ] at this
      exact this
    by_cases hστ : σ = τ
    · rw [hστ]
      exact hτ0
    · refine ih (C.erase τ) (Finset.erase_ssubset hτ)
        (fun ρ hρ ρ' hρ' => hchain ρ (Finset.mem_of_mem_erase hρ) ρ' (Finset.mem_of_mem_erase hρ'))
        (fun ρ hρ => hne ρ (Finset.mem_of_mem_erase hρ)) (fun w => ?_) σ
        (Finset.mem_erase.2 ⟨hστ, hσ⟩)
      have := h w
      rw [← Finset.add_sum_erase C _ hτ, hτ0] at this
      simpa using this

omit [Fintype ι] in
/-- For a positive combination of the indicator functions of a chain of sets, the values at the
points of a member of the chain exceed the values at the points outside it. -/
theorem sum_chain_lt_of_mem {A : Finset (Finset ι)}
    (hA : ∀ σ ∈ A, ∀ τ ∈ A, σ ⊆ τ ∨ τ ⊆ σ) {α : Finset ι → ℝ} (hα : ∀ σ ∈ A, 0 < α σ)
    {τ : Finset ι} (hτ : τ ∈ A) {v w : ι} (hv : v ∈ τ) (hw : w ∉ τ) :
    ∑ σ ∈ A, (if w ∈ σ then α σ else 0) < ∑ σ ∈ A, (if v ∈ σ then α σ else 0) := by
  rw [← sub_pos, ← Finset.sum_sub_distrib]
  refine (hα τ hτ).trans_le (le_trans (by rw [if_pos hv, if_neg hw, sub_zero])
    (Finset.single_le_sum (f := fun σ => (if v ∈ σ then α σ else 0) - if w ∈ σ then α σ else 0)
      (fun σ hσ => ?_) hτ))
  by_cases hwσ : w ∈ σ
  · have hvσ : v ∈ σ := (hA σ hσ τ hτ).elim (fun h => absurd (h hwσ) hw) fun h => h hv
    simp [hwσ, hvσ]
  · simp only [hwσ, if_false, sub_zero]
    split_ifs
    exacts [(hα σ hσ).le, le_rfl]

omit [Fintype ι] in
/-- A function on a finite set is in at most one way a positive combination of the indicator
functions of a chain of nonempty sets. -/
theorem eq_of_sum_chain_eq {A B : Finset (Finset ι)}
    (hA : ∀ σ ∈ A, ∀ τ ∈ A, σ ⊆ τ ∨ τ ⊆ σ) (hB : ∀ σ ∈ B, ∀ τ ∈ B, σ ⊆ τ ∨ τ ⊆ σ)
    (hAne : ∀ σ ∈ A, σ.Nonempty) (hBne : ∀ σ ∈ B, σ.Nonempty) {α β : Finset ι → ℝ}
    (hα : ∀ σ ∈ A, 0 < α σ) (hβ : ∀ σ ∈ B, 0 < β σ)
    (h : ∀ v, ∑ σ ∈ A, (if v ∈ σ then α σ else 0) = ∑ σ ∈ B, (if v ∈ σ then β σ else 0)) :
    A = B ∧ ∀ σ ∈ A, α σ = β σ := by
  -- members of the two chains are comparable
  have hAB : ∀ σ ∈ A, ∀ τ ∈ B, σ ⊆ τ ∨ τ ⊆ σ := by
    intro σ hσ τ hτ
    by_contra hn
    push Not at hn
    obtain ⟨v, hvσ, hvτ⟩ := Finset.not_subset.1 hn.1
    obtain ⟨w, hwτ, hwσ⟩ := Finset.not_subset.1 hn.2
    have h1 := sum_chain_lt_of_mem hA hα hσ hvσ hwσ
    have h2 := sum_chain_lt_of_mem hB hβ hτ hwτ hvτ
    rw [h v, h w] at h1
    exact lt_asymm h1 h2
  have hchain : ∀ σ ∈ A ∪ B, ∀ τ ∈ A ∪ B, σ ⊆ τ ∨ τ ⊆ σ := by
    intro σ hσ τ hτ
    rcases Finset.mem_union.1 hσ with hσ | hσ <;> rcases Finset.mem_union.1 hτ with hτ | hτ
    · exact hA σ hσ τ hτ
    · exact hAB σ hσ τ hτ
    · exact (hAB τ hτ σ hσ).symm
    · exact hB σ hσ τ hτ
  have hne : ∀ σ ∈ A ∪ B, σ.Nonempty := fun σ hσ =>
    (Finset.mem_union.1 hσ).elim (hAne σ) (hBne σ)
  -- the difference of the two combinations vanishes
  have hzero := eq_zero_of_sum_chain_eq_zero (A ∪ B) hchain hne
    (fun σ => (if σ ∈ A then α σ else 0) - if σ ∈ B then β σ else 0) fun v => by
      have e1 : ∑ σ ∈ A ∪ B, (if v ∈ σ then (if σ ∈ A then α σ else 0) else 0) =
          ∑ σ ∈ A, (if v ∈ σ then α σ else 0) := by
        rw [← Finset.sum_subset Finset.subset_union_left fun σ _ hσ => by simp [hσ]]
        exact Finset.sum_congr rfl fun σ hσ => by simp [hσ]
      have e2 : ∑ σ ∈ A ∪ B, (if v ∈ σ then (if σ ∈ B then β σ else 0) else 0) =
          ∑ σ ∈ B, (if v ∈ σ then β σ else 0) := by
        rw [← Finset.sum_subset Finset.subset_union_right fun σ _ hσ => by simp [hσ]]
        exact Finset.sum_congr rfl fun σ hσ => by simp [hσ]
      have e3 : ∀ σ : Finset ι, (if v ∈ σ then
          ((if σ ∈ A then α σ else 0) - if σ ∈ B then β σ else 0) else 0) =
          (if v ∈ σ then (if σ ∈ A then α σ else 0) else 0) -
            (if v ∈ σ then (if σ ∈ B then β σ else 0) else 0) := fun σ => by
        split_ifs <;> simp
      simp only [e3, Finset.sum_sub_distrib, e1, e2, h v, sub_self]
  have hsub : ∀ σ ∈ A, σ ∈ B ∧ α σ = β σ := by
    intro σ hσ
    have := hzero σ (Finset.mem_union_left B hσ)
    rw [if_pos hσ] at this
    by_cases hσB : σ ∈ B
    · rw [if_pos hσB] at this
      exact ⟨hσB, sub_eq_zero.1 this⟩
    · rw [if_neg hσB, sub_zero] at this
      exact absurd this (hα σ hσ).ne'
  have hsub' : ∀ σ ∈ B, σ ∈ A := by
    intro σ hσ
    have := hzero σ (Finset.mem_union_right A hσ)
    rw [if_pos hσ] at this
    by_contra hσA
    rw [if_neg hσA, zero_sub, neg_eq_zero] at this
    exact absurd this (hβ σ hσ).ne'
  exact ⟨Finset.Subset.antisymm (fun σ hσ => (hsub σ hσ).1) hsub', fun σ hσ => (hsub σ hσ).2⟩

/-- Every non-negative function on a finite set is a positive combination of the indicator
functions of a chain of nonempty sets on which the function does not vanish. -/
theorem exists_chain_sum_eq (y : ι → ℝ) (hy : ∀ v, 0 ≤ y v) :
    ∃ (C : Finset (Finset ι)) (α : Finset ι → ℝ), (∀ σ ∈ C, ∀ τ ∈ C, σ ⊆ τ ∨ τ ⊆ σ) ∧
      (∀ σ ∈ C, 0 < α σ) ∧ (∀ σ ∈ C, σ.Nonempty ∧ ∀ v ∈ σ, y v ≠ 0) ∧
      ∀ v, y v = ∑ σ ∈ C, if v ∈ σ then α σ else 0 := by
  induction hn : (Finset.univ.filter fun v => y v ≠ 0).card using Nat.strong_induction_on
    generalizing y with
  | _ n ih =>
    set U : Finset ι := Finset.univ.filter fun v => y v ≠ 0 with hU
    have hmemU : ∀ v, v ∈ U ↔ y v ≠ 0 := fun v => by simp [hU]
    rcases U.eq_empty_or_nonempty with hUe | hUne
    · refine ⟨∅, fun _ => 0, by simp, by simp, by simp, fun v => ?_⟩
      have : v ∉ U := by rw [hUe]; exact Finset.notMem_empty v
      rw [hmemU, not_not] at this
      simp [this]
    · obtain ⟨u0, hu0, hmin⟩ := Finset.exists_min_image U y hUne
      have hθ : 0 < y u0 := lt_of_le_of_ne (hy u0) (Ne.symm ((hmemU u0).1 hu0))
      -- remove the lowest layer
      let y' : ι → ℝ := fun v => if v ∈ U then y v - y u0 else 0
      have hy' : ∀ v, 0 ≤ y' v := fun v => by
        by_cases hv : v ∈ U
        · simpa [y', hv] using hmin v hv
        · simp [y', hv]
      have hsupp : ∀ v, y' v ≠ 0 → v ∈ U ∧ v ≠ u0 := fun v hv => by
        by_cases hvU : v ∈ U
        · refine ⟨hvU, ?_⟩
          rintro rfl
          simp [y', hvU] at hv
        · simp [y', hvU] at hv
      have hcard : (Finset.univ.filter fun v => y' v ≠ 0).card < n := by
        rw [← hn]
        refine Finset.card_lt_card ⟨fun v hv => (hsupp v (Finset.mem_filter.1 hv).2).1, fun h => ?_⟩
        exact (hsupp u0 (Finset.mem_filter.1 (h hu0)).2).2 rfl
      obtain ⟨C', α', hchain', hpos', hne', hsum'⟩ := ih _ hcard y' hy' rfl
      have hsubU : ∀ σ ∈ C', σ ⊆ U := fun σ hσ v hv => (hsupp v ((hne' σ hσ).2 v hv)).1
      have hUC' : U ∉ C' := fun h => (hsupp u0 ((hne' U h).2 u0 hu0)).2 rfl
      refine ⟨insert U C', fun σ => if σ = U then y u0 else α' σ, ?_, ?_, ?_, ?_⟩
      · intro σ hσ τ hτ
        rcases Finset.mem_insert.1 hσ with rfl | hσ <;> rcases Finset.mem_insert.1 hτ with rfl | hτ
        · exact Or.inl le_rfl
        · exact Or.inr (hsubU τ hτ)
        · exact Or.inl (hsubU σ hσ)
        · exact hchain' σ hσ τ hτ
      · intro σ hσ
        rcases Finset.mem_insert.1 hσ with rfl | hσ
        · simp [hθ]
        · have hσU : σ ≠ U := fun h => hUC' (h ▸ hσ)
          simpa [hσU] using hpos' σ hσ
      · intro σ hσ
        rcases Finset.mem_insert.1 hσ with rfl | hσ
        · exact ⟨hUne, fun v hv => (hmemU v).1 hv⟩
        · exact ⟨(hne' σ hσ).1, fun v hv => (hmemU v).1 (hsubU σ hσ hv)⟩
      · intro v
        rw [Finset.sum_insert hUC']
        beta_reduce
        rw [if_pos rfl]
        have hrest : ∑ σ ∈ C', (if v ∈ σ then (if σ = U then y u0 else α' σ) else 0) = y' v := by
          rw [hsum' v]
          refine Finset.sum_congr rfl fun σ hσ => ?_
          have hσU : σ ≠ U := fun h => hUC' (h ▸ hσ)
          rw [if_neg hσU]
        rw [hrest]
        by_cases hvU : v ∈ U
        · simp [y', hvU]
        · have : y v = 0 := by
            rw [hmemU, not_not] at hvU
            exact hvU
          simp [y', hvU, this]

/-- Every non-negative function on a finite type is the layer sum of a chain weight. -/
theorem exists_isChainWeight (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∃ c : Finset ι → ℝ, IsChainWeight c ∧ layerSum c = f := by
  obtain ⟨C, α, hchain, hpos, hne, hsum⟩ := exists_chain_sum_eq f hf
  have hmem : ∀ S : Finset ι, (if S ∈ C then α S else 0) ≠ 0 → S ∈ C := fun S hS => by
    by_contra hn
    exact hS (if_neg hn)
  refine ⟨fun S => if S ∈ C then α S else 0, ⟨fun S => ?_, fun S hS => (hne S (hmem S hS)).1,
    fun S T hS hT => hchain S (hmem S hS) T (hmem T hT)⟩, funext fun i => ?_⟩
  · split_ifs with h
    exacts [(hpos S h).le, le_rfl]
  · rw [hsum i, layerSum]
    have h1 : ∑ S ∈ C, (if i ∈ S then (if S ∈ C then α S else 0) else 0) =
        ∑ S : Finset ι, if i ∈ S then (if S ∈ C then α S else 0) else 0 :=
      Finset.sum_subset (Finset.subset_univ C) fun S _ hS => by rw [if_neg hS, ite_self]
    rw [← h1]
    exact Finset.sum_congr rfl fun S hS => by rw [if_pos hS]

/-- The layer sum of a chain weight is the sum over the sets of non-zero weight. -/
theorem layerSum_eq_sum_filter (c : Finset ι → ℝ) (i : ι) :
    layerSum c i = ∑ S ∈ Finset.univ.filter fun S => c S ≠ 0, if i ∈ S then c S else 0 := by
  refine (Finset.sum_subset (Finset.filter_subset _ _) fun S _ hS => ?_).symm
  have : c S = 0 := by
    by_contra h0
    exact hS (Finset.mem_filter.2 ⟨Finset.mem_univ S, h0⟩)
  rw [this, ite_self]

omit [Fintype ι] [DecidableEq ι] in
/-- A chain weight is positive on the sets of non-zero weight. -/
theorem IsChainWeight.pos {c : Finset ι → ℝ} (hc : IsChainWeight c) {S : Finset ι}
    (hS : c S ≠ 0) : 0 < c S :=
  lt_of_le_of_ne (hc.nonneg S) (Ne.symm hS)

/-- A chain weight is determined by its layer sum. -/
theorem IsChainWeight.eq_of_layerSum_eq {c c' : Finset ι → ℝ} (hc : IsChainWeight c)
    (hc' : IsChainWeight c') (h : layerSum c = layerSum c') : c = c' := by
  have hfilter : ∀ {c : Finset ι → ℝ} {S : Finset ι},
      S ∈ Finset.univ.filter (fun S => c S ≠ 0) ↔ c S ≠ 0 := by
    intro c S
    simp
  obtain ⟨hAB, hcc'⟩ := eq_of_sum_chain_eq
    (A := Finset.univ.filter fun S => c S ≠ 0) (B := Finset.univ.filter fun S => c' S ≠ 0)
    (fun S hS T hT => hc.chain S T (hfilter.1 hS) (hfilter.1 hT))
    (fun S hS T hT => hc'.chain S T (hfilter.1 hS) (hfilter.1 hT))
    (fun S hS => hc.nonempty S (hfilter.1 hS)) (fun S hS => hc'.nonempty S (hfilter.1 hS))
    (fun S hS => hc.pos (hfilter.1 hS)) (fun S hS => hc'.pos (hfilter.1 hS)) fun v => by
      rw [← layerSum_eq_sum_filter, ← layerSum_eq_sum_filter, h]
  funext S
  by_cases hS : c S ≠ 0
  · exact hcc' S (hfilter.2 hS)
  · have hS' : ¬ c' S ≠ 0 := fun h' => hS (hfilter.1 (hAB ▸ hfilter.2 h'))
    rw [not_not] at hS hS'
    rw [hS, hS']

/-- The layer sum of a chain weight is at most its total weight. -/
theorem IsChainWeight.layerSum_le_sum {c : Finset ι → ℝ} (hc : IsChainWeight c) (i : ι) :
    layerSum c i ≤ ∑ S, c S := by
  refine Finset.sum_le_sum fun S _ => ?_
  split_ifs
  exacts [le_rfl, hc.nonneg S]

/-- The layer sum of a chain weight is positive on the sets of non-zero weight. -/
theorem IsChainWeight.layerSum_pos {c : Finset ι → ℝ} (hc : IsChainWeight c) {S : Finset ι}
    (hS : c S ≠ 0) {i : ι} (hi : i ∈ S) : 0 < layerSum c i := by
  refine (hc.pos hS).trans_le ?_
  have := Finset.single_le_sum (f := fun T : Finset ι => if i ∈ T then c T else 0)
    (fun T _ => by split_ifs; exacts [hc.nonneg T, le_rfl]) (Finset.mem_univ S)
  rw [if_pos hi] at this
  exact this

/-- A non-zero chain weight has a point that lies in all sets of non-zero weight; there the
layer sum is the total weight. -/
theorem IsChainWeight.exists_layerSum_eq_sum {c : Finset ι → ℝ} (hc : IsChainWeight c)
    (hne : ∃ S, c S ≠ 0) : ∃ i, (∀ S, c S ≠ 0 → i ∈ S) ∧ layerSum c i = ∑ S, c S := by
  -- the smallest set of non-zero weight
  obtain ⟨S₀, hS₀⟩ := hne
  obtain ⟨S₁, hS₁, hmin⟩ := (Finset.univ.filter fun S => c S ≠ 0).exists_minimal
    ⟨S₀, Finset.mem_filter.2 ⟨Finset.mem_univ S₀, hS₀⟩⟩
  have hS₁' : c S₁ ≠ 0 := (Finset.mem_filter.1 hS₁).2
  obtain ⟨i, hi⟩ := hc.nonempty S₁ hS₁'
  have hall : ∀ S, c S ≠ 0 → i ∈ S := fun S hS =>
    (hc.chain S₁ S hS₁' hS).elim (fun h => h hi)
      fun h => hmin (Finset.mem_filter.2 ⟨Finset.mem_univ S, hS⟩) h hi
  refine ⟨i, hall, Finset.sum_congr rfl fun S _ => ?_⟩
  by_cases hS : c S = 0
  · rw [hS, ite_self]
  · rw [if_pos (hall S hS)]

/-- For a chain weight, the layer sum at a point of a set of non-zero weight exceeds the layer
sum at a point outside the set. -/
theorem IsChainWeight.layerSum_lt_of_mem {c : Finset ι → ℝ} (hc : IsChainWeight c)
    {S : Finset ι} (hS : c S ≠ 0) {v w : ι} (hv : v ∈ S) (hw : w ∉ S) :
    layerSum c w < layerSum c v := by
  rw [layerSum_eq_sum_filter, layerSum_eq_sum_filter]
  exact sum_chain_lt_of_mem
    (fun T hT T' hT' => hc.chain T T' (Finset.mem_filter.1 hT).2 (Finset.mem_filter.1 hT').2)
    (fun T hT => hc.pos (Finset.mem_filter.1 hT).2)
    (Finset.mem_filter.2 ⟨Finset.mem_univ S, hS⟩) hv hw

/-- All sets of non-zero weight of a non-zero chain weight meet `P` if and only if the layer sum
takes at some point of `P` a value that is at least its values off `P`. -/
theorem IsChainWeight.forall_inter_nonempty_iff {c : Finset ι → ℝ} (hc : IsChainWeight c)
    (hne : ∃ S, c S ≠ 0) (P : Finset ι) :
    (∀ S, c S ≠ 0 → (S ∩ P).Nonempty) ↔
      ∃ v ∈ P, ∀ w, w ∉ P → layerSum c w ≤ layerSum c v := by
  constructor
  · intro h
    -- the smallest set of non-zero weight meets `P`, and its points lie in all the sets
    obtain ⟨S₀, hS₀⟩ := hne
    obtain ⟨S₁, hS₁, hmin⟩ := (Finset.univ.filter fun S => c S ≠ 0).exists_minimal
      ⟨S₀, Finset.mem_filter.2 ⟨Finset.mem_univ S₀, hS₀⟩⟩
    have hS₁' : c S₁ ≠ 0 := (Finset.mem_filter.1 hS₁).2
    obtain ⟨v, hv⟩ := h S₁ hS₁'
    obtain ⟨hvS, hvP⟩ := Finset.mem_inter.1 hv
    have hall : ∀ S, c S ≠ 0 → v ∈ S := fun S hS =>
      (hc.chain S₁ S hS₁' hS).elim (fun h => h hvS)
        fun h => hmin (Finset.mem_filter.2 ⟨Finset.mem_univ S, hS⟩) h hvS
    have hv_sum : layerSum c v = ∑ S, c S := Finset.sum_congr rfl fun S _ => by
      by_cases hS : c S = 0
      · rw [hS, ite_self]
      · rw [if_pos (hall S hS)]
    exact ⟨v, hvP, fun w _ => hv_sum ▸ hc.layerSum_le_sum w⟩
  · rintro ⟨v, hvP, hv⟩ S hS
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    obtain ⟨w, hw⟩ := hc.nonempty S hS
    have hwP : w ∉ P := fun h => by
      have : w ∈ S ∩ P := Finset.mem_inter.2 ⟨hw, h⟩
      rw [hemp] at this
      exact Finset.notMem_empty w this
    have hvS : v ∉ S := fun h => by
      have : v ∈ S ∩ P := Finset.mem_inter.2 ⟨h, hvP⟩
      rw [hemp] at this
      exact Finset.notMem_empty v this
    exact absurd (hv w hwP) (not_le.2 (hc.layerSum_lt_of_mem hS hw hvS))

end LayerCake
