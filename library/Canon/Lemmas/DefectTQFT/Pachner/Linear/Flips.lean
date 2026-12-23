/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Pachner.Linear.GeneralPosition
import Canon.Lemmas.DefectTQFT.Pachner.Linear.Height
import Canon.Lemmas.DefectTQFT.Pachner.Linear.Rename
import Canon.Lemmas.DefectTQFT.Pachner.Linear.Stellar

/-!
# Flips are made of starrings

* `DefectTQFT.Linear.stellar_flip`: a flip of a complex, joined with a cycle around it, is a
  starring of a simplex at an inner point, followed by the inverse of another one.
* `DefectTQFT.Linear.stellar_join_cone`: so a complex with a convex height, joined with a cycle, is
  joined to a cone by starrings and their inverses.
-/

open Finset Module

namespace DefectTQFT.Linear

noncomputable section

section

variable {V : Type*} [DecidableEq V]

/-- The empty simplex is neutral for joins. -/
theorem empty_join (x : Chain V) : join (simplex ∅) x = x := by
  have : join (simplex (∅ : Finset V)) = LinearMap.id :=
    Finsupp.lhom_ext' fun s => LinearMap.ext_ring (by simp [join_simplex])
  rw [this, LinearMap.id_apply]

/-- A set that lies in no simplex has no link. -/
theorem link_eq_zero {B : Finset V} {T : Chain V} (h : ∀ F ∈ T.support, ¬B ⊆ F) :
    link B T = 0 := by
  rw [link, Finsupp.linearCombination_apply]
  exact sum_eq_zero fun F hF => by simp only [if_neg (h F hF), smul_zero]

/-- The link of a simplex in a join with it. -/
theorem link_join {B : Finset V} {Z : Chain V} (h : ∀ t ∈ Z.support, Disjoint B t) :
    link B (join (simplex B) Z) = Z := by
  conv_rhs => rw [← Z.sum_single]
  conv_lhs => rw [← Z.sum_single]
  rw [Finsupp.sum, map_sum, map_sum]
  refine sum_congr rfl fun t ht => ?_
  rw [← mul_one (Z t), ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, join_simplex,
    if_pos (h t ht), link, Finsupp.linearCombination_single, one_smul, if_pos subset_union_left,
    union_sdiff_cancel_left (h t ht)]

/-- Starring a vertex at itself changes nothing. -/
theorem starAt_singleton (x : V) (T : Chain V) : starAt {x} x T = T := by
  simp only [starAt, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply, bd_simplex,
    sum_singleton, erase_singleton, empty_join, ZModModule.add_self, add_zero]

/-- The simplices of a join. -/
theorem exists_of_mem_join {x y : Chain V} {F : Finset V} (hF : F ∈ (join x y).support) :
    ∃ s ∈ x.support, ∃ t ∈ y.support, Disjoint s t ∧ s ∪ t = F := by
  rw [Finsupp.mem_support_iff, join_apply] at hF
  obtain ⟨s, hs, h⟩ := exists_ne_zero_of_sum_ne_zero hF
  obtain ⟨t, ht, h⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨s, hs, t, ht, (ite_ne_right_iff.1 h).1⟩

/-- The simplices in the boundary of a simplex. -/
theorem exists_of_mem_bd_simplex {A F : Finset V} (hF : F ∈ (bd (simplex A)).support) :
    ∃ v ∈ A, A.erase v = F := by
  obtain ⟨G, hG, h⟩ := exists_of_mem_support_bd hF
  rwa [mem_singleton.1 (Finsupp.support_single_subset hG)] at h

/-- No simplex in the boundary of `B`, joined with `A`, contains `B`. -/
theorem join_bd_apply_eq_zero {A B s : Finset V} (hAB : Disjoint A B) (h : B ⊆ s) :
    join (simplex A) (bd (simplex B)) s = 0 := by
  by_contra hs
  obtain ⟨a, ha, b, hb, -, rfl⟩ := exists_of_mem_join (Finsupp.mem_support_iff.2 hs)
  obtain ⟨v, hv, rfl⟩ := exists_of_mem_bd_simplex hb
  rw [mem_singleton.1 (Finsupp.support_single_subset ha)] at h
  exact (mem_union.1 (h hv)).elim (fun h => disjoint_left.1 hAB h hv) (notMem_erase v B)

/-- The link of `B` where the simplices around it are those of `B` joined with `Z` and `L`. -/
theorem link_add_join {D : Set V} {B : Finset V} {R S L Z : Chain V} (hB : (B : Set V) ⊆ D)
    (hR : ∀ F ∈ R.support, ¬B ⊆ F) (hS : ∀ s ∈ S.support, (s : Set V) ⊆ D)
    (hL : ∀ t ∈ L.support, ∀ x ∈ t, x ∉ D) (hZ : ∀ s ∈ Z.support, (s : Set V) ⊆ D ∧ Disjoint B s)
    (h : ∀ s, B ⊆ s → L ≠ 0 → S s = join (simplex B) Z s) :
    link B (R + join S L) = join Z L := by
  classical
  have hBZ : ∀ s ∈ (S + join (simplex B) Z).support, ∀ x ∈ s, x ∈ D := fun s hs x hx => by
    obtain hs | hs := mem_union.1 (Finsupp.support_add hs)
    · exact hS s hs hx
    · obtain ⟨b, hb, t, ht, -, rfl⟩ := exists_of_mem_join hs
      rw [mem_singleton.1 (Finsupp.support_single_subset hb)] at hx
      exact (mem_union.1 hx).elim (fun h => hB h) fun h => (hZ t ht).1 h
  have h₁ : link B (R + join (S + join (simplex B) Z) L) = 0 := link_eq_zero fun F hF hBF => by
    rw [Finsupp.mem_support_iff, Finsupp.add_apply, join_apply_of_forall (· ∈ D) hBZ hL,
      Finsupp.notMem_support_iff.1 fun h => hR F h hBF, zero_add] at hF
    have hL0 : L ≠ 0 := by
      rintro rfl
      exact hF (mul_zero _)
    refine hF ?_
    rw [Finsupp.add_apply, h _ (fun x hx => mem_filter.2 ⟨hBF hx, hB hx⟩) hL0,
      ZModModule.add_self, zero_mul]
  have h₂ : link B (join (join (simplex B) Z) L) = join Z L := by
    rw [join_assoc, link_join]
    intro F hF
    obtain ⟨s, hs, t, ht, -, rfl⟩ := exists_of_mem_join hF
    exact disjoint_union_right.2
      ⟨(hZ s hs).2, disjoint_left.2 fun x hx hxt => hL t ht x hxt (hB hx)⟩
  have h₃ : R + join S L = R + join (S + join (simplex B) Z) L + join (join (simplex B) Z) L := by
    rw [map_add, LinearMap.add_apply, add_assoc, add_assoc, ZModModule.add_self, add_zero]
  rw [h₃, map_add, h₁, h₂, zero_add]

end

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {Q : Finset E} {γ : E → ℝ} {Z : Set E}

/-- An affine relation gives a point inside both sides. -/
theorem exists_radon (hne : Q.Nonempty) (h₀ : ∀ q ∈ Q, γ q ≠ 0) (h₁ : ∑ q ∈ Q, γ q = 0)
    (h₂ : ∑ q ∈ Q, γ q • q = 0) : ∃ (x : E) (a b : E → ℝ), (∀ q ∈ Q, 0 ≤ a q ∧ 0 ≤ b q) ∧
      (∀ q ∈ Q, (0 < a q ↔ 0 < γ q) ∧ (0 < b q ↔ γ q < 0)) ∧ ∑ q ∈ Q, a q = 1 ∧
        ∑ q ∈ Q, b q = 1 ∧ ∑ q ∈ Q, a q • q = x ∧ ∑ q ∈ Q, b q • q = x := by
  have hm : 0 < ∑ q ∈ Q, |γ q| := sum_pos (fun q hq => abs_pos.2 (h₀ q hq)) hne
  set m := ∑ q ∈ Q, |γ q| with hm'
  refine ⟨m⁻¹ • ∑ q ∈ Q, |γ q| • q, fun q => m⁻¹ * (|γ q| + γ q), fun q => m⁻¹ * (|γ q| - γ q),
    fun q _ => ⟨?_, ?_⟩, fun q hq => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact mul_nonneg (inv_pos.2 hm).le (by linarith [neg_abs_le (γ q)])
  · exact mul_nonneg (inv_pos.2 hm).le (by linarith [le_abs_self (γ q)])
  · rw [mul_pos_iff_of_pos_left (inv_pos.2 hm)]
    rcases (h₀ q hq).lt_or_gt with h | h
    · simp [abs_of_neg h, h.not_gt]
    · simp [abs_of_pos h, h]
  · rw [mul_pos_iff_of_pos_left (inv_pos.2 hm)]
    rcases (h₀ q hq).lt_or_gt with h | h
    · simp [abs_of_neg h, h]
    · simp [abs_of_pos h, h.not_gt]
  · rw [← mul_sum, sum_add_distrib, h₁, add_zero, inv_mul_cancel₀ hm.ne']
  · rw [← mul_sum, sum_sub_distrib, h₁, sub_zero, inv_mul_cancel₀ hm.ne']
  · simp_rw [mul_smul, add_smul]
    rw [← smul_sum, sum_add_distrib, h₂, add_zero]
  · simp_rw [mul_smul, sub_smul]
    rw [← smul_sum, sum_sub_distrib, h₂, sub_zero]

/-- A combination of the points of a set lies in their span. -/
theorem sum_smul_mem_affineSpan {F : Finset E} {β : E → ℝ} (hβ : ∑ p ∈ F, β p = 1) :
    ∑ p ∈ F, β p • p ∈ affineSpan ℝ (F : Set E) := by
  have := affineCombination_mem_affineSpan_image hβ (s' := (F : Set E))
    (fun p hp hpF => (hpF hp).elim) id
  rwa [F.affineCombination_eq_linear_combination _ _ hβ, Set.image_id] at this

omit [AddCommGroup E] [Module ℝ E] in
/-- Convex weights on a part of a simplex. -/
theorem weigh_mem_weights_of_subset {T : Chain E} {F F' : Finset E} (hF : F ∈ T.support)
    (hF' : F' ⊆ F) {f : E → ℝ} (hf : ∀ v ∈ F', 0 ≤ f v) (h₁ : ∑ v ∈ F', f v = 1) :
    weigh F' f ∈ weights T := by
  refine ⟨fun v => ?_, (mass_weigh F' f).trans h₁, F, hF, (support_weigh F' f).trans hF'⟩
  by_cases hv : v ∈ F'
  · exact (weigh_apply_of_mem f hv).symm ▸ hf v hv
  · exact (weigh_apply_of_notMem f hv).symm.le

variable [DecidableEq E]

section Side

variable {S L R : Chain E} {D : Set E} {x : E} {a b : E → ℝ}

omit [AddCommGroup E] [Module ℝ E] in
/-- The simplices of a complex that are joined with those of `L`. -/
theorem union_mem_support (hS : ∀ s ∈ S.support, (s : Set E) ⊆ D)
    (hL : ∀ t ∈ L.support, ∀ x ∈ t, x ∉ D) {s t : Finset E} (hs : s ∈ S.support)
    (ht : t ∈ L.support) (hR : s ∪ t ∉ R.support) : s ∪ t ∈ (R + join S L).support := by
  classical
  have h₃ : (s ∪ t).filter (· ∈ D) = s := by
    rw [filter_union, filter_true_of_mem fun v hv => hS s hs hv,
      filter_false_of_mem (hL t ht), union_empty]
  have h₄ : (s ∪ t).filter (· ∉ D) = t := by
    rw [filter_union, filter_false_of_mem fun v hv => not_not.2 (hS s hs hv),
      filter_true_of_mem (hL t ht), empty_union]
  rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.notMem_support_iff.1 hR, zero_add,
    join_apply_of_forall (· ∈ D) hS hL, h₃, h₄]
  exact (by decide : ∀ x y : ZMod 2, x ≠ 0 → y ≠ 0 → x * y ≠ 0) _ _
    (Finsupp.mem_support_iff.1 hs) (Finsupp.mem_support_iff.1 ht)

/-- In an embedded complex the simplices that contain one side of a relation are those of the
flip. -/
theorem exists_erase_eq_of_subset (h₀ : ∀ q ∈ Q, γ q ≠ 0) (h₁ : ∑ q ∈ Q, γ q = 0)
    (h₂ : ∑ q ∈ Q, γ q • q = 0) (hγ : ∃ q ∈ Q, 0 < γ q)
    (hS : ∀ q ∈ Q, 0 < γ q → Q.erase q ∈ S.support)
    (hD : ∀ s ∈ S.support, s.card + 1 = Q.card ∧ (s : Set E) ⊆ D ∧
      (s : Set E) ⊆ affineSpan ℝ (Q : Set E))
    (hL : ∀ t ∈ L.support, ∀ x ∈ t, x ∉ D) (hL0 : L ≠ 0)
    (hR : ∀ F ∈ R.support, ¬Q.filter (γ · < 0) ⊆ F)
    (hi : Set.InjOn point (weights (R + join S L))) {s : Finset E} (hs : s ∈ S.support)
    (hs' : Q.filter (γ · < 0) ⊆ s) : ∃ q ∈ Q, 0 < γ q ∧ Q.erase q = s := by
  classical
  obtain ⟨t, ht⟩ := Finsupp.support_nonempty_iff.2 hL0
  have hmem : ∀ s ∈ S.support, Q.filter (γ · < 0) ⊆ s → s ∪ t ∈ (R + join S L).support :=
    fun s hs h => union_mem_support (fun s hs => (hD s hs).2.1) hL hs ht fun h' =>
      hR _ h' (h.trans subset_union_left)
  obtain ⟨p₀, hp₀, hγp₀⟩ := hγ
  obtain ⟨x, a, b, hab, hpos, ha₁, hb₁, hax, hbx⟩ := exists_radon ⟨p₀, hp₀⟩ h₀ h₁ h₂
  have hw : ∀ q ∈ Q, 0 < 2⁻¹ * (a q + b q) := fun q hq => by
    rcases (h₀ q hq).lt_or_gt with h | h
    · linarith [(hab q hq).1, (hpos q hq).2.2 h]
    · linarith [(hab q hq).2, (hpos q hq).1.2 h]
  -- the barycentre of `s`
  have hs₀ : 0 < (s.card : ℝ)⁻¹ := by
    obtain ⟨q, hq, hbq⟩ : ∃ q ∈ Q, 0 < b q := exists_lt_of_sum_lt (by simp [hb₁])
    exact inv_pos.2 (Nat.cast_pos.2 (card_pos.2
      ⟨q, hs' (mem_filter.2 ⟨hq, (hpos q hq).2.1 hbq⟩)⟩))
  have hs₁ : ∑ _v ∈ s, (s.card : ℝ)⁻¹ = 1 := by
    rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ (inv_pos.1 hs₀).ne']
  obtain ⟨β, hβ₁, hβ, -⟩ := exists_coord (affineSpan_le.2 (hD s hs).2.2
    (sum_smul_mem_affineSpan hs₁))
  obtain ⟨ε, hε₀, hε₁, hε⟩ := exists_forall_pos Q β hw
  set u : E → ℝ := fun q => (1 - ε) * (2⁻¹ * (a q + b q)) + ε * β q with hu
  -- move along the relation to a face of the flip
  obtain ⟨p, hp, hmin⟩ := exists_min_image (Q.filter (0 < γ ·)) (fun q => u q / γ q)
    ⟨p₀, mem_filter.2 ⟨hp₀, hγp₀⟩⟩
  obtain ⟨hpQ, hγp⟩ := mem_filter.1 hp
  have hfp : u p - u p / γ p * γ p = 0 := by rw [div_mul_cancel₀ _ hγp.ne', sub_self]
  have h₅ : weigh (Q.erase p) (fun q => u q - u p / γ p * γ q) ∈ weights (R + join S L) := by
    refine weigh_mem_weights_of_subset (hmem _ (hS p hpQ hγp) fun q hq => ?_) subset_union_left
      (fun q hq => ?_) ?_
    · obtain ⟨hq, hγq⟩ := mem_filter.1 hq
      exact mem_erase.2 ⟨fun h => hγp.not_gt (h ▸ hγq), hq⟩
    · have hq := mem_of_mem_erase hq
      rw [sub_nonneg]
      rcases (h₀ q hq).lt_or_gt with h | h
      · exact (mul_neg_of_pos_of_neg (div_pos (hε p hpQ) hγp) h).le.trans (hε q hq).le
      · rw [← le_div_iff₀ h]
        exact hmin q (mem_filter.2 ⟨hq, h⟩)
    · rw [sum_erase Q hfp, sum_sub_distrib, ← mul_sum, h₁, hu, sum_add_distrib, ← mul_sum,
        ← mul_sum, ← mul_sum, sum_add_distrib, ha₁, hb₁, hβ₁]
      ring
  have hb₀ : ∀ q ∈ Q, q ∉ s ∩ Q → b q = 0 := fun q hq h => by
    refine ((hab q hq).2.eq_of_not_lt fun hbq => h (mem_inter.2 ⟨hs' (mem_filter.2
      ⟨hq, (hpos q hq).2.1 hbq⟩), hq⟩)).symm
  have h₆ : weigh s (fun v => (1 - ε) * (if v ∈ Q then b v else 0) + ε * (s.card : ℝ)⁻¹) ∈
      weights (R + join S L) := by
    refine weigh_mem_weights_of_subset (hmem s hs hs') subset_union_left (fun v hv => ?_) ?_
    · refine add_nonneg (mul_nonneg (by linarith) ?_) (mul_nonneg hε₀.le hs₀.le)
      split_ifs with h
      exacts [(hab v h).2, le_rfl]
    · rw [sum_add_distrib, ← mul_sum, ← mul_sum, hs₁, sum_ite_mem,
        sum_subset inter_subset_right hb₀, hb₁]
      ring
  have h₇ := hi h₅ h₆ (by
    rw [point_weigh, point_weigh, sum_erase Q (by rw [hfp, zero_smul])]
    simp_rw [hu, sub_smul, add_smul, mul_smul, add_smul, ite_smul, zero_smul]
    rw [sum_sub_distrib, ← smul_sum, h₂, smul_zero, sub_zero, sum_add_distrib, ← smul_sum,
      ← smul_sum, ← smul_sum, sum_add_distrib, hax, hbx, hβ, sum_add_distrib, ← smul_sum,
      ← smul_sum, sum_ite_mem, sum_subset inter_subset_right fun q hq h => by
        rw [hb₀ q hq h, zero_smul], hbx, ← two_smul ℝ x, inv_smul_smul₀ two_ne_zero,
      smul_sum, smul_sum])
  have h₈ : s ⊆ Q.erase p := fun v hv => support_weigh _ _ (Finsupp.mem_support_iff.2 (by
    rw [h₇, weigh_apply_of_mem _ hv]
    refine (add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) ?_) (mul_pos hε₀ hs₀)).ne'
    split_ifs with h
    exacts [(hab v h).2, le_rfl]))
  refine ⟨p, hpQ, hγp, (eq_of_subset_of_card_le h₈ ?_).symm⟩
  rw [card_erase_of_mem hpQ, ← (hD s hs).1, Nat.add_sub_cancel]

end Side

omit [DecidableEq E] in
/-- A point of an embedded complex lies inside only one simplex. -/
theorem IsInner.eq {T : Chain E} (hi : Set.InjOn point (weights T)) {A B F G : Finset E} {x : E}
    (hA : IsInner A x) (hB : IsInner B x) (hF : F ∈ T.support) (hAF : A ⊆ F) (hG : G ∈ T.support)
    (hBG : B ⊆ G) : A = B := by
  obtain ⟨a, ha, ha₁, hax⟩ := hA
  obtain ⟨b, hb, hb₁, hbx⟩ := hB
  have h := hi (weigh_mem_weights_of_subset hF hAF (fun v hv => (ha v hv).le) ha₁)
    (weigh_mem_weights_of_subset hG hBG (fun v hv => (hb v hv).le) hb₁)
    (by rw [point_weigh, point_weigh, hax, hbx])
  refine Subset.antisymm (fun v hv => support_weigh B b (h ▸ ?_)) fun v hv =>
    support_weigh A a (h ▸ ?_)
  · exact Finsupp.mem_support_iff.2 (weigh_apply_of_mem a hv ▸ (ha v hv).ne')
  · exact Finsupp.mem_support_iff.2 (weigh_apply_of_mem b hv ▸ (hb v hv).ne')

omit [DecidableEq E] in
/-- A point lies inside itself. -/
theorem isInner_singleton (x : E) : IsInner {x} x :=
  ⟨fun _ => 1, fun _ _ => one_pos, sum_singleton _ _, by rw [sum_singleton, one_smul]⟩

/-- A starring of a simplex that is not in the boundary, at an inner point. -/
theorem stellar_starAt {T : Chain E} (hi : Set.InjOn point (weights T)) {A : Finset E} {x : E}
    (hx : IsInner A x) (hxZ : x ∉ Z) {F : Finset E} (hF : F ∈ T.support) (hA : A ⊆ F)
    (h : ∀ F ∈ (bd T).support, ¬A ⊆ F) : Stellar Z T (starAt A x T) := by
  by_cases hAx : A = {x}
  · rw [hAx, starAt_singleton]
    exact .refl _
  · exact .rel _ _ ⟨A, x, hx, hxZ, ⟨F, hF, hA⟩, fun G hG hxG => hAx
      (hx.eq hi (isInner_singleton x) hF hA hG (singleton_subset_iff.2 hxG)), link_eq_zero h, rfl⟩

/-- **A flip is made of starrings.** Let the complex `S` in the set `D` contain the faces on one
side of the relation `γ` of the points of `Q`, and let `L` be a cycle of simplices off `D`.  The
exchange of these faces for those on the other side, all joined with `L`, is a starring of one side
at an inner point, followed by the inverse of a starring of the other. -/
theorem stellar_flip {S L R : Chain E} {D : Set E} (hne : Q.Nonempty) (h₁ : ∑ q ∈ Q, γ q = 0)
    (h₂ : ∑ q ∈ Q, γ q • q = 0) (hQD : (Q : Set E) ⊆ D)
    (hQ : ∀ q ∈ Q, γ q ≠ 0 ∧ S (Q.erase q) = if 0 < γ q then 1 else 0)
    (hD : ∀ s ∈ S.support, s.card + 1 = Q.card ∧ (s : Set E) ⊆ D ∧
      (s : Set E) ⊆ affineSpan ℝ (Q : Set E))
    (hL : ∀ t ∈ L.support, ∀ x ∈ t, x ∉ D) (hL' : bd L = 0)
    (hR : ∀ F, F ∈ R.support ∨ F ∈ (bd (R + join S L)).support →
      ¬Q.filter (0 < γ ·) ⊆ F ∧ ¬Q.filter (γ · < 0) ⊆ F)
    (hZ : ∀ f : E → ℝ, (∀ q ∈ Q, 0 < f q) → ∑ q ∈ Q, f q = 1 → ∑ q ∈ Q, f q • q ∉ Z)
    (hi : Set.InjOn point (weights (R + join S L))) :
    Stellar Z (R + join S L) (R + join (S + bd (simplex Q)) L) := by
  by_cases hL0 : L = 0
  · rw [hL0, map_zero, map_zero]
    exact .refl _
  obtain ⟨t, ht⟩ := Finsupp.support_nonempty_iff.2 hL0
  obtain ⟨x, a, b, hab, hpos, ha₁, hb₁, hax, hbx⟩ :=
    exists_radon hne (fun q hq => (hQ q hq).1) h₁ h₂
  set A := Q.filter (0 < γ ·) with hA
  set B := Q.filter (γ · < 0) with hB
  have hAQ : A ⊆ Q := filter_subset _ _
  have hBQ : B ⊆ Q := filter_subset _ _
  have hAB : Disjoint A B := disjoint_left.2 fun q hq hq' =>
    (mem_filter.1 hq).2.not_gt (mem_filter.1 hq').2
  have hABQ : A ∪ B = Q := by
    refine Subset.antisymm (union_subset hAQ hBQ) fun q hq => ?_
    rcases ((hQ q hq).1).lt_or_gt with h | h
    exacts [mem_union_right _ (mem_filter.2 ⟨hq, h⟩), mem_union_left _ (mem_filter.2 ⟨hq, h⟩)]
  have ha₀ : ∀ q ∈ Q, q ∉ A → a q = 0 := fun q hq h => ((hab q hq).1.eq_of_not_lt fun h' =>
    h (mem_filter.2 ⟨hq, (hpos q hq).1.1 h'⟩)).symm
  have hb₀ : ∀ q ∈ Q, q ∉ B → b q = 0 := fun q hq h => ((hab q hq).2.eq_of_not_lt fun h' =>
    h (mem_filter.2 ⟨hq, (hpos q hq).2.1 h'⟩)).symm
  have hxA : IsInner A x := ⟨a, fun v hv => (hpos v (hAQ hv)).1.2 (mem_filter.1 hv).2,
    (sum_subset hAQ ha₀).trans ha₁,
    (sum_subset hAQ fun q hq h => by rw [ha₀ q hq h, zero_smul]).trans hax⟩
  have hxB : IsInner B x := ⟨b, fun v hv => (hpos v (hBQ hv)).2.2 (mem_filter.1 hv).2,
    (sum_subset hBQ hb₀).trans hb₁,
    (sum_subset hBQ fun q hq h => by rw [hb₀ q hq h, zero_smul]).trans hbx⟩
  obtain ⟨p, hp⟩ : A.Nonempty := by
    obtain ⟨f, -, hf, -⟩ := hxA
    exact nonempty_of_sum_ne_zero (hf.trans_ne one_ne_zero)
  obtain ⟨hpQ, hγp⟩ := mem_filter.1 hp
  have hS : ∀ q ∈ Q, 0 < γ q → Q.erase q ∈ S.support := fun q hq h => by
    rw [Finsupp.mem_support_iff, (hQ q hq).2, if_pos h]
    exact one_ne_zero
  have hSD : ∀ s ∈ S.support, (s : Set E) ⊆ D := fun s hs => (hD s hs).2.1
  have hBp : B ⊆ Q.erase p := fun q hq =>
    mem_erase.2 ⟨fun h => disjoint_left.1 hAB hp (h ▸ hq), hBQ hq⟩
  have hpt := union_mem_support hSD hL (hS p hpQ hγp) ht fun h =>
    (hR _ (.inl h)).2 (hBp.trans subset_union_left)
  -- the simplices that contain `A` or `B`
  have hSA : ∀ s, A ⊆ s → S s = 0 := fun s hs => by
    by_contra h
    have h := union_mem_support hSD hL (Finsupp.mem_support_iff.2 h) ht fun h =>
      (hR _ (.inl h)).1 (hs.trans subset_union_left)
    have := hxA.eq hi hxB h (hs.trans subset_union_left) hpt (hBp.trans subset_union_left)
    exact disjoint_left.1 hAB hp (this ▸ hp)
  have hbd : bd (simplex Q) =
      join (simplex B) (bd (simplex A)) + join (simplex A) (bd (simplex B)) := by
    rw [← hABQ, ← join_comm (bd (simplex A)), ← bd_join, join_simplex, if_pos hAB]
  have hSB : ∀ s, B ⊆ s → L ≠ 0 → S s = join (simplex B) (bd (simplex A)) s := fun s hs _ => by
    have h := DFunLike.congr_fun hbd s
    rw [Finsupp.add_apply, join_bd_apply_eq_zero hAB hs, add_zero, bd_simplex_apply] at h
    rw [← h]
    split_ifs with h'
    · obtain ⟨q, hq, rfl⟩ := h'
      have hγ : 0 < γ q := ((hQ q hq).1.lt_or_gt).resolve_left fun h =>
        notMem_erase q Q (hs (mem_filter.2 ⟨hq, h⟩))
      rw [(hQ q hq).2, if_pos hγ]
    · by_contra h₀
      obtain ⟨q, hq, -, rfl⟩ := exists_erase_eq_of_subset (fun q hq => (hQ q hq).1) h₁ h₂
        ⟨p, hpQ, hγp⟩ hS hD hL hL0 (fun F hF => (hR F (.inl hF)).2) hi
        (Finsupp.mem_support_iff.2 h₀) hs
      exact h' ⟨q, hq, rfl⟩
  have hQA : ∀ s, A ⊆ s → (S + bd (simplex Q)) s = join (simplex A) (bd (simplex B)) s :=
    fun s hs => by
      rw [Finsupp.add_apply, hSA s hs, zero_add, hbd, Finsupp.add_apply,
        join_bd_apply_eq_zero hAB.symm hs, zero_add]
  have hQB : ∀ s, B ⊆ s → (S + bd (simplex Q)) s = 0 := fun s hs => by
    rw [Finsupp.add_apply, hSB s hs hL0, hbd, Finsupp.add_apply, join_bd_apply_eq_zero hAB hs,
      add_zero, ZModModule.add_self]
  have hSD' : ∀ s ∈ (S + bd (simplex Q)).support, (s : Set E) ⊆ D := fun s hs => by
    obtain hs | hs := mem_union.1 (Finsupp.support_add hs)
    · exact hSD s hs
    · obtain ⟨v, -, rfl⟩ := exists_of_mem_bd_simplex hs
      exact fun x hx => hQD (mem_of_mem_erase hx)
  have hxZ : x ∉ Z := by
    refine fun hx => hZ (fun q => 2⁻¹ * (a q + b q)) (fun q hq => ?_) ?_ ?_
    · rcases ((hQ q hq).1).lt_or_gt with h | h
      · linarith [(hab q hq).1, (hpos q hq).2.2 h]
      · linarith [(hab q hq).2, (hpos q hq).1.2 h]
    · rw [← mul_sum, sum_add_distrib, ha₁, hb₁]
      norm_num
    · simp_rw [mul_smul, add_smul]
      rwa [← smul_sum, sum_add_distrib, hax, hbx, ← two_smul ℝ x, inv_smul_smul₀ two_ne_zero]
  have hQ' : ∀ {A B : Finset E}, A ⊆ Q → Disjoint A B → ∀ s ∈ (bd (simplex A)).support,
      (s : Set E) ⊆ D ∧ Disjoint B s := fun hA hAB s hs => by
    obtain ⟨v, -, rfl⟩ := exists_of_mem_bd_simplex hs
    exact ⟨fun x hx => hQD (hA (mem_of_mem_erase hx)), hAB.symm.mono_right (erase_subset _ _)⟩
  -- both complexes become the same when a side is starred
  have hstar : starAt B x (R + join S L) = starAt A x (R + join (S + bd (simplex Q)) L) := by
    simp only [starAt, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply]
    rw [link_add_join (fun v hv => hQD (hBQ hv)) (fun F hF => (hR F (.inl hF)).2) hSD hL
      (hQ' hAQ hAB) hSB, link_add_join (fun v hv => hQD (hAQ hv)) (fun F hF => (hR F (.inl hF)).1)
      hSD' hL (hQ' hBQ hAB.symm) fun s hs _ => hQA s hs, hbd]
    simp only [map_add, LinearMap.add_apply, join_assoc]
    rw [← join_assoc (bd (simplex B)), join_comm (bd (simplex B)), join_assoc]
    have := ZModModule.add_self (join (simplex A) (join (bd (simplex B)) L))
    linear_combination (norm := module) -this
  refine (stellar_starAt hi hxB hxZ hpt (hBp.trans subset_union_left) fun F hF =>
    (hR F (.inr hF)).2).trans _ _ _ (hstar ▸ .symm _ _ ?_)
  obtain hAx | hAx := eq_or_ne A {x}
  · rw [hAx, starAt_singleton]
    exact .refl _
  obtain ⟨r, hr⟩ : B.Nonempty := by
    obtain ⟨f, -, hf, -⟩ := hxB
    exact nonempty_of_sum_ne_zero (hf.trans_ne one_ne_zero)
  have hAr : A ⊆ Q.erase r := fun q hq =>
    mem_erase.2 ⟨fun h => disjoint_right.1 hAB hr (h ▸ hq), hAQ hq⟩
  refine .rel _ _ ⟨A, x, hxA, hxZ, ⟨Q.erase r ∪ t, union_mem_support hSD' hL ?_ ht fun h =>
    (hR _ (.inl h)).1 (hAr.trans subset_union_left), hAr.trans subset_union_left⟩,
    fun F hF hxF => ?_, link_eq_zero fun F hF => (hR F (.inr ?_)).1, rfl⟩
  · rw [Finsupp.mem_support_iff, Finsupp.add_apply, hSA _ hAr, zero_add, bd_simplex_apply,
      if_pos ⟨r, hBQ hr, rfl⟩]
    exact one_ne_zero
  · -- the point `x` is no vertex
    have hxT : ∀ G ∈ (R + join S L).support, x ∈ G → B = {x} := fun G hG hxG =>
      hxB.eq hi (isInner_singleton x) hpt (hBp.trans subset_union_left) hG
        (singleton_subset_iff.2 hxG)
    have hxB' : B ≠ {x} := fun h => by
      classical
      have hBF : B ⊆ F := h ▸ singleton_subset_iff.2 hxF
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, join_apply_of_forall (· ∈ D) hSD' hL,
        Finsupp.notMem_support_iff.1 fun h => (hR F (.inl h)).2 hBF, zero_add,
        hQB _ fun v hv => mem_filter.2 ⟨hBF hv, hQD (hBQ hv)⟩, zero_mul] at hF
      exact hF rfl
    have hface : ∀ q ∈ A, ∀ t ∈ L.support, x ∉ Q.erase q ∪ t := fun q hq t ht hx => by
      have hBq : B ⊆ Q.erase q := fun v hv =>
        mem_erase.2 ⟨fun h => disjoint_left.1 hAB hq (h ▸ hv), hBQ hv⟩
      exact hxB' (hxT _ (union_mem_support hSD hL (hS q (hAQ hq) (mem_filter.1 hq).2) ht fun h =>
        (hR _ (.inl h)).2 (hBq.trans subset_union_left)) hx)
    have hF' : F ∈ (join (bd (simplex Q)) L).support := by
      have h₀ := Finsupp.notMem_support_iff.1 fun h => hxB' (hxT F h hxF)
      rw [map_add, LinearMap.add_apply, ← add_assoc] at hF
      rwa [Finsupp.mem_support_iff, Finsupp.add_apply, h₀, zero_add, ← Finsupp.mem_support_iff]
        at hF
    obtain ⟨s, hs, t', ht', -, rfl⟩ := exists_of_mem_join hF'
    obtain ⟨q, hq, rfl⟩ := exists_of_mem_bd_simplex hs
    obtain hx | hx := mem_union.1 hxF
    · obtain ⟨p', hp', hne⟩ : ∃ p' ∈ A, p' ≠ x := by
        by_contra! h
        exact hAx (eq_singleton_iff_unique_mem.2 ⟨h p hp ▸ hp, h⟩)
      exact hface p' hp' t' ht' (mem_union_left _ (mem_erase.2 ⟨hne.symm, mem_of_mem_erase hx⟩))
    · exact hface p hp t' ht' (mem_union_right _ hx)
  · rwa [map_add, map_add, LinearMap.add_apply, map_add, bd_join (bd _), bd_bd, hL', map_zero,
      map_zero, LinearMap.zero_apply, add_zero, add_zero, ← map_add] at hF

omit [DecidableEq E] in
/-- Affine relations hold for the values of affine functions. -/
theorem sum_mul_eq_zero (h₁ : ∑ q ∈ Q, γ q = 0) (h₂ : ∑ q ∈ Q, γ q • q = 0) (f : E →ᵃ[ℝ] ℝ) :
    ∑ q ∈ Q, γ q * f q = 0 := by
  have hf : ∀ x, f x = f.linear x + f 0 := fun x => by simpa using f.map_vadd 0 x
  rw [sum_congr rfl fun q _ => by rw [hf, mul_add], sum_add_distrib, ← sum_mul, h₁, zero_mul,
    add_zero, ← map_zero f.linear, ← h₂, map_sum]
  exact sum_congr rfl fun q _ => (f.linear.map_smul _ _).symm

/-- **Starrings to a cone.** Let `T` have a height as in `flips_cone`, and let its simplices span
the set `D`, which contains them.  Let the functions `φ` vanish on the simplices in the boundary of
`T`, and be positive at `w` and not negative on `D`.  Then `T`, joined with the chain `L` off `D`,
is joined to the cone over its boundary by starrings and their inverses. -/
theorem stellar_join_cone {ι : Type*} {φ : ι → E →ᵃ[ℝ] ℝ} {T L R : Chain E} {D : Set E} {w : E}
    {d : ℕ} {a : Finset E → E →ᵃ[ℝ] ℝ} (hφ : ∀ x ∈ D, ∀ i, 0 ≤ φ i x) (hw : w ∈ D)
    (hwφ : ∀ i, 0 < φ i w)
    (hT : ∀ F ∈ T.support, F.card = d ∧ AffineIndependent ℝ ((↑) : F → E) ∧ (F : Set E) ⊆ D ∧
      D ⊆ affineSpan ℝ (F : Set E))
    (ha : ∀ F ∈ T.support, ∀ F' ∈ T.support, ∀ q ∈ F, ∀ q' ∈ F', F.erase q = F'.erase q' → q ≠ q' →
      (∀ x ∈ F.erase q, a F x = a F' x) ∧ a F q' < a F' q')
    (hwF : ∀ F ∈ T.support, ∀ q ∈ F, w ∉ affineSpan ℝ (F.erase q : Set E))
    (hbd : ∀ F ∈ (bd T).support, ∃ i, ∀ x ∈ F, φ i x = 0)
    (hL : ∀ t ∈ L.support, ∀ x ∈ t, x ∉ D)
    (hR : ∀ F, F ∈ R.support ∨ F ∈ (bd (R + join T L)).support →
      ∃ i, ∀ x ∈ F, x ∈ D → φ i x = 0) (hZ : ∀ x, (∀ i, 0 < φ i x) → x ∉ Z)
    (hi : Set.InjOn point (weights (R + join T L))) :
    Stellar Z (R + join T L) (R + join (join (simplex {w}) (bd T)) L) := by
  obtain rfl | hT0 := eq_or_ne T 0
  · rw [map_zero, map_zero, map_zero]
    exact .refl _
  have hpos : ∀ F ∈ T.support, ∀ i, ¬∀ x ∈ F, φ i x = 0 := fun F hF i h => by
    obtain ⟨β, -, -, hβ⟩ := exists_coord ((hT F hF).2.2.2 hw)
    obtain ⟨q, hq⟩ := (affineSpan_nonempty ℝ).1 ⟨w, (hT F hF).2.2.2 hw⟩
    exact (hwφ i).ne' (by
      rw [hβ q hq (φ i) fun x hx => h x (mem_of_mem_erase hx), h q hq, mul_zero])
  have hL' : bd L = 0 := by
    by_contra h
    obtain ⟨t, ht⟩ := Finsupp.support_nonempty_iff.2 h
    obtain ⟨F, hF⟩ := Finsupp.support_nonempty_iff.2 hT0
    have hFD : ∀ G, F ⊆ G → ¬∃ i, ∀ x ∈ G, x ∈ D → φ i x = 0 := fun G hG ⟨i, hi⟩ =>
      hpos F hF i fun x hx => hi x (hG hx) ((hT F hF).2.2.1 hx)
    refine hFD (F ∪ t) subset_union_left (hR _ (.inr ?_))
    have := union_mem_support (R := bd R + join (bd T) L) (fun s hs => (hT s hs).2.2.1)
      (fun t ht x hx => ?_) hF ht fun h => ?_
    · rwa [map_add, bd_join, ← add_assoc]
    · obtain ⟨u, hu, v, -, rfl⟩ := exists_of_mem_support_bd ht
      exact hL u hu x (mem_of_mem_erase hx)
    · obtain h | h := mem_union.1 (Finsupp.support_add h)
      · obtain ⟨G, hG, v, -, hv⟩ := exists_of_mem_support_bd h
        exact hFD G (subset_union_left.trans (hv ▸ erase_subset v G)) (hR G (.inl hG))
      · obtain ⟨s, hs, u, hu, -, h⟩ := exists_of_mem_join h
        obtain ⟨i, hi⟩ := hbd s hs
        exact hFD (s ∪ u) (h ▸ subset_union_left) ⟨i, fun x hx hxD =>
          (mem_union.1 hx).elim (hi x) fun hx => (hL u hu x hx hxD).elim⟩
  have hout : ∀ F ∈ T.support, ∀ q ∈ F, (∀ F' ∈ T.support, F.erase q ⊆ F' → F' = F) →
      ∃ φ : E →ᵃ[ℝ] ℝ, (∀ x ∈ F.erase q, φ x = 0) ∧ 0 < φ q ∧ 0 < φ w := fun F hF q hq h => by
    obtain ⟨i, hi⟩ := hbd (F.erase q) (by
      rw [Finsupp.mem_support_iff, ← sum_support T, map_sum, Finsupp.finsetSum_apply,
        sum_eq_single_of_mem F hF fun G hG hGF => ?_, bd_simplex_apply, if_pos ⟨q, hq, rfl⟩]
      · exact one_ne_zero
      · rw [bd_simplex_apply, if_neg]
        rintro ⟨p, -, hp⟩
        exact hGF (h G hG (hp ▸ erase_subset p G)))
    refine ⟨φ i, hi, (hφ q ((hT F hF).2.2.1 hq) i).lt_of_ne fun h => hpos F hF i fun x hx => ?_,
      hwφ i⟩
    obtain rfl | hxq := eq_or_ne x q
    exacts [h.symm, hi x (mem_erase.2 ⟨hxq, hx⟩)]
  suffices H : ∀ S, Relation.ReflTransGen (IsFlip w T.support) T S →
      (∀ s ∈ S.support, s.card = d ∧ (s : Set E) ⊆ D) ∧ Stellar Z (R + join T L) (R + join S L) from
    (H _ (flips_cone a (fun F hF => ⟨(hT F hF).1, (hT F hF).2.1, (hT F hF).2.2.2 hw⟩) ha hwF
      hout)).2
  intro S hS
  induction hS with
  | refl => exact ⟨fun s hs => ⟨(hT s hs).1, (hT s hs).2.2.1⟩, .refl _⟩
  | @tail S _ _ h ih =>
    obtain ⟨F, hF, hwF, rfl, γ, h₁, h₂, hγ⟩ := h
    obtain ⟨hS, hRS⟩ := ih
    have hQ : (↑(insert w F) : Set E) ⊆ D := by
      rw [coe_insert]
      exact Set.insert_subset hw (hT F hF).2.2.1
    refine ⟨fun s hs => ?_, hRS.trans _ _ _ (stellar_flip (insert_nonempty w F) h₁ h₂ hQ
      (fun q hq => ⟨(hγ q hq).1, (hγ q hq).2.2⟩) (fun s hs => ⟨?_, (hS s hs).2, ?_⟩) hL hL'
      (fun G hG => ?_) (fun f hf hf₁ => hZ _ fun i => ?_) (hRS.injOn_iff.2 hi))⟩
    · obtain hs | hs := mem_union.1 (Finsupp.support_add hs)
      · exact hS s hs
      · obtain ⟨v, hv, rfl⟩ := exists_of_mem_bd_simplex hs
        rw [card_erase_of_mem hv, card_insert_of_notMem hwF, (hT F hF).1]
        exact ⟨rfl, fun x hx => hQ (mem_of_mem_erase hx)⟩
    · rw [card_insert_of_notMem hwF, (hT F hF).1, (hS s hs).1]
    · exact ((hS s hs).2.trans (hT F hF).2.2.2).trans
        (affineSpan_mono ℝ (coe_subset.2 (subset_insert w F)))
    · obtain ⟨i, hi⟩ := hR G (hRS.bd_eq ▸ hG)
      have hsum := sum_mul_eq_zero h₁ h₂ (φ i)
      have hw₀ : γ w * φ i w ≠ 0 := mul_ne_zero (hγ w (mem_insert_self w F)).1 (hwφ i).ne'
      refine ⟨fun h => hw₀ ?_, fun h => hw₀ ?_⟩
      · refine (sum_eq_zero_iff_of_nonpos fun q hq => ?_).1 hsum w (mem_insert_self w F)
        rcases lt_or_ge 0 (γ q) with h' | h'
        · rw [hi q (h (mem_filter.2 ⟨hq, h'⟩)) (hQ hq), mul_zero]
        · exact mul_nonpos_of_nonpos_of_nonneg h' (hφ q (hQ hq) i)
      · refine (sum_eq_zero_iff_of_nonneg fun q hq => ?_).1 hsum w (mem_insert_self w F)
        rcases lt_or_ge (γ q) 0 with h' | h'
        · rw [hi q (h (mem_filter.2 ⟨hq, h'⟩)) (hQ hq), mul_zero]
        · exact mul_nonneg h' (hφ q (hQ hq) i)
    · rw [map_sum_smul_of_sum_eq_one (φ i) hf₁]
      exact sum_pos' (fun q hq => mul_nonneg (hf q hq).le (hφ q (hQ hq) i))
        ⟨w, mem_insert_self w F, mul_pos (hf w (mem_insert_self w F)) (hwφ i)⟩

end

end DefectTQFT.Linear
