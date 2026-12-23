import Canon.CobordismProgram.Wall.Proofs.Planar.SlabTame
import Mathlib.Data.Set.Card
import Mathlib.Topology.Order.IntermediateValue

/-!
# The times at which a line meets the levels

When at each time at most one level is met, the times of an interval at which some level is met
are finitely many, each moves the slab by one, and the walk read over the interval has one
crossing for each of them.

## Main definitions

* `CobordismProgram.Walls.Planar.meetingTimes w s a b`: the times in `[a, b]` off which no level
  is met.

## Main results

* `CobordismProgram.Walls.Planar.IsSlabCurve.finite_meetingTimes`.
* `CobordismProgram.Walls.Planar.IsSlabCurve.length_readBetween`: one crossing for each.
* `CobordismProgram.Walls.Planar.IsSlabCurve.pos_iff_of_single`: the signs at a meeting time.
-/

open Set Filter Topology CobordismLow.DimensionOne.Lists

noncomputable section

namespace CobordismProgram.Walls.Planar

variable {P : Type*} [TopologicalSpace P] {k : ℕ} {Ω : Set (ℝ × P)}
  {w w' : ℝ × P → Fin (k + 1) → ℝ} {s : P} {a b t : ℝ}

/-- The times of an interval at which some level is met. -/
def meetingTimes (w : ℝ × P → Fin (k + 1) → ℝ) (s : P) (a b : ℝ) : Set ℝ :=
  {x ∈ Icc a b | ¬ IsOffLevels w (x, s)}

omit [TopologicalSpace P] in
/-- The meeting times of two adjacent intervals. -/
theorem meetingTimes_union (hat : a ≤ t) (htb : t ≤ b) :
    meetingTimes w s a t ∪ meetingTimes w s t b = meetingTimes w s a b := by
  refine Set.ext fun x ↦ or_and_right.symm.trans (and_congr_left fun _ ↦ ?_)
  exact Set.ext_iff.1 (Icc_union_Icc_eq_Icc hat htb) x

omit [TopologicalSpace P] in
/-- At a time off the levels no meeting time is counted twice. -/
theorem disjoint_meetingTimes (hoff : IsOffLevels w (t, s)) :
    Disjoint (meetingTimes w s a t) (meetingTimes w s t b) :=
  disjoint_left.2 fun x hx hx' ↦ hx.2 (by rwa [le_antisymm hx.1.2 hx'.1.1])

omit [TopologicalSpace P] in
/-- More positive levels give a higher slab. -/
theorem slabAt_mono {x y : ℝ} (hxy : ∀ j, 0 < w (x, s) j → 0 < w (y, s) j) :
    slabAt w s x ≤ slabAt w s y := by
  unfold slabAt positiveCount
  exact Finset.card_le_card fun j hj ↦
    Finset.mem_filter.2 ⟨Finset.mem_univ j, hxy j (Finset.mem_filter.1 hj).2⟩

omit [TopologicalSpace P] in
/-- The same positive levels give the same slab. -/
theorem slabAt_congr {x y : ℝ} (hxy : ∀ j, 0 < w (x, s) j ↔ 0 < w (y, s) j) :
    slabAt w s x = slabAt w s y :=
  (slabAt_mono fun j ↦ (hxy j).1).antisymm (slabAt_mono fun j ↦ (hxy j).2)

omit [TopologicalSpace P] in
/-- One more positive level gives the next slab. -/
theorem slabAt_succ {x y : ℝ} {j : Fin (k + 1)} (hx : ¬ 0 < w (x, s) j) (hy : 0 < w (y, s) j)
    (hxy : ∀ i, i ≠ j → (0 < w (x, s) i ↔ 0 < w (y, s) i)) :
    slabAt w s x + 1 = slabAt w s y := by
  unfold slabAt positiveCount
  rw [← Finset.card_cons (a := j) (s := Finset.univ.filter fun i ↦ 0 < w (x, s) i)
    (by simpa using hx)]
  refine congrArg Finset.card (Finset.ext fun i ↦ ?_)
  by_cases hi : i = j <;> simp [hi, hy, hxy]

namespace IsSlabCurve

variable (h : IsSlabCurve Ω w w') (hΩ : ∀ x ∈ Icc a b, (x, s) ∈ Ω)

include h hΩ

/-- **There are finitely many meeting times.** -/
theorem finite_meetingTimes : (meetingTimes w s a b).Finite := by
  by_contra hfin
  obtain ⟨x, hx, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hfin isCompact_Icc
    fun y hy ↦ hy.1
  have hev : ∀ᶠ y in 𝓝[≠] x, y ∉ meetingTimes w s a b :=
    (h.eventually_isOffLevels (hΩ x hx)).mono fun y hy hy' ↦ hy'.2 hy
  rw [accPt_iff_frequently_nhdsNE] at hacc
  exact hacc hev

omit h in
/-- Without meeting times on an interval no level changes its sign. -/
theorem pos_iff_of_ne_zero (hw : ContinuousOn w Ω) (hab : a ≤ b) {j : Fin (k + 1)}
    (h0 : ∀ x ∈ Icc a b, w (x, s) j ≠ 0) : 0 < w (a, s) j ↔ 0 < w (b, s) j := by
  have hc : ContinuousOn (fun x ↦ w (x, s) j) (Icc a b) :=
    ((continuous_apply j).comp_continuousOn hw).comp (by fun_prop) hΩ
  constructor <;> intro hp <;> by_contra hn
  · obtain ⟨x, hx, e⟩ := intermediate_value_Icc' hab hc ⟨not_lt.1 hn, hp.le⟩
    exact h0 x hx e
  · obtain ⟨x, hx, e⟩ := intermediate_value_Icc hab hc ⟨not_lt.1 hn, hp.le⟩
    exact h0 x hx e

/-- A level met once with a derivative changes its sign. -/
theorem sign_change {ε : ℝ} {j : Fin (k + 1)} (ht : t ∈ Icc a b) (hj : w (t, s) j = 0)
    (hε : 0 < ε * w' (t, s) j) (hu : ∀ x ∈ Icc a b, w (x, s) j = 0 → x = t) :
    ¬ 0 < ε * w (a, s) j ∧ ¬ ε * w (b, s) j < 0 := by
  have hd : ∀ x ∈ Icc a b, HasDerivAt (fun y ↦ ε * w (y, s) j) (ε * w' (x, s) j) x :=
    fun x hx ↦ (h.hasDerivAt (x, s) (hΩ x hx) j).const_mul ε
  have hε0 : ε ≠ 0 := left_ne_zero_of_mul hε.ne'
  have hpos : ∀ x ∈ Icc a b, ε * w (x, s) j = 0 → 0 < ε * w' (x, s) j := fun x hx e ↦ by
    obtain rfl := hu x hx ((mul_eq_zero.1 e).resolve_left hε0)
    exact hε
  constructor <;> intro hp
  · have := pos_of_forall_zero_deriv_pos ht.1 (fun x hx ↦ hd x ⟨hx.1, hx.2.trans ht.2⟩)
      (fun x hx ↦ hpos x ⟨hx.1, hx.2.trans ht.2⟩) hp
    simp [hj] at this
  · have hmem : ∀ x ∈ Icc (-b) (-t), -x ∈ Icc a b := fun x hx ↦
      ⟨by linarith [hx.2, ht.1], by linarith [hx.1]⟩
    have := pos_of_forall_zero_deriv_pos (f := fun x ↦ -(ε * w (-x, s) j))
      (f' := fun x ↦ ε * w' (-x, s) j) (neg_le_neg ht.2)
      (fun x hx ↦ by simpa [Function.comp_def] using
        ((hd _ (hmem x hx)).comp x (hasDerivAt_neg x)).fun_neg)
      (fun x hx e ↦ hpos _ (hmem x hx) (neg_eq_zero.1 e)) (by simpa using hp)
    simp [hj] at this

/-- Without meeting times the slab stays and the walk has no crossings. -/
theorem readBetween_eq_nil (hab : a ≤ b) (he : meetingTimes w s a b = ∅) :
    readBetween k (slabAt w s) a b = [] := by
  have h0 : ∀ x ∈ Icc a b, IsOffLevels w (x, s) := fun x hx ↦ not_not.1 fun hn ↦
    (eq_empty_iff_forall_notMem.1 he) x ⟨hx, hn⟩
  have hc : ∀ x ∈ Icc a b, slabAt w s x = slabAt w s a := fun x hx ↦ slabAt_congr fun j ↦
    (pos_iff_of_ne_zero (fun y hy ↦ hΩ y ⟨hy.1, hy.2.trans hx.2⟩) h.continuousOn hx.1
      fun y hy ↦ h0 y ⟨hy.1, hy.2.trans hx.2⟩ j).symm
  rw [readBetween_eq (slabAt_le w s) (P := [b, a]) (a := a) (b := b)
    ⟨hab, Or.inl fun u hu v hv _ ↦ ((hc u hu).trans (hc v hv).symm).le, trivial⟩ rfl rfl]
  simp [expand, hc b (right_mem_Icc.2 hab)]

/-- A meeting time inside is the only one between some nearby times off the levels. -/
theorem exists_single {δ : ℝ} (hδ : 0 < δ) (ht : t ∈ meetingTimes w s a b) (hat : a < t)
    (htb : t < b) : ∃ u ∈ Ioo (t - δ) t, ∃ v ∈ Ioo t (t + δ), a < u ∧ v < b ∧
      IsOffLevels w (u, s) ∧ IsOffLevels w (v, s) ∧ meetingTimes w s u v = {t} := by
  have hev : ∀ᶠ x in 𝓝 t, x ∈ Ioo a b ∧ x ∈ Ioo (t - δ) (t + δ) ∧
      x ∉ meetingTimes w s a b \ {t} :=
    (isOpen_Ioo.eventually_mem ⟨hat, htb⟩).and
      ((isOpen_Ioo.eventually_mem ⟨by linarith, by linarith⟩).and
        ((h.finite_meetingTimes hΩ).sdiff.isClosed.isOpen_compl.eventually_mem fun e ↦ e.2 rfl))
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have key : ∀ x, |x - t| < η → x ∈ Ioo a b ∧ x ∈ Ioo (t - δ) (t + δ) ∧
      (¬ IsOffLevels w (x, s) → x = t) := fun x hx ↦ by
    obtain ⟨h₁, h₂, h₃⟩ := hball (by rwa [Real.dist_eq])
    exact ⟨h₁, h₂, fun hn ↦ by_contra fun hne ↦ h₃ ⟨⟨Ioo_subset_Icc_self h₁, hn⟩, hne⟩⟩
  obtain ⟨hu₁, hu₂, hu₃⟩ := key (t - η / 2) (by rw [abs_lt]; constructor <;> linarith)
  obtain ⟨hv₁, hv₂, hv₃⟩ := key (t + η / 2) (by rw [abs_lt]; constructor <;> linarith)
  refine ⟨t - η / 2, ⟨hu₂.1, by linarith⟩, t + η / 2, ⟨by linarith, hv₂.2⟩, hu₁.1, hv₁.2,
    not_not.1 fun hn ↦ by linarith [hu₃ hn], not_not.1 fun hn ↦ by linarith [hv₃ hn], ?_⟩
  refine eq_singleton_iff_unique_mem.2 ⟨⟨⟨by linarith, by linarith⟩, ht.2⟩, fun x hx ↦ ?_⟩
  exact (key x (abs_lt.2 ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩)).2.2 hx.2

variable (hone : ∀ x ∈ Icc a b, ∀ i j, w (x, s) i = 0 → w (x, s) j = 0 → i = j)
  (ha : IsOffLevels w (a, s)) (hb : IsOffLevels w (b, s))

include hone ha hb

/-- **The signs at a meeting time and at both sides.** -/
theorem pos_iff_of_single (hs : meetingTimes w s a b = {t}) :
    a < t ∧ t < b ∧ (∀ j, 0 < w (t, s) j ↔ 0 < w (a, s) j ∧ 0 < w (b, s) j) ∧
      ∃ j : Fin (k + 1), ((0 < w (a, s) j ∧ ¬ 0 < w (b, s) j) ∨
          (¬ 0 < w (a, s) j ∧ 0 < w (b, s) j)) ∧
        ∀ i, i ≠ j → (0 < w (a, s) i ↔ 0 < w (b, s) i) := by
  obtain ⟨ht, hn⟩ := (hs ▸ mem_singleton t : t ∈ meetingTimes w s a b)
  have hu : ∀ x ∈ Icc a b, ∀ i, w (x, s) i = 0 → x = t := fun x hx i e ↦
    mem_singleton_iff.1 (hs ▸ (⟨hx, fun h ↦ h i e⟩ : x ∈ meetingTimes w s a b))
  obtain ⟨j, hj⟩ := not_forall.1 hn
  rw [not_not] at hj
  obtain ⟨ε, hε⟩ := h.transverse (t, s) (hΩ t ht)
  obtain ⟨h₁, h₂⟩ := h.sign_change hΩ ht hj (hε j hj) fun x hx ↦ hu x hx j
  have hε0 : ε ≠ 0 := left_ne_zero_of_mul (hε j hj).ne'
  have hne : ∀ i, i ≠ j → ∀ x ∈ Icc a b, w (x, s) i ≠ 0 := fun i hi x hx e ↦ by
    obtain rfl := hu x hx i e
    exact hi (hone x hx i j e hj)
  have hΩ' : ∀ {u v}, a ≤ u → v ≤ b → ∀ x ∈ Icc u v, (x, s) ∈ Ω := fun hu hv x hx ↦
    hΩ x ⟨hu.trans hx.1, hx.2.trans hv⟩
  have hothers : ∀ i, i ≠ j → (0 < w (a, s) i ↔ 0 < w (t, s) i) ∧
      (0 < w (t, s) i ↔ 0 < w (b, s) i) := fun i hi ↦
    ⟨pos_iff_of_ne_zero (hΩ' le_rfl ht.2) h.continuousOn ht.1
        fun x hx ↦ hne i hi x ⟨hx.1, hx.2.trans ht.2⟩,
      pos_iff_of_ne_zero (hΩ' ht.1 le_rfl) h.continuousOn ht.2
        fun x hx ↦ hne i hi x ⟨ht.1.trans hx.1, hx.2⟩⟩
  have hcase : (0 < w (a, s) j ∧ ¬ 0 < w (b, s) j) ∨ (¬ 0 < w (a, s) j ∧ 0 < w (b, s) j) := by
    rcases hε0.lt_or_gt with e | e
    · exact Or.inl ⟨(ha j).lt_or_gt.resolve_left fun h' ↦ h₁ (mul_pos_of_neg_of_neg e h'),
        fun h' ↦ h₂ (mul_neg_of_neg_of_pos e h')⟩
    · exact Or.inr ⟨fun h' ↦ h₁ (mul_pos e h'),
        (hb j).lt_or_gt.resolve_left fun h' ↦ h₂ (mul_neg_of_pos_of_neg e h')⟩
  refine ⟨ht.1.lt_of_ne fun e ↦ ha j (e ▸ hj), ht.2.lt_of_ne fun e ↦ hb j (e ▸ hj), fun i ↦ ?_, j,
    hcase, fun i hi ↦ (hothers i hi).1.trans (hothers i hi).2⟩
  by_cases hi : i = j
  · subst hi
    exact iff_of_false hj.le.not_gt fun h' ↦ hcase.elim (fun c ↦ c.2 h'.2) fun c ↦ c.1 h'.1
  · exact ⟨fun hp ↦ ⟨(hothers i hi).1.2 hp, (hothers i hi).2.1 hp⟩,
      fun hp ↦ (hothers i hi).2.2 hp.2⟩

/-- One meeting time gives one crossing. -/
theorem length_readBetween_single (hs : meetingTimes w s a b = {t}) :
    (readBetween k (slabAt w s) a b).length = 1 := by
  obtain ⟨hat, htb, -, j, hcase, hrest⟩ := h.pos_iff_of_single hΩ hone ha hb hs
  have hu : ∀ x ∈ Icc a b, x ≠ t → IsOffLevels w (x, s) := fun x hx hne ↦ not_not.1 fun hn ↦
    hne (mem_singleton_iff.1 (hs ▸ (⟨hx, hn⟩ : x ∈ meetingTimes w s a b)))
  have hside : ∀ x ∈ Icc a b, slabAt w s x ∈ Icc (min (slabAt w s a) (slabAt w s b))
      (max (slabAt w s a) (slabAt w s b)) ∧ (x < t → slabAt w s x = slabAt w s a) ∧
      (t < x → slabAt w s x = slabAt w s b) := by
    intro x hx
    have hl : x < t → slabAt w s x = slabAt w s a := fun hlt ↦
      slabAt_congr fun i ↦ (pos_iff_of_ne_zero
        (fun y hy ↦ hΩ y ⟨hy.1, hy.2.trans hx.2⟩) h.continuousOn hx.1 fun y hy ↦
          hu y ⟨hy.1, hy.2.trans hx.2⟩ (hy.2.trans_lt hlt).ne i).symm
    have hr : t < x → slabAt w s x = slabAt w s b := fun hlt ↦
      slabAt_congr fun i ↦ pos_iff_of_ne_zero
        (fun y hy ↦ hΩ y ⟨hx.1.trans hy.1, hy.2⟩) h.continuousOn hx.2 fun y hy ↦
          hu y ⟨hx.1.trans hy.1, hy.2⟩ (hlt.trans_le hy.1).ne' i
    refine ⟨?_, hl, hr⟩
    rcases lt_trichotomy x t with e | e | e
    · rw [hl e]
      exact ⟨min_le_left _ _, le_max_left _ _⟩
    · subst e
      obtain ⟨-, -, hmid, -⟩ := h.pos_iff_of_single hΩ hone ha hb hs
      refine ⟨?_, (slabAt_mono fun i hi ↦ ((hmid i).1 hi).1).trans (le_max_left _ _)⟩
      rcases hcase with ⟨-, c⟩ | ⟨c, -⟩
      · refine (min_le_right _ _).trans (slabAt_mono fun i hi ↦ ?_)
        exact (hmid i).2 ⟨(hrest i fun e ↦ c (e ▸ hi)).2 hi, hi⟩
      · refine (min_le_left _ _).trans (slabAt_mono fun i hi ↦ ?_)
        exact (hmid i).2 ⟨hi, (hrest i fun e ↦ c (e ▸ hi)).1 hi⟩
    · rw [hr e]
      exact ⟨min_le_right _ _, le_max_right _ _⟩
  have hab : a ≤ b := (hat.trans htb).le
  have hmono : MonotoneOn (slabAt w s) (Icc a b) ∨ AntitoneOn (slabAt w s) (Icc a b) := by
    rcases le_total (slabAt w s a) (slabAt w s b) with hle | hle
    · refine Or.inl fun u hu' v hv huv ↦ ?_
      obtain ⟨⟨hu₁, hu₂⟩, hul, hur⟩ := hside u hu'
      obtain ⟨⟨hv₁, hv₂⟩, hvl, hvr⟩ := hside v hv
      rw [min_eq_left hle] at hv₁
      rw [max_eq_right hle] at hu₂
      rcases huv.eq_or_lt with rfl | hlt
      · exact le_rfl
      · rcases lt_or_ge u t with e | e
        · exact (hul e).le.trans hv₁
        · exact hu₂.trans (hvr (e.trans_lt hlt)).ge
    · refine Or.inr fun u hu' v hv huv ↦ ?_
      obtain ⟨⟨hu₁, hu₂⟩, hul, hur⟩ := hside u hu'
      obtain ⟨⟨hv₁, hv₂⟩, hvl, hvr⟩ := hside v hv
      rw [min_eq_right hle] at hu₁
      rw [max_eq_left hle] at hv₂
      rcases huv.eq_or_lt with rfl | hlt
      · exact le_rfl
      · rcases lt_or_ge u t with e | e
        · exact hv₂.trans (hul e).ge
        · exact (hvr (e.trans_lt hlt)).le.trans hu₁
  have hdiff : slabAt w s a + 1 = slabAt w s b ∨ slabAt w s b + 1 = slabAt w s a := by
    rcases hcase with ⟨c₁, c₂⟩ | ⟨c₁, c₂⟩
    · exact Or.inr (slabAt_succ c₂ c₁ fun i hi ↦ (hrest i hi).symm)
    · exact Or.inl (slabAt_succ c₁ c₂ hrest)
  rw [readBetween_eq (slabAt_le w s) (P := [b, a]) (a := a) (b := b)
    ⟨hab, hmono, trivial⟩ rfl rfl]
  simp only [List.map_cons, List.map_nil, expand, List.append_nil, List.length_map, straight]
  split_ifs <;> simp <;> omega

/-- **The walk of an interval has one crossing for each meeting time.** -/
theorem length_readBetween (hab : a ≤ b) :
    (readBetween k (slabAt w s) a b).length = (meetingTimes w s a b).ncard := by
  generalize hn : (meetingTimes w s a b).ncard = n
  induction n using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
    have hfin := h.finite_meetingTimes hΩ
    rcases (meetingTimes w s a b).eq_empty_or_nonempty with he | hne
    · rw [h.readBetween_eq_nil hΩ hab he, ← hn, he, ncard_empty, List.length_nil]
    obtain ⟨t, ht, htmin⟩ := exists_min_image (meetingTimes w s a b) id hfin hne
    by_cases hsingle : meetingTimes w s a b = {t}
    · rw [h.length_readBetween_single hΩ hone ha hb hsingle, ← hn, hsingle, ncard_singleton]
    -- a time off the levels after the first meeting time and before all others
    obtain ⟨t', ht', hne'⟩ : ∃ t' ∈ meetingTimes w s a b, t' ≠ t := by
      by_contra hall
      push Not at hall
      exact hsingle (eq_singleton_iff_unique_mem.2 ⟨ht, hall⟩)
    obtain ⟨u, ⟨hu, hut'⟩, humin⟩ :=
      exists_min_image {x ∈ meetingTimes w s a b | x ≠ t} id (hfin.sep _) ⟨t', ht', hne'⟩
    have htu : t < u := (htmin u hu).lt_of_ne hut'.symm
    set c := (t + u) / 2
    have htc : t < c := by simp only [c]; linarith
    have hcu : c < u := by simp only [c]; linarith
    have hc : c ∈ Icc a b := ⟨ht.1.1.trans htc.le, hcu.le.trans hu.1.2⟩
    have hcoff : IsOffLevels w (c, s) := not_not.1 fun hn' ↦ by
      have := humin c ⟨⟨hc, hn'⟩, htc.ne'⟩
      exact hcu.not_ge this
    have hsub₁ : Icc a c ⊆ Icc a b := Icc_subset_Icc le_rfl hc.2
    have hsub₂ : Icc c b ⊆ Icc a b := Icc_subset_Icc hc.1 le_rfl
    have hdisj := disjoint_meetingTimes (a := a) (b := b) hcoff
    have hunion := meetingTimes_union (w := w) (s := s) hc.1 hc.2
    have hf₁ := h.finite_meetingTimes fun x hx ↦ hΩ x (hsub₁ hx)
    have hf₂ := h.finite_meetingTimes fun x hx ↦ hΩ x (hsub₂ hx)
    have hcard : n = (meetingTimes w s a c).ncard + (meetingTimes w s c b).ncard := by
      rw [← hn, ← hunion, ncard_union_eq hdisj hf₁ hf₂]
    have hpos₁ : 0 < (meetingTimes w s a c).ncard :=
      (ncard_pos hf₁).2 ⟨t, ⟨ht.1.1, htc.le⟩, ht.2⟩
    have hpos₂ : 0 < (meetingTimes w s c b).ncard :=
      (ncard_pos hf₂).2 ⟨u, ⟨hcu.le, hu.1.2⟩, hu.2⟩
    rw [readBetween_append (slabAt_le w s)
      (h.isReadable hc.1 (fun x hx ↦ hΩ x (hsub₁ hx)) ha hcoff)
      (h.isReadable hc.2 (fun x hx ↦ hΩ x (hsub₂ hx)) hcoff hb), List.length_append,
      ih _ (by omega) (fun x hx ↦ hΩ x (hsub₁ hx)) (fun x hx ↦ hone x (hsub₁ hx)) ha hcoff hc.1
        rfl,
      ih _ (by omega) (fun x hx ↦ hΩ x (hsub₂ hx)) (fun x hx ↦ hone x (hsub₂ hx)) hcoff hb hc.2
        rfl]
    omega

end IsSlabCurve

end CobordismProgram.Walls.Planar

end
