/-
Strings between marked points of the circles of a disc with holes.
-/
import Canon.Lemmas.BarNatan.ArcPicture.RegionArcs
import Canon.Lemmas.Perm.SwapCycles

/-!
# Strings between marked points of the circles of a disc with holes

Marked points on the circles of a disc with holes are paired by an involution, and some of the pairs
are joined by disjoint arcs, the strings.  The regions next to the marked points are followed along
the circles and the strings.

## Main definitions and results

* `BarNatan.HoledDisc.IsTurn`: the passage from a marked point to the next one.
* `BarNatan.HoledDisc.IsStrung`: the strings.
-/

open Set Metric Topology Filter Jordan Equiv
open scoped Real

noncomputable section

namespace BarNatan.HoledDisc

variable {ι : Type} (H : HoledDisc ι)

/-- The circle `c`, run through counterclockwise for a hole and clockwise for the outer circle. -/
def along (c : Option ι) (t : ℝ) : ℂ := H.point c (sense c * t)

theorem continuous_along (c : Option ι) : Continuous (H.along c) :=
  (H.continuous_point c).comp (continuous_const.mul continuous_id)

theorem along_mem_range (c : Option ι) (t : ℝ) : H.along c t ∈ range (H.circleMap c) :=
  H.range_point c ▸ mem_range_self _

theorem along_mem_surface (c : Option ι) (t : ℝ) : H.along c t ∈ H.surface :=
  H.range_circleMap_subset_surface c (H.along_mem_range c t)

variable {H} in
theorem along_sub {c : Option ι} {x y : ℝ} (h : H.along c x = H.along c y) (t : ℝ) :
    H.along c (x - t) = H.along c (y - t) := by
  obtain ⟨m, hm⟩ := H.point_eq_point_iff.1 h
  exact H.point_eq_point_iff.2 ⟨m, by rw [mul_sub, mul_sub, hm]; ring⟩

/-- The outer circle, and the closed holes. -/
def plate (c : Option ι) : Set ℂ :=
  c.elim (sphere 0 1) fun i => closedBall (H.centre i) (H.radius i)

theorem isCompact_plate (c : Option ι) : IsCompact (H.plate c) :=
  c.rec (isCompact_sphere _ _) fun _ => isCompact_closedBall _ _

theorem range_subset_plate (c : Option ι) : range (H.circleMap c) ⊆ H.plate c := by
  cases c with
  | none => exact H.range_circleMap_none.subset
  | some i => exact (H.range_circleMap_some i).subset.trans sphere_subset_closedBall

/-- The outer circle and the holes are disjoint. -/
theorem eq_of_mem_plate {c c' : Option ι} {z : ℂ} (h : z ∈ H.plate c) (h' : z ∈ H.plate c') :
    c = c' := by
  have h1 : ∀ i, z ∈ H.plate none → z ∈ H.plate (some i) → False := fun i h h' =>
    (mem_ball.1 (H.closedBall_subset i h')).ne (mem_sphere.1 h)
  cases c with
  | none =>
    cases c' with
    | none => rfl
    | some j => exact (h1 j h h').elim
  | some i =>
    cases c' with
    | none => exact (h1 i h' h).elim
    | some j =>
      by_contra hij
      exact (H.pairwise_disjoint fun e => hij (congrArg some e)).le_bot ⟨h, h'⟩

/-- The inner points are those off the outer circle and the holes. -/
theorem mem_inner_iff {z : ℂ} : z ∈ H.inner ↔ z ∈ ball (0 : ℂ) 1 ∧ ∀ c, z ∉ H.plate c := by
  refine ⟨fun h => ⟨h.1, fun c hc => ?_⟩, fun h => ⟨h.1, fun h' => ?_⟩⟩
  · cases c with
    | none => exact (mem_ball.1 h.1).ne (mem_sphere.1 hc)
    | some i => exact h.2 (mem_iUnion.2 ⟨i, hc⟩)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h'
    exact h.2 (some i) hi

/-- The circles have no inner points. -/
theorem notMem_inner {c : Option ι} {z : ℂ} (h : z ∈ range (H.circleMap c)) : z ∉ H.inner :=
  fun hz => (H.mem_inner_iff.1 hz).2 c (H.range_subset_plate c h)

variable {D : Type*}

/-- The permutation `σ` takes every marked point, the point `d` being at the place `φ d` of the
circle `v d`, to the next one on its circle. -/
structure IsTurn (v : D → Option ι) (φ : D → ℝ) (σ : Perm D) : Prop where
  vertex : ∀ d, v (σ d) = v d
  injective : Function.Injective fun d => H.along (v d) (φ d)
  next : ∀ d, ∃ τ > 0, H.along (v d) (φ (σ d)) = H.along (v d) (φ d + τ) ∧
    ∀ t ∈ Ioo 0 τ, ∀ e, H.along (v e) (φ e) ≠ H.along (v d) (φ d + t)

/-- The arcs `A d` are disjoint strings between the marked points `d` and `β d`; the fixed points of
`β` have no string. -/
structure IsStrung (v : D → Option ι) (φ : D → ℝ) (β : Perm D) (A : D → Set ℂ) : Prop where
  involutive : ∀ d, β (β d) = d
  flip : ∀ d, A (β d) = A d
  empty : ∀ d, β d = d → A d = ∅
  isArc : ∀ d, β d ≠ d → IsArc (A d) (H.along (v d) (φ d)) (H.along (v (β d)) (φ (β d)))
  inner : ∀ d, A d \ {H.along (v d) (φ d), H.along (v (β d)) (φ (β d))} ⊆ H.inner
  disjoint : ∀ d e, e ≠ d → e ≠ β d → Disjoint (A d) (A e)

variable {H} {v : D → Option ι} {φ : D → ℝ} {σ β : Perm D} {A : D → Set ℂ}

namespace IsStrung

theorem isCompact (h : H.IsStrung v φ β A) (d : D) : IsCompact (A d) := by
  by_cases hd : β d = d
  · rw [h.empty d hd]
    exact isCompact_empty
  · exact (h.isArc d hd).isCompact

theorem isClosed [Finite D] (h : H.IsStrung v φ β A) : IsClosed (⋃ d, A d) :=
  isClosed_iUnion_of_finite fun d => (h.isCompact d).isClosed

/-- The strings meet the circles at their ends. -/
theorem exists_eq (h : H.IsStrung v φ β A) {c : Option ι} {z : ℂ} (hz : z ∈ range (H.circleMap c))
    {d : D} (hd : z ∈ A d) : ∃ e, β e ≠ e ∧ A e = A d ∧ H.along (v e) (φ e) = z := by
  have h1 : β d ≠ d := fun h1 => by simp [h.empty d h1] at hd
  by_contra! h2
  refine H.notMem_inner hz (h.inner d ⟨hd, ?_⟩)
  rintro (h3 | h3)
  · exact h2 d h1 rfl h3.symm
  · exact h2 (β d) (fun h4 => h1 (β.injective h4)) (h.flip d) h3.symm

/-- A marked point without a string lies on no string. -/
theorem notMem (h : H.IsStrung v φ β A) (hσ : H.IsTurn v φ σ) {d : D} (hd : β d = d) :
    H.along (v d) (φ d) ∉ ⋃ e, A e := by
  intro h1
  obtain ⟨e, he⟩ := mem_iUnion.1 h1
  obtain ⟨f, hf, -, h2⟩ := h.exists_eq (H.along_mem_range _ _) he
  exact hf (hσ.injective h2 ▸ hd)

/-- The piece of circle that begins at a marked point lies on no string. -/
theorem image_subset (h : H.IsStrung v φ β A) {d : D} {τ : ℝ}
    (hτ : ∀ t ∈ Ioo 0 τ, ∀ e, H.along (v e) (φ e) ≠ H.along (v d) (φ d + t)) {t : ℝ}
    (ht : t ∈ Ioo 0 τ) : H.along (v d) (φ d + t) ∉ ⋃ e, A e := by
  intro h1
  obtain ⟨e, he⟩ := mem_iUnion.1 h1
  obtain ⟨f, -, -, h2⟩ := h.exists_eq (H.along_mem_range _ _) he
  exact hτ t ht f h2

/-- Around a marked point without a string the circle lies in one region. -/
theorem exists_Ioo [Finite D] (h : H.IsStrung v φ β A) (hσ : H.IsTurn v φ σ) {d : D}
    (hd : β d = d) : ∃ ε > 0, ∀ t ∈ Ioo (-ε) ε, H.along (v d) (φ d + t) ∉ ⋃ e, A e := by
  have h1 : Continuous fun t : ℝ => H.along (v d) (φ d + t) :=
    (H.continuous_along _).comp (continuous_const.add continuous_id)
  have h2 := h1.tendsto 0
  simp only [add_zero] at h2
  obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff_ball.1
    (h2.eventually (h.isClosed.isOpen_compl.mem_nhds (h.notMem hσ hd)))
  exact ⟨ε, hε, fun t ht => h3 t (by rwa [Real.ball_eq_Ioo, zero_sub, zero_add])⟩

/-- **Around a corner and along a string.**  The pieces of circle that end at a marked point and at
the marked point after its partner touch one region. -/
theorem exists_next [Finite ι] [Finite D] (h : H.IsStrung v φ β A) (hσ : H.IsTurn v φ σ) (d : D) :
    ∃ R, IsPreconnected R ∧ R ⊆ H.surface \ ⋃ e, A e ∧
      (∀ᶠ t in 𝓝[>] 0, H.along (v d) (φ d - t) ∈ R) ∧
      ∀ᶠ t in 𝓝[>] 0, H.along (v (σ (β d))) (φ (σ (β d)) - t) ∈ R := by
  obtain ⟨τ, hτ, h1, h2⟩ := hσ.next (β d)
  have hcont : ∀ e, Continuous fun t : ℝ => H.along (v e) (φ e + t) := fun e =>
    (H.continuous_along _).comp (continuous_const.add continuous_id)
  have hend : ∀ t, H.along (v (σ (β d))) (φ (σ (β d)) - t) =
      H.along (v (β d)) (φ (β d) + (τ - t)) := fun t => by
    rw [hσ.vertex, along_sub h1, add_sub_assoc]
  have hev : ∀ {a b : ℝ}, a < b → ∀ᶠ t in 𝓝[>] (0 : ℝ), a + t ∈ Ioo a b := fun {a b} hab => by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hab)] with t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  by_cases hd : β d = d
  · obtain ⟨ε, hε, h3⟩ := h.exists_Ioo hσ hd
    rw [hd] at h1 h2 hend ⊢
    refine ⟨(fun t : ℝ => H.along (v d) (φ d + t)) '' Ioo (-ε) τ,
      isPreconnected_Ioo.image _ (hcont d).continuousOn, ?_, ?_, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      refine ⟨H.along_mem_surface _ _, ?_⟩
      rcases lt_or_ge t ε with h4 | h4
      · exact h3 t ⟨ht.1, h4⟩
      · exact h.image_subset h2 ⟨hε.trans_le h4, ht.2⟩
    · filter_upwards [Ioo_mem_nhdsGT hε] with t ht
      exact ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp only [sub_eq_add_neg]⟩
    · filter_upwards [Ioo_mem_nhdsGT hτ] with t ht
      exact ⟨τ - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, (hend t).symm⟩
  · have hβ : β (β d) ≠ β d := fun h4 => hd (β.injective h4)
    have hA := h.isArc d hd
    have hin := h.inner d
    have hU : IsOpen (⋃ e ∈ {e | e ≠ d ∧ e ≠ β d}, A e)ᶜ :=
      ((Set.toFinite {e | e ≠ d ∧ e ≠ β d}).isClosed_biUnion
        fun e _ => (h.isCompact e).isClosed).isOpen_compl
    have hAU : A d ⊆ (⋃ e ∈ {e | e ≠ d ∧ e ≠ β d}, A e)ᶜ := by
      intro z hz hz'
      obtain ⟨e, he, hze⟩ := mem_iUnion₂.1 hz'
      exact (h.disjoint d e he.1 he.2).le_bot ⟨hz, hze⟩
    obtain ⟨R, R', hR, -, hRS, h3, -⟩ := H.exists_sides hA hin hU hAU
    have hRS' : R ⊆ H.surface \ ⋃ e, A e := by
      intro z hz
      have h4 := hRS (Or.inl hz)
      refine ⟨h4.1.1, fun h5 => ?_⟩
      obtain ⟨e, he⟩ := mem_iUnion.1 h5
      by_cases h6 : e = d
      · exact h4.2 (h6 ▸ he)
      by_cases h7 : e = β d
      · exact h4.2 (h.flip d ▸ h7 ▸ he)
      · exact h4.1.2 (mem_iUnion₂.2 ⟨e, ⟨h6, h7⟩, he⟩)
    have hs : ∀ c : Option ι, sense c * sense c = 1 := fun c => by cases c <;> simp [sense]
    have h4 : ∀ᶠ t in 𝓝[>] 0, H.along (v (β d)) (φ (β d) + t) ∈ R := by
      filter_upwards [h3] with t ht
      have := ht.2.2.1
      rwa [← mul_add] at this
    obtain ⟨t₀, ht₀, ht₀'⟩ := (h4.and (Ioo_mem_nhdsGT hτ)).exists
    refine ⟨R ∪ (fun t : ℝ => H.along (v (β d)) (φ (β d) + t)) '' Ioo 0 τ,
      hR.union _ ht₀ (mem_image_of_mem _ ht₀') (isPreconnected_Ioo.image _
        (hcont (β d)).continuousOn), union_subset hRS' ?_, ?_, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨H.along_mem_surface _ _, h.image_subset h2 ht⟩
    · filter_upwards [h3] with t ht
      have := ht.1
      rw [← mul_sub] at this
      exact Or.inl this
    · filter_upwards [Ioo_mem_nhdsGT hτ] with t ht
      exact Or.inr ⟨τ - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, (hend t).symm⟩

/-- **Around a face.**  The pieces of circle that end at the marked points of one face touch one
region. -/
theorem exists_of_sameCycle [Finite ι] [Finite D] (h : H.IsStrung v φ β A) (hσ : H.IsTurn v φ σ)
    {d e : D} (hde : (σ * β).SameCycle d e) :
    ∃ R, IsPreconnected R ∧ R ⊆ H.surface \ ⋃ f, A f ∧
      (∀ᶠ t in 𝓝[>] 0, H.along (v d) (φ d - t) ∈ R) ∧
      ∀ᶠ t in 𝓝[>] 0, H.along (v e) (φ e - t) ∈ R := by
  refine hde.rel_of_forall_rel_apply (r := fun d e => ∃ R, IsPreconnected R ∧
    R ⊆ H.surface \ ⋃ f, A f ∧ (∀ᶠ t in 𝓝[>] 0, H.along (v d) (φ d - t) ∈ R) ∧
      ∀ᶠ t in 𝓝[>] 0, H.along (v e) (φ e - t) ∈ R) ⟨fun d => ?_, ?_, ?_⟩ (h.exists_next hσ)
  · obtain ⟨R, hR, hRS, h1, -⟩ := h.exists_next hσ d
    exact ⟨R, hR, hRS, h1, h1⟩
  · rintro d e ⟨R, hR, hRS, h1, h2⟩
    exact ⟨R, hR, hRS, h2, h1⟩
  · rintro d e f ⟨R, hR, hRS, h1, h2⟩ ⟨R', hR', hRS', h1', h2'⟩
    obtain ⟨t, ht, ht'⟩ := (h2.and h1').exists
    exact ⟨R ∪ R', hR.union _ ht ht' hR', union_subset hRS hRS', h1.mono fun _ => Or.inl,
      h2'.mono fun _ => Or.inr⟩

/-- The region next to a marked point without a string contains this point. -/
theorem exists_mem [Finite D] (h : H.IsStrung v φ β A) (hσ : H.IsTurn v φ σ) {d : D}
    (hd : β d = d) {R : Set ℂ} (hR : IsPreconnected R) (hRS : R ⊆ H.surface \ ⋃ f, A f)
    (hdR : ∀ᶠ t in 𝓝[>] 0, H.along (v d) (φ d - t) ∈ R) :
    ∃ R', IsPreconnected R' ∧ R' ⊆ H.surface \ ⋃ f, A f ∧ R ⊆ R' ∧ H.along (v d) (φ d) ∈ R' := by
  obtain ⟨ε, hε, h1⟩ := h.exists_Ioo hσ hd
  obtain ⟨t, ht, ht'⟩ := (hdR.and (Ioo_mem_nhdsGT hε)).exists
  refine ⟨R ∪ (fun t : ℝ => H.along (v d) (φ d + t)) '' Ioo (-ε) ε, hR.union _ ht
    ⟨-t, ⟨by linarith [ht'.2], by linarith [ht'.1]⟩, by simp only [sub_eq_add_neg]⟩
    (isPreconnected_Ioo.image _ ((H.continuous_along _).comp
      (continuous_const.add continuous_id)).continuousOn), union_subset hRS ?_, subset_union_left,
    Or.inr ⟨0, ⟨by linarith, hε⟩, by simp only [add_zero]⟩⟩
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨H.along_mem_surface _ _, h1 t ht⟩

/-- Two marked points of one face without strings are joined by a new string. -/
theorem exists_isArc [Finite ι] [Finite D] (h : H.IsStrung v φ β A) (hσ : H.IsTurn v φ σ)
    {a b : D} (hab : a ≠ b) (ha : β a = a) (hb : β b = b) (hs : (σ * β).SameCycle a b) :
    ∃ L, IsArc L (H.along (v a) (φ a)) (H.along (v b) (φ b)) ∧
      L ⊆ H.inner \ (⋃ d, A d) ∪ {H.along (v a) (φ a), H.along (v b) (φ b)} := by
  obtain ⟨R, hR, hRS, h1, h2⟩ := h.exists_of_sameCycle hσ hs
  obtain ⟨R₁, hR₁, hRS₁, hRR₁, h3⟩ := h.exists_mem hσ ha hR hRS h1
  obtain ⟨R₂, hR₂, hRS₂, hRR₂, h4⟩ := h.exists_mem hσ hb hR₁ hRS₁ (h2.mono fun _ ht => hRR₁ ht)
  exact H.exists_isArc_of_isPreconnected h.isClosed hR₂ hRS₂ (H.along_mem_range _ _)
    (H.along_mem_range _ _) (fun h => hab (hσ.injective h)) (hRR₂ h3) h4

/-- A new string. -/
theorem insert [DecidableEq D] (h : H.IsStrung v φ β A) (hσ : H.IsTurn v φ σ) {a b : D}
    (hab : a ≠ b) (ha : β a = a) (hb : β b = b) {L : Set ℂ}
    (hL : IsArc L (H.along (v a) (φ a)) (H.along (v b) (φ b)))
    (hLS : L ⊆ H.inner \ (⋃ d, A d) ∪ {H.along (v a) (φ a), H.along (v b) (φ b)}) :
    H.IsStrung v φ (β * swap a b) fun d => if d = a ∨ d = b then L else A d := by
  have hβ : ∀ d, d ≠ a → d ≠ b → (β * swap a b) d = β d := fun d h1 h2 => by
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2]
  have hβa : (β * swap a b) a = b := by rw [Perm.mul_apply, swap_apply_left, hb]
  have hβb : (β * swap a b) b = a := by rw [Perm.mul_apply, swap_apply_right, ha]
  have hne : ∀ d, d ≠ a → d ≠ b → β d ≠ a ∧ β d ≠ b := fun d h1 h2 =>
    ⟨fun h3 => h1 (β.injective (h3.trans ha.symm)), fun h3 => h2 (β.injective (h3.trans hb.symm))⟩
  have hLA : ∀ d, Disjoint L (A d) := by
    intro d
    rw [disjoint_left]
    intro z hz hz'
    rcases hLS hz with h1 | h1 | h1
    · exact h1.2 (mem_iUnion.2 ⟨d, hz'⟩)
    · exact h.notMem hσ ha (mem_iUnion.2 ⟨d, h1 ▸ hz'⟩)
    · exact h.notMem hσ hb (mem_iUnion.2 ⟨d, (mem_singleton_iff.1 h1) ▸ hz'⟩)
  refine ⟨fun d => ?_, fun d => ?_, fun d hd => ?_, fun d hd => ?_, fun d => ?_,
    fun d e hde hde' => ?_⟩
  · by_cases h1 : d = a
    · rw [h1, hβa, hβb]
    by_cases h2 : d = b
    · rw [h2, hβb, hβa]
    rw [hβ d h1 h2, hβ _ (hne d h1 h2).1 (hne d h1 h2).2, h.involutive]
  · by_cases h1 : d = a
    · simp [h1, hβa]
    by_cases h2 : d = b
    · simp [h2, hβb]
    rw [hβ d h1 h2, if_neg (by simpa using hne d h1 h2), if_neg (by simp [h1, h2]), h.flip]
  · by_cases h1 : d = a
    · rw [h1, hβa] at hd
      exact absurd hd.symm hab
    by_cases h2 : d = b
    · rw [h2, hβb] at hd
      exact absurd hd hab
    rw [hβ d h1 h2] at hd
    rw [if_neg (by simp [h1, h2]), h.empty d hd]
  · by_cases h1 : d = a
    · rw [h1, hβa, if_pos (Or.inl rfl)]
      exact hL
    by_cases h2 : d = b
    · rw [h2, hβb, if_pos (Or.inr rfl)]
      exact hL.symm
    rw [hβ d h1 h2] at hd ⊢
    rw [if_neg (by simp [h1, h2])]
    exact h.isArc d hd
  · by_cases h1 : d = a
    · rw [h1, hβa, if_pos (Or.inl rfl)]
      exact fun z hz => ((hLS hz.1).resolve_right hz.2).1
    by_cases h2 : d = b
    · rw [h2, hβb, if_pos (Or.inr rfl), pair_comm]
      exact fun z hz => ((hLS hz.1).resolve_right hz.2).1
    rw [hβ d h1 h2, if_neg (by simp [h1, h2])]
    exact h.inner d
  · by_cases h1 : d = a ∨ d = b
    · have h2 : ¬(e = a ∨ e = b) := by
        rcases h1 with rfl | rfl
        · rw [hβa] at hde'
          simp [hde, hde']
        · rw [hβb] at hde'
          simp [hde, hde']
      rw [if_pos h1, if_neg h2]
      exact hLA e
    · rw [if_neg h1]
      by_cases h2 : e = a ∨ e = b
      · rw [if_pos h2]
        exact (hLA d).symm
      · rw [if_neg h2]
        obtain ⟨h3, h4⟩ := not_or.1 h1
        rw [hβ d h3 h4] at hde'
        exact h.disjoint d e hde hde'

/-- A new string between circles that are not joined yet separates nothing. -/
theorem isPreconnected_insert [Finite ι] [Finite D] [DecidableEq D] (h : H.IsStrung v φ β A)
    {a b : D} (ha : β a = a) (hb : β b = b) {L : Set ℂ}
    (hL : IsArc L (H.along (v a) (φ a)) (H.along (v b) (φ b)))
    (hLS : L ⊆ H.inner \ (⋃ d, A d) ∪ {H.along (v a) (φ a), H.along (v b) (φ b)})
    {P : Option ι → Prop} (hP : ∀ d, P (v (β d)) ↔ P (v d)) (haP : P (v a)) (hbP : ¬P (v b))
    (hconn : IsPreconnected (H.inner \ ⋃ d, A d)) :
    IsPreconnected (H.inner \ ⋃ d, if d = a ∨ d = b then L else A d) := by
  let X : (Option ι → Prop) → Set ℂ := fun Q =>
    (⋃ c ∈ {c | Q c}, H.plate c) ∪ ⋃ d ∈ {d | Q (v d)}, A d
  have hX : ∀ Q, IsCompact (X Q) := fun Q =>
    ((Set.toFinite _).isCompact_biUnion fun c _ => H.isCompact_plate c).union
      ((Set.toFinite _).isCompact_biUnion fun d _ => h.isCompact d)
  have hmem : ∀ Q z, z ∈ X Q ↔ (∃ c, Q c ∧ z ∈ H.plate c) ∨ ∃ d, Q (v d) ∧ z ∈ A d := by
    intro Q z
    simp [X]
  have hA : ∀ z c d, z ∈ H.plate c → z ∈ A d → (P c ↔ P (v d)) := by
    intro z c d hz hz'
    have h1 : z ∈ ({H.along (v d) (φ d), H.along (v (β d)) (φ (β d))} : Set ℂ) := by
      by_contra h1
      exact (H.mem_inner_iff.1 (h.inner d ⟨hz', h1⟩)).2 c hz
    rcases h1 with h1 | h1
    · rw [H.eq_of_mem_plate hz (H.range_subset_plate _ (h1 ▸ H.along_mem_range _ _))]
    · rw [H.eq_of_mem_plate hz (H.range_subset_plate _
        ((mem_singleton_iff.1 h1) ▸ H.along_mem_range _ _)), hP]
  have hdisj : Disjoint (X P) (X fun c => ¬P c) := by
    rw [disjoint_left]
    intro z hz hz'
    rcases (hmem _ z).1 hz with ⟨c, hc, h1⟩ | ⟨d, hd, h1⟩ <;>
      rcases (hmem _ z).1 hz' with ⟨c', hc', h2⟩ | ⟨d', hd', h2⟩
    · exact hc' (H.eq_of_mem_plate h1 h2 ▸ hc)
    · exact hd' ((hA z c d' h1 h2).1 hc)
    · exact hc' ((hA z c' d h2 h1).2 hd)
    · by_cases h3 : d' = d
      · exact hd' (h3 ▸ hd)
      by_cases h4 : d' = β d
      · exact hd' (h4 ▸ (hP d).2 hd)
      exact (h.disjoint d d' h3 h4).le_bot ⟨h1, h2⟩
  have hunion : ∀ z, z ∈ X P ∪ X (fun c => ¬P c) ↔ (∃ c, z ∈ H.plate c) ∨ z ∈ ⋃ d, A d := by
    intro z
    rw [mem_union, hmem, hmem, mem_iUnion]
    constructor
    · rintro ((⟨c, -, h1⟩ | ⟨d, -, h1⟩) | ⟨c, -, h1⟩ | ⟨d, -, h1⟩)
      exacts [Or.inl ⟨c, h1⟩, Or.inr ⟨d, h1⟩, Or.inl ⟨c, h1⟩, Or.inr ⟨d, h1⟩]
    · rintro (⟨c, h1⟩ | ⟨d, h1⟩)
      · by_cases hc : P c
        exacts [Or.inl (Or.inl ⟨c, hc, h1⟩), Or.inr (Or.inl ⟨c, hc, h1⟩)]
      · by_cases hd : P (v d)
        exacts [Or.inl (Or.inr ⟨d, hd, h1⟩), Or.inr (Or.inr ⟨d, hd, h1⟩)]
  have hLX : ∀ Q, X Q ⊆ X P ∪ X (fun c => ¬P c) → ∀ z ∈ L, z ∈ X Q →
      z = H.along (v a) (φ a) ∨ z = H.along (v b) (φ b) := by
    intro Q hQ z hz hzX
    refine (hLS hz).resolve_left fun h1 => ?_
    rcases (hunion z).1 (hQ hzX) with ⟨c, h2⟩ | h2
    exacts [(H.mem_inner_iff.1 h1.1).2 c h2, h1.2 h2]
  have haX : H.along (v a) (φ a) ∈ X P := (hmem _ _).2
    (Or.inl ⟨v a, haP, H.range_subset_plate _ (H.along_mem_range _ _)⟩)
  have hbX : H.along (v b) (φ b) ∈ X fun c => ¬P c := (hmem _ _).2
    (Or.inl ⟨v b, hbP, H.range_subset_plate _ (H.along_mem_range _ _)⟩)
  have h1 : L ∩ X P = {H.along (v a) (φ a)} := by
    refine Subset.antisymm (fun z hz => ?_) (singleton_subset_iff.2 ⟨hL.left_mem, haX⟩)
    rcases hLX P subset_union_left z hz.1 hz.2 with h1 | h1
    exacts [h1, (hdisj.le_bot ⟨hz.2, h1 ▸ hbX⟩).elim]
  have h2 : L ∩ X (fun c => ¬P c) = {H.along (v b) (φ b)} := by
    refine Subset.antisymm (fun z hz => ?_) (singleton_subset_iff.2 ⟨hL.right_mem, hbX⟩)
    rcases hLX _ subset_union_right z hz.1 hz.2 with h1 | h1
    exacts [(hdisj.le_bot ⟨h1 ▸ haX, hz.2⟩).elim, h1]
  have h3 : ball (0 : ℂ) 1 \ (X P ∪ X fun c => ¬P c) = H.inner \ ⋃ d, A d := by
    ext z
    rw [Set.mem_sdiff, Set.mem_sdiff, hunion, H.mem_inner_iff, not_or, not_exists, and_assoc]
  have h4 : ball (0 : ℂ) 1 \ ((X P ∪ X fun c => ¬P c) ∪ L) =
      H.inner \ ⋃ d, if d = a ∨ d = b then L else A d := by
    have h5 : (⋃ d, if d = a ∨ d = b then L else A d) = (⋃ d, A d) ∪ L := by
      ext z
      rw [mem_union, mem_iUnion, mem_iUnion]
      constructor
      · rintro ⟨d, hd⟩
        split_ifs at hd
        exacts [Or.inr hd, Or.inl ⟨d, hd⟩]
      · rintro (⟨d, hd⟩ | hz)
        · refine ⟨d, ?_⟩
          rw [if_neg]
          · exact hd
          · rintro (rfl | rfl)
            · simp [h.empty _ ha] at hd
            · simp [h.empty _ hb] at hd
        · exact ⟨a, by rwa [if_pos (Or.inl rfl)]⟩
    rw [h5, ← Set.sdiff_sdiff (t := ⋃ d, A d), ← h3, Set.sdiff_sdiff]
  rw [← h4]
  exact isPreconnected_ball_diff_union (hX _) (hX _) hdisj
    (fun z hz => (hunion z).2 (Or.inl ⟨none, hz⟩)) hL h1 h2 (h3 ▸ hconn)

end IsStrung

end BarNatan.HoledDisc
