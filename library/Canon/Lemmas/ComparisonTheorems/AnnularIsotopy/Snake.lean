/-
A zigzag in a plane curve in an annulus adds a cap and a cup to its word.
-/
import Canon.Lemmas.ComparisonTheorems.AnnularIsotopy.RowCount
import Canon.Lemmas.ComparisonTheorems.AnnularIsotopy.ZigzagShape
import Mathlib.Order.CountableDenseLinearOrder

/-!
# A zigzag adds a cap and a cup

A curve in an annulus is read from top to bottom as a word of cups, caps and the hole.  When a
zigzag is put into one of the strings between two slices, the word gets a cap and a cup there that
share one leg.

## Main results

* `ComparisonTheorems.AnnularIsotopy.IsPlotted.exists_snake`: every zigzag can be put into the word by an
  isotopy.
-/

open Set Filter PlanarAlgebra PlanarAlgebraB TangleB IsotopyExtension
open scoped ContDiff Topology

namespace ComparisonTheorems.AnnularIsotopy

namespace ZigzagPlace

variable {j k : ℕ} {T : Set ℂ} (Z : ZigzagPlace T)

/-- **A curve with a new zigzag is read as a word with a new cap and a new cup.** -/
theorem exists_isPlotted {P₁ P₂ : List ℂ} {u v : List Entry}
    (h : IsPlotted j k T (P₁ ++ P₂) (u ++ v)) (hlen : P₁.length = u.length)
    (hb : ∀ z ∈ Z.box, z ∉ frontier (annulus j k)) (h₀ : ∀ y ∈ Icc (0 : ℝ) 1, 3 ≤ |Z.time y|)
    (h₁ : ∀ p ∈ P₁, 3 ≤ Z.time p.im) (h₂ : ∀ p ∈ P₂, Z.time p.im ≤ -3) {i : ℕ}
    (hi : ∀ y, |Z.time y| < 1 → (row T y ∩ Iio (Z.g y)).ncard = i) :
    ∃ H, IsAmbientIsotopyRel (annulus j k) H ∧
      IsPlotted j k (H 1 '' T) (P₁ ++ [Z.turnPoint true, Z.turnPoint false] ++ P₂)
        (u ++ [Slice.cap (i + if 0 < Z.δ * turnSign true then 1 else 0),
          Slice.cup (i + if 0 < Z.δ * turnSign false then 1 else 0)] ++ v) := by
  obtain ⟨H, hH, hHT⟩ := Z.exists_isAmbientIsotopyRel h hb
  refine ⟨H, hH, ?_⟩
  have hA : MapsTo (H 1) (annulus j k) (annulus j k) := (hH.2.2 1).2.2.1
  have hsub : H 1 '' T ⊆ annulus j k := (image_mono h.subset_annulus).trans hA.image_subset
  have hcpt : IsCompact (H 1 '' T) := h.isCompact.image
    (hH.1.continuous.comp (continuous_const.prodMk continuous_id) : Continuous (H 1))
  rw [image_congr hHT] at hsub hcpt ⊢
  -- the old slices
  have hold : ∀ p ∈ P₁ ++ P₂, ∀ g, ShowsAt j k T p g → ShowsAt j k (Z.map '' T) p g := by
    intro p hp g hg
    have h3 : 3 ≤ |Z.time p.im| := by
      rcases List.mem_append.1 hp with h3 | h3
      · exact (h₁ p h3).trans (le_abs_self _)
      · exact (le_neg.1 (h₂ p h3)).trans (neg_le_abs _)
    refine ⟨by rw [rank, Z.row_image h3]; exact hg.1, hg.2.imp_left ?_⟩
    rintro ⟨b, a, hgb, hpf, him, ha⟩
    refine ⟨b, a, hgb, hpf, him, ha.1, ha.2.1, ?_⟩
    have hpT : p ∈ T := ha.2.2.self_of_nhds.2 (by simp [ha.2.1])
    filter_upwards [ha.2.2, Z.eventually_mem_image_iff hH hHT hpT fun h4 =>
      h3.not_gt (Z.abs_time_lt_iff.2 h4.1)] with z h4 h5
    rw [h5, h4]
  -- the new slices
  have htime : ∀ b, Z.time (Z.turnPoint b).im = -(turnSign b / 6) := fun b => Z.time_im_add _
  have hnew : ∀ b, ShowsAt j k (Z.map '' T) (Z.turnPoint b)
      (i + if 0 < Z.δ * turnSign b then 1 else 0, Sum.inl b) := by
    intro b
    have h3 : |Z.time (Z.turnPoint b).im| < 1 := by
      rw [htime]
      cases b <;> norm_num [turnSign, abs_div]
    have h4 : Z.turnPoint b ∈ Z.box := by
      rw [Z.turnPoint_eq b]
      refine Z.mk_mem_box ?_
      rw [Z.time_im_add]
      cases b <;> norm_num [turnSign, abs_div]
    obtain ⟨a, ha⟩ := Z.exists_isParabolaAt hH hHT b
    obtain ⟨a', ha'⟩ := h.exists_isDrawn
    have hfin : (row T (Z.turnPoint b).im).Finite := (ha'.finite_row _).subset fun x => Or.inl
    exact ⟨Z.rank_turnPoint b hfin (hi _ h3),
      Or.inl ⟨b, a, rfl, hb _ h4, fun h5 => by linarith [h₀ _ h5], ha⟩⟩
  have hpw := List.pairwise_append.1 h.pairwise
  refine ⟨hcpt, hsub, ?_, ?_, ?_, fun p hp hpP => ?_⟩
  · rw [← h.inter_frontier]
    ext z
    exact and_congr_left fun hz => Z.mem_image_iff fun hzb => hb z hzb hz
  · have h3 : ∀ p ∈ P₁, ∀ b, (Z.turnPoint b).im < p.im := fun p hp b => by
      rw [← Z.time_lt_time_iff, htime]
      refine lt_of_lt_of_le ?_ (h₁ p hp)
      cases b <;> norm_num [turnSign]
    have h4 : ∀ p ∈ P₂, ∀ b, p.im < (Z.turnPoint b).im := fun p hp b => by
      rw [← Z.time_lt_time_iff, htime]
      refine lt_of_le_of_lt (h₂ p hp) ?_
      cases b <;> norm_num [turnSign]
    have h5 : (Z.turnPoint false).im < (Z.turnPoint true).im := by
      rw [← Z.time_lt_time_iff, htime, htime]
      norm_num [turnSign]
    simp only [List.append_assoc, List.cons_append, List.nil_append, List.pairwise_append,
      List.pairwise_cons, List.mem_cons]
    refine ⟨hpw.1, ⟨?_, fun p hp => h4 p hp false, hpw.2.1⟩, fun p hp => ?_⟩
    · rintro _ (rfl | hp)
      exacts [h5, h4 _ hp true]
    · rintro _ (rfl | rfl | hp')
      exacts [h3 p hp true, h3 p hp false, hpw.2.2 p hp _ hp']
  · have h3 := List.forall₂_take_append _ _ _ h.showsAt
    have h4 := List.forall₂_drop_append _ _ _ h.showsAt
    rw [← hlen, List.take_left] at h3
    rw [← hlen, List.drop_left] at h4
    refine List.rel_append (List.rel_append ?_ ?_) ?_
    · exact ((List.forall₂_and_left _ _).2 ⟨fun p hp => List.mem_append_left P₂ hp, h3⟩).imp
        fun p g hg => hold p hg.1 g hg.2
    · exact .cons (hnew true) (.cons (hnew false) .nil)
    · exact ((List.forall₂_and_left _ _).2 ⟨fun p hp => List.mem_append_right P₁ hp, h4⟩).imp
        fun p g hg => hold p hg.1 g hg.2
  · obtain ⟨p', hp', rfl⟩ := hp
    rcases Z.cases hp' with ⟨hpb, hpg⟩ | ⟨hpb, hpp⟩
    · have h3 := (Z.mem_box hpg).1 hpb
      rw [Z.map_of_eq hpg] at hpP ⊢
      obtain ⟨g, hg, hgp, hgT⟩ := Z.exists_graph hH hHT h3 fun hd => hpP (by
        have h4 : ∃ b, Z.time p'.im = turnSign b / 4 := by
          rcases Z.isZigzag.deriv_eq_zero _ hd with h5 | h5
          · exact ⟨false, h5⟩
          · exact ⟨true, h5.trans (by norm_num [turnSign])⟩
        obtain ⟨b, h4⟩ := h4
        have h5 := Z.turnPoint_eq b
        rw [← h4, Z.im_add_mul_time] at h5
        rw [← h5]
        cases b <;> simp)
      refine ⟨g, hg, hgp, ?_⟩
      have h4 : annulus j k ∈ 𝓝 (⟨Z.abscissa p'.im, Z.height p'.im⟩ : ℂ) := by
        rw [← mem_interior_iff_mem_nhds]
        by_contra hcon
        exact hb _ (Z.mk_mem_box h3) ⟨subset_closure (hsub (Z.mk_mem_image h3)), hcon⟩
      filter_upwards [hgT, h4] with z h5 h6
      rw [h5, and_iff_right h6]
    · rw [hpp] at hpP ⊢
      obtain ⟨g, hg, hgp, hgT⟩ := h.exists_graph p' hp' fun h3 => hpP (by
        rcases List.mem_append.1 h3 with h4 | h4 <;> simp [h4])
      refine ⟨g, hg, hgp, ?_⟩
      filter_upwards [hgT, Z.eventually_mem_image_iff hH hHT hp' hpb] with z h3 h4
      rw [h4, h3]

end ZigzagPlace

variable {j k : ℕ} {T : Set ℂ}

/-- Between two slices there is a height above or below the hole. -/
theorem IsPlotted.exists_height {P₁ P₂ : List ℂ} {w : List Entry}
    (h : IsPlotted j k T (P₁ ++ P₂) w) :
    ∃ y ∈ Ioo (-(1 / 2) : ℝ) (j + 3 / 2), y ∉ Icc (0 : ℝ) 1 ∧ (∀ p ∈ P₁, y < p.im) ∧
      ∀ p ∈ P₂, p.im < y := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hP : ∀ p ∈ P₁ ++ P₂, p.im ∈ Ioo (-(1 / 2) : ℝ) (j + 3 / 2) ∧
      (p.im ∉ Icc (0 : ℝ) 1 ∨ p.im = 1 / 2) := by
    intro p hp
    obtain ⟨g, hg⟩ : ∃ g, ShowsAt j k T p g := by
      obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hp
      exact ⟨_, h.showsAt.get hn (h.showsAt.length_eq ▸ hn)⟩
    rcases hg.2 with ⟨b, a, -, hf, him, ha⟩ | ⟨-, rfl⟩
    · have h1 : p ∈ T := ha.2.2.self_of_nhds.2 (by simp [ha.2.1])
      exact ⟨(mem_Ioo_of_notMem_frontier (h.subset_annulus h1) hf).2, Or.inl him⟩
    · exact ⟨⟨by norm_num, by norm_num; linarith⟩, Or.inr rfl⟩
  have hlt := (List.pairwise_append.1 h.pairwise).2.2
  have key : ∀ a b : ℝ, -(1 / 2) ≤ a → b ≤ j + 3 / 2 → a < b → (∀ p ∈ P₁, a < p.im) →
      (∀ p ∈ P₂, p.im < b) → ∃ y ∈ Ioo a b, (∀ p ∈ P₁, y < p.im) ∧ ∀ p ∈ P₂, p.im < y := by
    intro a b ha hb hab h1 h2
    obtain ⟨y, hy1, hy2⟩ := Order.exists_between_finsets
      (insert a (P₂.map Complex.im).toFinset) (insert b (P₁.map Complex.im).toFinset) (by
        simp only [Finset.mem_insert, List.mem_toFinset, List.mem_map]
        rintro _ (rfl | ⟨p, hp, rfl⟩) _ (rfl | ⟨p', hp', rfl⟩)
        exacts [hab, h1 p' hp', h2 p hp, hlt p' hp' p hp])
    simp only [Finset.mem_insert, List.mem_toFinset, List.mem_map] at hy1 hy2
    exact ⟨y, ⟨hy1 _ (Or.inl rfl), hy2 _ (Or.inl rfl)⟩, fun p hp => hy2 _ (Or.inr ⟨p, hp, rfl⟩),
      fun p hp => hy1 _ (Or.inr ⟨p, hp, rfl⟩)⟩
  by_cases H : ∀ p ∈ P₁, 1 < p.im
  · obtain ⟨y, hy, h1, h2⟩ := key 1 (j + 3 / 2) (by norm_num) le_rfl (by linarith) H
      fun p hp => (hP p (List.mem_append_right _ hp)).1.2
    exact ⟨y, ⟨by linarith [hy.1], hy.2⟩, fun h3 => hy.1.not_ge h3.2, h1, h2⟩
  · push Not at H
    obtain ⟨q, hq, hq1⟩ := H
    have hq2 : q.im ≤ 1 / 2 := by
      rcases (hP q (List.mem_append_left _ hq)).2 with h1 | h1
      · by_contra! h2
        exact h1 ⟨by linarith, hq1⟩
      · exact h1.le
    obtain ⟨y, hy, h1, h2⟩ := key (-(1 / 2)) 0 le_rfl (by linarith) (by norm_num)
      (fun p hp => (hP p (List.mem_append_left _ hp)).1.1) fun p hp => by
        have h3 := hlt q hq p hp
        rcases (hP p (List.mem_append_right _ hp)).2 with h1 | h1
        · by_contra! h2
          exact h1 ⟨h2, by linarith⟩
        · linarith
    exact ⟨y, ⟨hy.1, by linarith [hy.2]⟩, fun h3 => hy.2.not_ge h3.1, h1, h2⟩

/-- **Between two slices there is a place for a zigzag on every string.** -/
theorem IsPlotted.exists_zigzagPlace {P₁ P₂ : List ℂ} {u v : List Entry}
    (h : IsPlotted j k T (P₁ ++ P₂) (u ++ v)) (hlen : P₁.length = u.length) {s : Bool} {c : ℕ}
    (hu : Valid s k u c) {i : ℕ} (hi : i < c) {σ : ℝ} (hσ : |σ| = 1) :
    ∃ Z : ZigzagPlace T, 0 < σ * Z.δ ∧ (∀ z ∈ Z.box, z ∉ frontier (annulus j k)) ∧
      (∀ y ∈ Icc (0 : ℝ) 1, 3 ≤ |Z.time y|) ∧ (∀ p ∈ P₁, 3 ≤ Z.time p.im) ∧
      (∀ p ∈ P₂, Z.time p.im ≤ -3) ∧
      ∀ y, |Z.time y| < 1 → (row T y ∩ Iio (Z.g y)).ncard = i := by
  obtain ⟨y₀, hy₀, hy₀', h₁, h₂⟩ := h.exists_height
  obtain ⟨a, ha⟩ := h.exists_isDrawn
  -- the point of the string at the height `y₀`
  have hc := h.ncard_row_of_valid hlen hu h₁ h₂
  have hfin := ha.finite_row y₀
  rw [row_union_rays hy₀ hy₀'] at hc hfin
  obtain ⟨x, hx, hxi⟩ := exists_mem_ncard_inter_Iio hfin (hi.trans_eq hc.symm)
  have hxT : (⟨x, y₀⟩ : ℂ) ∈ T := hx
  have hP : ∀ p ∈ P₁ ++ P₂, p.im ≠ y₀ := fun p hp =>
    (List.mem_append.1 hp).elim (fun h3 => (h₁ p h3).ne') fun h3 => (h₂ p h3).ne
  obtain ⟨g, hg, hgx, hgT⟩ := h.exists_graph _ hxT fun hp => hP _ hp rfl
  have hxf : (⟨x, y₀⟩ : ℂ) ∉ frontier (annulus j k) := fun hf =>
    (row_union_rays (T := ∅) hy₀ hy₀').subset (show x ∈ row (∅ ∪ rays j k) y₀ from
      Or.inr (annulusMarks_subset_rays j k (h.inter_frontier.subset ⟨hxT, hf⟩)))
  have hN : ∀ᶠ z in 𝓝 (⟨x, y₀⟩ : ℂ), z ∉ frontier (annulus j k) ∧ (z ∈ T ↔ z.re = g z.im) := by
    have h3 : annulus j k ∈ 𝓝 (⟨x, y₀⟩ : ℂ) := mem_interior_iff_mem_nhds.1
      (self_sdiff_frontier (annulus j k) ▸ ⟨h.subset_annulus hxT, hxf⟩)
    filter_upwards [hgT, h3, isClosed_frontier.isOpen_compl.mem_nhds hxf] with z h4 h5 h6
    exact ⟨h6, h4.trans (and_iff_right h5)⟩
  obtain ⟨r, hr, hbox⟩ := Metric.eventually_nhds_iff.1 (eventually_mk_swap hN)
  -- the heights near `y₀`
  have hcount : ∀ᶠ y in 𝓝 y₀, (row T y ∩ Iio (g y)).ncard = i := by
    have h3 : ∀ᶠ y in 𝓝 y₀, y ∈ Ioo (-(1 / 2) : ℝ) (j + 3 / 2) ∧ y ∉ Icc (0 : ℝ) 1 :=
      (isOpen_Ioo.eventually_mem hy₀).and (isClosed_Icc.isOpen_compl.eventually_mem hy₀')
    have h4 : IsUprightAt T ⟨x, y₀⟩ g :=
      ⟨hg.continuous.continuousAt, hgx, hN.mono fun z => And.right⟩
    have h5 := ha.eventually_ncard (y₀ := y₀) hg.continuous.continuousAt (fun n hn => by
      have h5 : n.1 < (P₁ ++ P₂).length := n.1.2.trans_eq h.showsAt.length_eq.symm
      refine absurd hn (hP _ ?_)
      rw [List.getD_eq_getElem _ _ h5]
      exact List.getElem_mem h5) (by
      filter_upwards [h4.eventually_notMem_row, continuousAt_fst.eventually h3] with q h5 h6 h7
      rw [row_union_rays h6.1 h6.2]
      exact h5 h7)
    filter_upwards [h3, h5] with y h6 h7
    rw [row_union_rays h6.1 h6.2, row_union_rays hy₀ hy₀'] at h7
    rw [h7.2, ← hxi]
    exact congrArg (fun x => (row T y₀ ∩ Iio x).ncard) hgx
  have hQ : ∀ᶠ y in 𝓝 y₀, |g y - x| < r ∧ |deriv g y| < |deriv g y₀| + 1 ∧ y ∉ Icc (0 : ℝ) 1 ∧
      (∀ p ∈ P₁, y < p.im) ∧ (∀ p ∈ P₂, p.im < y) ∧ (row T y ∩ Iio (g y)).ncard = i := by
    have h3 : Continuous fun y => |g y - x| := (hg.continuous.sub continuous_const).abs
    have h4 : Continuous fun y => |deriv g y| := (hg.continuous_deriv (by simp)).abs
    refine (h3.continuousAt.eventually_lt_const ?_).and <|
      (h4.continuousAt.eventually_lt_const (lt_add_one _)).and <|
      (isClosed_Icc.isOpen_compl.eventually_mem hy₀').and <|
      ((eventually_all_finite (List.finite_toSet P₁)).2 fun p hp => gt_mem_nhds (h₁ p hp)).and <|
      ((eventually_all_finite (List.finite_toSet P₂)).2 fun p hp => lt_mem_nhds (h₂ p hp)).and
        hcount
    simpa [hgx] using hr
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 hQ
  -- the place
  obtain ⟨ζ, hζ⟩ := exists_zigzag
  obtain ⟨l, hl, hl₁, hl₂, hl₃⟩ : ∃ l > 0, 3 * l ≤ ρ ∧ 3 * l ≤ r ∧
      (|deriv g y₀| + 1) * l ≤ r / 4 :=
    ⟨min (ρ / 3) (min (r / 3) (r / 4 / (|deriv g y₀| + 1))), by positivity,
      (le_div_iff₀' (by positivity)).1 (min_le_left _ _),
      (le_div_iff₀' (by positivity)).1 ((min_le_right _ _).trans (min_le_left _ _)),
      (le_div_iff₀' (by positivity)).1 ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hδ : |σ * (r / 4)| = r / 4 := by
    rw [abs_mul, hσ, one_mul, abs_of_pos (by positivity)]
  have hσ2 : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
  have hb : ∀ z : ℂ, |z.im - y₀| < 3 * l → |z.re - x| < r →
      z ∉ frontier (annulus j k) ∧ (z ∈ T ↔ z.re = g z.im) := fun z h3 h4 =>
    hbox (y := (z.im, z.re)) (max_lt (h3.trans_le hl₂) h4)
  have hy : ∀ y, |y - y₀| < 3 * l → _ := fun y h3 => hball (y := y) (h3.trans_le hl₁)
  let Z : ZigzagPlace T :=
    { ζ := ζ
      g := g
      c := ⟨x, y₀⟩
      h := l
      δ := σ * (r / 4)
      r := r
      isZigzag := hζ
      contDiff := hg
      h_pos := hl
      δ_ne := abs_pos.1 (by rw [hδ]; positivity)
      δ_lt := by rw [hδ]; linarith
      mem_iff := fun z h3 h4 => (hb z h3 h4).2
      abs_sub_lt := fun y h3 => (hy y h3).1
      abs_deriv_lt := fun y h3 => by
        rw [hδ, abs_mul, abs_of_pos hl]
        exact (mul_lt_mul_of_pos_right (hy y h3).2.1 hl).trans_le hl₃ }
  have hZ : ∀ y, |Z.time y| < 3 → _ := fun y h3 => hy y (Z.abs_time_lt_iff.1 h3)
  have hZ₀ : Z.time y₀ = 0 := by simp [ZigzagPlace.time, Z]
  refine ⟨Z, ?_, fun z hz => (hb z hz.1 hz.2).1, fun y h3 => ?_, fun p hp => ?_, fun p hp => ?_,
    fun y h3 => (hZ y (h3.trans (by norm_num))).2.2.2.2.2⟩
  · show 0 < σ * (σ * (r / 4))
    rw [← mul_assoc, hσ2]
    positivity
  · by_contra! h4
    exact (hZ y h4).2.2.1 h3
  · have h3 := Z.time_lt_time_iff.2 (h₁ p hp)
    by_contra! h4
    exact ((hZ p.im (abs_lt.2 ⟨by linarith, h4⟩)).2.2.2.1 p hp).false
  · have h3 := Z.time_lt_time_iff.2 (h₂ p hp)
    by_contra! h4
    exact ((hZ p.im (abs_lt.2 ⟨h4, by linarith⟩)).2.2.2.2.1 p hp).false

/-- **Every zigzag can be put into the word by an isotopy.**  A curve that is read as the slices `u`
and `v` is isotopic to one with a zigzag between them. -/
theorem IsPlotted.exists_snake {P : List ℂ} {u v l : List Entry} (h : IsPlotted j k T P (u ++ v))
    {s : Bool} {c : ℕ} (hu : Valid s k u c) (hl : Snake l) (hlc : Valid s c l c) :
    ∃ H, IsAmbientIsotopyRel (annulus j k) H ∧ ∃ P', IsPlotted j k (H 1 '' T) P' (u ++ l ++ v) := by
  have hlen : (P.take u.length).length = u.length := by
    have h1 := h.showsAt.length_eq
    rw [List.length_append] at h1
    rw [List.length_take, h1]
    omega
  rw [← List.take_append_drop u.length P] at h
  have ht : (turnSign true : ℝ) = -1 ∧ (turnSign false : ℝ) = 1 := ⟨rfl, rfl⟩
  obtain ⟨i, rfl | rfl⟩ := hl
  · have hi : i + 1 + 2 ≤ c - 0 + 2 := hlc.2.1
    obtain ⟨Z, hδ, hb, h₀, h₁, h₂, hr⟩ :=
      h.exists_zigzagPlace hlen hu (show i < c by omega) (σ := 1) (by norm_num)
    obtain ⟨H, hH, h3⟩ := Z.exists_isPlotted h hlen hb h₀ h₁ h₂ hr
    rw [ht.1, ht.2, if_neg (by linarith), if_pos (by linarith)] at h3
    exact ⟨H, hH, _, h3⟩
  · have hi : i + 1 ≤ c := hlc.1
    obtain ⟨Z, hδ, hb, h₀, h₁, h₂, hr⟩ :=
      h.exists_zigzagPlace hlen hu (show i < c by omega) (σ := -1) (by norm_num)
    obtain ⟨H, hH, h3⟩ := Z.exists_isPlotted h hlen hb h₀ h₁ h₂ hr
    rw [ht.1, ht.2, if_pos (by linarith), if_neg (by linarith)] at h3
    exact ⟨H, hH, _, h3⟩

end ComparisonTheorems.AnnularIsotopy
