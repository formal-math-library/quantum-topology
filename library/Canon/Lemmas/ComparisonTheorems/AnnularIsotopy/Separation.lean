/-
A graph that separates two slices of a curve in an annulus.
-/
import Canon.Lemmas.ComparisonTheorems.AnnularIsotopy.RowCount
import Canon.Lemmas.IsotopyExtension.Ambient

/-!
# Separating two slices

Let a curve in the annulus `A_{j,k}` be read as a word from top to bottom, and let one slice be
followed by a slice on its right. Then a graph over the vertical axis runs between the two slices,
and does not meet the curve at their heights.
-/

open Set Filter PlanarAlgebra PlanarAlgebraB TangleB IsotopyExtension
open scoped ContDiff Topology

namespace ComparisonTheorems.AnnularIsotopy

/-! ### Gaps in finite sets of numbers -/

/-- Between two numbers there is a gap of a finite set with a given number of elements on its left,
if this number lies between those at the two ends. -/
theorem exists_mem_Ioo_ncard {S : Set ℝ} (hS : S.Finite) {l r : ℝ} (hlr : l < r) {n : ℕ}
    (hl : (S ∩ Iic l).ncard ≤ n) (hr : n ≤ (S ∩ Iio r).ncard) :
    ∃ x ∈ Ioo l r, x ∉ S ∧ (S ∩ Iio x).ncard = n := by
  obtain ⟨s, hls, hsr, hs⟩ : ∃ s, l < s ∧ s ≤ r ∧ (S ∩ Iio s).ncard = n := by
    rcases hr.eq_or_lt with hn | hn
    · exact ⟨r, hlr, le_rfl, hn.symm⟩
    · obtain ⟨s, ⟨hsS, hsr⟩, hs⟩ := exists_mem_ncard_inter_Iio (hS.inter_of_left _) hn
      rw [inter_assoc, Iio_inter_Iio, min_eq_right (le_of_lt hsr)] at hs
      refine ⟨s, not_le.1 fun hsl => ?_, le_of_lt hsr, hs⟩
      have h : (S ∩ Iio s).ncard < (S ∩ Iic l).ncard := ncard_lt_ncard
        ((inter_subset_inter_right S fun x hx => (lt_of_lt_of_le hx hsl).le).ssubset_of_mem_notMem
          ⟨hsS, hsl⟩ fun h => lt_irrefl s h.2) (hS.inter_of_left _)
      omega
  have h : ∀ᶠ x in 𝓝[<] s, ∀ s' ∈ S, s' < s → s' < x :=
    (eventually_all_finite hS).2 fun s' _ => by
      by_cases hs' : s' < s
      · exact ((eventually_gt_nhds hs').filter_mono nhdsWithin_le_nhds).mono fun x hx _ => hx
      · exact Eventually.of_forall fun x h => absurd h hs'
  obtain ⟨x, hx, hx'⟩ := (h.and (Ioo_mem_nhdsLT hls)).exists
  refine ⟨x, ⟨hx'.1, hx'.2.trans_le hsr⟩, fun hxS => lt_irrefl x (hx x hxS hx'.2), ?_⟩
  rw [← hs]
  congr 1
  exact Subset.antisymm (fun y hy => ⟨hy.1, hy.2.trans hx'.2⟩) fun y hy => ⟨hy.1, hx y hy.1 hy.2⟩

/-- The gaps of a finite set with a given number of elements on their left form a convex set. -/
theorem convex_ncard_inter_Iio {S : Set ℝ} (hS : S.Finite) (n : ℤ) :
    Convex ℝ {x | x ∉ S ∧ ((S ∩ Iio x).ncard : ℤ) = n} := by
  refine (ordConnected_iff.2 ?_).convex
  rintro x ⟨-, hx⟩ y ⟨hyS, hy⟩ hxy z ⟨hxz, hzy⟩
  have h₁ : (S ∩ Iio x).ncard ≤ (S ∩ Iio z).ncard :=
    ncard_le_ncard (inter_subset_inter_right S (Iio_subset_Iio hxz)) (hS.inter_of_left _)
  have h₂ : (S ∩ Iio z).ncard ≤ (S ∩ Iio y).ncard :=
    ncard_le_ncard (inter_subset_inter_right S (Iio_subset_Iio hzy)) (hS.inter_of_left _)
  refine ⟨fun hz => ?_, by omega⟩
  have h₃ : (S ∩ Iio z).ncard < (S ∩ Iio y).ncard := ncard_lt_ncard
    ((inter_subset_inter_right S (Iio_subset_Iio hzy)).ssubset_of_mem_notMem
      ⟨hz, lt_of_le_of_ne hzy fun h => hyS (h ▸ hz)⟩ fun h => lt_irrefl z h.2) (hS.inter_of_left _)
  omega

/-- A convex condition that is imposed only in one case is convex. -/
theorem convex_imp {p : Prop} {S : Set ℝ} (hS : p → Convex ℝ S) : Convex ℝ {x | p → x ∈ S} :=
  fun _ hx _ hy _ _ ha hb hab hp => hS hp (hx hp) (hy hp) ha hb hab

variable {j k : ℕ} {T : Set ℂ} {P : List ℂ} {w : List Entry}

namespace IsPlotted

/-- Between the horizontal edges of the outer rectangle the points of the continued curve lie
strictly between the vertical ones. -/
theorem row_subset_Ioo (h : IsPlotted j k T P w) {y : ℝ} (hy : y ∈ Ioo (-(1 / 2) : ℝ) (j + 3 / 2)) :
    row (T ∪ rays j k) y ⊆ Ioo (-(1 / 2) : ℝ) (((j : ℝ) + 2) * (k + 1) - 1 / 2) := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hi : ∀ x : ℝ, (∃ i : ℕ, 1 ≤ i ∧ i ≤ j ∧ x = i) →
      x ∈ Ioo (-(1 / 2) : ℝ) (((j : ℝ) + 2) * (k + 1) - 1 / 2) := by
    rintro _ ⟨i, h1, h2, rfl⟩
    have h1' : (1 : ℝ) ≤ i := by exact_mod_cast h1
    have h2' : (i : ℝ) ≤ j := by exact_mod_cast h2
    constructor <;> nlinarith
  rintro x (hx | ⟨hx, -⟩ | ⟨-, hx | hx⟩)
  · by_cases hm : (⟨x, y⟩ : ℂ) ∈ annulusMarks j k
    · rcases mem_annulusMarks.1 hm with ⟨h1, -⟩ | ⟨-, h1 | h1⟩
      · exact hi x h1
      · exact absurd h1 hy.1.ne'
      · exact absurd h1 hy.2.ne
    · exact (mem_Ioo_of_notMem_frontier (h.subset_annulus hx) (h.notMem_frontier hx hm)).1
  · exact hi x hx
  · exact absurd hx (not_le.2 hy.1)
  · exact absurd hx (not_le.2 hy.2)

/-- At the heights of the hole there are `j` points between its left and its right edge. -/
theorem ncard_row_inter_Iic (h : IsPlotted j k T P w) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    (row (T ∪ rays j k) y ∩ Iic ((j : ℝ) + 1)).ncard =
      (row (T ∪ rays j k) y ∩ Iio 0).ncard + j := by
  obtain ⟨a, ha⟩ := h.exists_isDrawn
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have h1 : row (T ∪ rays j k) y ∩ Iic ((j : ℝ) + 1) =
      (row (T ∪ rays j k) y ∩ Iio 0) ∪ ((↑) : ℕ → ℝ) '' Icc 1 j := by
    ext x
    constructor
    · rintro ⟨hx, hxj⟩
      rcases h.re_cases hx hy with h1 | ⟨i, h1, h2, h3⟩ | h1
      · exact Or.inl ⟨hx, h1⟩
      · exact Or.inr ⟨i, ⟨h1, h2⟩, h3.symm⟩
      · exact absurd hxj (not_le.2 h1)
    · rintro (⟨hx, hx0⟩ | ⟨i, ⟨h1, h2⟩, rfl⟩)
      · exact ⟨hx, (lt_of_lt_of_le (mem_Iio.1 hx0) (by linarith)).le⟩
      · have h2' : (i : ℝ) ≤ j := by exact_mod_cast h2
        exact ⟨Or.inr (Or.inl ⟨⟨i, h1, h2, rfl⟩, hy⟩), h2'.trans (by linarith)⟩
  rw [h1, ncard_union_eq _ ((ha.finite_row _).inter_of_left _) ((finite_Icc 1 j).image _),
    ncard_image_of_injective _ Nat.cast_injective]
  · congr 1
    rw [ncard_eq_toFinset_card']
    simp
  · rw [disjoint_left]
    rintro _ ⟨-, hx⟩ ⟨i, -, rfl⟩
    exact absurd (mem_Iio.1 hx) (not_lt.2 (Nat.cast_nonneg i))

/-- The number of strings at the heights of two consecutive slices. -/
theorem ncard_row_of_pair {P₁ P₂ : List ℂ} {p p' : ℂ} {u v : List Entry} {g g' : Entry}
    (h : IsPlotted j k T (P₁ ++ p :: p' :: P₂) (u ++ g :: g' :: v)) (hlen : P₁.length = u.length)
    {s : Bool} {c : ℕ} (hu : Valid s k u c) {y : ℝ} (h₁ : ∀ q ∈ P₁, y < q.im)
    (h₂ : ∀ q ∈ P₂, q.im < y) : ((row (T ∪ rays j k) y).ncard : ℤ) =
      c + jump g (y - p.im) + jump g' (y - p'.im) := by
  have h1 := h.ncard_row_eq y
  rw [sum_get_getD (fun g p => jump g (y - p.im)) _ _ h.showsAt.length_eq,
    List.zipWith_append hlen.symm, List.sum_append, List.zipWith_cons_cons, List.zipWith_cons_cons,
    List.sum_cons, List.sum_cons] at h1
  have h2 := add_sum_zipWith_jump hlen hu h₁
  have h3 : (List.zipWith (fun g (p : ℂ) => jump g (y - p.im)) v P₂).sum = 0 := by
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hx
    rw [List.getElem_zipWith]
    exact jump_of_pos _ (sub_pos.2 (h₂ _ (List.getElem_mem _)))
  omega

end IsPlotted

/-- The change at a slice is at least the loss of all strings on its upper side. -/
theorem neg_top_le_jump (g : Entry) (u : ℝ) : -(g.top : ℤ) ≤ jump g u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rw [jump_of_neg g hu]
    omega
  · rcases g with ⟨n, (_ | _) | x⟩ <;> simp [jump, turnCount, Slice.top]
  · rw [jump_of_pos g hu]
    omega

/-- The entries of two lists at one place belong to two consecutive slices, or the place is before
or after them. -/
theorem getD_cases {P₁ P₂ : List ℂ} {p p' : ℂ} {u v : List Entry} {g g' : Entry}
    (hlen : P₁.length = u.length) (hlen' : P₂.length = v.length)
    (i : Fin (u ++ g :: g' :: v).length) :
    (P₁ ++ p :: p' :: P₂).getD i 0 ∈ P₁ ∨ (P₁ ++ p :: p' :: P₂).getD i 0 ∈ P₂ ∨
      ((P₁ ++ p :: p' :: P₂).getD i 0 = p ∧ (u ++ g :: g' :: v).get i = g) ∨
      ((P₁ ++ p :: p' :: P₂).getD i 0 = p' ∧ (u ++ g :: g' :: v).get i = g') := by
  obtain ⟨i, hi⟩ := i
  dsimp only
  rcases lt_or_ge i u.length with h | h
  · rw [List.getD_append _ _ _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    exact Or.inl (List.getElem_mem _)
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [List.getD_append_right _ _ _ _ (by simp [hlen]), List.get_eq_getElem,
      List.getElem_append_right (by simp)]
    simp only [List.length_append, List.length_cons] at hi
    have hm : u.length + m - P₁.length = m := by omega
    simp only [hm, add_tsub_cancel_left]
    rcases m with _ | _ | m
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · refine Or.inr (Or.inl ?_)
      rw [List.getD_cons_succ, List.getD_cons_succ, List.getD_eq_getElem _ _ (by omega)]
      exact List.getElem_mem _

/-- The first of two consecutive slices has a place in the lists. -/
theorem exists_getD_eq {P₁ P₂ : List ℂ} {p : ℂ} {u v : List Entry} {g : Entry}
    (hlen : P₁.length = u.length) :
    ∃ i : Fin (u ++ g :: v).length, (P₁ ++ p :: P₂).getD i 0 = p ∧ (u ++ g :: v).get i = g :=
  ⟨⟨u.length, by simp⟩, by simp [← hlen], by simp⟩

/-- The change at a cup or cap, at its height. -/
theorem jump_zero_add_top_pos {g : Entry} (hg : g.2.isLeft) : 0 < jump g 0 + g.top := by
  rcases g with ⟨n, (_ | _) | x⟩
  · simp [jump, turnCount, Slice.top]
  · simp [jump, turnCount, Slice.top]
  · simp at hg

section Pair

variable {P₁ P₂ : List ℂ} {p p' : ℂ} {u v : List Entry} {g g' : Entry} {y₀ y₁ : ℝ} {d : ℕ}
  (h : IsPlotted j k T (P₁ ++ p :: p' :: P₂) (u ++ g :: g' :: v)) (hlen : P₁.length = u.length)
  (hd : g'.pos = g.pos + g.bot + d) (h₁ : ∀ q ∈ P₁, y₁ < q.im)
  (h₂ : ∀ q ∈ P₂, q.im < y₀)
include h hlen hd h₁ h₂

/-- A point between the two slices stays between them when its height changes a little. -/
theorem IsPlotted.eventually_ncard_of_pair {y x : ℝ} (hy : y ∈ Icc y₀ y₁)
    (hx : x ∉ row (T ∪ rays j k) y)
    (hc : ((row (T ∪ rays j k) y ∩ Iio x).ncard : ℤ) =
      g.pos + g.top + d + jump g (y - p.im)) :
    ∀ᶠ y' in 𝓝 y, x ∉ row (T ∪ rays j k) y' ∧ ((row (T ∪ rays j k) y' ∩ Iio x).ncard : ℤ) =
      g.pos + g.top + d + jump g (y' - p.im) := by
  obtain ⟨a, ha⟩ := h.exists_isDrawn
  have hlen' : P₂.length = v.length := by
    have := h.showsAt.length_eq
    simp only [List.length_append, List.length_cons] at this
    omega
  have hpp' : p'.im < p.im := by
    have h3 := (List.pairwise_append.1 h.pairwise).2.1
    exact (List.pairwise_cons.1 h3).1 p' List.mem_cons_self
  have hmem : ∀ᶠ q : ℝ × ℝ in 𝓝 (y, x), q.2 ∉ row (T ∪ rays j k) q.1 :=
    eventually_mk_swap (ha.isClosed.isOpen_compl.mem_nhds hx)
  have hxy : ∀ᶠ y' in 𝓝 y, x ∉ row (T ∪ rays j k) y' :=
    (Continuous.prodMk_left x).continuousAt.eventually hmem
  by_cases hq : ∃ i : Turn (u ++ g :: g' :: v), ((P₁ ++ p :: p' :: P₂).getD i.1 0).im = y ∧
      ((P₁ ++ p :: p' :: P₂).getD i.1 0).re < x
  · obtain ⟨i, rfl, hlt⟩ := hq
    have h3 := ha.eventually_ncard_add_one i (m := fun _ => x) continuousAt_const hlt
      (hmem.mono fun q hq _ => hq)
    have hrank := (h.showsAt_getD i.1).rank_union_rays h.subset_annulus
    have h4 : rank (T ∪ rays j k) ((P₁ ++ p :: p' :: P₂).getD i.1 0) <
        (row (T ∪ rays j k) ((P₁ ++ p :: p' :: P₂).getD i.1 0).im ∩ Iio x).ncard :=
      ncard_lt_ncard ((inter_subset_inter_right _ (Iio_subset_Iio hlt.le)).ssubset_of_mem_notMem
        ⟨ha.mem i, hlt⟩ fun h => lt_irrefl _ (mem_Iio.1 h.2)) ((ha.finite_row _).inter_of_left _)
    rcases getD_cases (p := p) (p' := p') (g := g) (g' := g') hlen hlen' i.1 with
      h5 | h5 | ⟨h5, h6⟩ | ⟨h5, h6⟩
    · exact absurd hy.2 (not_le.2 (h₁ _ h5))
    · exact absurd hy.1 (not_le.2 (h₂ _ h5))
    · filter_upwards [hxy, h3] with y' h7 h8
      refine ⟨h7, ?_⟩
      have h9 := jump_sub_jump_zero i (y' - ((P₁ ++ p :: p' :: P₂).getD i.1 0).im)
      rw [h6] at h9
      rw [h5] at h8 h9 hc
      rw [sub_self] at hc
      have h10 := h8.2
      omega
    · rw [hrank, h6] at h4
      rw [h5, jump_of_neg g (sub_neg.2 hpp')] at hc
      rw [h5] at h4
      omega
  · have h3 := ha.eventually_ncard (y₀ := y) (m := fun _ => x) continuousAt_const
      (fun i hi => not_lt.1 fun hlt => hq ⟨i, hi, hlt⟩) (hmem.mono fun q hq _ => hq)
    have h4 : ∀ᶠ y' in 𝓝 y, jump g (y' - p.im) = jump g (y - p.im) := by
      by_cases hyp : y = p.im
      · subst hyp
        by_cases hg : g.2.isLeft
        · obtain ⟨i, hi, hig⟩ := exists_getD_eq (P₂ := p' :: P₂) (p := p) (v := g' :: v) (g := g)
            hlen
          have h5 : x ≤ p.re := not_lt.1 fun hlt => hq ⟨⟨i, by rw [hig]; exact hg⟩, by rw [hi],
            by rw [hi]; exact hlt⟩
          have hrank := (h.showsAt_getD i).rank_union_rays h.subset_annulus
          rw [hi, hig] at hrank
          have h6 : (row (T ∪ rays j k) p.im ∩ Iio x).ncard ≤ g.pos := hrank ▸ ncard_le_ncard
            (inter_subset_inter_right _ (Iio_subset_Iio h5)) ((ha.finite_row _).inter_of_left _)
          have h7 := jump_zero_add_top_pos hg
          rw [sub_self] at hc
          omega
        · obtain ⟨n, b | b⟩ := g
          · exact absurd rfl hg
          · exact Eventually.of_forall fun _ => rfl
      · exact eventually_jump_eq g hyp
    filter_upwards [hxy, h3, h4] with y' h5 h6 h7
    exact ⟨h5, by rw [h6.2, hc, h7]⟩

/-- At every height there are points between the two slices, beside the hole if one of them is the
hole. -/
theorem IsPlotted.exists_between {s : Bool} (hw : Valid s k (u ++ g :: g' :: v) k)
    (h0 : -(1 / 2) < y₀) (h1 : y₁ < j + 3 / 2) (y : ℝ) :
    ∃ x ∈ Ioo (-(1 / 2) : ℝ) (((j : ℝ) + 2) * (k + 1) - 1 / 2),
      (y ∈ Icc y₀ y₁ → x ∉ row (T ∪ rays j k) y ∧ ((row (T ∪ rays j k) y ∩ Iio x).ncard : ℤ) =
        g.pos + g.top + d + jump g (y - p.im)) ∧
      (g.2.isRight → y ∈ Icc (0 : ℝ) 1 → (j : ℝ) + 1 < x) ∧
      (g'.2.isRight → y ∈ Icc (0 : ℝ) 1 → x < 0) := by
  obtain ⟨a, ha⟩ := h.exists_isDrawn
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hR : (j : ℝ) + 1 < ((j : ℝ) + 2) * (k + 1) - 1 / 2 := by nlinarith
  have hpp' : p'.im < p.im := by
    have h3 := (List.pairwise_append.1 h.pairwise).2.1
    exact (List.pairwise_cons.1 h3).1 p' List.mem_cons_self
  obtain ⟨hg, hg'⟩ : ShowsAt j k T p g ∧ ShowsAt j k T p' g' := by
    have h3 := List.forall₂_drop_append _ _ _ h.showsAt
    rw [← hlen, List.drop_left] at h3
    obtain - | ⟨h4, - | ⟨h5, -⟩⟩ := h3
    exact ⟨h4, h5⟩
  have hhole : ∀ {q : ℂ} {f : Entry}, ShowsAt j k T q f → f.2.isRight →
      q = ⟨0, 1 / 2⟩ ∧ f.top = j ∧ f.bot = j := by
    rintro q ⟨n, f⟩ ⟨-, ⟨b, -, rfl, -⟩ | ⟨⟨x, rfl⟩, rfl⟩⟩ hf
    · simp at hf
    · exact ⟨rfl, rfl, rfl⟩
  obtain ⟨c, hu, hfit, hfit'⟩ := hw.of_append
  have htop := hfit.pos_add_top_le
  have htop' := hfit'.1.pos_add_top_le
  obtain ⟨l, r, hlr, hl, hr, hgl, hgr, hcount⟩ : ∃ l r : ℝ, l < r ∧ -(1 / 2) ≤ l ∧
      r ≤ ((j : ℝ) + 2) * (k + 1) - 1 / 2 ∧ (g.2.isRight → y ∈ Icc (0 : ℝ) 1 → (j : ℝ) + 1 ≤ l) ∧
      (g'.2.isRight → y ∈ Icc (0 : ℝ) 1 → r ≤ 0) ∧ (y ∈ Icc y₀ y₁ →
        ((row (T ∪ rays j k) y ∩ Iic l).ncard : ℤ) ≤ g.pos + g.top + d + jump g (y - p.im) ∧
        g.pos + g.top + d + jump g (y - p.im) ≤ (row (T ∪ rays j k) y ∩ Iio r).ncard) := by
    have hjump : -(g.top : ℤ) ≤ jump g (y - p.im) := neg_top_le_jump g _
    have hsub : y ∈ Icc y₀ y₁ → row (T ∪ rays j k) y ∩ Iic (-(1 / 2)) = ∅ ∧
        row (T ∪ rays j k) y ∩ Iio (((j : ℝ) + 2) * (k + 1) - 1 / 2) = row (T ∪ rays j k) y := by
      intro hy
      have h3 := h.row_subset_Ioo ⟨h0.trans_le hy.1, hy.2.trans_lt h1⟩
      exact ⟨eq_empty_of_forall_notMem fun x hx => not_le.2 (h3 hx.1).1 hx.2,
        inter_eq_left.2 fun x hx => (h3 hx).2⟩
    have hle : y ∈ Icc y₀ y₁ → g.pos + g.top + d + jump g (y - p.im) ≤
        ((row (T ∪ rays j k) y).ncard : ℤ) := by
      intro hy
      rw [h.ncard_row_of_pair hlen hu (fun q hq => hy.2.trans_lt (h₁ q hq))
        fun q hq => (h₂ q hq).trans_le hy.1]
      have h3 := neg_top_le_jump g' (y - p'.im)
      omega
    by_cases hI : y ∈ Icc (0 : ℝ) 1
    · have hI' : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
      by_cases hgR : g.2.isRight
      · obtain ⟨rfl, ht, hb⟩ := hhole hg hgR
        refine ⟨j + 1, _, hR, by linarith, le_rfl, fun _ _ => le_rfl, fun hg'R _ => ?_,
          fun hy => ⟨?_, by rw [(hsub hy).2]; exact hle hy⟩⟩
        · obtain ⟨rfl, -⟩ := hhole hg' hg'R
          exact absurd hpp' (lt_irrefl _)
        · have h3 := hg.rank_union_rays h.subset_annulus
          have h4 : jump g (y - 1 / 2) = 0 := by
            obtain ⟨n, b | b⟩ := g
            · exact absurd hgR Bool.false_ne_true
            · rfl
          rw [h.ncard_row_inter_Iic hI, h.ncard_row_inter_Iio_zero hI hI',
            show (row (T ∪ rays j k) (1 / 2) ∩ Iio 0).ncard = g.pos from h3, ht, h4]
          omega
      · by_cases hg'R : g'.2.isRight
        · obtain ⟨rfl, -⟩ := hhole hg' hg'R
          refine ⟨-(1 / 2), 0, by norm_num, le_rfl, by linarith, fun h _ => absurd h hgR,
            fun _ _ => le_rfl, fun hy => ⟨by rw [(hsub hy).1, ncard_empty]; omega, ?_⟩⟩
          have h3 := hg'.rank_union_rays h.subset_annulus
          have h4 : 1 < p.im := by
            rcases hg.2 with ⟨-, -, -, -, h4, -⟩ | ⟨⟨x, hx⟩, -⟩
            · exact not_le.1 fun h5 => h4 ⟨(hI'.1.trans_lt hpp').le, h5⟩
            · exact absurd (by rw [hx]; rfl) hgR
          rw [h.ncard_row_inter_Iio_zero hI hI',
            show (row (T ∪ rays j k) (1 / 2) ∩ Iio 0).ncard = g'.pos from h3,
            jump_of_neg g (sub_neg.2 (hI.2.trans_lt h4))]
          omega
        · exact ⟨-(1 / 2), _, by linarith, le_rfl, le_rfl, fun h _ => absurd h hgR,
            fun h _ => absurd h hg'R, fun hy => ⟨by rw [(hsub hy).1, ncard_empty]; omega,
              by rw [(hsub hy).2]; exact hle hy⟩⟩
    · exact ⟨-(1 / 2), _, by linarith, le_rfl, le_rfl, fun _ h => absurd h hI,
        fun _ h => absurd h hI, fun hy => ⟨by rw [(hsub hy).1, ncard_empty]; omega,
          by rw [(hsub hy).2]; exact hle hy⟩⟩
  by_cases hy : y ∈ Icc y₀ y₁
  · obtain ⟨h3, h4⟩ := hcount hy
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (le_trans (Int.natCast_nonneg _) h3)
    rw [hn] at h3 h4
    obtain ⟨x, hx, hxS, hxn⟩ := exists_mem_Ioo_ncard (ha.finite_row y) hlr (by exact_mod_cast h3)
      (by exact_mod_cast h4)
    exact ⟨x, ⟨hl.trans_lt hx.1, hx.2.trans_le hr⟩, fun _ => ⟨hxS, by rw [hxn, hn]⟩,
      fun h5 h6 => (hgl h5 h6).trans_lt hx.1, fun h5 h6 => hx.2.trans_le (hgr h5 h6)⟩
  · obtain ⟨x, hx⟩ := _root_.exists_between hlr
    exact ⟨x, ⟨hl.trans_lt hx.1, hx.2.trans_le hr⟩, fun h => absurd h hy,
      fun h5 h6 => (hgl h5 h6).trans_lt hx.1, fun h5 h6 => hx.2.trans_le (hgr h5 h6)⟩

/-- **Separating two slices.** A smooth graph over the vertical axis runs between a slice `g` and
the next slice `g'`, which is on its right. Near their heights it does not meet the curve, with the
strings on its left that the word gives, and it runs beside the hole if one of them is the hole. -/
theorem IsPlotted.exists_separation {s : Bool} (hw : Valid s k (u ++ g :: g' :: v) k)
    (h0 : -(1 / 2) < y₀) (h1 : y₁ < j + 3 / 2) :
    ∃ c : ℝ → ℝ, ContDiff ℝ ∞ c ∧
      (∀ y, c y ∈ Ioo (-(1 / 2) : ℝ) (((j : ℝ) + 2) * (k + 1) - 1 / 2)) ∧
      (∀ y ∈ Icc y₀ y₁, c y ∉ row (T ∪ rays j k) y ∧
        ((row (T ∪ rays j k) y ∩ Iio (c y)).ncard : ℤ) =
          g.pos + g.top + d + jump g (y - p.im)) ∧
      (g.2.isRight → ∀ y ∈ Icc (0 : ℝ) 1, (j : ℝ) + 1 < c y) ∧
      (g'.2.isRight → ∀ y ∈ Icc (0 : ℝ) 1, c y < 0) := by
  obtain ⟨a, ha⟩ := h.exists_isDrawn
  have hI : ∀ {a b y : ℝ}, y ∉ Icc a b → ∀ᶠ y' in 𝓝 y, y' ∉ Icc a b := fun hy =>
    isClosed_Icc.isOpen_compl.mem_nhds hy
  let t : ℝ → Set ℝ := fun y => {x | x ∈ Ioo (-(1 / 2) : ℝ) (((j : ℝ) + 2) * (k + 1) - 1 / 2) ∧
    (y ∈ Icc y₀ y₁ → x ∉ row (T ∪ rays j k) y ∧ ((row (T ∪ rays j k) y ∩ Iio x).ncard : ℤ) =
      g.pos + g.top + d + jump g (y - p.im)) ∧
    (g.2.isRight → y ∈ Icc (0 : ℝ) 1 → (j : ℝ) + 1 < x) ∧
    (g'.2.isRight → y ∈ Icc (0 : ℝ) 1 → x < 0)}
  have ht : ∀ y, Convex ℝ (t y) := fun y =>
    (convex_Ioo _ _).inter ((convex_imp fun _ => convex_ncard_inter_Iio (ha.finite_row y) _).inter
      ((convex_imp fun _ => convex_imp fun _ => convex_Ioi _).inter
        (convex_imp fun _ => convex_imp fun _ => convex_Iio _)))
  have hloc : ∀ y, ∃ U ∈ 𝓝 y, ∃ g : ℝ → ℝ, ContDiffOn ℝ ∞ g U ∧ ∀ y' ∈ U, g y' ∈ t y' := by
    intro y
    obtain ⟨x, hx, h3, h4, h5⟩ := h.exists_between hlen hd h₁ h₂ hw h0 h1 y
    refine ⟨{y' | x ∈ t y'}, ?_, fun _ => x, contDiffOn_const, fun _ h => h⟩
    have h6 : ∀ᶠ y' in 𝓝 y, y' ∈ Icc y₀ y₁ → x ∉ row (T ∪ rays j k) y' ∧
        ((row (T ∪ rays j k) y' ∩ Iio x).ncard : ℤ) =
          g.pos + g.top + d + jump g (y' - p.im) := by
      by_cases hy : y ∈ Icc y₀ y₁
      · exact (h.eventually_ncard_of_pair hlen hd h₁ h₂ hy (h3 hy).1 (h3 hy).2).mono fun _ h _ => h
      · exact (hI hy).mono fun _ h h' => absurd h' h
    by_cases hy : y ∈ Icc (0 : ℝ) 1
    · filter_upwards [h6] with y' h7
      exact ⟨hx, h7, fun h8 _ => h4 h8 hy, fun h8 _ => h5 h8 hy⟩
    · filter_upwards [h6, hI hy] with y' h7 h8
      exact ⟨hx, h7, fun _ h => absurd h h8, fun _ h => absurd h h8⟩
  obtain ⟨c, hc, hct⟩ := exists_contDiff_forall_mem_convex_of_local ht hloc
  exact ⟨c, hc, fun y => (hct y).1, fun y hy => (hct y).2.1 hy,
    fun hg y hy => (hct y).2.2.1 hg hy, fun hg y hy => (hct y).2.2.2 hg hy⟩

end Pair

end ComparisonTheorems.AnnularIsotopy
