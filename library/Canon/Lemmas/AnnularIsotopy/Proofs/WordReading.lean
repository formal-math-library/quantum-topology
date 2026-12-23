/-
Annular tangles in general position are read as words of cups and caps.
-/
import Canon.Lemmas.AnnularIsotopy.Proofs.MorsePosition
import Canon.Lemmas.AnnularIsotopy.Proofs.ShadingCount
import Canon.Lemmas.ComparisonTheorems.AnnularIsotopy.RowCount
import Canon.Lemmas.Reidemeister.PatternFold

/-!
# Reading a tangle in general position

A tangle whose horizontal points are turning points at different heights, above or below the hole,
is read from top to bottom as a word of cups and caps.

## Main results

* `ComparisonTheorems.AnnularIsotopy.GeometricTangle.exists_realizes_of_isTurningAt`
-/

open Set Filter Topology AnnularTL HigherBord PlanarAlgebra PlanarAlgebraB TangleB
open scoped ContDiff

namespace ComparisonTheorems.AnnularIsotopy

/-! ### Valid words -/

/-- The change of the number of strings at a cap or a cup. -/
def gain (g : ℕ × Bool) : ℤ :=
  if g.2 then 2 else -2

/-- A list of cups and caps fits between two rows when there are enough strings at each of them. -/
theorem plainValid_of_forall {l : List (ℕ × Bool)} {m n : ℕ}
    (h : ∀ u g v, l = u ++ g :: v → (g.1 : ℤ) + (if g.2 then 0 else 2) ≤ m + (u.map gain).sum)
    (hn : (m : ℤ) + (l.map gain).sum = n) : PlainValid m l n := by
  induction l generalizing m with
  | nil =>
    have h1 : m = n := by simpa using hn
    exact h1
  | cons g l ih =>
    have h1 := h [] g l rfl
    have key : ∀ m' : ℕ, (m' : ℤ) = m + gain g → PlainValid m' l n := fun m' hm' =>
      ih (fun u g' v hl => by
        have h2 := h (g :: u) g' v (by rw [hl, List.cons_append])
        rw [List.map_cons, List.sum_cons] at h2
        linarith) (by
        rw [List.map_cons, List.sum_cons] at hn
        linarith)
    obtain ⟨p, _ | _⟩ := g
    · have h2 : p + 2 ≤ m := by
        simp at h1
        omega
      exact ⟨h2, key (m - 2 + 0) (by simp [gain]; omega)⟩
    · have h2 : p ≤ m := by simpa using h1
      exact ⟨h2, key (m - 0 + 2) (by simp [gain])⟩

/-! ### The number of strings at the height of a slice -/

variable {j k : ℕ} {T : Set ℂ}

/-- The sum of the changes at slices that all lie above a height. -/
theorem sum_zipWith_jump_of_lt {y : ℝ} : ∀ {w : List Entry} {P : List ℂ}, P.length = w.length →
    (∀ p ∈ P, y < p.im) → (List.zipWith (fun g (p : ℂ) => jump g (y - p.im)) w P).sum =
      (w.map fun g => (g.bot : ℤ) - g.top).sum
  | [], [], _, _ => rfl
  | g :: w, p :: P, h, hP => by
    rw [List.zipWith_cons_cons, List.sum_cons, List.map_cons, List.sum_cons,
      jump_of_neg g (sub_neg.2 (hP p List.mem_cons_self)),
      sum_zipWith_jump_of_lt (by simpa using h) fun p hp => hP p (List.mem_cons_of_mem _ hp)]

/-- The number of strings at the height of a slice, from the slices above it. -/
theorem IsPlotted.ncard_row_im {w w' : List Entry} {P P' : List ℂ} {g : Entry} {p : ℂ}
    (h : IsPlotted j k T (P ++ p :: P') (w ++ g :: w')) (hlen : P.length = w.length) :
    ((row (T ∪ rays j k) p.im).ncard : ℤ) =
      k + (w.map fun g => (g.bot : ℤ) - g.top).sum + jump g 0 := by
  obtain ⟨-, h1, h2⟩ := List.pairwise_append.1 h.pairwise
  have h3 : (List.zipWith (fun g (q : ℂ) => jump g (p.im - q.im)) w' P').sum = 0 := by
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hx
    rw [List.getElem_zipWith]
    exact jump_of_pos _ (sub_pos.2 ((List.pairwise_cons.1 h1).1 _ (List.getElem_mem _)))
  rw [h.ncard_row_eq, sum_get_getD (fun g q => jump g (p.im - q.im)) _ _ h.showsAt.length_eq,
    List.zipWith_append hlen.symm, List.sum_append, List.zipWith_cons_cons, List.sum_cons, h3,
    sub_self, sum_zipWith_jump_of_lt hlen fun q hq => h2 q hq p List.mem_cons_self]
  ring

/-- At a cup or cap there are enough strings. -/
theorem IsPlotted.pos_add_le {w w' : List Entry} {P P' : List ℂ} {g : ℕ × Bool} {p : ℂ}
    (h : IsPlotted j k T (P ++ p :: P') (w ++ plainSlice g :: w')) (hlen : P.length = w.length)
    (hpT : p ∈ T) (hp : ShowsAt j k T p (plainSlice g)) :
    (g.1 : ℤ) + (if g.2 then 0 else 2) ≤ k + (w.map fun g => (g.bot : ℤ) - g.top).sum := by
  obtain ⟨a, ha⟩ := h.exists_isDrawn
  have hpX : p.re ∈ row (T ∪ rays j k) p.im := mem_row.2 (Or.inl hpT)
  have h1 : rank (T ∪ rays j k) p < (row (T ∪ rays j k) p.im).ncard :=
    ncard_lt_ncard (inter_subset_left.ssubset_of_mem_notMem hpX fun h => lt_irrefl p.re h.2)
      (ha.finite_row _)
  rw [hp.rank_union_rays h.subset_annulus] at h1
  have h2 := h.ncard_row_im hlen
  have h3 : jump (plainSlice g : Entry) 0 = if g.2 then 1 else -1 := by
    obtain ⟨n, _ | _⟩ := g <;> simp [jump, plainSlice, turnCount]
  have h4 : (plainSlice g : Entry).pos = g.1 := rfl
  rw [h3] at h2
  rw [h4] at h1
  split_ifs at h2 ⊢ <;> omega

/-- The number of points of a curve at some height in a set of abscissas. -/
theorem encard_setOf_im_eq {X : Set ℂ} {y : ℝ} (h : (row X y).Finite) (I : Set ℝ) :
    {z ∈ X | z.im = y ∧ z.re ∈ I}.encard = (row X y ∩ I).ncard := by
  have h1 : row X y ∩ I = Complex.re '' {z ∈ X | z.im = y ∧ z.re ∈ I} := by
    ext x
    constructor
    · rintro ⟨hx, hxI⟩
      exact ⟨⟨x, y⟩, ⟨hx, rfl, hxI⟩, rfl⟩
    · rintro ⟨z, ⟨hz, him, hzI⟩, rfl⟩
      exact ⟨by rw [mem_row, ← him]; exact hz, hzI⟩
  have h2 : InjOn Complex.re {z ∈ X | z.im = y ∧ z.re ∈ I} := fun z hz z' hz' he =>
    Complex.ext he (hz.2.1.trans hz'.2.1.symm)
  rw [(h.inter_of_left I).cast_ncard_eq, h1, h2.encard_image]

/-- At the heights of the hole the points of the continued curve are on the left of the hole, over
its marked points, or on its right. -/
theorem IsPlotted.ncard_row_beside {w : List Entry} {P : List ℂ} (h : IsPlotted j k T P w) {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) : (row (T ∪ rays j k) y).ncard =
      (row T y ∩ Iio 0).ncard + j + (row T y ∩ Ioi ((j : ℝ) + 1)).ncard := by
  obtain ⟨a, ha⟩ := h.exists_isDrawn
  have hfin : (row T y).Finite := (ha.finite_row y).subset fun x hx => Or.inl hx
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hray : ∀ x, (⟨x, y⟩ : ℂ) ∈ rays j k ↔ ∃ i : ℕ, 1 ≤ i ∧ i ≤ j ∧ x = i := fun x => by
    constructor
    · rintro (⟨h1, -⟩ | ⟨-, h1 | h1⟩)
      · exact h1
      · linarith [hy.1, show y ≤ -(1 / 2) from h1]
      · linarith [hy.2, show (j : ℝ) + 3 / 2 ≤ y from h1]
    · exact fun h1 => Or.inl ⟨h1, hy⟩
  have h1 : row (T ∪ rays j k) y =
      (row T y ∩ Iio 0 ∪ ((↑) : ℕ → ℝ) '' Icc 1 j) ∪ row T y ∩ Ioi ((j : ℝ) + 1) := by
    ext x
    constructor
    · intro hx
      have hx' : ∀ i : ℕ, 1 ≤ i → i ≤ j → x = i → 0 < x ∧ x < j + 1 := fun i h1 h2 h3 => by
        have h1' : (1 : ℝ) ≤ i := by exact_mod_cast h1
        have h2' : (i : ℝ) ≤ j := by exact_mod_cast h2
        rw [h3]
        constructor <;> linarith
      have hxT : ¬(0 < x ∧ x < j + 1) → x ∈ row T y := fun hn => hx.resolve_right fun hr => by
        obtain ⟨i, h1, h2, h3⟩ := (hray x).1 hr
        exact hn (hx' i h1 h2 h3)
      rcases h.re_cases hx hy with h1 | ⟨i, h1, h2, h3⟩ | h1
      · exact Or.inl (Or.inl ⟨hxT fun h2 => lt_asymm h2.1 h1, h1⟩)
      · exact Or.inl (Or.inr ⟨i, ⟨h1, h2⟩, h3.symm⟩)
      · exact Or.inr ⟨hxT fun h2 => lt_asymm h2.2 h1, h1⟩
    · rintro ((hx | ⟨i, hi, rfl⟩) | hx)
      · exact Or.inl hx.1
      · exact Or.inr ((hray _).2 ⟨i, hi.1, hi.2, rfl⟩)
      · exact Or.inl hx.1
  have h2 : (((↑) : ℕ → ℝ) '' Icc 1 j).ncard = j := by
    rw [ncard_image_of_injective _ Nat.cast_injective, ← Finset.coe_Icc, ncard_coe_finset,
      Nat.card_Icc, Nat.add_sub_cancel]
  rw [h1, ncard_union_eq ?_ ((hfin.inter_of_left _).union ((finite_Icc 1 j).image _))
    (hfin.inter_of_left _), ncard_union_eq ?_ (hfin.inter_of_left _) ((finite_Icc 1 j).image _), h2]
  · refine disjoint_left.2 fun x hx => ?_
    rintro ⟨i, -, rfl⟩
    exact absurd (mem_Iio.1 hx.2) (not_lt.2 (Nat.cast_nonneg i))
  · refine disjoint_left.2 fun x hx hx' => ?_
    have h3 := mem_Ioi.1 hx'.2
    rcases hx with hx | ⟨i, hi, rfl⟩
    · linarith [mem_Iio.1 hx.2]
    · have h4 : (i : ℝ) ≤ j := by exact_mod_cast hi.2
      linarith

/-- The numbers of points on the two sides of the hole are the same at all heights of the hole. -/
theorem IsPlotted.ncard_sides {w : List Entry} {P : List ℂ} (h : IsPlotted j k T P w) {y y' : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) (hy' : y' ∈ Icc (0 : ℝ) 1) :
    (row T y ∩ Iio 0).ncard = (row T y' ∩ Iio 0).ncard ∧
      (row T y ∩ Ioi ((j : ℝ) + 1)).ncard = (row T y' ∩ Ioi ((j : ℝ) + 1)).ncard := by
  obtain ⟨a, ha⟩ := h.exists_isDrawn
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have h1 : ∀ y ∈ Icc (0 : ℝ) 1, row (T ∪ rays j k) y ∩ Iio 0 = row T y ∩ Iio 0 := fun y hy =>
    row_union_rays_inter_Iio ⟨by linarith [hy.1], by linarith [hy.2]⟩ fun _ => zero_le_one
  have h2 := h.ncard_row_inter_Iio_zero hy hy'
  rw [h1 y hy, h1 y' hy'] at h2
  have h3 : (row (T ∪ rays j k) y).ncard = (row (T ∪ rays j k) y').ncard :=
    eq_of_forall_eventually_eq (f := fun y => (row (T ∪ rays j k) y).ncard) isPreconnected_Icc
      (fun y hy => ha.eventually_ncard_row fun i hi => (h.exists_isParabolaAt i).2.1 (hi ▸ hy))
      hy hy'
  rw [h.ncard_row_beside hy, h.ncard_row_beside hy'] at h3
  exact ⟨h2, by omega⟩

/-! ### Reading the word -/

variable {a b : ShadedObj}

/-- The change at a cap or cup, from the numbers of its end points. -/
theorem bot_sub_top_plainSlice (g : ℕ × Bool) :
    ((plainSlice g : Entry).bot : ℤ) - (plainSlice g : Entry).top = gain g := by
  obtain ⟨n, _ | _⟩ := g <;> rfl

/-- The turning points of a tangle above and below the hole, from top to bottom. -/
theorem GeometricTangle.exists_lists {T : GeometricTangle a b}
    (hT : ∀ p ∈ T.curve, p.im ∈ Icc (0 : ℝ) 1 → T.IsSteepAt p)
    (hturn : ∀ p ∈ T.curve, T.IsSteepAt p ∨ T.IsTurningAt p)
    (hinj : InjOn Complex.im {p ∈ T.curve | ¬ T.IsSteepAt p}) :
    ∃ u v : List ℂ, (u ++ v).Pairwise (fun q q' => q'.im < q.im) ∧ (∀ q ∈ u, 1 < q.im) ∧
      (∀ q ∈ v, q.im < 0) ∧ ∀ q, q ∈ u ++ v ↔ q ∈ T.curve ∧ ¬ T.IsSteepAt q := by
  obtain ⟨L, hL, hLmem⟩ := Reidemeister.exists_list_pairwise_lt (finite_setOf_not_isSteepAt hturn)
    (fun p => -p.im) fun p hp q hq h => hinj hp hq (neg_injective h)
  have hL' : L.Pairwise fun q q' => q'.im < q.im := hL.imp neg_lt_neg_iff.1
  have hu : ∀ q, q ∈ L.filter (fun q => 1 < q.im) ↔ q ∈ L ∧ 1 < q.im := fun q => by simp
  have hv : ∀ q, q ∈ L.filter (fun q => q.im < 0) ↔ q ∈ L ∧ q.im < 0 := fun q => by simp
  refine ⟨L.filter fun q => 1 < q.im, L.filter fun q => q.im < 0,
    List.pairwise_append.2 ⟨hL'.filter _, hL'.filter _, fun q hq q' hq' => ?_⟩,
    fun q hq => ((hu q).1 hq).2, fun q hq => ((hv q).1 hq).2, fun q => ?_⟩
  · linarith [((hu q).1 hq).2, ((hv q').1 hq').2]
  · rw [List.mem_append, hu, hv, ← and_or_left, hLmem]
    refine and_iff_left_of_imp fun h => ?_
    by_contra h3
    rw [not_or, not_lt, not_lt] at h3
    exact h.2 (hT q h.1 ⟨h3.2, h3.1⟩)

/-- **Reading a tangle.** A tangle that is steep at the heights of the hole and turns at its other
horizontal points, at different heights, realizes a word. -/
theorem GeometricTangle.exists_realizes_of_isTurningAt (T : GeometricTangle a b)
    (hT : ∀ p ∈ T.curve, p.im ∈ Icc (0 : ℝ) 1 → T.IsSteepAt p)
    (hturn : ∀ p ∈ T.curve, T.IsSteepAt p ∨ T.IsTurningAt p)
    (hinj : InjOn Complex.im {p ∈ T.curve | ¬ T.IsSteepAt p}) :
    ∃ w : AnnularTLTangle a b, T.Realizes w := by
  obtain ⟨u, v, huv, hu, hv, hmem⟩ := exists_lists hT hturn hinj
  have hfun : ∀ q ∈ u ++ v, ∃ β : Bool, ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧
      (∀ᶠ z in 𝓝 q, z ∈ T.curve ↔ z.im = f z.re) ∧ deriv f q.re = 0 ∧
      if β then deriv (deriv f) q.re < 0 else 0 < deriv (deriv f) q.re := fun q hq => by
    obtain ⟨h1, h2⟩ := (hmem q).1 hq
    obtain ⟨f, hf, -, h0, h3, h⟩ := (hturn q h1).resolve_left h2
    rcases h3.lt_or_gt with h3 | h3
    · exact ⟨true, f, hf, h, h0, by simpa using h3⟩
    · exact ⟨false, f, hf, h, h0, by simpa using h3⟩
  choose! β hβ using hfun
  let E : ℂ → ℕ × Bool := fun q => (rank T.curve q, β q)
  have hpf : ∀ q ∈ u ++ v, q ∉ frontier (annulus a.weight b.weight) := fun q hq hf =>
    ((hmem q).1 hq).2 (T.exists_graph (T.inter_frontier.subset ⟨((hmem q).1 hq).1, hf⟩))
  have hshow : ∀ q ∈ u ++ v, ShowsAt a.weight b.weight T.curve q (plainSlice (E q)) :=
    fun q hq => by
      obtain ⟨f, hf, h, h0, h2⟩ := hβ q hq
      obtain ⟨c, hc⟩ := exists_isParabolaAt ((hmem q).1 hq).1 hf h h0 h2
      refine ⟨rfl, Or.inl ⟨β q, c, rfl, hpf q hq, fun hI => ?_, hc⟩⟩
      exact ((hmem q).1 hq).2 (hT q ((hmem q).1 hq).1 hI)
  have hplot : IsPlotted a.weight b.weight T.curve (u ++ ⟨0, 1 / 2⟩ :: v)
      (u.map (fun q => plainSlice (E q)) ++ (rank T.curve ⟨0, 1 / 2⟩,
        Sum.inr ⟨a.weight, none⟩) :: v.map fun q => plainSlice (E q)) := by
    obtain ⟨h1, h2, -⟩ := List.pairwise_append.1 huv
    refine ⟨T.isCompact, T.subset_annulus, T.inter_frontier, ?_, ?_, fun p hp hpP => ?_⟩
    · refine List.pairwise_append.2 ⟨h1, List.pairwise_cons.2 ⟨fun q hq => ?_, h2⟩,
        fun q hq q' hq' => ?_⟩
      · exact (hv q hq).trans (by norm_num)
      · rcases List.mem_cons.1 hq' with rfl | hq'
        · exact lt_trans (by norm_num) (hu q hq)
        · linarith [hu q hq, hv q' hq']
    · refine List.rel_append (R := ShowsAt a.weight b.weight T.curve) ?_ (List.Forall₂.cons ?_ ?_)
      · exact List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun q hq =>
          hshow q (List.mem_append_left _ hq))
      · exact ⟨rfl, Or.inr ⟨⟨none, rfl⟩, rfl⟩⟩
      · exact List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun q hq =>
          hshow q (List.mem_append_right _ hq))
    · by_contra hcon
      rcases List.mem_append.1 ((hmem p).2 ⟨hp, hcon⟩) with h | h
      · exact hpP (List.mem_append_left _ h)
      · exact hpP (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  obtain ⟨c, hc⟩ := hplot.exists_isDrawn
  have hfin : ∀ y, (row T.curve y).Finite := fun y => (hc.finite_row y).subset fun x hx => Or.inl hx
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  obtain ⟨n, hn⟩ : ∃ n, n = (row T.curve (1 / 2) ∩ Iio 0).ncard := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = (row T.curve (1 / 2) ∩ Ioi ((a.weight : ℝ) + 1)).ncard := ⟨_, rfl⟩
  have hsum : ∀ l : List ℂ, ((l.map fun q => (plainSlice (E q) : Entry)).map
      fun g => (g.bot : ℤ) - g.top).sum = ((l.map E).map gain).sum := fun l => by
    simp only [List.map_map]
    exact congrArg List.sum (List.map_congr_left fun q _ => bot_sub_top_plainSlice (E q))
  -- the number of strings at the heights of the hole
  have hrow : (b.weight : ℤ) + ((u.map E).map gain).sum = (n + a.weight + r : ℕ) := by
    have h1 := hplot.ncard_row_im (by simp)
    have h2 := hplot.ncard_row_beside hhalf
    rw [← hn, ← hr] at h2
    rw [hsum, h2, jump, add_zero] at h1
    exact h1.symm
  have hup : PlainValid b.weight (u.map E) (n + a.weight + r) :=
    plainValid_of_forall (fun U g V h => by
      obtain ⟨l₁, l₂, hl, rfl, h2⟩ := List.map_eq_append_iff.1 h
      obtain ⟨q, l₃, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 h2
      have hq : q ∈ u ++ v := by simp [hl]
      have h3 : IsPlotted a.weight b.weight T.curve (l₁ ++ q :: (l₃ ++ ⟨0, 1 / 2⟩ :: v))
          (l₁.map (fun q => plainSlice (E q)) ++ plainSlice (E q) ::
            (l₃.map (fun q => plainSlice (E q)) ++ (rank T.curve ⟨0, 1 / 2⟩,
              Sum.inr ⟨a.weight, none⟩) :: v.map fun q => plainSlice (E q))) := by
        simpa [hl] using hplot
      exact (h3.pos_add_le (by simp) ((hmem q).1 hq).1 (hshow q hq)).trans_eq (by rw [hsum])) hrow
  have hdown : PlainValid (n + a.weight + r) (v.map E) b.weight :=
    plainValid_of_forall (fun U g V h => by
      obtain ⟨l₁, l₂, hl, rfl, h2⟩ := List.map_eq_append_iff.1 h
      obtain ⟨q, l₃, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 h2
      have hq : q ∈ u ++ v := by simp [hl]
      have h3 : IsPlotted a.weight b.weight T.curve ((u ++ ⟨0, 1 / 2⟩ :: l₁) ++ q :: l₃)
          ((u.map (fun q => plainSlice (E q)) ++ (rank T.curve ⟨0, 1 / 2⟩,
            Sum.inr ⟨a.weight, none⟩) :: l₁.map fun q => plainSlice (E q)) ++ plainSlice (E q) ::
              l₃.map fun q => plainSlice (E q)) := by
        simpa [hl] using hplot
      refine (h3.pos_add_le (by simp) ((hmem q).1 hq).1 (hshow q hq)).trans_eq ?_
      rw [List.map_append, List.map_cons, List.sum_append, List.sum_cons, hsum, hsum, ← hrow]
      simp only [Slice.bot, Slice.top]
      ring) (by
      have h1 := hplot.ncard_row_eq (-(1 / 2))
      rw [sum_get_getD (fun g q => jump g (-(1 / 2) - q.im)) _ _ hplot.showsAt.length_eq,
        sum_zipWith_jump_of_lt hplot.showsAt.length_eq fun q hq => ?_,
        hplot.row_union_rays_of_outer (Or.inl le_rfl), List.map_append, List.map_cons,
        List.sum_append, List.sum_cons, hsum, hsum] at h1
      · have h2 : row (rays a.weight b.weight) (-(1 / 2)) =
            row (rays a.weight b.weight) (a.weight + 3 / 2) := by
          have h3 : (0 : ℝ) ≤ a.weight := Nat.cast_nonneg _
          ext x
          constructor
          · rintro (⟨-, h4, -⟩ | ⟨h4, -⟩)
            · linarith [show (0 : ℝ) ≤ -(1 / 2) from h4]
            · exact Or.inr ⟨h4, Or.inr le_rfl⟩
          · rintro (⟨-, -, h4⟩ | ⟨h4, -⟩)
            · linarith [show (a.weight : ℝ) + 3 / 2 ≤ 1 from h4]
            · exact Or.inr ⟨h4, Or.inl le_rfl⟩
        rw [h2, ncard_row_rays] at h1
        simp only [Slice.bot, Slice.top] at h1
        linarith
      · have h2 : ∀ q ∈ u ++ v, -(1 / 2) < q.im := fun q hq =>
          (mem_Ioo_of_notMem_frontier (T.subset_annulus ((hmem q).1 hq).1) (hpf q hq)).2.1
        rcases List.mem_append.1 hq with h3 | h3
        · exact h2 q (List.mem_append_left _ h3)
        · rcases List.mem_cons.1 h3 with rfl | h3
          · norm_num
          · exact h2 q (List.mem_append_right _ h3))
  have hturns : ∀ q ∈ u ++ v, TurnsAs T.curve q (E q) := fun q hq =>
    ⟨((hmem q).1 hq).1, encard_setOf_im_eq (hfin q.im) (Iio q.re), hβ q hq⟩
  refine ⟨⟨n, r, u.map E, v.map E, hup, hdown, ?_⟩, u, v, huv, hu, ?_, hv, ?_, fun p hp hpuv => ?_,
    fun y hy => ⟨?_, ?_⟩⟩
  · rw [hn]
    exact T.shade_eq_markShade (by norm_num) (fun p hp hpy => hT p hp (hpy ▸ hhalf))
      ((hfin _).inter_of_left _)
  · exact List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun q hq =>
      hturns q (List.mem_append_left _ hq))
  · exact List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun q hq =>
      hturns q (List.mem_append_right _ hq))
  · have h1 : T.IsSteepAt p := by_contra fun h => hpuv ((hmem p).2 ⟨hp.1, h⟩)
    exact h1.isSubmersiveOnAt hp.1 hp.2
  · exact (encard_setOf_im_eq (hfin y) (Iio 0)).trans
      (congrArg Nat.cast ((hplot.ncard_sides hy hhalf).1.trans hn.symm))
  · exact (encard_setOf_im_eq (hfin y) (Ioi _)).trans
      (congrArg Nat.cast ((hplot.ncard_sides hy hhalf).2.trans hr.symm))

end ComparisonTheorems.AnnularIsotopy
