/-
Two neighbouring slices of a curve in an annulus, one on the left of the other, exchange heights.
-/
import Canon.Lemmas.ComparisonTheorems.AnnularIsotopy.CutWord
import Canon.Lemmas.ComparisonTheorems.AnnularIsotopy.Separation

/-!
# Exchanging slices of a curve

If a curve in the annulus `A_{j,k}` is read as a word in which a slice lies on the left of the next
one, then an isotopy relative to the annulus carries it to a curve that is read as the word with the
two slices exchanged. A graph over the vertical axis runs between the two slices. A cup or cap on
its left moves down, together with all that is near it; if the slice on the left is the hole, then
the one on the right moves up.

## Main result

* `ComparisonTheorems.AnnularIsotopy.IsPlotted.exists_of_exchange`: the height exchange of two slices.
-/

open Set Filter Function PlanarAlgebra PlanarAlgebraB TangleB IsotopyExtension
open scoped ContDiff Topology

namespace ComparisonTheorems.AnnularIsotopy

variable {j k : ℕ} {T : Set ℂ}

/-- If the word of a curve is split at two neighbouring slices, then so is its list of points. -/
theorem IsPlotted.exists_split {P : List ℂ} {u v : List Entry} {g g' : Entry}
    (h : IsPlotted j k T P (u ++ g :: g' :: v)) :
    ∃ P₁ p p' P₂, P = P₁ ++ p :: p' :: P₂ ∧ List.Forall₂ (ShowsAt j k T) P₁ u ∧
      ShowsAt j k T p g ∧ ShowsAt j k T p' g' ∧ List.Forall₂ (ShowsAt j k T) P₂ v := by
  have h1 := List.forall₂_take_append _ _ _ h.showsAt
  have h2 := List.forall₂_drop_append _ _ _ h.showsAt
  obtain ⟨p, P', hp, h3, h4⟩ := List.forall₂_cons_right_iff.1 h2
  obtain ⟨p', P₂, hp', h5, rfl⟩ := List.forall₂_cons_right_iff.1 h3
  refine ⟨_, p, p', P₂, ?_, h1, hp, hp', h5⟩
  rw [← h4, List.take_append_drop]

/-- Every point of the list shows a slice. -/
theorem exists_showsAt {P : List ℂ} {w : List Entry} (h : List.Forall₂ (ShowsAt j k T) P w) {q : ℂ}
    (hq : q ∈ P) : ∃ g, ShowsAt j k T q g := by
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hq
  exact ⟨_, h.get hn (h.length_eq ▸ hn)⟩

/-- If the hole is in the word, then the midpoint of its left edge is in the list of points. -/
theorem exists_showsAt_hole {P : List ℂ} {w : List Entry} (h : List.Forall₂ (ShowsAt j k T) P w)
    (hole : ∃ g ∈ w, g.2.isRight) :
    (⟨0, 1 / 2⟩ : ℂ) ∈ P ∧ ∃ g : Entry, g.2.isRight ∧ ShowsAt j k T ⟨0, 1 / 2⟩ g := by
  obtain ⟨g, hg, hg2⟩ := hole
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hg
  have h1 := h.get (h.length_eq ▸ hn) hn
  have h2 := h1.eq_of_isRight hg2
  exact ⟨h2 ▸ List.get_mem _ _, _, hg2, h2 ▸ h1⟩

/-- There is room between a slice and the slices below it. -/
theorem exists_room_below {P : List ℂ} {v : List Entry} (h : List.Forall₂ (ShowsAt j k T) P v)
    (hTA : T ⊆ annulus j k) {p : ℂ} {g : Entry} (hp : ShowsAt j k T p g)
    (hlt : ∀ q ∈ P, q.im < p.im) : ∃ y, -(1 / 2) < y ∧ y < p.im - halfHeight g ∧
      (∀ q ∈ P, q.im < y) ∧ ((∃ g ∈ v, g.2.isRight) → 1 < y) := by
  have h1 : ∀ᶠ y in 𝓝[<] (p.im - halfHeight g), -(1 / 2) < y :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (hp.mem_Ioo hTA).1)
  have h2 : ∀ᶠ y in 𝓝[<] (p.im - halfHeight g), ∀ q ∈ P, q.im < y := by
    refine (eventually_all_finite P.finite_toSet).2 fun q hq => nhdsWithin_le_nhds (Ioi_mem_nhds ?_)
    obtain ⟨g', hg'⟩ := exists_showsAt h hq
    exact lt_of_le_of_lt (le_add_of_nonneg_right (halfHeight_nonneg g')) (hg'.add_lt hp (hlt q hq))
  have h3 : ∀ᶠ y in 𝓝[<] (p.im - halfHeight g), (∃ g ∈ v, g.2.isRight) → 1 < y := by
    by_cases hole : ∃ g ∈ v, g.2.isRight
    · obtain ⟨hmem, g', hg', hs⟩ := exists_showsAt_hole h hole
      have h4 := hs.add_lt hp (hlt _ hmem)
      rw [halfHeight_of_isRight hg'] at h4
      norm_num at h4
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds h4)] with y hy _ using hy
    · exact Eventually.of_forall fun y h' => absurd h' hole
  obtain ⟨y, ⟨⟨h4, h5⟩, h6⟩, h7⟩ := (((h1.and h2).and h3).and self_mem_nhdsWithin).exists
  exact ⟨y, h4, h7, h5, h6⟩

/-- There is room between a slice and the slices above it. -/
theorem exists_room_above {P : List ℂ} {v : List Entry} (h : List.Forall₂ (ShowsAt j k T) P v)
    (hTA : T ⊆ annulus j k) {p : ℂ} {g : Entry} (hp : ShowsAt j k T p g)
    (hlt : ∀ q ∈ P, p.im < q.im) : ∃ y : ℝ, y < j + 3 / 2 ∧ p.im + halfHeight g < y ∧
      (∀ q ∈ P, y < q.im) ∧ ((∃ g ∈ v, g.2.isRight) → y < 0) := by
  have h1 : ∀ᶠ y in 𝓝[>] (p.im + halfHeight g), y < (j : ℝ) + 3 / 2 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (hp.mem_Ioo hTA).2)
  have h2 : ∀ᶠ y in 𝓝[>] (p.im + halfHeight g), ∀ q ∈ P, y < q.im := by
    refine (eventually_all_finite P.finite_toSet).2 fun q hq => nhdsWithin_le_nhds (Iio_mem_nhds ?_)
    obtain ⟨g', hg'⟩ := exists_showsAt h hq
    exact lt_of_lt_of_le (hp.add_lt hg' (hlt q hq)) (sub_le_self _ (halfHeight_nonneg g'))
  have h3 : ∀ᶠ y in 𝓝[>] (p.im + halfHeight g), (∃ g ∈ v, g.2.isRight) → y < 0 := by
    by_cases hole : ∃ g ∈ v, g.2.isRight
    · obtain ⟨hmem, g', hg', hs⟩ := exists_showsAt_hole h hole
      have h4 := hp.add_lt hs (hlt _ hmem)
      rw [halfHeight_of_isRight hg'] at h4
      norm_num at h4
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h4)] with y hy _ using hy
    · exact Eventually.of_forall fun y h' => absurd h' hole
  obtain ⟨y, ⟨⟨h4, h5⟩, h6⟩, h7⟩ := (((h1.and h2).and h3).and self_mem_nhdsWithin).exists
  exact ⟨y, h4, h7, h5, h6⟩

/-- A slice with fewer points on its left than a place of the same row is on the left of it. -/
theorem ShowsAt.re_lt (hTA : T ⊆ annulus j k) {p : ℂ} {g : Entry} (h : ShowsAt j k T p g)
    (hfin : (row (T ∪ rays j k) p.im).Finite) {x : ℝ}
    (hlt : g.pos < (row (T ∪ rays j k) p.im ∩ Iio x).ncard) : p.re < x := by
  by_contra hcon
  have h1 := ncard_le_ncard (inter_subset_inter_right (row (T ∪ rays j k) p.im)
    (Iio_subset_Iio (not_lt.1 hcon))) (hfin.inter_of_left _)
  exact (hlt.trans_le h1).ne (h.rank_union_rays hTA).symm

/-- A turning point with at least as many points on its left as a place of the same row is not on
the left of it. -/
theorem ShowsAt.le_re (hTA : T ⊆ annulus j k) {p : ℂ} {g : Entry} (h : ShowsAt j k T p g)
    (hp : p ∈ T) (hfin : (row (T ∪ rays j k) p.im).Finite) {x : ℝ}
    (hle : (row (T ∪ rays j k) p.im ∩ Iio x).ncard ≤ g.pos) : x ≤ p.re := by
  by_contra hcon
  rw [← h.rank_union_rays hTA, rank, ← not_lt] at hle
  refine hle (ncard_lt_ncard ⟨inter_subset_inter_right _ (Iio_subset_Iio (not_le.1 hcon).le),
    fun h1 => ?_⟩ (hfin.inter_of_left _))
  exact lt_irrefl p.re (h1 ⟨Or.inl hp, not_le.1 hcon⟩).2

/-- **Exchanging two neighbouring slices.** A slice that lies on the left of the next one moves
below it by an isotopy relative to the annulus. -/
theorem IsPlotted.exists_exchange {P : List ℂ} {u v : List Entry} {g g' : Entry} {s : Bool} {d : ℕ}
    (h : IsPlotted j k T P (u ++ g :: g' :: v)) (hw : Valid s k (u ++ g :: g' :: v) k)
    (hd : g'.pos = g.pos + g.bot + d) (hole : ∃ x ∈ u ++ g :: g' :: v, x.2.isRight) :
    ∃ H P', IsAmbientIsotopyRel (annulus j k) H ∧
      IsPlotted j k (H 1 '' T) P' (u ++ (g.pos + g.top + d, g'.2) :: g :: v) := by
  obtain ⟨P₁, p, p', P₂, rfl, hu, hg, hg', hv⟩ := h.exists_split
  have hTA := h.subset_annulus
  obtain ⟨a, ha⟩ := h.exists_isDrawn
  have hfin := ha.finite_row
  obtain ⟨-, h4, h5⟩ := List.pairwise_append.1 h.pairwise
  obtain ⟨h6, h7⟩ := List.pairwise_cons.1 h4
  have hlt : p'.im < p.im := h6 p' List.mem_cons_self
  -- the heights between the neighbours of the two slices, and a graph between the two slices
  obtain ⟨y₀, h0, h01, h₂, hole₂⟩ := exists_room_below hv hTA hg' (List.pairwise_cons.1 h7).1
  obtain ⟨y₁, h1, h11, h₁, hole₁⟩ := exists_room_above hu hTA hg
    fun q hq => h5 q hq p List.mem_cons_self
  obtain ⟨c, hc, hcI, hcount, hcg, hcg'⟩ := h.exists_separation hu.length_eq hd h₁ h₂ hw h0 h1
  have hh := halfHeight_nonneg g
  have hh' := halfHeight_nonneg g'
  have hpK : p.im ∈ Icc y₀ y₁ := ⟨by linarith, by linarith⟩
  have hpK' : p'.im ∈ Icc y₀ y₁ := ⟨by linarith, by linarith⟩
  -- only these two slices can be at the heights of the hole
  have hI : ∀ y ∈ Icc y₀ y₁, y ∈ Icc (0 : ℝ) 1 → g.2.isRight ∨ g'.2.isRight := fun y hy hyI => by
    obtain ⟨x, hx, hx2⟩ := hole
    rcases List.mem_append.1 hx with hx | hx
    · linarith [hole₁ ⟨x, hx, hx2⟩, hy.2, hyI.1]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Or.inl hx2
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Or.inr hx2
    · linarith [hole₂ ⟨x, hx, hx2⟩, hy.1, hyI.2]
  -- the slices are on the two sides of the graph
  have hre : p.re < c p.im := by
    rcases hg.2 with ⟨b, a, hb, -⟩ | ⟨⟨x, hx⟩, rfl⟩
    · refine hg.re_lt hTA (hfin _) ?_
      have h8 := (hcount _ hpK).2
      rw [sub_self] at h8
      have h9 := jump_zero_add_top_pos (g := g) (by rw [hb]; rfl)
      omega
    · have h8 := hcg (by rw [hx]; rfl) (1 / 2) (by norm_num)
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      show (0 : ℝ) < c (1 / 2)
      linarith
  have hre' : c p'.im ≤ p'.re ∧ (p'.im ∈ Icc (0 : ℝ) 1 → c p'.im < 0) := by
    rcases hg'.2 with ⟨b, a, hb, hf, him, ha⟩ | ⟨⟨x, hx⟩, rfl⟩
    · refine ⟨hg'.le_re hTA (ha.2.2.self_of_nhds.2 (by simp [ha.2.1])) (hfin _) ?_,
        fun h => absurd h him⟩
      have h8 := (hcount _ hpK').2
      rw [jump_of_neg g (sub_neg.2 hlt)] at h8
      omega
    · have h8 := hcg' (by rw [hx]; rfl) (1 / 2) (by norm_num)
      exact ⟨h8.le, fun _ => h8⟩
  -- it suffices to find the motions of the heights on the two sides
  suffices hs : ∃ φ ψ, IsIncrDiffeo φ ∧ IsIncrDiffeo ψ ∧ (∀ t ∉ Ioo y₀ y₁, φ t = t ∧ ψ t = t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, φ t ≠ t → c t < 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ψ t ≠ t → (j : ℝ) + 1 < c t) ∧
      (∀ᶠ t in 𝓝 p.im, φ t = φ p.im + (t - p.im)) ∧
      (∀ᶠ t in 𝓝 p'.im, ψ t = ψ p'.im + (t - p'.im)) ∧ φ p.im < ψ p'.im ∧
      (g.2.isLeft → φ p.im ∉ Icc (0 : ℝ) 1) ∧ (g'.2.isLeft → ψ p'.im ∉ Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Icc y₀ y₁, t ∈ Icc (0 : ℝ) 1 → φ t = ψ p'.im → c t < 0) by
    obtain ⟨φ, ψ, hφ, hψ, hfix, hφI, hψI, hφp, hψp, hφψ, hgI, hgI', hy⟩ := hs
    have hcut : IsCut j k T c φ ψ := ⟨hc, hcI, hφ, hψ, ⟨Icc y₀ y₁, isClosed_Icc,
      fun t ht => ⟨h0.trans_le ht.1, ht.2.trans_lt h1⟩, fun t ht hT => (hcount t ht).1 (Or.inl hT),
      fun t ht => hfix t fun h => ht (Ioo_subset_Icc_self h)⟩, hφI, hψI⟩
    set y := invFun φ (ψ p'.im)
    have hφy : φ y = ψ p'.im := hφ.apply_invFun _
    have hy₀ : φ y₀ = y₀ := (hfix y₀ fun h => lt_irrefl _ h.1).1
    have hy₁ : φ y₁ = y₁ ∧ ψ y₁ = y₁ := hfix y₁ fun h => lt_irrefl _ h.2
    have h8 : y₀ < φ p.im := hy₀ ▸ hφ.strictMono (show y₀ < p.im by linarith)
    have h9 : ψ p'.im < y₁ := hy₁.2 ▸ hψ.strictMono (show p'.im < y₁ by linarith)
    have h10 : p.im < y := hφ.strictMono.lt_iff_lt.1 (hφy ▸ hφψ)
    have h11 : y < y₁ := hφ.strictMono.lt_iff_lt.1 (by rw [hφy, hy₁.1]; exact h9)
    have hyK : y ∈ Icc y₀ y₁ := ⟨by linarith, h11.le⟩
    refine h.exists_exchange_of_isCut hu.length_eq hcut hre hre'.1 (fun q hq => ?_) hφp hψp hφψ
      (fun q hq => h9.trans (h₁ q hq)) (fun q hq => (h₂ q hq).trans h8) hgI hgI' ?_
    · rcases List.mem_append.1 hq with hq | hq
      · filter_upwards [Ioi_mem_nhds (h₁ q hq)] with t ht using hfix t fun h => lt_asymm ht h.2
      · filter_upwards [Iio_mem_nhds (h₂ q hq)] with t ht using hfix t fun h => lt_asymm ht h.1
    · have h12 := (hcount _ hpK').2
      have h13 := (hcount _ hyK).2
      rw [row_union_rays_inter_Iio ⟨h0.trans_le hpK'.1, hpK'.2.trans_lt h1⟩
        fun hI => (hre'.2 hI).le.trans zero_le_one, jump_of_neg g (sub_neg.2 hlt)] at h12
      rw [row_union_rays_inter_Iio ⟨h0.trans_le hyK.1, hyK.2.trans_lt h1⟩
        fun hI => (hy y hyK hI hφy).le.trans zero_le_one, jump_of_pos g (sub_pos.2 h10)] at h13
      change _ = g'.pos + (row T y ∩ Iio (c y)).ncard
      omega
  rcases hgl : g.2 with b | x
  · -- the left part moves below the lower slice
    have hI' : ∀ t ∈ Icc y₀ y₁, t ∈ Icc (0 : ℝ) 1 → g'.2.isRight := fun t ht htI =>
      (hI t ht htI).resolve_left (by simp [hgl])
    obtain ⟨y, hy, hy'⟩ := _root_.exists_between h01
    obtain ⟨φ, hφ, hfix, rfl, hφp⟩ := exists_isIncrDiffeo_apply (a := p.im) (b := y) (c := y₀)
      (d := y₁) ⟨by linarith, by linarith⟩ ⟨hy, by linarith⟩
    refine ⟨φ, fun t => t, hφ, isIncrDiffeo_id, fun t ht => ⟨hfix t ht, rfl⟩, fun t ht hne =>
      hcg' (hI' t (Ioo_subset_Icc_self (not_not.1 fun h => hne (hfix t h))) ht) t ht,
      fun t _ hne => absurd rfl hne, hφp, Eventually.of_forall fun t => by ring, by linarith,
      fun _ h => ?_, hg'.notMem_Icc, fun t ht htI _ => hcg' (hI' t ht htI) t htI⟩
    have h8 := hI' _ ⟨hy.le, by linarith⟩ h
    rw [hg'.eq_of_isRight h8, halfHeight_of_isRight h8] at hy'
    norm_num at hy'
    linarith [h.1]
  · -- the right part moves above the hole
    have hgr : g.2.isRight := by rw [hgl]; rfl
    obtain ⟨y, hy, hy'⟩ := _root_.exists_between h11
    obtain ⟨ψ, hψ, hfix, rfl, hψp⟩ := exists_isIncrDiffeo_apply (a := p'.im) (b := y) (c := y₀)
      (d := y₁) ⟨by linarith, by linarith⟩ ⟨by linarith, hy'⟩
    have hy1 : 1 < ψ p'.im := by
      rw [halfHeight_of_isRight hgr, hg.eq_of_isRight hgr] at hy
      norm_num at hy
      exact hy
    exact ⟨fun t => t, ψ, isIncrDiffeo_id, hψ, fun t ht => ⟨rfl, hfix t ht⟩,
      fun t _ hne => absurd rfl hne, fun t ht _ => hcg hgr t ht,
      Eventually.of_forall fun t => by ring, hψp, by linarith,
      fun h => by simp at h, fun _ h => hy1.not_ge h.2,
      fun t _ ht h => absurd (h ▸ ht.2) hy1.not_ge⟩

/-- **Height exchange.** A curve that is read as a word becomes, by an isotopy relative to the
annulus, one that is read as the word after an exchange of heights. -/
theorem IsPlotted.exists_of_exchange {P : List ℂ} {u v l l' : List Entry} {s : Bool}
    (h : IsPlotted j k T P (u ++ l ++ v)) (hw : Valid s k (u ++ l ++ v) k)
    (hole : ∃ g ∈ u ++ l ++ v, g.2.isRight) (hl : Exchange l l') :
    ∃ H P', IsAmbientIsotopyRel (annulus j k) H ∧ IsPlotted j k (H 1 '' T) P' (u ++ l' ++ v) := by
  obtain ⟨g, t, d, rfl, rfl⟩ := hl
  rw [List.append_assoc] at h hw hole ⊢
  exact h.exists_exchange hw rfl hole

end ComparisonTheorems.AnnularIsotopy
