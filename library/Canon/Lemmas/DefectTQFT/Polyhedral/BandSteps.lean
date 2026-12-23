/-
Bands at the bare lines as additional steps of a filtered space.
-/
import Canon.Lemmas.DefectTQFT.Polyhedral.BareLines
import Canon.Lemmas.DefectTQFT.Polyhedral.BookSides

/-!
# Bands as steps

With bands at its bare lines, and their outer edges as further lines, a space of dimension three is
again a book near each point, and each of its lines bounds surfaces.  A connected part of one of the
new strata lies in one of the old ones.

## Main definitions

* `CutOpen.bandSteps K b ε`: the bands at `K` of width `ε` with their edges, as steps.
* `CutOpen.IsBanding F b ε`: `b` is a family of bands at the bare lines.

## Main results

* `CutOpen.IsBanding.isBookAt_of_chart`, `CutOpen.IsBanding.hasPagesAt`
* `CutOpen.IsBanding.exists_subset_stratumOf`
-/

open Set Filter Topology OrientedStratified OrientedStratified.Stratification

noncomputable section

namespace CutOpen

variable {X : Type*} [TopologicalSpace X] {E : Set X} {F : ℕ → Set X} {n : ℕ}

/-- Books are carried by charts. -/
theorem IsBookAt.of_openPartialHomeomorph {Z : Type*} [TopologicalSpace Z]
    (h : OpenPartialHomeomorph Z X) {z : Z} (hz : z ∈ h.source) {E' : Set Z} {F' : ℕ → Set Z}
    (hb : IsBookAt E' F' n z) (he : ∀ᶠ w in 𝓝 z, (h w ∈ E ↔ w ∈ E') ∧ ∀ i, h w ∈ F i ↔ w ∈ F' i) :
    IsBookAt E F n (h z) := by
  have h1 : IsBookAt (h ⁻¹' E) (fun i => h ⁻¹' F i) n z :=
    hb.congr (he.mono fun w hw => ⟨hw.1.symm, fun i => (hw.2 i).symm⟩)
  exact (h1.comap (g := fun w : h.source => (w : Z)) (y := ⟨z, hz⟩)
    h.open_source.isOpenEmbedding_subtypeVal).map h.isOpenEmbedding_restrict (fun _ => Iff.rfl)
    fun _ _ => Iff.rfl

/-- Near each point of the segment the plane is a book. -/
theorem isBookAt_segmentSteps {ε r : ℝ} (hε : 0 < ε) (hr : r ∈ Icc 0 ε) :
    IsBookAt ∅ (segmentSteps ε) 2 (r : ℂ) := by
  obtain ⟨G, hG, e, he, h⟩ := exists_isBook_segmentSteps hε hr
  exact he ▸ .of_eventually_inner hG e.isOpenEmbedding (h.mono fun y hy => ⟨id, hy⟩)

variable {K : Set X} {b : X → ℝ → X} {ε : ℝ}

/-- The bands `b y r` of the points `y` of `K`, with their edges. -/
def bandSteps (K : Set X) (b : X → ℝ → X) (ε : ℝ) : ℕ → Set X
  | 0 => ∅
  | i + 1 => {x | ∃ r ∈ Icc 0 ε, (r : ℂ) ∈ segmentSteps ε i ∧ ∃ y ∈ K, b y r = x}

omit [TopologicalSpace X] in
/-- The steps with the bands, where the lines are bare. -/
theorem mem_union_bandSteps_iff (hε : 0 ≤ ε) (hF : ∀ i, i ≤ 2 → F i ⊆ F 2)
    (h3 : ∀ i, 3 ≤ i → F i = univ) (hb : ∀ y ∈ K, b y 0 = y) {x : X} (hx : x ∈ F 2 → x ∈ K) {z : ℂ}
    (h : ∀ r ∈ Icc 0 ε, (∃ y ∈ K, b y r = x) ↔ (r : ℂ) = z) (i : ℕ) :
    x ∈ F (i + 1) ∪ bandSteps K b ε (i + 1) ↔ z ∈ segmentSteps ε i := by
  constructor
  · rintro (hxF | ⟨r, hr, hri, hrx⟩)
    · rcases le_or_gt 2 i with hi | hi
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
        trivial
      · have hz : ((0 : ℝ) : ℂ) = z := (h 0 ⟨le_rfl, hε⟩).1
          ⟨x, hx (hF (i + 1) (by omega) hxF), hb x (hx (hF (i + 1) (by omega) hxF))⟩
        subst hz
        interval_cases i
        · exact Or.inl Complex.ofReal_zero
        · exact ⟨0, ⟨le_rfl, hε⟩, rfl⟩
    · exact (h r hr).1 hrx ▸ hri
  · intro hz
    rcases le_or_gt 2 i with hi | hi
    · exact Or.inl (h3 (i + 1) (by omega) ▸ mem_univ x)
    · have hzr : ∃ r ∈ Icc 0 ε, (r : ℂ) = z := by
        interval_cases i
        · rcases hz with rfl | hz
          · exact ⟨0, ⟨le_rfl, hε⟩, Complex.ofReal_zero⟩
          · exact ⟨ε, ⟨hε, le_rfl⟩, (mem_singleton_iff.1 hz).symm⟩
        · exact hz
      obtain ⟨r, hr, rfl⟩ := hzr
      exact Or.inr ⟨r, hr, hz, (h r hr).2 rfl⟩

omit [TopologicalSpace X] in
/-- The bands contain their edges. -/
theorem bandSteps_subset (i : ℕ) : bandSteps K b ε i ⊆ bandSteps K b ε 2 := by
  cases i with
  | zero => exact empty_subset _
  | succ i => exact fun x ⟨r, hr, _, h⟩ => ⟨r, hr, ⟨r, hr, rfl⟩, h⟩

omit [TopologicalSpace X] in
/-- The bands are steps. -/
theorem monotone_bandSteps : Monotone (bandSteps K b ε) := by
  refine monotone_nat_of_le_succ fun i => ?_
  match i with
  | 0 => exact empty_subset _
  | 1 => exact bandSteps_subset 1
  | i + 2 => exact fun x ⟨r, hr, _, h⟩ => ⟨r, hr, trivial, h⟩

/-- A space of dimension three has no points of step zero where it is a book. -/
theorem IsBookAt.notMem_zero {x : X} (h : IsBookAt E F 3 x) : x ∉ F 0 := by
  cases h with
  | inner hG hf hE hF =>
    cases hG with
    | line hG => exact fun h => (hF 0 0).1 h
  | outer hG hf hE hF => exact fun h => (hF 0 _).1 h

/-- The segments `b y r`, `0 ≤ r ≤ ε`, are an embedded band at the bare lines, off the rest of the
second step. -/
structure IsBanding (F : ℕ → Set X) (b : X → ℝ → X) (ε : ℝ) : Prop where
  /-- The band has positive width. -/
  pos : 0 < ε
  /-- It is embedded. -/
  isEmbedding : IsEmbedding fun q : bareLines F × Icc 0 ε => b q.1 q.2
  /-- Its inner edge is the line. -/
  apply_zero : ∀ y ∈ bareLines F, b y 0 = y
  /-- It is off the rest of the second step. -/
  notMem : ∀ y ∈ bareLines F, ∀ r ∈ Icc 0 ε, b y r ∉ closure (F 2 \ bareLines F)

namespace IsBanding

/-- The band meets the second step in its inner edge. -/
theorem eq_zero (h : IsBanding F b ε) {y : X} (hy : y ∈ bareLines F) {r : ℝ} (hr : r ∈ Icc 0 ε)
    (hyr : b y r ∈ F 2) : r = 0 := by
  have h1 : b y r ∈ bareLines F := by_contra fun h1 => h.notMem y hy r hr (subset_closure ⟨hyr, h1⟩)
  have h2 := h.isEmbedding.injective (a₁ := (⟨_, h1⟩, ⟨0, le_rfl, h.pos.le⟩))
    (a₂ := (⟨y, hy⟩, ⟨r, hr⟩)) (h.apply_zero _ h1)
  exact (congrArg (fun q => (q.2 : ℝ)) h2).symm

/-- The bands and their edges are closed. -/
theorem isClosed_bandSteps [T2Space X] (h : IsBanding F b ε) (hK : IsCompact (bareLines F))
    (i : ℕ) : IsClosed (bandSteps (bareLines F) b ε i) := by
  have : CompactSpace (bareLines F) := isCompact_iff_compactSpace.1 hK
  cases i with
  | zero => exact isClosed_empty
  | succ i =>
    have h1 : IsClosed (segmentSteps ε i) := by
      match i with
      | 0 => exact ((finite_singleton _).insert _).isClosed
      | 1 => exact (isCompact_Icc.image Complex.continuous_ofReal).isClosed
      | _ + 2 => exact isClosed_univ
    have h2 := ((h1.preimage (f := fun q : bareLines F × Icc 0 ε => ((q.2 : ℝ) : ℂ))
      (by fun_prop)).isCompact.image h.isEmbedding.continuous).isClosed
    convert h2 using 1
    ext x
    constructor
    · rintro ⟨r, hr, hri, y, hy, rfl⟩
      exact ⟨(⟨y, hy⟩, ⟨r, hr⟩), hri, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.2, q.2.2, hq, q.1, q.1.2, rfl⟩

/-- Where the steps with the bands are described by a chart. -/
theorem isBookAt_of_chart (h : IsBanding F b ε) (hm : Monotone F) (hB : ∀ x, IsBookAt E F 3 x)
    {K : Set ℝ} {r : ℝ} {t : K} {E' : Set (ℂ × K)}
    (hK : IsBookAt E' (prodSkeleton (segmentSteps ε) K) 3 ((r : ℂ), t))
    (g : OpenPartialHomeomorph (ℂ × K) X) (hg : ((r : ℂ), t) ∈ g.source) (hr : r ∈ Icc 0 ε)
    (hgE : ∀ᶠ p in 𝓝 ((r : ℂ), t), g p ∈ E ↔ p ∈ E')
    (hgb : ∀ᶠ p in 𝓝 ((r : ℂ), t), ∀ s ∈ Icc 0 ε,
      (∃ y ∈ bareLines F, b y s = g p) ↔ (s : ℂ) = p.1) :
    IsBookAt E (fun i => F i ∪ bandSteps (bareLines F) b ε i) 3 (g (r, t)) := by
  refine .of_openPartialHomeomorph g hg hK ?_
  have h1 : ∀ᶠ p in 𝓝 ((r : ℂ), t), g p ∉ closure (F 2 \ bareLines F) := by
    refine (g.continuousAt hg).eventually (isClosed_closure.isOpen_compl.mem_nhds ?_)
    obtain ⟨y, hy, hyr⟩ := (hgb.self_of_nhds r hr).2 rfl
    exact hyr ▸ h.notMem y hy r hr
  filter_upwards [hgE, hgb, h1] with p hpE hp hp2
  refine ⟨hpE, fun i => ?_⟩
  cases i with
  | zero => exact iff_of_false (fun h => h.elim (hB _).notMem_zero id) id
  | succ i =>
    exact mem_union_bandSteps_iff h.pos.le (fun i hi => hm hi)
      (fun i hi => eq_univ_of_forall fun x => (hB x).mem_step hi) h.apply_zero
      (fun hx => by_contra fun hx' => hp2 (subset_closure ⟨hx, hx'⟩)) hp i

/-- The bands meet the second step in the bare lines. -/
theorem mem_bareLines (h : IsBanding F b ε) {x : X} (hx : x ∈ bandSteps (bareLines F) b ε 2)
    (hxF : x ∈ F 2) : x ∈ bareLines F := by
  obtain ⟨r, hr, -, y, hy, rfl⟩ := hx
  rw [h.eq_zero hy hr hxF, h.apply_zero y hy]
  exact hy

/-- A connected part of a stratum with bands lies in a stratum without them. -/
theorem exists_subset_stratumOf [T2Space X] (h : IsBanding F b ε) (hm : Monotone F)
    (hF : ∀ i, IsClosed (F i)) (hB : ∀ x, IsBookAt E F 3 x) (hK : IsCompact (bareLines F))
    {s : Set X} (hs : IsPreconnected s) {i : ℕ}
    (hi : s ⊆ stratumOf (fun i => F i ∪ bandSteps (bareLines F) b ε i) i) :
    ∃ j, s ⊆ stratumOf F j := by
  suffices H : s ⊆ F 2 ∨ Disjoint s (F 2) by
    rcases H with H | H
    · refine ⟨i, fun x hx => ⟨?_, fun j hj hxj => (hi hx).2 j hj (Or.inl hxj)⟩⟩
      rcases (hi hx).1 with h1 | h1
      · exact h1
      · have hx1 : x ∈ F 1 := (h.mem_bareLines (bandSteps_subset i h1) (H hx)).1
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · exact h1.elim
        · exact hm hi0 hx1
    · exact ⟨3, fun x hx => ⟨(hB x).mem_step le_rfl, fun j hj hxj =>
        disjoint_left.1 H hx (hm (Nat.le_of_lt_succ hj) hxj)⟩⟩
  have key {v : Set X} (hv : IsClosed v) (h1 : s ⊆ F 2 ∪ v) (h2 : Disjoint v (F 2 ∩ s)) :
      s ⊆ F 2 ∨ Disjoint s (F 2) := by
    refine (isPreconnected_iff_subset_of_disjoint_closed.1 hs _ _ (hF 2) hv h1 ?_).imp_right
      fun h3 => disjoint_left.2 fun x hx hx' => disjoint_left.1 h2 (h3 hx) ⟨hx', hx⟩
    exact eq_empty_of_forall_notMem fun x hx => disjoint_left.1 h2 hx.2.2 ⟨hx.2.1, hx.1⟩
  match i with
  | 0 => exact Or.inl fun x hx => ((hi hx).1.resolve_right id |> hm (Nat.zero_le 2))
  | 1 =>
    have : CompactSpace (bareLines F) := isCompact_iff_compactSpace.1 hK
    have hv : IsClosed (range fun y : bareLines F => b y ε) := by
      refine (isCompact_range ?_).isClosed
      exact h.isEmbedding.continuous.comp (f := fun y => (y, ⟨ε, h.pos.le, le_rfl⟩)) (by fun_prop)
    refine key hv (fun x hx => ?_) (disjoint_left.2 ?_)
    · rcases (hi hx).1 with h1 | ⟨r, hr, hr', y, hy, rfl⟩
      · exact Or.inl (hm one_le_two h1)
      · rcases hr' with hr' | hr'
        · obtain rfl : r = 0 := Complex.ofReal_injective hr'
          rw [h.apply_zero y hy]
          exact Or.inl (hm one_le_two hy.1)
        · obtain rfl : r = ε := Complex.ofReal_injective hr'
          exact Or.inr ⟨⟨y, hy⟩, rfl⟩
    · rintro _ ⟨y, rfl⟩ hy
      exact h.pos.ne' (h.eq_zero y.2 ⟨h.pos.le, le_rfl⟩ hy.1)
  | 2 =>
    refine key (h.isClosed_bandSteps hK 2) (fun x hx => (hi hx).1)
      (disjoint_left.2 fun x hx hx' => ?_)
    exact (hi hx'.2).2 1 one_lt_two (Or.inl (h.mem_bareLines hx hx'.1).1)
  | i + 3 => exact Or.inr (disjoint_left.2 fun x hx hx' => (hi hx).2 2 (by omega) (Or.inl hx'))

/-- The inside of a band is a surface of its own. -/
theorem mem_stratumOf (h : IsBanding F b ε) (hm : Monotone F) {y : X} (hy : y ∈ bareLines F) {r : ℝ}
    (hr : r ∈ Ioo 0 ε) :
    b y r ∈ stratumOf (fun i => F i ∪ bandSteps (bareLines F) b ε i) 2 := by
  have hr' := Ioo_subset_Icc_self hr
  refine ⟨Or.inr ⟨r, hr', ⟨r, hr', rfl⟩, y, hy, rfl⟩, fun j hj hj' => ?_⟩
  rcases hj' with hj' | hj'
  · exact hr.1.ne' (h.eq_zero hy hr' (hm hj.le hj'))
  · match j with
    | 0 => exact hj'
    | 1 =>
      obtain ⟨r', hr'', hr0, y', hy', hyr⟩ := hj'
      have h1 := h.isEmbedding.injective (a₁ := (⟨y', hy'⟩, ⟨r', hr''⟩))
        (a₂ := (⟨y, hy⟩, ⟨r, hr'⟩)) hyr
      obtain rfl : r' = r := congrArg (fun q => (q.2 : ℝ)) h1
      rcases hr0 with hr0 | hr0
      · exact hr.1.ne' (Complex.ofReal_injective hr0)
      · exact hr.2.ne (Complex.ofReal_injective hr0)

/-- **No bare lines.** With the bands the lines bound surfaces. -/
theorem hasPagesAt [T2Space X] (h : IsBanding F b ε) (hm : Monotone F)
    (hK : IsCompact (bareLines F)) (x : X) :
    HasPagesAt 3 (fun i => F i ∪ bandSteps (bareLines F) b ε i) x := by
  intro i hi hx
  obtain rfl : i = 1 := by omega
  have key {y : X} (hy : y ∈ bareLines F) {r : ℝ} (hr : r ∈ Icc 0 ε) :
      b y r ∈ closure (stratumOf (fun i => F i ∪ bandSteps (bareLines F) b ε i) 2) := by
    have h1 : ContinuousOn (b y) (Icc 0 ε) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact h.isEmbedding.continuous.comp (f := fun r => (⟨y, hy⟩, r)) (by fun_prop)
    have h2 : r ∈ closure (Ioo 0 ε) := by rwa [closure_Ioo h.pos.ne]
    refine closure_mono ?_ (((h1 r hr).mono Ioo_subset_Icc_self).mem_closure_image h2)
    rintro _ ⟨s, hs, rfl⟩
    exact h.mem_stratumOf hm hy hs
  rcases hx with hx | ⟨r, hr, -, y, hy, rfl⟩
  · by_cases hxK : x ∈ bareLines F
    · exact h.apply_zero x hxK ▸ key hxK ⟨le_rfl, h.pos.le⟩
    · have h1 : x ∈ closure (stratumOf F 2) := by_contra fun h1 => hxK ⟨hx, h1⟩
      have h2 : x ∉ bandSteps (bareLines F) b ε 2 := fun h2 =>
        hxK (h.mem_bareLines h2 (hm one_le_two hx))
      refine closure_mono ?_ ((h.isClosed_bandSteps hK 2).isOpen_compl.inter_closure ⟨h2, h1⟩)
      rintro z ⟨hz, hzF⟩
      exact ⟨Or.inl hzF.1, fun j hj hzj =>
        hzj.elim (hzF.2 j hj) fun h3 => hz (bandSteps_subset j h3)⟩
  · exact key hy hr

end IsBanding

end CutOpen
