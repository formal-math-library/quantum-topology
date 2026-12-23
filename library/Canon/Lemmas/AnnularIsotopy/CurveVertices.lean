/-
Fine sets of vertices on compact curves.
-/
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Vertices on a curve

A finite set of points, the vertices, cuts a compact curve into pieces.  When there are enough
vertices every piece is a short arc, an inner vertex has two neighbours and an end of the curve has
one.  The curve need not be connected and no parametrisation of its components is needed.

## Main definitions and results

* `ComparisonTheorems.AnnularIsotopy.Adjacent`: two vertices are neighbours on the curve.
* `ComparisonTheorems.AnnularIsotopy.IsArc`: a parametrised arc whose inner points form an open part of
  the curve.
* `ComparisonTheorems.AnnularIsotopy.exists_vertices`: enough vertices.
-/

open Set Topology

namespace ComparisonTheorems.AnnularIsotopy

variable {K : Type*} [TopologicalSpace K]

/-- Two points of `V` are neighbours on the curve `K` when a connected part of the curve contains
them and no other point of `V`. -/
def Adjacent (V : Set K) (a b : K) : Prop :=
  a ≠ b ∧ ∃ α : Set K, IsPreconnected α ∧ α ∩ V = {a, b}

/-- Being neighbours is symmetric. -/
theorem Adjacent.symm {V : Set K} {a b : K} (h : Adjacent V a b) : Adjacent V b a :=
  ⟨h.1.symm, h.2.imp fun _ h' => ⟨h'.1, h'.2.trans (pair_comm a b)⟩⟩

/-- The map `γ` runs injectively through a part of the curve `K`, and its inner points form an open
subset of the curve. -/
structure IsArc (γ : ℝ → K) (a b : ℝ) : Prop where
  continuousOn : ContinuousOn γ (Icc a b)
  injOn : InjOn γ (Icc a b)
  isOpen : IsOpen (γ '' Ioo a b)

/-- The map `γ` runs injectively through a part of the curve `K` that begins at an end of the
curve. -/
structure IsEndArc (γ : ℝ → K) (a b : ℝ) : Prop where
  continuousOn : ContinuousOn γ (Icc a b)
  injOn : InjOn γ (Icc a b)
  isOpen : IsOpen (γ '' Ico a b)

variable {γ : ℝ → K} {a b c d s : ℝ} {V : Set K}

/-- The image of a closed interval under a continuous map is closed. -/
theorem isClosed_image_Icc [T2Space K] (h : ContinuousOn γ (Icc a b)) (hc : a ≤ c) (hd : d ≤ b) :
    IsClosed (γ '' Icc c d) :=
  (isCompact_Icc.image_of_continuousOn (h.mono (Icc_subset_Icc hc hd))).isClosed

/-- A part of an arc is an arc. -/
theorem IsArc.mono [T2Space K] (h : IsArc γ a b) (hc : a ≤ c) (hd : d ≤ b) : IsArc γ c d := by
  refine ⟨h.continuousOn.mono (Icc_subset_Icc hc hd), h.injOn.mono (Icc_subset_Icc hc hd), ?_⟩
  rcases lt_or_ge d c with hcd | hcd
  · simp [Ioo_eq_empty hcd.not_gt]
  have e : γ '' Ioo c d = γ '' Ioo a b \ (γ '' Icc a c ∪ γ '' Icc d b) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : x ∈ Icc a b := ⟨hc.trans hx.1.le, hx.2.le.trans hd⟩
      refine ⟨⟨x, ⟨hc.trans_lt hx.1, hx.2.trans_le hd⟩, rfl⟩, ?_⟩
      rintro (⟨y, hy, e⟩ | ⟨y, hy, e⟩)
      · obtain rfl := h.injOn ⟨hy.1, hy.2.trans (hx.1.le.trans hx'.2)⟩ hx' e
        exact hy.2.not_gt hx.1
      · obtain rfl := h.injOn ⟨(hx'.1.trans hx.2.le).trans hy.1, hy.2⟩ hx' e
        exact hy.1.not_gt hx.2
    · rintro ⟨⟨x, hx, rfl⟩, hn⟩
      refine ⟨x, ⟨?_, ?_⟩, rfl⟩
      · by_contra h'
        exact hn (Or.inl ⟨x, ⟨hx.1.le, not_lt.1 h'⟩, rfl⟩)
      · by_contra h'
        exact hn (Or.inr ⟨x, ⟨not_lt.1 h', hx.2.le⟩, rfl⟩)
  rw [e]
  exact h.isOpen.sdiff ((isClosed_image_Icc h.continuousOn le_rfl (hcd.trans hd)).union
    (isClosed_image_Icc h.continuousOn (hc.trans hcd) le_rfl))

/-- A first part of an arc that begins at an end of the curve is such an arc. -/
theorem IsEndArc.mono [T2Space K] (h : IsEndArc γ a b) (hd : d ≤ b) : IsEndArc γ a d := by
  refine ⟨h.continuousOn.mono (Icc_subset_Icc le_rfl hd), h.injOn.mono (Icc_subset_Icc le_rfl hd),
    ?_⟩
  rcases lt_or_ge d a with had | had
  · simp [Ico_eq_empty had.not_gt]
  have e : γ '' Ico a d = γ '' Ico a b \ γ '' Icc d b := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨x, ⟨hx.1, hx.2.trans_le hd⟩, rfl⟩, ?_⟩
      rintro ⟨y, hy, e⟩
      obtain rfl := h.injOn ⟨had.trans hy.1, hy.2⟩ ⟨hx.1, hx.2.le.trans hd⟩ e
      exact hy.1.not_gt hx.2
    · rintro ⟨⟨x, hx, rfl⟩, hn⟩
      refine ⟨x, ⟨hx.1, ?_⟩, rfl⟩
      by_contra h'
      exact hn ⟨x, ⟨not_lt.1 h', hx.2.le⟩, rfl⟩
  rw [e]
  exact h.isOpen.sdiff (isClosed_image_Icc h.continuousOn had le_rfl)

/-- An arc that begins at an end of the curve is an arc. -/
theorem IsEndArc.isArc [T2Space K] (h : IsEndArc γ a b) : IsArc γ a b := by
  refine ⟨h.continuousOn, h.injOn, ?_⟩
  rcases lt_or_ge a b with hab | hab
  · have e : γ '' Ioo a b = γ '' Ico a b \ {γ a} := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨⟨x, ⟨hx.1.le, hx.2⟩, rfl⟩, fun e => hx.1.ne' ?_⟩
        exact h.injOn ⟨hx.1.le, hx.2.le⟩ ⟨le_rfl, hab.le⟩ e
      · rintro ⟨⟨x, hx, rfl⟩, hn⟩
        exact ⟨x, ⟨lt_of_le_of_ne hx.1 fun e => hn (congrArg γ e.symm), hx.2⟩, rfl⟩
    rw [e]
    exact h.isOpen.sdiff isClosed_singleton
  · simp [Ioo_eq_empty hab.not_gt]

/-- A connected set that begins in the inner part of a closed set and avoids its boundary stays in
the inner part. -/
theorem subset_of_disjoint_diff {α W N : Set K} (hα : IsPreconnected α) (hW : IsOpen W)
    (hN : IsClosed N) (hαN : Disjoint α (N \ W)) (hWN : W ⊆ N) (hne : (α ∩ W).Nonempty) :
    α ⊆ W := by
  refine hα.subset_left_of_subset_union hW hN.isOpen_compl
    (disjoint_compl_right_iff_subset.2 hWN) (fun z hz => ?_) hne
  by_contra h'
  rw [mem_union, not_or, notMem_compl_iff] at h'
  exact hαN.le_bot ⟨hz, h'.2, h'.1⟩

/-- The neighbours of an inner vertex of an arc are the next vertices on its two sides. -/
theorem IsArc.adjacent_iff [T2Space K] (h : IsArc γ a b) (hs : s ∈ Ioo a b)
    (hV : γ '' Icc a b ∩ V = {γ a, γ s, γ b}) {w : K} :
    Adjacent V (γ s) w ↔ w = γ a ∨ w = γ b := by
  have hab : a ≤ b := (hs.1.trans hs.2).le
  have hsI : s ∈ Icc a b := Ioo_subset_Icc_self hs
  have hsa : γ s ≠ γ a := fun e => hs.1.ne' (h.injOn hsI ⟨le_rfl, hab⟩ e)
  have hsb : γ s ≠ γ b := fun e => hs.2.ne (h.injOn hsI ⟨hab, le_rfl⟩ e)
  have haV : γ a ∈ V := (hV.symm.subset (by simp)).2
  have hsV : γ s ∈ V := (hV.symm.subset (by simp)).2
  have hbV : γ b ∈ V := (hV.symm.subset (by simp)).2
  constructor
  · rintro ⟨hne, α, hα, hαV⟩
    by_contra hw
    rw [not_or] at hw
    have hsα : γ s ∈ α := (hαV.symm.subset (by simp)).1
    have hwα : w ∈ α ∩ V := hαV.symm.subset (by simp)
    have h1 : α ⊆ γ '' Ioo a b := by
      refine subset_of_disjoint_diff hα h.isOpen (isClosed_image_Icc h.continuousOn le_rfl le_rfl)
        (disjoint_left.2 ?_) (image_mono Ioo_subset_Icc_self) ⟨γ s, hsα, s, hs, rfl⟩
      rintro z hz ⟨⟨x, hx, rfl⟩, hn⟩
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hx with rfl | rfl | hx'
      · rcases hαV.subset ⟨hz, haV⟩ with e | e
        · exact hsa e.symm
        · exact hw.1 e.symm
      · rcases hαV.subset ⟨hz, hbV⟩ with e | e
        · exact hsb e.symm
        · exact hw.2 e.symm
      · exact hn ⟨x, hx', rfl⟩
    have h2 : w ∈ γ '' Icc a b ∩ V := ⟨image_mono Ioo_subset_Icc_self (h1 hwα.1), hwα.2⟩
    rcases hV.subset h2 with e | e | e
    · exact hw.1 e
    · exact hne e.symm
    · exact hw.2 e
  · rintro (rfl | rfl)
    · refine ⟨hsa, γ '' Icc a s, isPreconnected_Icc.image γ
        (h.continuousOn.mono (Icc_subset_Icc le_rfl hs.2.le)), ?_⟩
      ext z
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hz⟩
        rcases hV.subset ⟨⟨x, ⟨hx.1, hx.2.trans hs.2.le⟩, rfl⟩, hz⟩ with e | e | e
        · exact Or.inr e
        · exact Or.inl e
        · exact absurd (h.injOn ⟨hx.1, hx.2.trans hs.2.le⟩ ⟨hab, le_rfl⟩ e)
            (hx.2.trans_lt hs.2).ne
      · rintro (rfl | rfl)
        · exact ⟨⟨s, ⟨hs.1.le, le_rfl⟩, rfl⟩, hsV⟩
        · exact ⟨⟨a, ⟨le_rfl, hs.1.le⟩, rfl⟩, haV⟩
    · refine ⟨hsb, γ '' Icc s b, isPreconnected_Icc.image γ
        (h.continuousOn.mono (Icc_subset_Icc hs.1.le le_rfl)), ?_⟩
      ext z
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hz⟩
        rcases hV.subset ⟨⟨x, ⟨hs.1.le.trans hx.1, hx.2⟩, rfl⟩, hz⟩ with e | e | e
        · exact absurd (h.injOn ⟨hs.1.le.trans hx.1, hx.2⟩ ⟨le_rfl, hab⟩ e)
            (hs.1.trans_le hx.1).ne'
        · exact Or.inl e
        · exact Or.inr e
      · rintro (rfl | rfl)
        · exact ⟨⟨s, ⟨le_rfl, hs.2.le⟩, rfl⟩, hsV⟩
        · exact ⟨⟨b, ⟨hs.2.le, le_rfl⟩, rfl⟩, hbV⟩

/-- An end of the curve has one neighbour, the next vertex. -/
theorem IsEndArc.adjacent_iff [T2Space K] (h : IsEndArc γ a b) (hab : a < b)
    (hV : γ '' Icc a b ∩ V = {γ a, γ b}) {w : K} : Adjacent V (γ a) w ↔ w = γ b := by
  have hne' : γ a ≠ γ b := fun e => hab.ne (h.injOn ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ e)
  have hbV : γ b ∈ V := (hV.symm.subset (by simp)).2
  constructor
  · rintro ⟨hne, α, hα, hαV⟩
    by_contra hw
    have haα : γ a ∈ α := (hαV.symm.subset (by simp)).1
    have hwα : w ∈ α ∩ V := hαV.symm.subset (by simp)
    have h1 : α ⊆ γ '' Ico a b := by
      refine subset_of_disjoint_diff hα h.isOpen (isClosed_image_Icc h.continuousOn le_rfl le_rfl)
        (disjoint_left.2 ?_) (image_mono Ico_subset_Icc_self) ⟨γ a, haα, a, ⟨le_rfl, hab⟩, rfl⟩
      rintro z hz ⟨⟨x, hx, rfl⟩, hn⟩
      rcases hx.2.eq_or_lt with rfl | hx'
      · rcases hαV.subset ⟨hz, hbV⟩ with e | e
        · exact hne' e.symm
        · exact hw e.symm
      · exact hn ⟨x, ⟨hx.1, hx'⟩, rfl⟩
    have h2 : w ∈ γ '' Icc a b ∩ V := ⟨image_mono Ico_subset_Icc_self (h1 hwα.1), hwα.2⟩
    rcases hV.subset h2 with e | e
    · exact hne e.symm
    · exact hw e
  · rintro rfl
    exact ⟨hne', γ '' Icc a b, isPreconnected_Icc.image γ h.continuousOn, hV⟩

/-- An arc run backwards. -/
theorem IsArc.reverse (h : IsArc γ a b) : IsArc (fun t => γ (-t)) (-b) (-a) := by
  have e : ∀ {t}, t ∈ Icc (-b) (-a) → -t ∈ Icc a b := fun {t} ht =>
    ⟨le_neg.1 ht.2, neg_le.1 ht.1⟩
  refine ⟨h.continuousOn.comp continuousOn_neg fun t ht => e ht, fun t ht u hu htu =>
    neg_injective (h.injOn (e ht) (e hu) htu), ?_⟩
  convert h.isOpen using 1
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨-t, ⟨lt_neg.1 ht.2, neg_lt.1 ht.1⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨-t, ⟨neg_lt_neg ht.2, neg_lt_neg ht.1⟩, by simp⟩

omit [TopologicalSpace K] in
/-- The next vertex along an arc that ends at a vertex. -/
theorem exists_next (hi : InjOn γ (Icc a b)) (hV : V.Finite) (hs : s ∈ Ico a b) (hb : γ b ∈ V) :
    ∃ d ∈ Ioc s b, γ d ∈ V ∧ ∀ x ∈ Ioo s d, γ x ∉ V := by
  have hfin : {x | x ∈ Ioc s b ∧ γ x ∈ V}.Finite :=
    Finite.of_finite_image (hV.subset (image_subset_iff.2 fun x hx => hx.2)) fun x hx y hy e =>
      hi ⟨hs.1.trans hx.1.1.le, hx.1.2⟩ ⟨hs.1.trans hy.1.1.le, hy.1.2⟩ e
  obtain ⟨d, hd, hmin⟩ := hfin.isCompact.exists_isLeast ⟨b, ⟨hs.2, le_rfl⟩, hb⟩
  refine ⟨d, hd.1, hd.2, fun x hx hxV => ?_⟩
  have h : x ∈ {x | x ∈ Ioc s b ∧ γ x ∈ V} := ⟨⟨hx.1, hx.2.le.trans hd.1.2⟩, hxV⟩
  exact (hmin h).not_gt hx.2

omit [TopologicalSpace K] in
/-- The last vertex before a point of an arc that begins at a vertex. -/
theorem exists_prev (hi : InjOn γ (Icc a b)) (hV : V.Finite) (hs : s ∈ Ioc a b) (ha : γ a ∈ V) :
    ∃ c ∈ Ico a s, γ c ∈ V ∧ ∀ x ∈ Ioo c s, γ x ∉ V := by
  have hfin : {x | x ∈ Ico a s ∧ γ x ∈ V}.Finite :=
    Finite.of_finite_image (hV.subset (image_subset_iff.2 fun x hx => hx.2)) fun x hx y hy e =>
      hi ⟨hx.1.1, hx.1.2.le.trans hs.2⟩ ⟨hy.1.1, hy.1.2.le.trans hs.2⟩ e
  obtain ⟨c, hc, hmax⟩ := hfin.isCompact.exists_isGreatest ⟨a, ⟨le_rfl, hs.1⟩, ha⟩
  refine ⟨c, hc.1, hc.2, fun x hx hxV => ?_⟩
  have h : x ∈ {x | x ∈ Ico a s ∧ γ x ∈ V} := ⟨⟨hc.1.1.trans hx.1.le, hx.2⟩, hxV⟩
  exact (hmax h).not_gt hx.1

omit [TopologicalSpace K] in
/-- The vertices on an interval with no vertex inside. -/
theorem image_Icc_inter_eq_pair (hcd : c ≤ d) (hc : γ c ∈ V) (hd : γ d ∈ V)
    (h : ∀ x ∈ Ioo c d, γ x ∉ V) : γ '' Icc c d ∩ V = {γ c, γ d} := by
  ext z
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hz⟩
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hx with rfl | rfl | hx'
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hz (h x hx')
  · rintro (rfl | rfl)
    · exact ⟨⟨c, ⟨le_rfl, hcd⟩, rfl⟩, hc⟩
    · exact ⟨⟨d, ⟨hcd, le_rfl⟩, rfl⟩, hd⟩

/-- A short piece of the curve between two neighbours `v`, `w`, inside one of the sets `O p`. -/
def IsPiece (O : K → Set K) (V : Set K) (v w : K) : Prop :=
  ∃ (p : K) (γ : ℝ → K) (a b : ℝ), a < b ∧ IsArc γ a b ∧ γ a = v ∧ γ b = w ∧
    γ '' Icc a b ∩ V = {v, w} ∧ γ '' Icc a b ⊆ O p

/-- **Enough vertices.**  On a compact curve with finitely many ends there are finitely many
vertices, among them given points and all ends, such that an inner vertex has two neighbours, an
end has one, and neighbours bound a short arc. -/
theorem exists_vertices [CompactSpace K] [T2Space K] {E F : Set K} (hE : E.Finite)
    (hF : F.Finite) {O : K → Set K} (hO : ∀ p, O p ∈ 𝓝 p)
    (hinner : ∀ p ∉ E, ∃ (γ : ℝ → K) (a b s : ℝ), IsArc γ a b ∧ s ∈ Ioo a b ∧ γ s = p)
    (hend : ∀ p ∈ E, ∃ (γ : ℝ → K) (a b : ℝ), a < b ∧ IsEndArc γ a b ∧ γ a = p) :
    ∃ V : Set K, V.Finite ∧ F ⊆ V ∧ E ⊆ V ∧
      (∀ v ∈ V, v ∉ E → ∃ u w, u ≠ w ∧ ∀ x, Adjacent V v x ↔ x = u ∨ x = w) ∧
      (∀ v ∈ E, ∃ u, ∀ x, Adjacent V v x ↔ x = u) ∧ ∀ v w, Adjacent V v w → IsPiece O V v w := by
  -- a short arc through every point
  have hloc : ∀ p, ∃ (γ : ℝ → K) (a b : ℝ), a < b ∧ IsArc γ a b ∧ γ '' Icc a b ⊆ O p ∧
      ((p ∉ E ∧ p ∈ γ '' Ioo a b) ∨ (p ∈ E ∧ γ a = p ∧ IsEndArc γ a b)) := by
    intro p
    by_cases hp : p ∈ E
    · obtain ⟨γ, a, b, hab, h, rfl⟩ := hend p hp
      have h1 : γ ⁻¹' O (γ a) ∈ 𝓝[≥] a := by
        rw [← nhdsWithin_Icc_eq_nhdsGE hab]
        exact h.continuousOn a ⟨le_rfl, hab.le⟩ (hO _)
      obtain ⟨u, hu, huO⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 h1
      have h2 : IsEndArc γ a (min u b) := h.mono (min_le_right _ _)
      exact ⟨γ, a, min u b, lt_min hu hab, h2.isArc,
        image_subset_iff.2 fun x hx => huO ⟨hx.1, hx.2.trans (min_le_left _ _)⟩,
        Or.inr ⟨hp, rfl, h2⟩⟩
    · obtain ⟨γ, a, b, s, h, hs, rfl⟩ := hinner p hp
      have h1 : γ ⁻¹' O (γ s) ∈ 𝓝 s :=
        (h.continuousOn.continuousAt (Icc_mem_nhds hs.1 hs.2)) (hO _)
      obtain ⟨r, hr, hrO⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h1
      rw [Real.closedBall_eq_Icc] at hrO
      refine ⟨γ, max a (s - r), min b (s + r), ?_, h.mono (le_max_left _ _) (min_le_left _ _),
        image_subset_iff.2 fun x hx => hrO ⟨(le_max_right _ _).trans hx.1,
          hx.2.trans (min_le_right _ _)⟩, Or.inl ⟨hp, s, ⟨?_, ?_⟩, rfl⟩⟩
      · exact (max_lt hs.1 (by linarith)).trans (lt_min hs.2 (by linarith))
      · exact max_lt hs.1 (by linarith)
      · exact lt_min hs.2 (by linarith)
  choose γ a b hab hγ hγO hp using hloc
  have hU : ∀ p, γ p '' Ioo (a p) (b p) ∪ {p} ∈ 𝓝 p := by
    intro p
    rcases hp p with ⟨-, h⟩ | ⟨-, h, h'⟩
    · exact Filter.mem_of_superset ((hγ p).isOpen.mem_nhds h) subset_union_left
    · refine Filter.mem_of_superset (h'.isOpen.mem_nhds ⟨a p, ⟨le_rfl, hab p⟩, h⟩) ?_
      rintro _ ⟨x, hx, rfl⟩
      rcases hx.1.eq_or_lt with rfl | hx'
      · exact Or.inr h
      · exact Or.inl ⟨x, ⟨hx', hx.2⟩, rfl⟩
  obtain ⟨P, -, hP⟩ := isCompact_univ.elim_nhds_subcover _ fun p _ => hU p
  let V : Set K := F ∪ E ∪ (fun p => γ p (b p)) '' E ∪ (fun p => γ p (a p)) '' P ∪
    (fun p => γ p (b p)) '' P
  have hVF : V.Finite := (((hF.union hE).union (hE.image _)).union (P.finite_toSet.image _)).union
    (P.finite_toSet.image _)
  have hEV : E ⊆ V := fun v hv => Or.inl (Or.inl (Or.inl (Or.inr hv)))
  -- the two sides of an inner vertex
  have hin : ∀ v ∈ V, v ∉ E → ∃ p c d s, IsArc (γ p) c d ∧ s ∈ Ioo c d ∧ γ p s = v ∧
      γ p '' Icc c d ⊆ O p ∧ γ p '' Icc c s ∩ V = {γ p c, v} ∧ γ p '' Icc s d ∩ V = {v, γ p d} := by
    intro v hv hvE
    obtain ⟨p, hpP, hvp⟩ := mem_iUnion₂.1 (hP (mem_univ v))
    have hvp' : v ∈ γ p '' Ioo (a p) (b p) := by
      rcases hvp with h | h
      · exact h
      · obtain rfl : v = p := h
        exact ((hp v).resolve_right fun h => hvE h.1).2
    obtain ⟨s, hs, rfl⟩ := hvp'
    obtain ⟨c, hc, hcV, hc'⟩ := exists_prev (hγ p).injOn hVF ⟨hs.1, hs.2.le⟩
      (Or.inl (Or.inr ⟨p, hpP, rfl⟩))
    obtain ⟨d, hd, hdV, hd'⟩ := exists_next (hγ p).injOn hVF ⟨hs.1.le, hs.2⟩
      (Or.inr ⟨p, hpP, rfl⟩)
    exact ⟨p, c, d, s, (hγ p).mono hc.1 hd.2, ⟨hc.2, hd.1⟩, rfl,
      (image_mono (Icc_subset_Icc hc.1 hd.2)).trans (hγO p),
      image_Icc_inter_eq_pair hc.2.le hcV hv hc', image_Icc_inter_eq_pair hd.1.le hv hdV hd'⟩
  -- the side of an end
  have hout : ∀ v ∈ E, ∃ d, a v < d ∧ IsEndArc (γ v) (a v) d ∧ γ v (a v) = v ∧
      γ v '' Icc (a v) d ⊆ O v ∧ γ v '' Icc (a v) d ∩ V = {v, γ v d} := by
    intro v hv
    obtain ⟨-, hva, h⟩ := (hp v).resolve_left fun h => h.1 hv
    obtain ⟨d, hd, hdV, hd'⟩ := exists_next (hγ v).injOn hVF ⟨le_rfl, hab v⟩
      (Or.inl (Or.inl (Or.inr ⟨v, hv, rfl⟩)))
    have h1 := image_Icc_inter_eq_pair hd.1.le (hva.symm ▸ hEV hv) hdV hd'
    rw [hva] at h1
    exact ⟨d, hd.1, h.mono hd.2, hva, (image_mono (Icc_subset_Icc le_rfl hd.2)).trans (hγO v), h1⟩
  have hadj : ∀ {p c d s}, IsArc (γ p) c d → s ∈ Ioo c d → γ p '' Icc c s ∩ V = {γ p c, γ p s} →
      γ p '' Icc s d ∩ V = {γ p s, γ p d} → ∀ x, Adjacent V (γ p s) x ↔ x = γ p c ∨ x = γ p d := by
    intro p c d s h hs h1 h2 x
    refine h.adjacent_iff hs ?_
    rw [← Icc_union_Icc_eq_Icc hs.1.le hs.2.le, image_union, union_inter_distrib_right, h1, h2]
    ext z
    simp only [mem_union, mem_insert_iff, mem_singleton_iff]
    tauto
  refine ⟨V, hVF, fun v hv => Or.inl (Or.inl (Or.inl (Or.inl hv))), hEV, ?_, ?_, ?_⟩
  · intro v hv hvE
    obtain ⟨p, c, d, s, h, hs, rfl, -, h1, h2⟩ := hin v hv hvE
    exact ⟨γ p c, γ p d, fun e => (hs.1.trans hs.2).ne
      (h.injOn ⟨le_rfl, (hs.1.trans hs.2).le⟩ ⟨(hs.1.trans hs.2).le, le_rfl⟩ e), hadj h hs h1 h2⟩
  · intro v hv
    obtain ⟨d, hd, h, hva, -, h1⟩ := hout v hv
    have h2 := fun x => h.adjacent_iff hd (V := V) (w := x) (by rw [h1, hva])
    rw [hva] at h2
    exact ⟨γ v d, h2⟩
  · intro v w hvw
    have hvV : v ∈ V := by
      obtain ⟨α, -, hα⟩ := hvw.2
      exact (hα.symm.subset (mem_insert v {w})).2
    by_cases hvE : v ∈ E
    · obtain ⟨d, hd, h, hva, hO', h1⟩ := hout v hvE
      have h2 := fun x => h.adjacent_iff hd (V := V) (w := x) (by rw [h1, hva])
      rw [hva] at h2
      obtain rfl := (h2 w).1 hvw
      exact ⟨v, γ v, a v, d, hd, h.isArc, hva, rfl, h1, hO'⟩
    · obtain ⟨p, c, d, s, h, hs, rfl, hO', h1, h2⟩ := hin v hvV hvE
      rcases (hadj h hs h1 h2 w).1 hvw with rfl | rfl
      · have e : (fun t => γ p (-t)) '' Icc (-s) (-c) = γ p '' Icc c s := by
          rw [← image_image (γ p) Neg.neg, image_neg_Icc, neg_neg, neg_neg]
        refine ⟨p, fun t => γ p (-t), -s, -c, neg_lt_neg hs.1, (h.mono le_rfl hs.2.le).reverse,
          by simp, by simp, ?_, ?_⟩
        · rw [e, h1, pair_comm]
        · exact e.subset.trans ((image_mono (Icc_subset_Icc le_rfl hs.2.le)).trans hO')
      · exact ⟨p, γ p, s, d, hs.2, h.mono hs.1.le le_rfl, rfl, rfl, h2,
          (image_mono (Icc_subset_Icc hs.1.le le_rfl)).trans hO'⟩

end ComparisonTheorems.AnnularIsotopy
