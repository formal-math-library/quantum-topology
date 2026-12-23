/-
The tiles of a resolved code and the deleted arcs between them.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.ResolvedSquare

/-!
# Tiles and deleted arcs

The old circles with the crosscut cut the surface into the old regions, the first square cut in
halves: the tiles.  A resolved code keeps of these circles all but the open deleted arcs, and each
of these arcs has one tile on either side.

## Main results

* `FloerAnalysis.BDC.IsResolution.tile_eq_region`: the tiles outside the first square.
* `FloerAnalysis.BDC.IsResolution.exists_halves`: the two tiles of the first square.
* `FloerAnalysis.BDC.IsResolution.eventually_side`: a deleted arc has one tile on either side.
-/

noncomputable section

open Set Function Metric Filter Topology HeegaardFloer
open scoped Topology

namespace FloerAnalysis.BDC

open Gadget
open CodeDarts (IsDartCode codeMap endColour)

/-- A preconnected part that is open and closed in a set is a component of it. -/
theorem connectedComponentIn_eq_of_isClopen {X : Type*} [TopologicalSpace X] {F U : Set X}
    (hU : IsPreconnected U) (hUF : U ⊆ F) {y : X} (hy : y ∈ U) (hopen : ∀ z ∈ U, U ∈ 𝓝[F] z)
    (hclosed : closure U ∩ F ⊆ U) : connectedComponentIn F y = U := by
  refine Subset.antisymm (fun x hx => ?_) (hU.subset_connectedComponentIn hy hUF)
  by_contra hxU
  choose V hV hzV hVU using fun z hz => mem_nhdsWithin.1 (hopen z hz)
  obtain ⟨z, hzC, hz, hz'⟩ := isPreconnected_connectedComponentIn (F := F) (x := y)
    (⋃ z, ⋃ hz : z ∈ U, V z hz) (closure U)ᶜ (isOpen_iUnion fun z => isOpen_iUnion (hV z))
    isClosed_closure.isOpen_compl
    (fun z hz => by
      by_cases h : z ∈ U
      · exact Or.inl (mem_iUnion₂.2 ⟨z, h, hzV z h⟩)
      · exact Or.inr fun hcl => h (hclosed ⟨hcl, connectedComponentIn_subset _ _ hz⟩))
    ⟨y, mem_connectedComponentIn (hUF hy), mem_iUnion₂.2 ⟨y, hy, hzV y hy⟩⟩
    ⟨x, hx, fun h => hxU (hclosed ⟨h, connectedComponentIn_subset _ _ hx⟩)⟩
  obtain ⟨z₀, h₀, hzz⟩ := mem_iUnion₂.1 hz
  exact hz' (subset_closure (hVU z₀ h₀ ⟨hzz, connectedComponentIn_subset _ _ hzC⟩))

variable {Y : Type*} [TopologicalSpace Y] {m g : ℕ} {S : Set Y} {a b : Fin g × Circle → Y}
  {w : Y} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)} {pt : Fin m → Y} {c χ : Fin m → OpenPartialHomeomorph S ℂ}
  {arc : Fin m × ZMod 4 → ℝ → Y} {hc : IsDartCode edge circ} {o : Fin m × ZMod 4} {L k N : ℕ}
  {γ : ℝ → Y} {t₀ t₁ : ℝ} {u u' : Fin m × ZMod 4} {Q : ℝ × ℝ → Y} {α β : ℝ → ℝ}

/-- The old circles with the crosscut. -/
def cutCircles (a b : Fin g × Circle → Y) (γ : ℝ → Y) : Set Y :=
  range a ∪ range b ∪ γ '' Icc 0 1

/-- The tile of a corner. -/
def tile (a b : Fin g × Circle → Y) (γ : ℝ → Y) (χ : Fin m → OpenPartialHomeomorph S ℂ)
    (x : Fin m × ZMod 4) : Set Y :=
  cornerRegion (cutCircles a b γ) χ x

/-- A deleted open arc. -/
def cutArc (hc : IsDartCode edge circ) (o : Fin m × ZMod 4) (arc : Fin m × ZMod 4 → ℝ → Y)
    (k : ℕ) (t₀ t₁ : ℝ) (e : Fin (k + 1)) : Set Y :=
  arc (pos hc o e) '' Ioo (if (e : ℕ) = 0 then t₀ else 0) (if (e : ℕ) = k then t₁ else 1)

/-- The right half of the first square. -/
def rightHalf (Q : ℝ × ℝ → Y) : Set Y :=
  Q '' Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1

/-- The left half of the first square. -/
def leftHalf (Q : ℝ × ℝ → Y) : Set Y :=
  Q '' Ioo (-1 : ℝ) 0 ×ˢ Ioo (-1 : ℝ) 1

omit [TopologicalSpace Y] in
/-- The left half is the right half of the square turned half round. -/
theorem rightHalf_neg : rightHalf (fun q => Q (-q.1, -q.2)) = leftHalf Q := by
  rw [rightHalf, leftHalf, ← image_image Q]
  congr 1
  ext ⟨x, y⟩
  constructor
  · rintro ⟨⟨x', y'⟩, ⟨hx, hy⟩, e⟩
    obtain ⟨rfl, rfl⟩ : -x' = x ∧ -y' = y := Prod.mk.injEq _ _ _ _ ▸ e
    exact ⟨⟨by linarith [hx.2], by linarith [hx.1]⟩, by linarith [hy.2], by linarith [hy.1]⟩
  · rintro ⟨hx, hy⟩
    exact ⟨(-x, -y), ⟨⟨by linarith [hx.2], by linarith [hx.1]⟩, by linarith [hy.2],
      by linarith [hy.1]⟩, by simp⟩

omit [TopologicalSpace Y] in
/-- The new circles lie on the cut circles. -/
theorem newCircles_subset :
    newCircles hc o a b arc k γ t₀ t₁ ⊆ cutCircles a b γ :=
  resolvedLower_union_subset

/-- A point of a region is off the circles. -/
theorem cornerRegion_subset {C : Set Y} (χ : Fin m → OpenPartialHomeomorph S ℂ)
    (x : Fin m × ZMod 4) : cornerRegion C χ x ⊆ S \ C :=
  connectedComponentIn_subset _ _

/-- The point of a small corner on its middle line. -/
theorem cornerDir_mem_cornerSet (χ : Fin m → OpenPartialHomeomorph S ℂ) (x : Fin m × ZMod 4) :
    (((χ x.1).symm (cornerDir x.2) : S) : Y) ∈ cornerSet (χ x.1) x.2 :=
  ⟨_, cornerDir_mem_sector x.2, rfl⟩

/-- A tile lies in the region of its corner. -/
theorem tile_subset_newRegion (χ : Fin m → OpenPartialHomeomorph S ℂ) (x : Fin m × ZMod 4) :
    tile a b γ χ x ⊆ cornerRegion (newCircles hc o a b arc k γ t₀ t₁) χ x :=
  connectedComponentIn_mono _ (sdiff_subset_sdiff_right newCircles_subset)

namespace IsSquareMap

variable (H : IsSquareMap a b pt c arc hc o k γ t₀ t₁ u u' Q α β)
include H

/-- The first square off the crosscut is the union of the halves. -/
theorem square_cut_cases {y : Y}
    (hy : y ∈ cornerRegion (range a ∪ range b) c (corner hc o k 0)) (hγ : y ∉ γ '' Icc 0 1) :
    y ∈ rightHalf Q ∨ y ∈ leftHalf Q := by
  rw [← H.image] at hy
  obtain ⟨⟨x, s⟩, ⟨hx, hs⟩, rfl⟩ := hy
  rcases lt_trichotomy x 0 with h | rfl | h
  · exact Or.inr ⟨(x, s), ⟨⟨hx.1, h⟩, hs⟩, rfl⟩
  · exact absurd (H.middle ▸ mem_image_of_mem (fun s => Q (0, s)) (Ioo_subset_Icc_self hs)) hγ
  · exact Or.inl ⟨(x, s), ⟨⟨h, hx.2⟩, hs⟩, rfl⟩

/-- A half avoids the closed other one. -/
theorem disjoint_rightHalf :
    Disjoint (rightHalf Q) (Q '' Icc (-1) 0 ×ˢ Icc (-1) 1) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', e⟩
  have := H.injOn ⟨⟨hq'.1.1, hq'.1.2.trans zero_le_one⟩, hq'.2⟩
    ⟨⟨by linarith [hq.1.1], hq.1.2.le⟩, Ioo_subset_Icc_self hq.2⟩ e
  subst this
  linarith [hq.1.1, hq'.1.2]

/-- A half avoids the closed other one. -/
theorem disjoint_leftHalf :
    Disjoint (leftHalf Q) (Q '' Icc 0 1 ×ˢ Icc (-1) 1) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', e⟩
  have := H.injOn ⟨⟨by linarith [hq'.1.1], hq'.1.2⟩, hq'.2⟩
    ⟨⟨hq.1.1.le, by linarith [hq.1.2]⟩, Ioo_subset_Icc_self hq.2⟩ e
  subst this
  linarith [hq.1.2, hq'.1.1]

/-- The halves are off the cut circles. -/
theorem half_subset : rightHalf Q ⊆ cornerRegion (range a ∪ range b) c (corner hc o k 0) ∧
    rightHalf Q ⊆ S \ cutCircles a b γ := by
  have h : rightHalf Q ⊆ cornerRegion (range a ∪ range b) c (corner hc o k 0) :=
    H.image ▸ image_mono (Set.prod_mono (Ioo_subset_Ioo_left (by norm_num)) Subset.rfl)
  refine ⟨h, fun y hy => ⟨(cornerRegion_subset c _ (h hy)).1, fun hm => ?_⟩⟩
  rcases hm with hm | hm
  · exact (cornerRegion_subset c _ (h hy)).2 hm
  · rw [← H.middle] at hm
    obtain ⟨s, hs, e⟩ := hm
    exact disjoint_left.1 (H.disjoint_rightHalf) hy
      ⟨(0, s), ⟨⟨by norm_num, le_rfl⟩, hs⟩, e⟩

end IsSquareMap

namespace IsResolution

variable (R : IsResolution S a b w P pt c arc hc o L k N γ t₀ t₁)

include R

/-! ### The circles -/

/-- A region other than the first square misses the crosscut. -/
theorem region_subset_cut {y : Y}
    (h : region S (range a ∪ range b) y ≠ cornerRegion (range a ∪ range b) c (corner hc o k 0)) :
    region S (range a ∪ range b) y ⊆ S \ cutCircles a b γ := by
  intro z hz
  have hzC := connectedComponentIn_subset _ _ hz
  refine ⟨hzC.1, fun hm => hm.elim hzC.2 fun hγ => ?_⟩
  rcases R.crosscut_cases hγ with e | e | ⟨e, -⟩
  · have := R.cells.arc_mem (pos hc o 0) t₀ (Ioo_subset_Icc_self R.mem₀)
    rw [(colour_pos hc o 0).trans R.strip.colour, ← e] at this
    exact hzC.2 (Or.inl this)
  · have := R.cells.arc_mem (pos hc o k) t₁ (Ioo_subset_Icc_self R.mem₁)
    rw [(colour_pos hc o k).trans R.strip.colour, ← e] at this
    exact hzC.2 (Or.inl this)
  · exact h ((connectedComponentIn_eq hz).trans (connectedComponentIn_eq e).symm)

/-- A region other than the first square is a component off the crosscut too. -/
theorem region_cut_eq {y : Y} (hy : y ∈ S \ (range a ∪ range b))
    (h : region S (range a ∪ range b) y ≠ cornerRegion (range a ∪ range b) c (corner hc o k 0)) :
    region S (cutCircles a b γ) y = region S (range a ∪ range b) y :=
  Subset.antisymm (connectedComponentIn_mono _ (sdiff_subset_sdiff_right subset_union_left))
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hy) (R.region_subset_cut h))

/-- The lower arcs of the first arc are told apart by their numbers. -/
theorem pos_arc_inj {i j : ℕ} (hi : i ≤ k) (hj : j ≤ k) {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) (e : arc (pos hc o i) s = arc (pos hc o j) t) : i = j ∧ s = t := by
  have h := R.strip
  have hL := h.lt_right
  have hN := h.one_le
  rcases R.cells.eq_of_arc_eq hs ht e with ⟨e', e''⟩ | ⟨e', -⟩
  · rw [← corner_zero hc o, ← corner_zero hc o i, h.corner_inj (by omega) (by omega)] at e'
    exact ⟨e'.1.symm, e''.symm⟩
  · rw [edge_pos hc o, ← corner_zero hc o, h.corner_inj (by omega) (by omega)] at e'
    exact absurd e'.2 (by decide)

/-- The times of a deleted open arc. -/
theorem cutTimes (e : Fin (k + 1)) :
    (if (e : ℕ) = 0 then t₀ else 0) < (if (e : ℕ) = k then t₁ else 1) ∧
      0 ≤ (if (e : ℕ) = 0 then t₀ else 0) ∧ (if (e : ℕ) = k then t₁ else 1) ≤ 1 := by
  have := R.two_le
  obtain ⟨h0, h0'⟩ := R.mem₀
  obtain ⟨h1, h1'⟩ := R.mem₁
  split_ifs with e0 e1 <;> first | omega | exact ⟨by linarith, by linarith, by linarith⟩

/-- A deleted open arc is an open piece of its arc. -/
theorem exists_time_of_mem_cutArc {e : Fin (k + 1)} {y : Y}
    (hy : y ∈ cutArc hc o arc k t₀ t₁ e) :
    ∃ t ∈ Ioo (0 : ℝ) 1, ((e : ℕ) = 0 → t₀ < t) ∧ ((e : ℕ) = k → t < t₁) ∧
      arc (pos hc o e) t = y := by
  obtain ⟨t, ht, rfl⟩ := hy
  obtain ⟨-, h0, h1⟩ := R.cutTimes e
  exact ⟨t, ⟨h0.trans_lt ht.1, ht.2.trans_le h1⟩, fun h => by simpa [h] using ht.1,
    fun h => by simpa [h] using ht.2, rfl⟩

/-- A deleted open arc lies on the old lower circles. -/
theorem cutArc_subset_lower (e : Fin (k + 1)) : cutArc hc o arc k t₀ t₁ e ⊆ range a := by
  intro y hy
  obtain ⟨t, ht, -, -, rfl⟩ := R.exists_time_of_mem_cutArc hy
  have := R.cells.arc_mem (pos hc o e) t (Ioo_subset_Icc_self ht)
  rwa [(colour_pos hc o e).trans R.strip.colour] at this

/-- A deleted open arc is off the new circles. -/
theorem cutArc_subset (e : Fin (k + 1)) :
    cutArc hc o arc k t₀ t₁ e ⊆ S \ newCircles hc o a b arc k γ t₀ t₁ := by
  intro y hy
  have hya := R.cutArc_subset_lower e hy
  obtain ⟨t, ht, h0, hk, rfl⟩ := R.exists_time_of_mem_cutArc hy
  have hnb := R.cells.arc_notMem_other (d := pos hc o e) ht
  rw [(colour_pos hc o e).trans R.strip.colour] at hnb
  have hek : (e : ℕ) ≤ k := Nat.lt_succ_iff.1 e.2
  refine ⟨R.cells.subset (Or.inl hya), fun hm => ?_⟩
  rcases hm with (⟨-, hm⟩ | hm) | hm
  · refine hm ?_
    rcases Nat.eq_zero_or_pos (e : ℕ) with he | he
    · refine Or.inl (Or.inl ?_)
      rw [he]
      exact ⟨t, ⟨h0 he, ht.2.le⟩, rfl⟩
    rcases hek.eq_or_lt with hek | hek
    · refine Or.inr ?_
      rw [hek]
      exact ⟨t, ⟨ht.1.le, hk hek⟩, rfl⟩
    · exact Or.inl (Or.inr (mem_biUnion (show (e : ℕ) ∈ Ico 1 k from ⟨he, hek⟩)
        (mem_image_of_mem _ (Ioo_subset_Icc_self ht))))
  · rcases R.crosscut_cases hm with h | h | ⟨-, h⟩
    · obtain ⟨he, rfl⟩ := R.pos_arc_inj hek (Nat.zero_le k) ht R.mem₀ h
      exact lt_irrefl _ (h0 he)
    · obtain ⟨he, rfl⟩ := R.pos_arc_inj hek le_rfl ht R.mem₁ h
      exact lt_irrefl _ (hk he)
    · exact h (Or.inl hya)
  · exact hnb hm

/-- Off the new circles are the points off the cut circles and the deleted open arcs. -/
theorem cut_cases {y : Y} (hy : y ∈ S \ newCircles hc o a b arc k γ t₀ t₁) :
    y ∈ S \ cutCircles a b γ ∨ ∃ e, y ∈ cutArc hc o arc k t₀ t₁ e := by
  by_cases hm : y ∈ cutCircles a b γ
  swap
  · exact Or.inl ⟨hy.1, hm⟩
  refine Or.inr ?_
  have hnb : y ∉ range b := fun h => hy.2 (Or.inr h)
  have hnγ : y ∉ γ '' Icc 0 1 := fun h => hy.2 (Or.inl (Or.inr h))
  obtain ⟨hya | hya⟩ | hyγ := hm
  rotate_left
  · exact absurd hya hnb
  · exact absurd hyγ hnγ
  have hD : y ∈ deletedPart hc o arc k t₀ t₁ :=
    by_contra fun h => hy.2 (Or.inl (Or.inl ⟨hya, h⟩))
  have h2 := R.two_le
  have hpt : ∀ p, y ≠ pt p := fun p e => hnb ((R.cells.readOff.crossings.2 _).1 ⟨p, e.symm⟩).2
  rcases hD with (⟨t, ht, rfl⟩ | hD) | ⟨t, ht, rfl⟩
  · have h1 : t < 1 := ht.2.lt_of_ne fun e => hpt _ (e.symm ▸ R.cells.arc_one _)
    exact ⟨0, t, by simp [show (0 : ℕ) ≠ k by omega, ht.1, h1], rfl⟩
  · simp only [mem_iUnion, exists_prop] at hD
    obtain ⟨i, hi, t, ht, rfl⟩ := hD
    have h0 : 0 < t := ht.1.lt_of_ne fun e => hpt _ (e ▸ R.cells.arc_zero _)
    have h1 : t < 1 := ht.2.lt_of_ne fun e => hpt _ (e.symm ▸ R.cells.arc_one _)
    refine ⟨⟨i, by have := hi.2; omega⟩, t, ?_, rfl⟩
    simp [show i ≠ 0 by have := hi.1; omega, show i ≠ k by have := hi.2; omega, h0, h1]
  · have h0 : 0 < t := ht.1.lt_of_ne fun e => hpt _ (e ▸ R.cells.arc_zero _)
    exact ⟨⟨k, by omega⟩, t, by simp [show k ≠ 0 by omega, h0, ht.2], rfl⟩

/-- The closure of a deleted open arc lies on its closed arc. -/
theorem closure_cutArc [T2Space Y] (e : Fin (k + 1)) :
    closure (cutArc hc o arc k t₀ t₁ e) ⊆ arc (pos hc o e) '' Icc 0 1 :=
  closure_minimal (image_mono fun _ ht => by
      obtain ⟨-, h0, h1⟩ := R.cutTimes e
      exact ⟨(h0.trans_lt ht.1).le, (ht.2.trans_le h1).le⟩)
    (isCompact_Icc.image_of_continuousOn (R.cells.continuous_arc _)).isClosed

/-- The closure of a deleted open arc meets no other one. -/
theorem disjoint_cutArc [T2Space Y] {e e' : Fin (k + 1)} (he : e ≠ e') :
    Disjoint (closure (cutArc hc o arc k t₀ t₁ e)) (cutArc hc o arc k t₀ t₁ e') := by
  refine disjoint_left.2 fun y hy hy' => ?_
  obtain ⟨t, ht, rfl⟩ := R.closure_cutArc e hy
  obtain ⟨s, hs, -, -, es⟩ := R.exists_time_of_mem_cutArc hy'
  have hp := R.cells.arc_notMem (pos hc o e') s hs
  rw [es] at hp
  rcases ht.1.eq_or_lt with rfl | h0
  · exact hp ⟨_, (R.cells.arc_zero _).symm⟩
  rcases ht.2.eq_or_lt with rfl | h1
  · exact hp ⟨_, (R.cells.arc_one _).symm⟩
  exact he (Fin.ext (R.pos_arc_inj (Nat.lt_succ_iff.1 e'.2) (Nat.lt_succ_iff.1 e.2) hs ⟨h0, h1⟩
    es).1.symm)

/-- The closure of a deleted open arc adds no point off the new circles. -/
theorem closure_cutArc_inter [T2Space Y] (e : Fin (k + 1)) :
    closure (cutArc hc o arc k t₀ t₁ e) ∩ (S \ newCircles hc o a b arc k γ t₀ t₁) ⊆
      cutArc hc o arc k t₀ t₁ e := by
  rintro y ⟨hy, hy'⟩
  rcases R.cut_cases hy' with h | ⟨e', h⟩
  · obtain ⟨t, ht, rfl⟩ := R.closure_cutArc e hy
    have := R.cells.arc_mem (pos hc o e) t ht
    rw [(colour_pos hc o e).trans R.strip.colour] at this
    exact absurd (Or.inl (Or.inl this)) h.2
  · by_cases he : e = e'
    · exact he ▸ h
    · exact absurd h (disjoint_left.1 (R.disjoint_cutArc he) hy)

/-! ### The two halves -/

variable (H : IsSquareMap a b pt c arc hc o k γ t₀ t₁ u u' Q α β)
include H

/-- A half is a component off the cut circles, and open. -/
theorem region_cut_rightHalf [T2Space Y] {y : Y} (hy : y ∈ rightHalf Q) :
    region S (cutCircles a b γ) y = rightHalf Q ∧ rightHalf Q ∈ 𝓝[S] y := by
  have hcl : ∀ {I : Set ℝ}, IsCompact I → I ⊆ Icc (-1) 1 → IsClosed (Q '' I ×ˢ Icc (-1) 1) :=
    fun hI hsub => ((hI.prod isCompact_Icc).image_of_continuousOn
      (H.continuousOn.mono (Set.prod_mono hsub Subset.rfl))).isClosed
  have hR := hcl (I := Icc 0 1) isCompact_Icc (Icc_subset_Icc_left (by norm_num))
  have hL := hcl (I := Icc (-1) 0) isCompact_Icc (Icc_subset_Icc_right zero_le_one)
  have hopen : ∀ z ∈ rightHalf Q, rightHalf Q ∈ 𝓝[S] z := by
    intro z hz
    have hz' := H.half_subset.1 hz
    have hS : cornerRegion (range a ∪ range b) c (corner hc o k 0) ∈ 𝓝[S] z := by
      have := R.cells.region_mem z (cornerRegion_subset c _ hz')
      rwa [region, ← connectedComponentIn_eq hz'] at this
    filter_upwards [hS, mem_nhdsWithin_of_mem_nhds (hL.isOpen_compl.mem_nhds
      (disjoint_left.1 (H.disjoint_rightHalf) hz))] with v hv hvL
    by_cases hγ : v ∈ γ '' Icc 0 1
    · rw [← H.middle] at hγ
      obtain ⟨s, hs, e⟩ := hγ
      exact absurd ⟨(0, s), ⟨⟨by norm_num, le_rfl⟩, hs⟩, e⟩ hvL
    rcases H.square_cut_cases hv hγ with h | h
    · exact h
    · exact absurd (image_mono (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) h) hvL
  refine ⟨connectedComponentIn_eq_of_isClopen ?_ H.half_subset.2 hy
    (fun z hz => nhdsWithin_mono _ sdiff_subset (hopen z hz)) ?_, hopen y hy⟩
  · exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (H.continuousOn.mono
      (Set.prod_mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left (by norm_num)))
        Ioo_subset_Icc_self))
  · rintro z ⟨hz, hzK⟩
    have hz' : z ∈ Q '' Icc 0 1 ×ˢ Icc (-1) 1 :=
      closure_minimal (image_mono (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)) hR hz
    have hreg : z ∈ cornerRegion (range a ∪ range b) c (corner hc o k 0) := by
      have hzC : z ∈ S \ (range a ∪ range b) := ⟨hzK.1, fun h => hzK.2 (Or.inl h)⟩
      have hy' := H.half_subset.1 hy
      rw [cornerRegion, region, connectedComponentIn_eq hy']
      refine R.cells.mem_region_of_mem_closure hzC (closure_mono ?_ hz)
      rw [region, ← connectedComponentIn_eq hy']
      exact H.half_subset.1
    rcases H.square_cut_cases hreg fun h => hzK.2 (Or.inr h) with h | h
    · exact h
    · exact absurd hz' (disjoint_left.1 (H.disjoint_leftHalf) h)

end IsResolution

namespace IsResolution

variable (R : IsResolution S a b w P pt c arc hc o L k N γ t₀ t₁)
include R

/-- A point off the cut circles has an open component. -/
theorem region_cut_mem_nhds [T2Space Y] {y : Y} (hy : y ∈ S \ cutCircles a b γ) :
    region S (cutCircles a b γ) y ∈ 𝓝[S] y := by
  have hy' : y ∈ S \ (range a ∪ range b) := ⟨hy.1, fun h => hy.2 (Or.inl h)⟩
  by_cases hsq : region S (range a ∪ range b) y =
      cornerRegion (range a ∪ range b) c (corner hc o k 0)
  swap
  · rw [R.region_cut_eq hy' hsq]
    exact R.cells.region_mem y hy'
  obtain ⟨Q, α, β, H, -⟩ := R.exists_squareMap
  rcases H.square_cut_cases (hsq ▸ mem_connectedComponentIn hy' : _)
    (fun h => hy.2 (Or.inr h)) with h | h
  · rw [(R.region_cut_rightHalf H h).1]
    exact (R.region_cut_rightHalf H h).2
  · rw [← rightHalf_neg] at h
    rw [(R.region_cut_rightHalf (H.neg R) h).1]
    exact (R.region_cut_rightHalf (H.neg R) h).2

/-- A component holds the points off the cut circles of its closure. -/
theorem mem_region_cut_of_mem_closure [T2Space Y]
    {y z : Y} (hy : y ∈ S \ cutCircles a b γ)
    (h : y ∈ closure (region S (cutCircles a b γ) z)) :
    y ∈ region S (cutCircles a b γ) z := by
  obtain ⟨V, hV, hyV, hsub⟩ := mem_nhdsWithin.1 (R.region_cut_mem_nhds hy)
  obtain ⟨v, hvV, hv⟩ := mem_closure_iff.1 h V hV hyV
  have hv' := hsub ⟨hvV, (connectedComponentIn_subset _ _ hv).1⟩
  rw [region, connectedComponentIn_eq hv, ← connectedComponentIn_eq hv']
  exact mem_connectedComponentIn hy

end IsResolution

/-! ### Tiles -/

namespace IsResolution

variable (R : IsResolution S a b w P pt c arc hc o L k N γ t₀ t₁)
  (hχ : IsSmallCharts a b (outsideArc hc o k) (resolvedLower hc o a arc k γ t₀ t₁)
    (γ '' Icc 0 1) c χ)

include R hχ

/-- A small corner is off the cut circles. -/
theorem cornerSet_subset_cut (x : Fin m × ZMod 4) :
    cornerSet (χ x.1) x.2 ⊆ S \ cutCircles a b γ := by
  intro y hy
  have hC := R.cells.readOff.cornerSet_subset x (hχ.cornerSet_subset x hy)
  obtain ⟨z, hz, rfl⟩ := hy
  exact ⟨hC.1, fun h => h.elim hC.2 (hχ.notMem _ z (Manifold3.sector_subset_ball _ hz))⟩

/-- A point of a small corner names its tile. -/
theorem region_cut_eq_tile {x : Fin m × ZMod 4} {y : Y} (hy : y ∈ cornerSet (χ x.1) x.2) :
    region S (cutCircles a b γ) y = tile a b γ χ x :=
  (connectedComponentIn_eq
    ((hχ.isPreconnected_cornerSet R.cells.readOff x).subset_connectedComponentIn
      ⟨_, cornerDir_mem_sector x.2, rfl⟩ (R.cornerSet_subset_cut hχ x) hy)).symm

/-- A small corner lies in its tile. -/
theorem cornerSet_subset_tile (x : Fin m × ZMod 4) :
    cornerSet (χ x.1) x.2 ⊆ tile a b γ χ x := fun _ hy =>
  R.region_cut_eq_tile hχ hy ▸ mem_connectedComponentIn (R.cornerSet_subset_cut hχ x hy)

/-- **A tile outside the first square is the old region.** -/
theorem tile_eq_region {x : Fin m × ZMod 4}
    (h : cornerRegion (range a ∪ range b) c x ≠
      cornerRegion (range a ∪ range b) c (corner hc o k 0)) :
    tile a b γ χ x = cornerRegion (range a ∪ range b) c x := by
  have hm := hχ.cornerSet_subset x (cornerDir_mem_cornerSet χ x)
  have e := R.cells.readOff.region_eq_of_mem hm
  rw [tile, cornerRegion, R.region_cut_eq (R.cells.readOff.cornerSet_subset x hm) (e ▸ h), e]

/-- The right half is the tile of its corners. -/
theorem tile_eq_rightHalf [T2Space Y]
    (H : IsSquareMap a b pt c arc hc o k γ t₀ t₁ u u' Q α β)
    {z : Fin m × ZMod 4} (hz : z ∈ square hc o k 1) {v : ℝ} (hv : v = 1 ∨ v = -1)
    (hzv : Q (1, v) = pt z.1) : tile a b γ χ z = rightHalf Q := by
  have hR := R.cells.readOff
  set q : ℝ → Y := fun s => Q (1 - s / 2, v * (1 - s / 2)) with hq
  have hbox : ∀ s ∈ Icc (0 : ℝ) 1, (1 - s / 2, v * (1 - s / 2)) ∈
      Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun s hs => by
    rcases hv with rfl | rfl <;>
      exact ⟨⟨by linarith [hs.2], by linarith [hs.1]⟩, by constructor <;> linarith [hs.1, hs.2]⟩
  have hqc : ContinuousOn q (Icc 0 1) :=
    H.continuousOn.comp (f := fun s : ℝ => (1 - s / 2, v * (1 - s / 2))) (by fun_prop) hbox
  have hin : ∀ s ∈ Ioc (0 : ℝ) 1, q s ∈ rightHalf Q := fun s hs => by
    refine mem_image_of_mem Q ⟨⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
    rcases hv with rfl | rfl <;> constructor <;> linarith [hs.1, hs.2]
  have hq0 : q 0 = pt z.1 := by simpa [hq] using hzv
  have hS : MapsTo q (Icc 0 1) S := fun s hs => by
    rcases hs.1.eq_or_lt with rfl | h0
    · rw [hq0]
      exact R.cells.subset (Or.inl ((hR.crossings.2 _).1 ⟨_, rfl⟩).1)
    · exact (H.half_subset.2 (hin s ⟨h0, hs.2⟩)).1
  have hev : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] 0,
      q s ∉ range a ∪ range b → ∃ j, q s ∈ cornerSet (c z.1) j :=
    ((hqc 0 (left_mem_Icc.2 zero_le_one)).tendsto_nhdsWithin hS).eventually
      (hq0.symm ▸ hR.eventually_mem_cornerSet _)
  obtain ⟨ρ, hρ, hρs⟩ := Metric.mem_nhdsWithin_iff.1 hev
  set δ := min (ρ / 2) 1 with hδdef
  have hδ : δ ∈ Ioc (0 : ℝ) 1 := ⟨lt_min (by linarith) one_pos, min_le_right _ _⟩
  obtain ⟨-, -, -, hinj⟩ := R.faceOf_square
  have hcor : ∀ s ∈ Ioc (0 : ℝ) 1, q (δ * s) ∈ cornerSet (c z.1) z.2 := by
    intro s hs
    have h0 : 0 < δ * s := mul_pos hδ.1 hs.1
    have h1 : δ * s ≤ δ := mul_le_of_le_one_right hδ.1.le hs.2
    have hsq := H.half_subset.1 (hin _ ⟨h0, h1.trans hδ.2⟩)
    obtain ⟨j, hj⟩ := hρs ⟨by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos h0]
      linarith [h1, min_le_left (ρ / 2) 1], h0.le, h1.trans hδ.2⟩ (cornerRegion_subset c _ hsq).2
    have e : cornerRegion (range a ∪ range b) c (z.1, j) =
        cornerRegion (range a ∪ range b) c (corner hc o k 0) :=
      ((hR.region_eq_of_mem (d := (z.1, j)) hj).symm).trans (connectedComponentIn_eq hsq).symm
    have : j = z.2 := congrArg Prod.snd (hinj (R.mem_square_of_region e) hz rfl)
    exact this ▸ hj
  obtain ⟨δ', hδ', hsmall⟩ := hχ.exists_mem_cornerSet hR (q := fun s => q (δ * s))
    (hqc.comp (by fun_prop) fun s hs =>
      ⟨mul_nonneg hδ.1.le hs.1, mul_le_one₀ hδ.2 hs.1 hs.2⟩) (by simp [hq0]) hcor
  rw [← R.region_cut_eq_tile hχ (hsmall δ' ⟨hδ'.1, le_rfl⟩)]
  exact (R.region_cut_rightHalf H
    (hin _ ⟨mul_pos hδ.1 hδ'.1, mul_le_one₀ hδ.2 hδ'.1.le hδ'.2⟩)).1

/-- **The two halves of the first square** and their corners. -/
theorem exists_halves [T2Space Y] : ∃ (Q : ℝ × ℝ → Y) (α β : ℝ → ℝ),
    IsSquareMap a b pt c arc hc o k γ t₀ t₁ (pos hc o 0) (pos hc o k) Q α β ∧
      α 0 = t₀ ∧ β 0 = t₁ ∧ tile a b γ χ (corner hc o 1 2) = rightHalf Q ∧
      tile a b γ χ (corner hc o (k + 1) 1) = rightHalf Q ∧
      tile a b γ χ (corner hc o 0 3) = leftHalf Q ∧
      tile a b γ χ (corner hc o k 0) = leftHalf Q := by
  obtain ⟨Q, α, β, H, hα, hβ⟩ := R.exists_squareMap
  have hl : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by simp
  have hr : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by simp
  refine ⟨Q, α, β, H, hα, hβ, ?_, ?_, ?_, ?_⟩
  · refine R.tile_eq_rightHalf hχ H (v := -1) (by simp [square]) (Or.inr rfl) ?_
    rw [H.bottom 1 hr, H.bottomTime.2.2.2, R.cells.arc_one, edge_pos hc o]
  · refine R.tile_eq_rightHalf hχ H (v := 1) (by simp [square]) (Or.inl rfl) ?_
    rw [H.top 1 hr, H.topTime.2.2.2, R.cells.arc_one, edge_pos hc o]
    rfl
  · rw [← rightHalf_neg]
    refine R.tile_eq_rightHalf hχ (H.neg R) (v := 1) (by simp [square]) (Or.inl rfl) ?_
    rw [H.bottom (-1) hl, H.bottomTime.2.2.1, R.cells.arc_zero]
    rfl
  · rw [← rightHalf_neg]
    refine R.tile_eq_rightHalf hχ (H.neg R) (v := -1) (by simp [square]) (Or.inr rfl) ?_
    show Q (-1, - -1) = _
    rw [neg_neg, H.top (-1) hl, H.topTime.2.2.1, R.cells.arc_zero]
    rfl

/-- A side of a deleted open arc in the first square lies in its half. -/
theorem eventually_square_side [T2Space Y] {e : Fin (k + 1)} {p : Y}
    (hp : p ∈ cutArc hc o arc k t₀ t₁ e) {x : Fin m × ZMod 4}
    (hx : x = corner hc o e 0 ∨ x = corner hc o ((e : ℕ) + 1) 2)
    (hsq : cornerRegion (range a ∪ range b) c x =
      cornerRegion (range a ∪ range b) c (corner hc o k 0)) :
    ∀ᶠ y in 𝓝[S] p, y ∈ cornerRegion (range a ∪ range b) c x → y ∉ cutCircles a b γ →
      y ∈ tile a b γ χ x := by
  obtain ⟨Q, α, β, H, hα, hβ, e12, -, -, ek0⟩ := R.exists_halves hχ
  have h := R.strip
  have hL := h.lt_right
  have hN := h.one_le
  have h2 := R.two_le
  have he := Nat.lt_succ_iff.1 e.2
  have hcl : ∀ {I : Set ℝ}, IsCompact I → I ⊆ Icc (-1) 1 → IsClosed (Q '' I ×ˢ Icc (-1) 1) :=
    fun hI hsub => ((hI.prod isCompact_Icc).image_of_continuousOn
      (H.continuousOn.mono (Set.prod_mono hsub Subset.rfl))).isClosed
  obtain ⟨t, ht, h0, hk, rfl⟩ := R.exists_time_of_mem_cutArc hp
  have hmem := R.mem_square_of_region hsq
  rw [mem_square_iff] at hmem
  rcases hx with rfl | rfl
  · obtain hek : (e : ℕ) = k := by
      rcases hmem with q | q | q | q <;>
        obtain ⟨e1, e2⟩ := (h.corner_inj (by omega) (by omega)).1 q <;>
        first | omega | exact absurd e2 (by decide)
    obtain ⟨ξ, hξ, eξ⟩ := intermediate_value_Ioo (by norm_num : (-1 : ℝ) ≤ 0)
      (H.topTime.1.mono (Icc_subset_Icc_right zero_le_one))
      (show t ∈ Ioo (β (-1)) (β 0) by rw [H.topTime.2.2.1, hβ]; exact ⟨ht.1, hk hek⟩)
    have hξI : ξ ∈ Icc (-1 : ℝ) 1 := ⟨hξ.1.le, by linarith [hξ.2]⟩
    have hout : arc (pos hc o e) t ∉ Q '' Icc 0 1 ×ˢ Icc (-1) 1 := by
      rintro ⟨q, hq, eq⟩
      rw [hek, ← eξ, ← H.top ξ hξI] at eq
      have := congrArg Prod.fst (H.injOn ⟨⟨by linarith [hq.1.1], hq.1.2⟩, hq.2⟩
        ⟨hξI, by simp⟩ eq)
      simp only at this
      linarith [hq.1.1, hξ.2]
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((hcl isCompact_Icc
      (Icc_subset_Icc_left (by norm_num))).isOpen_compl.mem_nhds hout)] with y hy hyr hyK
    rw [hek] at hyr ⊢
    rw [ek0]
    rcases H.square_cut_cases hyr (fun q => hyK (Or.inr q)) with q | q
    · exact absurd (image_mono (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) q) hy
    · exact q
  · obtain he0 : (e : ℕ) = 0 := by
      rcases hmem with q | q | q | q <;>
        obtain ⟨e1, e2⟩ := (h.corner_inj (by omega) (by omega)).1 q <;>
        first | omega | exact absurd e2 (by decide)
    obtain ⟨ξ, hξ, eξ⟩ := intermediate_value_Ioo (zero_le_one' ℝ)
      (H.bottomTime.1.mono (Icc_subset_Icc_left (by norm_num)))
      (show t ∈ Ioo (α 0) (α 1) by rw [H.bottomTime.2.2.2, hα]; exact ⟨h0 he0, ht.2⟩)
    have hξI : ξ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hξ.1], hξ.2.le⟩
    have hout : arc (pos hc o e) t ∉ Q '' Icc (-1) 0 ×ˢ Icc (-1) 1 := by
      rintro ⟨q, hq, eq⟩
      rw [he0, ← eξ, ← H.bottom ξ hξI] at eq
      have := congrArg Prod.fst (H.injOn ⟨⟨hq.1.1, by linarith [hq.1.2]⟩, hq.2⟩
        ⟨hξI, by simp⟩ eq)
      simp only at this
      linarith [hq.1.2, hξ.1]
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((hcl isCompact_Icc
      (Icc_subset_Icc_right zero_le_one)).isOpen_compl.mem_nhds hout)] with y hy hyr hyK
    rw [he0] at hyr ⊢
    rw [Nat.zero_add] at hyr ⊢
    rw [e12]
    have hsq' : cornerRegion (range a ∪ range b) c (corner hc o 1 2) =
        cornerRegion (range a ∪ range b) c (corner hc o k 0) := by
      simpa [he0] using hsq
    rcases H.square_cut_cases (hsq' ▸ hyr) (fun q => hyK (Or.inr q)) with q | q
    · exact q
    · exact absurd (image_mono (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) q) hy

/-- **A deleted open arc has one tile on either side.** -/
theorem eventually_side [T2Space Y] {e : Fin (k + 1)} {p : Y}
    (hp : p ∈ cutArc hc o arc k t₀ t₁ e) :
    ∀ᶠ y in 𝓝[S] p, y ∈ S \ newCircles hc o a b arc k γ t₀ t₁ →
      y ∈ cutArc hc o arc k t₀ t₁ e ∨ y ∈ tile a b γ χ (corner hc o e 0) ∨
        y ∈ tile a b γ χ (corner hc o ((e : ℕ) + 1) 2) := by
  have hW : IsClosed (⋃ e' ∈ Finset.univ.erase e, closure (cutArc hc o arc k t₀ t₁ e')) :=
    isClosed_biUnion_finset fun _ _ => isClosed_closure
  have hpW : p ∉ ⋃ e' ∈ Finset.univ.erase e, closure (cutArc hc o arc k t₀ t₁ e') := by
    simp only [mem_iUnion, exists_prop, Finset.mem_erase, Finset.mem_univ, and_true, not_exists,
      not_and]
    exact fun e' he' h => disjoint_left.1 (R.disjoint_cutArc he') h hp
  have hside : ∀ x, x = corner hc o e 0 ∨ x = corner hc o ((e : ℕ) + 1) 2 →
      ∀ᶠ y in 𝓝[S] p, y ∈ cornerRegion (range a ∪ range b) c x → y ∉ cutCircles a b γ →
        y ∈ tile a b γ χ x := by
    intro x hx
    by_cases hsq : cornerRegion (range a ∪ range b) c x =
        cornerRegion (range a ∪ range b) c (corner hc o k 0)
    · exact R.eventually_square_side hχ hp hx hsq
    · exact Eventually.of_forall fun y hy _ => R.tile_eq_region hχ hsq ▸ hy
  obtain ⟨t, ht, -, -, rfl⟩ := R.exists_time_of_mem_cutArc hp
  filter_upwards [R.cells.near_arc (pos hc o e) t ht,
    mem_nhdsWithin_of_mem_nhds (hW.isOpen_compl.mem_nhds hpW),
    hside _ (Or.inl rfl), hside _ (Or.inr rfl)] with y hy hyW hlo hhi hy'
  rcases R.cut_cases hy' with hK | ⟨e', he'⟩
  · rcases hy with q | q | q
    · exact absurd (Or.inl q) hK.2
    · rw [← corner_zero hc o] at q
      exact Or.inr (Or.inl (hlo q hK.2))
    · rw [edge_pos hc o] at q
      exact Or.inr (Or.inr (hhi q hK.2))
  · by_cases hee : e' = e
    · exact Or.inl (hee ▸ he')
    · exact absurd (mem_biUnion (show e' ∈ (Finset.univ.erase e : Finset _) by simp [hee])
        (subset_closure he')) hyW

/-- A tile meets the closure of a deleted open arc only from its two sides. -/
theorem tile_eq_of_mem_closure [T2Space Y] {e : Fin (k + 1)} {p : Y}
    (hp : p ∈ cutArc hc o arc k t₀ t₁ e) {x : Fin m × ZMod 4}
    (h : p ∈ closure (tile a b γ χ x)) :
    tile a b γ χ x = tile a b γ χ (corner hc o e 0) ∨
      tile a b γ χ x = tile a b γ χ (corner hc o ((e : ℕ) + 1) 2) := by
  obtain ⟨V, hV, hpV, hsub⟩ := mem_nhdsWithin.1 (R.eventually_side hχ hp)
  obtain ⟨y, hyV, hy⟩ := mem_closure_iff.1 h V hV hpV
  have hyK := cornerRegion_subset χ x hy
  rcases hsub ⟨hyV, hyK.1⟩ ⟨hyK.1, fun q => hyK.2 (newCircles_subset q)⟩ with q | q | q
  · exact absurd (Or.inl (Or.inl (R.cutArc_subset_lower e q))) hyK.2
  · exact Or.inl ((connectedComponentIn_eq hy).trans (connectedComponentIn_eq q).symm)
  · exact Or.inr ((connectedComponentIn_eq hy).trans (connectedComponentIn_eq q).symm)

omit hχ in
/-- The basepoint is off the cut circles. -/
theorem base_mem_cut : w ∈ S \ cutCircles a b γ := by
  have hw := R.cells.readOff.base.1
  refine R.region_subset_cut (fun e => R.corner_notMem ?_) (mem_connectedComponentIn hw)
  exact (R.cells.readOff.mem_base_iff _).2 e.symm

/-- Every region without the basepoint has the region of a corner. -/
theorem exists_newRegion_eq [T2Space Y] {y : Y}
    (hy : y ∈ S \ newCircles hc o a b arc k γ t₀ t₁)
    (hw : w ∉ region S (newCircles hc o a b arc k γ t₀ t₁) y) :
    ∃ x, cornerRegion (newCircles hc o a b arc k γ t₀ t₁) χ x =
      region S (newCircles hc o a b arc k γ t₀ t₁) y := by
  wlog hK : y ∈ S \ cutCircles a b γ generalizing y
  · obtain ⟨e, he⟩ := (R.cut_cases hy).resolve_left hK
    obtain ⟨t, ht, -, -, rfl⟩ := R.exists_time_of_mem_cutArc he
    obtain ⟨h, hh, hbot, hside⟩ := R.cells.strip (pos hc o e)
    have hline : ContinuousOn (fun s => h t s) (Icc 0 1) :=
      hh.comp (f := fun s : ℝ => (t, s)) (by fun_prop) fun s hs =>
        ⟨Ioo_subset_Icc_self ht, hs⟩
    have hγ : arc (pos hc o e) t ∉ γ '' Icc 0 1 := fun q => hy.2 (Or.inl (Or.inr q))
    have hγc : IsClosed (γ '' Icc 0 1) :=
      (isCompact_Icc.image_of_continuousOn R.continuousOn).isClosed
    obtain ⟨ρ, hρ, hρs⟩ := Metric.mem_nhdsWithin_iff.1 ((hline 0 (left_mem_Icc.2
      zero_le_one)).preimage_mem_nhdsWithin (hγc.isOpen_compl.mem_nhds
        (show h t 0 ∈ (γ '' Icc 0 1)ᶜ by rw [hbot t (Ioo_subset_Icc_self ht)]; exact hγ)))
    set δ := min (ρ / 2) 1
    have hδ : δ ∈ Ioc (0 : ℝ) 1 := ⟨lt_min (by linarith) one_pos, min_le_right _ _⟩
    have hseg : ∀ s ∈ Ioc (0 : ℝ) δ, h t s ∈ S \ cutCircles a b γ := fun s hs => by
      have hs1 : s ∈ Ioc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hδ.2⟩
      have hC := (hside s hs1).2.2 t (Ioo_subset_Icc_self ht)
      refine ⟨hC.1, fun q => q.elim hC.2 fun q => hρs ⟨?_, Ioc_subset_Icc_self hs1⟩ q⟩
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs.1]
      linarith [hs.2.trans (min_le_left _ _)]
    have hsub : (fun s => h t s) '' Icc 0 δ ⊆ S \ newCircles hc o a b arc k γ t₀ t₁ := by
      rintro _ ⟨s, hs, rfl⟩
      rcases hs.1.eq_or_lt with rfl | h0
      · show h t 0 ∈ _
        rw [hbot t (Ioo_subset_Icc_self ht)]
        exact hy
      · exact ⟨(hseg s ⟨h0, hs.2⟩).1, fun q => (hseg s ⟨h0, hs.2⟩).2 (newCircles_subset q)⟩
    have hconn := isPreconnected_Icc.image _ (hline.mono (Icc_subset_Icc_right hδ.2))
    have hmem := hconn.subset_connectedComponentIn
      ⟨0, left_mem_Icc.2 hδ.1.le, hbot t (Ioo_subset_Icc_self ht)⟩ hsub
      ⟨δ, right_mem_Icc.2 hδ.1.le, rfl⟩
    have heq := connectedComponentIn_eq hmem
    obtain ⟨x, hx⟩ := this (hsub ⟨δ, right_mem_Icc.2 hδ.1.le, rfl⟩)
      (by rwa [region, ← heq]) (hseg δ ⟨hδ.1, le_rfl⟩)
    exact ⟨x, hx.trans heq.symm⟩
  suffices ∃ x, tile a b γ χ x = region S (cutCircles a b γ) y by
    obtain ⟨x, hx⟩ := this
    exact ⟨x, connectedComponentIn_eq
      (tile_subset_newRegion (hc := hc) χ x (hx ▸ mem_connectedComponentIn hK))⟩
  have hy' : y ∈ S \ (range a ∪ range b) := ⟨hy.1, fun h => hK.2 (Or.inl h)⟩
  by_cases hsq : region S (range a ∪ range b) y =
      cornerRegion (range a ∪ range b) c (corner hc o k 0)
  swap
  · have hw' : w ∉ region S (range a ∪ range b) y := fun h => hw (by
      rw [← R.region_cut_eq hy' hsq] at h
      exact connectedComponentIn_mono _ (sdiff_subset_sdiff_right newCircles_subset) h)
    obtain ⟨x, hx⟩ := R.cells.readOff.exists_corner y hy' hw'
    rw [R.cells.readOff.cornerSet_subset_iff] at hx
    exact ⟨x, by rw [R.tile_eq_region hχ (hx ▸ hsq), R.region_cut_eq hy' hsq, hx]⟩
  obtain ⟨Q, α, β, H, -, -, e12, -, -, ek0⟩ := R.exists_halves hχ
  rcases H.square_cut_cases (hsq ▸ mem_connectedComponentIn hy' : _)
    (fun h => hK.2 (Or.inr h)) with h | h
  · exact ⟨_, e12.trans (R.region_cut_rightHalf H h).1.symm⟩
  · rw [← rightHalf_neg] at h
    exact ⟨_, (ek0.trans rightHalf_neg.symm).trans (R.region_cut_rightHalf (H.neg R) h).1.symm⟩

end IsResolution

end FloerAnalysis.BDC
