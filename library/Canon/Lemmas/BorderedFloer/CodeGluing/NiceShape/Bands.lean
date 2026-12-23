/-
Bands of neighbouring tracks are counted polygons.
-/
import Canon.Lemmas.BorderedFloer.CodeGluing.NiceShape.Rays

/-!
# Bands

A band is one track, or three side by side.  It is an embedded disc of squares and triangles whose
boundary turns at the far ends of its two outer rays, so it is counted between two generators
that differ there and have no point inside.

## Main definitions

* `BorderedFloer.CodeGluing.IsRun`: the labels a band can have.
* `BorderedFloer.CodeGluing.IsBand`, `bandSet`: bands and their corners.
* `BorderedFloer.CodeGluing.BandEnds`: generators at the two ends of a band.

## Main statements

* `BorderedFloer.CodeGluing.IsBand.isCountedPolygon`: a band is a counted polygon.
-/

namespace BorderedFloer.CodeGluing

open Finset Function HeegaardFloer

variable {m g : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P S : Finset (Fin m × ZMod 4)}
  {x y : Finset (Fin m)} {J : Finset (ZMod 4)} {H : ℕ}

/-- The sets of labels of bands. -/
def IsRun (J : Finset (ZMod 4)) : Prop :=
  J = {1} ∨ J = {2} ∨ J = {3} ∨ J = {1, 2, 3}

/-- The labels and squares of a band are unmarked and its tracks are there. -/
structure IsBand (p₀ : Fin m) (edge : Fin m × ZMod 4 → Fin m × ZMod 4)
    (P : Finset (Fin m × ZMod 4)) (J : Finset (ZMod 4)) (H : ℕ) : Prop where
  /-- The labels form a run. -/
  isRun : IsRun J
  /-- Each label has a track. -/
  track : ∀ j ∈ J, IsTrack p₀ edge j H
  /-- The triangles are unmarked. -/
  label_notMem : ∀ j ∈ J, (p₀, j) ∉ P
  /-- The squares are unmarked. -/
  square_notMem : ∀ j ∈ J, ∀ i < H, oppEnd (ray p₀ edge j i) ∉ P

/-- The corners of a band at a crossing of the ray from `k` whose arrival is the end `r`, the
band going on beyond when `more` holds. -/
def InBand (J : Finset (ZMod 4)) (k : ZMod 4) (more : Bool) (r c : ZMod 4) : Prop :=
  k ∈ J ∧ (c = r - 1 ∨ more = true ∧ c = r + 2) ∨ k - 1 ∈ J ∧ (c = r ∨ more = true ∧ c = r + 1)

instance (J : Finset (ZMod 4)) (k : ZMod 4) (more : Bool) (r c : ZMod 4) :
    Decidable (InBand J k more r c) := by
  unfold InBand
  infer_instance

/-- The rays of a band. -/
def bandRays (J : Finset (ZMod 4)) : Finset (ZMod 4) :=
  Finset.univ.filter fun k => k ∈ J ∨ k - 1 ∈ J

/-- The corners of a band. -/
def bandSet (p₀ : Fin m) (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (J : Finset (ZMod 4)) (H : ℕ) :
    Finset (Fin m × ZMod 4) :=
  J.image (Prod.mk p₀) ∪ (bandRays J).biUnion fun k => (Finset.range (H + 1)).biUnion fun i =>
    (Finset.univ.filter fun c => InBand J k (decide (i < H)) (ray p₀ edge k i).2 c).image
      (Prod.mk (ray p₀ edge k i).1)

/-- Generators at the two ends of a band. -/
structure BandEnds (p₀ : Fin m) (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (J : Finset (ZMod 4))
    (H : ℕ) (x y : Finset (Fin m)) : Prop where
  /-- The first outer ray ends at a point of `y`. -/
  near : ∀ k ∈ J, k - 1 ∉ J → (ray p₀ edge k H).1 ∈ y ∧ (ray p₀ edge k H).1 ∉ x
  /-- The second outer ray ends at a point of `x`. -/
  far : ∀ k, k ∉ J → k - 1 ∈ J → (ray p₀ edge k H).1 ∈ x ∧ (ray p₀ edge k H).1 ∉ y
  /-- No point is inside. -/
  inner : ∀ k ∈ J, k - 1 ∈ J → ∀ i < H, (ray p₀ edge k i).1 ∉ x ∪ y
  /-- The generators agree elsewhere. -/
  agree : ∀ p, p ≠ p₀ →
    (∀ k ∈ bandRays J, (k ∈ J ↔ k - 1 ∉ J) → p ≠ (ray p₀ edge k H).1) → (p ∈ x ↔ p ∈ y)

/-- Membership in the corners of a band. -/
theorem mem_bandSet {d : Fin m × ZMod 4} : d ∈ bandSet p₀ edge J H ↔ d.1 = p₀ ∧ d.2 ∈ J ∨
    ∃ k ∈ bandRays J, ∃ i ∈ Finset.range (H + 1),
      d.1 = (ray p₀ edge k i).1 ∧ InBand J k (decide (i < H)) (ray p₀ edge k i).2 d.2 := by
  obtain ⟨p, c⟩ := d
  simp only [bandSet, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro (⟨c', hc', rfl, rfl⟩ | ⟨k, hk, i, hi, c', hc', rfl, rfl⟩)
    · exact Or.inl ⟨rfl, hc'⟩
    · exact Or.inr ⟨k, hk, i, hi, rfl, hc'⟩
  · rintro (⟨rfl, hc⟩ | ⟨k, hk, i, hi, rfl, hc⟩)
    · exact Or.inl ⟨c, hc, rfl, rfl⟩
    · exact Or.inr ⟨k, hk, i, hi, c, hc, rfl, rfl⟩

/-- A finite set closed under passing to the next corner is closed under going back. -/
theorem faceNext_mem_iff_of_forward (hedge : ∀ d, edge (edge d) = d)
    (h : ∀ d ∈ S, faceNext edge d ∈ S) (d : Fin m × ZMod 4) : faceNext edge d ∈ S ↔ d ∈ S := by
  refine ⟨fun hd => ?_, h d⟩
  have hper := (faceNext_injective hedge).mem_periodicPts d
  have hit : ∀ i, (faceNext edge)^[i + 1] d ∈ S := fun i => by
    induction i with
    | zero => exact hd
    | succ i ih => rw [iterate_succ_apply']; exact h _ ih
  have := hit (minimalPeriod (faceNext edge) d - 1)
  rwa [Nat.sub_add_cancel (minimalPeriod_pos_of_mem_periodicPts hper),
    isPeriodicPt_minimalPeriod _ d] at this

namespace IsBand

/-- The rays of a band do not return. -/
theorem clear (hb : IsBand p₀ edge P J H) {k : ZMod 4} (hk : k ∈ bandRays J) :
    IsClear p₀ edge k H := by
  rcases (Finset.mem_filter.1 hk).2 with h | h
  · exact (hb.track k h).clear_left
  · have := (hb.track _ h).clear_right
    rwa [sub_add_cancel] at this

/-- **The crossings on the rays of a band are distinct.** -/
theorem crossing_injective (h : IsLoopCode p₀ edge low P) (hb : IsBand p₀ edge P J H)
    {k k' : ZMod 4} (hk : k ∈ bandRays J) (hk' : k' ∈ bandRays J) {i l : ℕ} (hi : i ≤ H)
    (hl : l ≤ H) (he : (ray p₀ edge k i).1 = (ray p₀ edge k' l).1) : k = k' ∧ i = l := by
  have hloop := (ray_loop h (hb.clear hk) hi).2
  rw [he, (ray_loop h (hb.clear hk') hl).2] at hloop
  have hloop' := Sum.inr_injective hloop
  have key₁ : ∀ k k' : ZMod 4, endLoop k' = endLoop k → k = k' ∨ k' = k + 2 := by decide
  rcases key₁ k k' hloop' with rfl | rfl
  · exact ⟨rfl, ray_crossing_injective h (hb.clear hk) hi hl he⟩
  · simp only [bandRays, Finset.mem_filter, Finset.mem_univ, true_and] at hk hk'
    have key : ∀ (J : Finset (ZMod 4)) (k : ZMod 4), k ∈ J ∨ k - 1 ∈ J →
        k + 2 ∈ J ∨ k + 2 - 1 ∈ J → (J = {1} ∨ J = {2} ∨ J = {3} ∨ J = {1, 2, 3}) →
        (k ∈ J ∧ k + 1 ∈ J) ∨ (k + 2 ∈ J ∧ k + 2 + 1 ∈ J) := by decide
    have h2 : k + 1 + 1 = k + 2 := by ring
    have h4 : k + 2 + 1 + 1 = k := by
      have key4 : ∀ k : ZMod 4, k + 2 + 1 + 1 = k := by decide
      exact key4 k
    rcases key J k hk hk' hb.isRun with ⟨ha, hb'⟩ | ⟨ha, hb'⟩
    · exact absurd (h2.symm ▸ he)
        (IsTrack.fst_ne h (hb.track k ha) (hb.track _ hb') hi hl)
    · exact absurd (h4.symm ▸ he.symm)
        (IsTrack.fst_ne h (hb.track _ ha) (hb.track _ hb') hl hi)

/-- The corners of a band at one of its crossings. -/
theorem mem_bandSet_ray (h : IsLoopCode p₀ edge low P) (hb : IsBand p₀ edge P J H) {k : ZMod 4}
    (hk : k ∈ bandRays J) {i : ℕ} (hi : i ≤ H) (c : ZMod 4) :
    ((ray p₀ edge k i).1, c) ∈ bandSet p₀ edge J H ↔
      InBand J k (decide (i < H)) (ray p₀ edge k i).2 c := by
  constructor
  · intro hm
    rcases mem_bandSet.1 hm with ⟨h0, -⟩ | ⟨k', hk', l, hl, he, hin⟩
    · exact absurd h0 (hb.clear hk i hi)
    · have hl' : l ≤ H := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
      obtain ⟨rfl, rfl⟩ := hb.crossing_injective h hk hk' hi hl' he
      exact hin
  · exact fun hin => mem_bandSet.2 (Or.inr
      ⟨k, hk, i, Finset.mem_range.2 (Nat.lt_succ_of_le hi), rfl, hin⟩)

/-- The corners of a band at the extra point are its labels. -/
theorem mem_bandSet_point (hb : IsBand p₀ edge P J H) (c : ZMod 4) :
    (p₀, c) ∈ bandSet p₀ edge J H ↔ c ∈ J := by
  refine ⟨fun hm => ?_, fun hc => mem_bandSet.2 (Or.inl ⟨rfl, hc⟩)⟩
  rcases mem_bandSet.1 hm with ⟨-, hc⟩ | ⟨k, hk, i, hi, he, -⟩
  · exact hc
  · exact absurd he.symm (hb.clear hk i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))

/-- The rays beside a label belong to the band. -/
theorem mem_bandRays {j : ZMod 4} (hj : j ∈ J) : j ∈ bandRays J ∧ j + 1 ∈ bandRays J := by
  simp [bandRays, hj]

/-- The five kinds of corners of a band. -/
theorem bandSet_cases {d : Fin m × ZMod 4} (hd : d ∈ bandSet p₀ edge J H) :
    (d.1 = p₀ ∧ d.2 ∈ J) ∨ ∃ j ∈ J, ∃ i ≤ H, d = nearCorner (ray p₀ edge j i) ∨
      d = ray p₀ edge (j + 1) i ∨ (i < H ∧ d = oppEnd (ray p₀ edge j i)) ∨
      (i < H ∧ d = ((ray p₀ edge (j + 1) i).1, (ray p₀ edge (j + 1) i).2 + 1)) := by
  rcases mem_bandSet.1 hd with hp | ⟨k, -, i, hi, he, hin⟩
  · exact Or.inl hp
  have hi' : i ≤ H := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  right
  rcases hin with ⟨hk, hc⟩ | ⟨hk, hc⟩
  · refine ⟨k, hk, i, hi', ?_⟩
    rcases hc with hc | ⟨hlt, hc⟩
    · exact Or.inl (Prod.ext he hc)
    · exact Or.inr (Or.inr (Or.inl ⟨of_decide_eq_true hlt, Prod.ext he hc⟩))
  · refine ⟨k - 1, hk, i, hi', ?_⟩
    rw [sub_add_cancel]
    rcases hc with hc | ⟨hlt, hc⟩
    · exact Or.inr (Or.inl (Prod.ext he hc))
    · exact Or.inr (Or.inr (Or.inr ⟨of_decide_eq_true hlt, Prod.ext he hc⟩))

/-- The corners beside a label in each row. -/
theorem row_mem (h : IsLoopCode p₀ edge low P) (hb : IsBand p₀ edge P J H) {j : ZMod 4}
    (hj : j ∈ J) {i : ℕ} (hi : i ≤ H) :
    nearCorner (ray p₀ edge j i) ∈ bandSet p₀ edge J H ∧
      ray p₀ edge (j + 1) i ∈ bandSet p₀ edge J H ∧
      (i < H → oppEnd (ray p₀ edge j i) ∈ bandSet p₀ edge J H ∧
        ((ray p₀ edge (j + 1) i).1, (ray p₀ edge (j + 1) i).2 + 1) ∈ bandSet p₀ edge J H) := by
  have hk := (mem_bandRays hj).1
  have hk' := (mem_bandRays hj).2
  have hj' : j + 1 - 1 ∈ J := by simpa using hj
  exact ⟨(hb.mem_bandSet_ray h hk hi _).2 (Or.inl ⟨hj, Or.inl rfl⟩),
    (hb.mem_bandSet_ray h hk' hi _).2 (Or.inr ⟨hj', Or.inl rfl⟩),
    fun hlt => ⟨(hb.mem_bandSet_ray h hk hi _).2 (Or.inl ⟨hj, Or.inr ⟨decide_eq_true hlt, rfl⟩⟩),
      (hb.mem_bandSet_ray h hk' hi _).2 (Or.inr ⟨hj', Or.inr ⟨decide_eq_true hlt, rfl⟩⟩)⟩⟩

/-- The next corner after each kind of corner. -/
theorem faceNext_row (h : IsLoopCode p₀ edge low P) {j : ZMod 4} (i : ℕ) :
    faceNext edge (p₀, j) = nearCorner (ray p₀ edge j 0) ∧
      faceNext edge (oppEnd (ray p₀ edge j i)) = nearCorner (ray p₀ edge j (i + 1)) ∧
      faceNext edge (ray p₀ edge (j + 1) 0) = (p₀, j) ∧
      faceNext edge (ray p₀ edge (j + 1) (i + 1)) =
        ((ray p₀ edge (j + 1) i).1, (ray p₀ edge (j + 1) i).2 + 1) := by
  refine ⟨rfl, by rw [ray_succ]; rfl, ?_, ?_⟩
  · rw [faceNext]
    simp [ray, h.edge_edge]
  · rw [faceNext, edge_ray_succ h]
    refine Prod.ext rfl ?_
    show (ray p₀ edge (j + 1) i).2 + 2 - 1 = _
    ring

/-- **A band is a union of faces.** -/
theorem isFaceUnion (h : IsLoopCode p₀ edge low P) (hb : IsBand p₀ edge P J H) :
    IsFaceUnion edge P (bandSet p₀ edge J H) := by
  refine ⟨faceNext_mem_iff_of_forward h.edge_edge fun d hd => ?_, fun d hd => ?_⟩
  · rcases bandSet_cases hd with
      ⟨hp, hc⟩ | ⟨j, hj, i, hi, rfl | rfl | ⟨hlt, rfl⟩ | ⟨hlt, rfl⟩⟩
    · rw [show d = (p₀, d.2) from Prod.ext hp rfl, (faceNext_row h 0).1]
      exact (hb.row_mem h hc (Nat.zero_le H)).1
    · rw [(hb.track j hj).row i hi]
      exact (hb.row_mem h hj hi).2.1
    · cases i with
      | zero =>
        rw [(faceNext_row h 0).2.2.1]
        exact (hb.mem_bandSet_point j).2 hj
      | succ i =>
        rw [(faceNext_row h i).2.2.2]
        exact ((hb.row_mem h hj (Nat.le_of_succ_le hi)).2.2 (Nat.lt_of_succ_le hi)).2
    · rw [(faceNext_row h i).2.1]
      exact (hb.row_mem h hj hlt).1
    · rw [(hb.track j hj).faceNext_back h hi]
      exact ((hb.row_mem h hj hi).2.2 hlt).1
  · have hnear : ∀ j ∈ J, ∀ i ≤ H, nearCorner (ray p₀ edge j i) ∉ P := fun j hj i hi => by
      cases i with
      | zero =>
        rw [← (faceNext_row h 0).1, h.faceNext_mem]
        exact hb.label_notMem j hj
      | succ i =>
        rw [← (faceNext_row h (j := j) i).2.1, h.faceNext_mem]
        exact hb.square_notMem j hj i (Nat.lt_of_succ_le hi)
    rcases bandSet_cases hd with
      ⟨hp, hc⟩ | ⟨j, hj, i, hi, rfl | rfl | ⟨hlt, rfl⟩ | ⟨hlt, rfl⟩⟩
    · rw [show d = (p₀, d.2) from Prod.ext hp rfl]
      exact hb.label_notMem _ hc
    · exact hnear j hj i hi
    · rw [← (hb.track j hj).row i hi, h.faceNext_mem]
      exact hnear j hj i hi
    · exact hb.square_notMem j hj i hlt
    · rw [← h.faceNext_mem, (hb.track j hj).faceNext_back h hi]
      exact hb.square_notMem j hj i hlt

/-- Two steps along a face of a band lead to another loop or pass the extra point. -/
theorem bigonCorners_eq_empty (h : IsLoopCode p₀ edge low P) (hb : IsBand p₀ edge P J H) :
    bigonCorners edge (bandSet p₀ edge J H) = ∅ := by
  refine Finset.filter_eq_empty_iff.2 fun d hd hfix => ?_
  have hloops : ∀ j ∈ J, ∀ i ≤ H, ∀ l ≤ H,
      (ray p₀ edge j i).1 ≠ (ray p₀ edge (j + 1) l).1 := fun j hj i hi l hl he => by
    have key : ∀ j : ZMod 4, j ≠ j + 1 := by decide
    exact key j (hb.crossing_injective h (mem_bandRays hj).1 (mem_bandRays hj).2 hi hl he).1
  rcases bandSet_cases hd with
    ⟨hp, hc⟩ | ⟨j, hj, i, hi, rfl | rfl | ⟨hlt, rfl⟩ | ⟨hlt, rfl⟩⟩
  · rw [show d = (p₀, d.2) from Prod.ext hp rfl, (faceNext_row h 0).1,
      (hb.track _ hc).row 0 (Nat.zero_le H)] at hfix
    exact (hb.track _ hc).clear_right 0 (Nat.zero_le H) ((Prod.ext_iff.1 hfix).1)
  · rw [(hb.track j hj).row i hi] at hfix
    cases i with
    | zero =>
      rw [(faceNext_row h 0).2.2.1] at hfix
      exact (hb.track j hj).clear_left 0 hi ((Prod.ext_iff.1 hfix).1).symm
    | succ i =>
      rw [(faceNext_row h i).2.2.2] at hfix
      exact hloops j hj _ hi i (Nat.le_of_succ_le hi) ((Prod.ext_iff.1 hfix).1).symm
  · cases i with
    | zero =>
      rw [(faceNext_row h 0).2.2.1, (faceNext_row h 0).1] at hfix
      exact hloops j hj 0 hi 0 hi ((Prod.ext_iff.1 hfix).1)
    | succ i =>
      rw [(faceNext_row h i).2.2.2, (hb.track j hj).faceNext_back h (Nat.le_of_succ_le hi)] at hfix
      exact hloops j hj i (Nat.le_of_succ_le hi) _ hi ((Prod.ext_iff.1 hfix).1)
  · rw [(faceNext_row h i).2.1, (hb.track j hj).row (i + 1) hlt] at hfix
    exact hloops j hj i hi _ hlt ((Prod.ext_iff.1 hfix).1).symm
  · rw [(hb.track j hj).faceNext_back h hi, (faceNext_row h i).2.1] at hfix
    exact hloops j hj _ hlt i hi ((Prod.ext_iff.1 hfix).1)

/-- A band in the search for the corners of a disc. -/
theorem isEmbeddedDisc_grow (h : IsLoopCode p₀ edge low P) (hb : IsBand p₀ edge P J H) :
    ∃ d ∈ bandSet p₀ edge J H,
      (grow edge (bandSet p₀ edge J H))^[(bandSet p₀ edge J H).card] {d} =
        bandSet p₀ edge J H := by
  obtain ⟨j₀, hj₀, hfirst⟩ : ∃ j₀ ∈ J, ∀ j ∈ J, j = j₀ ∨ j = j₀ + 1 ∧ j₀ + 1 ∈ J ∨
      j = j₀ + 1 + 1 ∧ j₀ + 1 ∈ J ∧ j₀ + 1 + 1 ∈ J := by
    rcases hb.isRun with rfl | rfl | rfl | rfl <;> decide
  refine ⟨(p₀, j₀), (hb.mem_bandSet_point _).2 hj₀,
    (iterate_grow_eq_iff_forall ((hb.mem_bandSet_point _).2 hj₀)).2 fun Q hQ hstep a ha => ?_⟩
  have hup : ∀ i, i ∈ J → i + 1 ∈ J → Q (p₀, i) → Q (p₀, i + 1) := fun i hi hi' =>
    hstep _ ((hb.mem_bandSet_point _).2 hi) _ ((hb.mem_bandSet_point _).2 hi')
      (Or.inr (Or.inl (Prod.ext rfl (add_sub_cancel_right _ _).symm)))
  have hlabel : ∀ j ∈ J, Q (p₀, j) := fun j hj => by
    rcases hfirst j hj with rfl | ⟨rfl, h1⟩ | ⟨rfl, h1, h2⟩
    · exact hQ
    · exact hup _ hj₀ h1 hQ
    · exact hup _ h1 h2 (hup _ hj₀ h1 hQ)
  have hrows : ∀ j ∈ J, ∀ i ≤ H, Q (nearCorner (ray p₀ edge j i)) ∧
      Q (ray p₀ edge (j + 1) i) ∧ (i < H → Q (oppEnd (ray p₀ edge j i)) ∧
        Q ((ray p₀ edge (j + 1) i).1, (ray p₀ edge (j + 1) i).2 + 1)) := by
    intro j hj i hi
    have hfar : ∀ i ≤ H, Q (nearCorner (ray p₀ edge j i)) → Q (ray p₀ edge (j + 1) i) ∧
        (i < H → Q (oppEnd (ray p₀ edge j i)) ∧
          Q ((ray p₀ edge (j + 1) i).1, (ray p₀ edge (j + 1) i).2 + 1)) := fun i hi hn => by
      obtain ⟨ha, hb', hc⟩ := hb.row_mem h hj hi
      have h1 := hstep _ ha _ hb' (Or.inr (Or.inr ((hb.track j hj).row i hi))) hn
      refine ⟨h1, fun hlt => ?_⟩
      obtain ⟨hu, hv⟩ := hc hlt
      have h2 := hstep _ hb' _ hv
        (Or.inr (Or.inl (Prod.ext rfl (add_sub_cancel_right _ _).symm))) h1
      exact ⟨hstep _ hv _ hu (Or.inr (Or.inr ((hb.track j hj).faceNext_back h hi))) h2, h2⟩
    have hnear : Q (nearCorner (ray p₀ edge j i)) := by
      induction i with
      | zero =>
        exact hstep _ ((hb.mem_bandSet_point _).2 hj) _ (hb.row_mem h hj hi).1
          (Or.inr (Or.inr (faceNext_row h 0).1)) (hlabel j hj)
      | succ i ih =>
        exact hstep _ ((hb.row_mem h hj (Nat.le_of_succ_le hi)).2.2 (Nat.lt_of_succ_le hi)).1 _
          (hb.row_mem h hj hi).1 (Or.inr (Or.inr (faceNext_row h i).2.1))
          ((hfar i (Nat.le_of_succ_le hi) (ih (Nat.le_of_succ_le hi))).2 (Nat.lt_of_succ_le hi)).1
    exact ⟨hnear, hfar i hi hnear⟩
  rcases bandSet_cases ha with
    ⟨hp, hc⟩ | ⟨j, hj, i, hi, rfl | rfl | ⟨hlt, rfl⟩ | ⟨hlt, rfl⟩⟩
  · rw [show a = (p₀, a.2) from Prod.ext hp rfl]
    exact hlabel _ hc
  · exact (hrows j hj i hi).1
  · exact (hrows j hj i hi).2.1
  · exact ((hrows j hj i hi).2.2 hlt).1
  · exact ((hrows j hj i hi).2.2 hlt).2

/-- The corners of a band at a crossing on one of its rays. -/
theorem band_count (J : Finset (ZMod 4)) (hJ : IsRun J) (k : ZMod 4) (hk : k ∈ bandRays J)
    (more : Bool) (r : ZMod 4) (hr : r = 0 ∨ r = 2) :
    ((univ.filter fun c => InBand J k more r c).card = 1 ↔ more = false ∧ (k ∈ J ↔ k - 1 ∉ J)) ∧
      (univ.filter fun c => InBand J k more r c).card ≠ 3 ∧
      ((univ.filter fun c => InBand J k more r c).card = 4 → more = true ∧ k ∈ J ∧ k - 1 ∈ J) ∧
      (∀ c, InBand J k more r c → InBand J k more r (c + 2) →
        InBand J k more r (c + 1) ∨ InBand J k more r (c + 3)) ∧
      ((if InBand J k more r 1 then 1 else 0) + (if InBand J k more r 3 then 1 else 0) -
        (if InBand J k more r 0 then 1 else 0) - (if InBand J k more r 2 then 1 else 0) : ℤ) =
        if more then 0 else if k ∈ J then (if k - 1 ∈ J then 0 else 1) else -1 := by
  simp only [bandRays, Finset.mem_filter, Finset.mem_univ, true_and] at hk
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rcases hJ with rfl | rfl | rfl | rfl <;>
    rcases hr with rfl | rfl <;> revert k more <;> decide

/-- **A band between generators at its ends is a counted polygon with its labels.** -/
theorem isCountedPolygon (h : IsLoopCode p₀ edge low P) (hb : IsBand p₀ edge P J H)
    (hx : IsBorderedGenerator p₀ low up x) (hy : IsBorderedGenerator p₀ low up y)
    (he : BandEnds p₀ edge J H x y) :
    IsCountedPolygon p₀ edge (bandSet p₀ edge J H) x y ∧
      pointLabels p₀ (bandSet p₀ edge J H) = J := by
  have hu := hb.isFaceUnion h
  have hcases : ∀ p, p ≠ p₀ → (∀ c, (p, c) ∉ bandSet p₀ edge J H) ∧
      (∀ k ∈ bandRays J, ∀ i ≤ H, p ≠ (ray p₀ edge k i).1) ∨
      ∃ k ∈ bandRays J, ∃ i ≤ H, p = (ray p₀ edge k i).1 := fun p hp => by
    by_cases hex : ∃ k ∈ bandRays J, ∃ i ≤ H, p = (ray p₀ edge k i).1
    · exact Or.inr hex
    · refine Or.inl ⟨fun c hc => ?_, fun k hk i hi e => hex ⟨k, hk, i, hi, e⟩⟩
      rcases mem_bandSet.1 hc with ⟨e, -⟩ | ⟨k, hk, i, hi, e, -⟩
      · exact hp e
      · exact hex ⟨k, hk, i, Nat.lt_succ_iff.1 (Finset.mem_range.1 hi), e⟩
  have hcount : ∀ k ∈ bandRays J, ∀ i ≤ H,
      cornerCount (bandSet p₀ edge J H) (ray p₀ edge k i).1 =
        (univ.filter fun c => InBand J k (decide (i < H)) (ray p₀ edge k i).2 c).card :=
    fun k hk i hi =>
      congrArg Finset.card (Finset.filter_congr fun c _ => hb.mem_bandSet_ray h hk hi c)
  have hnum : ∀ k ∈ bandRays J, ∀ i ≤ H, _ := fun k hk i hi =>
    band_count J hb.isRun k hk (decide (i < H)) _ (ray_loop h (hb.clear hk) hi).1
  have hlabels : pointLabels p₀ (bandSet p₀ edge J H) = J := by
    ext c
    simp [pointLabels, hb.mem_bandSet_point]
  have hloc : IsLocal p₀ (bandSet p₀ edge J H) x y := by
    refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p c hp hc hc2 => ?_⟩
    · rw [← jump_form]
      rcases hcases p hp with ⟨hno, hne⟩ | ⟨k, hk, i, hi, rfl⟩
      · have hag := he.agree p hp fun k hk _ => hne k hk H le_rfl
        simp only [hno, if_false, hag]
        split_ifs <;> simp
      · simp only [hb.mem_bandSet_ray h hk hi]
        rw [(hnum k hk i hi).2.2.2.2]
        by_cases hlt : i < H
        · rw [if_pos (decide_eq_true hlt)]
          have hag := he.agree _ hp fun k' hk' _ e => by
            obtain ⟨-, rfl⟩ := hb.crossing_injective h hk hk' hi le_rfl e
            exact lt_irrefl _ hlt
          simp only [hag, sub_self]
        · obtain rfl : i = H := le_antisymm hi (not_lt.1 hlt)
          rw [if_neg (by simp)]
          simp only [bandRays, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          by_cases hkJ : k ∈ J
          · by_cases hkJ' : k - 1 ∈ J
            · have hag := he.agree _ hp fun k' hk' hone e => by
                obtain ⟨rfl, -⟩ := hb.crossing_injective h
                  (Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩) hk' le_rfl le_rfl e
                exact hone.1 hkJ hkJ'
              simp [hkJ, hkJ', hag]
            · simp [hkJ, hkJ', (he.near k hkJ hkJ').1, (he.near k hkJ hkJ').2]
          · have hkJ' := hk.resolve_left hkJ
            simp [hkJ, (he.far k hkJ hkJ').1, (he.far k hkJ hkJ').2]
    · rcases hcases p hp with ⟨hno, -⟩ | ⟨k, hk, i, hi, rfl⟩
      · simp [cornerCount, hno]
      · rw [hcount k hk i hi]
        exact (hnum k hk i hi).2.1
    · have hp₀ : p ≠ p₀ := fun e => (Finset.mem_union.1 hp).elim (e ▸ hx.1) (e ▸ hy.1)
      rcases hcases p hp₀ with ⟨hno, -⟩ | ⟨k, hk, i, hi, rfl⟩
      · simp [cornerCount, hno]
      · rw [hcount k hk i hi]
        intro h4
        obtain ⟨hlt, hkJ, hkJ'⟩ := (hnum k hk i hi).2.2.1 h4
        exact he.inner k hkJ hkJ' i (of_decide_eq_true hlt) hp
    · rcases hcases p hp with ⟨hno, -⟩ | ⟨k, hk, i, hi, rfl⟩
      · exact absurd hc (hno c)
      · simp only [hb.mem_bandSet_ray h hk hi] at hc hc2 ⊢
        exact (hnum k hk i hi).2.2.2.1 c hc hc2
  have hturns : (turns p₀ (bandSet p₀ edge J H)).card = 2 := by
    have houter : ((bandRays J).filter fun k => k ∈ J ↔ k - 1 ∉ J).card = 2 := by
      rcases hb.isRun with rfl | rfl | rfl | rfl <;> decide
    rw [← houter]
    refine (Finset.card_bij (fun k _ => (ray p₀ edge k H).1) (fun k hk => ?_) (fun k hk k' hk' e =>
      (hb.crossing_injective h (Finset.mem_filter.1 hk).1 (Finset.mem_filter.1 hk').1 le_rfl le_rfl
        e).1) fun p hp => ?_).symm
    · obtain ⟨hk, hone⟩ := Finset.mem_filter.1 hk
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hb.clear hk H le_rfl, ?_⟩
      rw [hcount k hk H le_rfl]
      exact (hnum k hk H le_rfl).1.2 ⟨decide_eq_false (lt_irrefl H), hone⟩
    · obtain ⟨-, hp₀, hp1⟩ := Finset.mem_filter.1 hp
      rcases hcases p hp₀ with ⟨hno, -⟩ | ⟨k, hk, i, hi, rfl⟩
      · simp [cornerCount, hno] at hp1
      · rw [hcount k hk i hi] at hp1
        obtain ⟨hnlt, hone⟩ := (hnum k hk i hi).1.1 hp1
        obtain rfl : i = H := le_antisymm hi (not_lt.1 (of_decide_eq_false hnlt))
        exact ⟨k, Finset.mem_filter.2 ⟨hk, hone⟩, rfl⟩
  have hne : pointLabels p₀ (bandSet p₀ edge J H) ≠ ∅ := by
    rw [hlabels]
    rcases hb.isRun with rfl | rfl | rfl | rfl <;> decide
  have heuler := euler_half h hu hloc hx hy
  rw [if_neg hne, hturns, hb.bigonCorners_eq_empty h, Finset.card_empty, ends] at heuler
  exact ⟨(isCountedPolygon_iff h hu).2 ⟨hloc, ⟨by omega, no_opposite h hu hloc hx hy,
    hb.isEmbeddedDisc_grow h⟩, by rw [if_neg hne]; exact hturns⟩, hlabels⟩

end IsBand

end BorderedFloer.CodeGluing
