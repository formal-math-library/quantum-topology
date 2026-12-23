/-
Segments of a diagram stretched over the broken lines at their ends.
-/
import Canon.FoamCategories.Ball.Proofs.Transport.EnlargedPiece
import Canon.FoamCategories.Ball.Proofs.Transport.Stretch

/-!
# Stretched diagrams

A homeomorphism stretches each segment of an inner diagram over the broken lines at its ends.  The
broken lines and the segments then follow each other on the images in the direction of the
segments, so each keeps the direction of the parameter.

## Main definitions

* `FloerLinks.Enlarging.arcFrom`: the rest of a broken line from a point.
* `FloerLinks.Enlarging.Stretches`: such homeomorphisms.

## Main results

* `FloerLinks.Enlarging.Stretches.core_order`, `ring_order`: the directions.
-/

open Set GlFoam FoamCat
open FloerLinks.Enlarging.Joins (ends segment_ends pair_ends)

noncomputable section

namespace FloerLinks.Enlarging

variable {ι : Type} {R P : DrawnDiagram} {U₀ U : Set (ℝ × ℝ)} {m₀ m n : ℕ} {v : ι → ℕ → ℝ × ℝ}
  {fwd : ι → Bool} {F : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}

/-- The part of a broken line of `n` segments from its point `k` on. -/
def arcFrom (v : ι → ℕ → ℝ × ℝ) (n : ℕ) (i : ι) (k : ℕ) : Set (ℝ × ℝ) :=
  insert (v i n) (⋃ l ∈ Ico k n, segment ℝ (v i l) (v i (l + 1)))

/-- The end is on the rest of a broken line. -/
theorem end_mem_arcFrom (i : ι) (k : ℕ) : v i n ∈ arcFrom v n i k := mem_insert _ _

/-- The later segments are on the rest of a broken line. -/
theorem segment_subset_arcFrom {i : ι} {k l : ℕ} (hkl : k ≤ l) (hl : l < n) :
    segment ℝ (v i l) (v i (l + 1)) ⊆ arcFrom v n i k :=
  fun _ hx => mem_insert_of_mem _ (mem_biUnion (show l ∈ Ico k n from ⟨hkl, hl⟩) hx)

/-- The point from which the rest starts is on it. -/
theorem mem_arcFrom_self {i : ι} {k : ℕ} (hk : k ≤ n) : v i k ∈ arcFrom v n i k := by
  rcases hk.eq_or_lt with rfl | hlt
  · exact end_mem_arcFrom i k
  · exact segment_subset_arcFrom le_rfl hlt (left_mem_segment ℝ _ _)

/-- The rest from a later point is smaller. -/
theorem arcFrom_anti {i : ι} {k l : ℕ} (hkl : k ≤ l) : arcFrom v n i l ⊆ arcFrom v n i k :=
  insert_subset_insert (biUnion_subset_biUnion_left fun _ hj => ⟨hkl.trans hj.1, hj.2⟩)

/-- Each point of the rest of a broken line is joined in it to the end. -/
theorem joinedIn_arcFrom {i : ι} {k : ℕ} {x : ℝ × ℝ} (hx : x ∈ arcFrom v n i k) :
    JoinedIn (arcFrom v n i k) x (v i n) := by
  -- from a point of the line to the next
  have step : ∀ l, k ≤ l → l < n → ∀ y ∈ segment ℝ (v i l) (v i (l + 1)),
      JoinedIn (arcFrom v n i k) y (v i (l + 1)) := fun l hkl hl y hy =>
    (((convex_segment _ _).isPathConnected ⟨y, hy⟩).joinedIn _ hy _ (right_mem_segment ℝ _ _)).mono
      (segment_subset_arcFrom hkl hl)
  have chain : ∀ d l, n = l + d → k ≤ l → JoinedIn (arcFrom v n i k) (v i l) (v i n) := by
    intro d
    induction d with
    | zero =>
      intro l hl _
      rw [show l = n by omega]
      exact .refl (end_mem_arcFrom i k)
    | succ d ih =>
      intro l hl hkl
      exact (step l hkl (by omega) _ (left_mem_segment ℝ _ _)).trans
        (ih (l + 1) (by omega) (by omega))
  rcases mem_insert_iff.1 hx with rfl | hx
  · exact .refl (end_mem_arcFrom i k)
  obtain ⟨l, hl, hx⟩ := mem_iUnion₂.1 hx
  exact (step l hl.1 hl.2 x hx).trans (chain (n - (l + 1)) (l + 1)
    (by have := hl.2; omega) (by have := hl.1; omega))

/-- The rest of a broken line is connected. -/
theorem isPreconnected_arcFrom (i : ι) (k : ℕ) : IsPreconnected (arcFrom v n i k) :=
  (IsPathConnected.isConnected ⟨v i n, end_mem_arcFrom i k, fun _ hx =>
    (joinedIn_arcFrom hx).symm⟩).isPreconnected

namespace Joins

variable (hj : Joins R P U₀ U m₀ m n v fwd)
include hj

/-- Of a broken line only the first point is in the small disc. -/
theorem eq_start_of_mem_arcFrom {i : ι} {k : ℕ} {x : ℝ × ℝ} (hx : x ∈ arcFrom v n i k)
    (hxU : x ∈ U₀) : x = v i 0 := by
  rcases mem_insert_iff.1 hx with rfl | hx
  · rw [hj.eq_zero_of_mem i le_rfl hxU]
  obtain ⟨l, hl, hx⟩ := mem_iUnion₂.1 hx
  rw [← insert_endpoints_openSegment] at hx
  rcases hx with rfl | rfl | hx
  · rw [hj.eq_zero_of_mem i hl.2.le hxU]
  · exact congrArg (v i) (hj.eq_zero_of_mem i hl.2 hxU)
  · exact absurd hxU (hj.open_subset i l hl.2 hx).2

/-- A broken line is off the interior of the small disc. -/
theorem notMem_interior_arcFrom {i : ι} {k : ℕ} {x : ℝ × ℝ} (hx : x ∈ arcFrom v n i k) :
    x ∉ interior U₀ := fun h => (hj.start_mem i).2
  (hj.eq_start_of_mem_arcFrom hx (interior_subset h) ▸ h)

/-- The rest of a broken line after a point is without it. -/
theorem notMem_arcFrom_succ {i : ι} {k : ℕ} (hk : k < n) : v i k ∉ arcFrom v n i (k + 1) := by
  intro hx
  rcases mem_insert_iff.1 hx with hx | hx
  · exact hk.ne (hj.point_inj hk.le le_rfl hx).2
  obtain ⟨l, hl, hx⟩ := mem_iUnion₂.1 hx
  obtain ⟨-, h | ⟨hkl, h⟩ | ⟨hlk, -⟩⟩ :=
    hj.meet i i k l hk hl.2 _ (left_mem_segment ℝ _ _) hx
  · have := hl.1
    omega
  · exact absurd (hj.point_inj hk.le hl.2.le h).2 (by omega)
  · have := hl.1
    omega

end Joins

/-- The homeomorphism stretches the segments in the small disc over the broken lines at their ends
and keeps their other ends and their crossing points. -/
structure Stretches (R P : DrawnDiagram) (U₀ U : Set (ℝ × ℝ)) (m₀ m n : ℕ)
    (v : ι → ℕ → ℝ × ℝ) (fwd : ι → Bool) (F : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) : Prop
    extends Joins R P U₀ U m₀ m n v fwd where
  /-- Where a broken line leads outwards, an inner segment stops. -/
  inner_end : ∀ i, fwd i = true → ∃ e, InDisc R U₀ e ∧ R.head e = v i 0
  /-- The ends inside stay. -/
  end_fixed : ∀ e, InDisc R U₀ e → ∀ x, x = R.tail e ∨ x = R.head e → x ∈ interior U₀ → F x = x
  /-- The crossing points inside stay. -/
  cross_fixed : ∀ x : Fin R.numCrossings, m₀ ≤ (x : ℕ) → ∀ p,
    Placement.IsCrossPoint R x p → F p = p
  /-- The start of a broken line goes to its end. -/
  start_map : ∀ i, F (v i 0) = v i n
  /-- A segment goes onto itself with the broken lines at its ends. -/
  image_eq : ∀ e, InDisc R U₀ e → F '' segment ℝ (R.tail e) (R.head e) =
    segment ℝ (R.tail e) (R.head e) ∪
      ⋃ i ∈ {i | v i 0 = R.tail e ∨ v i 0 = R.head e}, arcFrom v n i 0

namespace Stretches

variable (hs : Stretches R P U₀ U m₀ m n v fwd F) {f : Fin R.numEdges} (hf : InDisc R U₀ f)
include hs hf

/-- A segment is part of its image. -/
theorem segment_subset_image :
    segment ℝ (R.tail f) (R.head f) ⊆ F '' segment ℝ (R.tail f) (R.head f) := by
  rw [hs.image_eq f hf]
  exact subset_union_left

/-- The broken line at an end of a segment is part of its image. -/
theorem arcFrom_subset_image {i : ι} (hi : v i 0 = R.tail f ∨ v i 0 = R.head f) (k : ℕ) :
    arcFrom v n i k ⊆ F '' segment ℝ (R.tail f) (R.head f) := by
  rw [hs.image_eq f hf]
  exact fun x hx => Or.inr (mem_biUnion (x := i) hi (arcFrom_anti (Nat.zero_le k) hx))

/-- **The segment keeps its direction.** -/
theorem core_order : stretchParam (R.tail f) (R.head f) F (R.tail f) <
    stretchParam (R.tail f) (R.head f) F (R.head f) := by
  have hth := R.tail_ne_head f
  have ht := hs.segment_subset_image hf (left_mem_segment ℝ _ _)
  have hh := hs.segment_subset_image hf (right_mem_segment ℝ _ _)
  have hne : stretchParam (R.tail f) (R.head f) F (R.tail f) ≠
      stretchParam (R.tail f) (R.head f) F (R.head f) := fun e =>
    hth (stretchParam_injOn hth ht hh e)
  by_cases hti : R.tail f ∈ interior U₀
  · refine lt_of_le_of_ne (le_trans (le_of_eq ?_) (lineMap_stretchParam hth hh).2.1) hne
    rw [stretchParam, (F.symm_apply_eq).2 (hs.end_fixed f hf _ (.inl rfl) hti).symm]
    simpa using RoundMoves.segParam_lineMap hth 0
  by_cases hhi : R.head f ∈ interior U₀
  · refine lt_of_le_of_ne (le_trans (lineMap_stretchParam hth ht).2.2 (le_of_eq ?_)) hne
    rw [stretchParam, (F.symm_apply_eq).2 (hs.end_fixed f hf _ (.inr rfl) hhi).symm]
    simpa using (RoundMoves.segParam_lineMap hth 1).symm
  obtain ⟨i, -, hv⟩ := hs.inner_tail f hf hti
  refine lt_of_prefix hth (isPreconnected_arcFrom i 0) (hs.arcFrom_subset_image hf (.inl hv) 0)
    ?_ (hv ▸ mem_arcFrom_self (Nat.zero_le n)) hh fun hmem => hth ?_
  · rw [← hv, hs.start_map]
    exact end_mem_arcFrom i 0
  · rw [← hv, hs.eq_start_of_mem_arcFrom hmem hf.2]

/-- **A broken line keeps the direction.** -/
theorem ring_order {a : ι × Fin n} (ha : v a.1 0 = R.tail f ∨ v a.1 0 = R.head f) :
    segment ℝ (ends v fwd a).1 (ends v fwd a).2 ⊆ F '' segment ℝ (R.tail f) (R.head f) ∧
      stretchParam (R.tail f) (R.head f) F (ends v fwd a).1 <
        stretchParam (R.tail f) (R.head f) F (ends v fwd a).2 := by
  obtain ⟨i, k⟩ := a
  have hsub : segment ℝ (v i k) (v i (k + 1)) ⊆ F '' segment ℝ (R.tail f) (R.head f) :=
    (segment_subset_arcFrom (Nat.zero_le _) k.2).trans (hs.arcFrom_subset_image hf ha 0)
  refine ⟨by rwa [segment_ends], ?_⟩
  have hth := R.tail_ne_head f
  have hni := (hs.start_mem i).2
  rcases ha with e | e
  · obtain ⟨j, hj, hv⟩ := hs.inner_tail f hf (e ▸ hni)
    obtain rfl : i = j := hs.eq_of_start (e.trans hv.symm)
    have hi : fwd i = false := hj
    simp only [ends, hi, Bool.false_eq_true, if_false]
    refine lt_of_prefix hth (isPreconnected_arcFrom i (k + 1))
      (hs.arcFrom_subset_image hf (.inl e) _) ?_ (mem_arcFrom_self k.2)
      (hsub (left_mem_segment ℝ _ _)) (hs.notMem_arcFrom_succ k.2)
    rw [← e, hs.start_map]
    exact end_mem_arcFrom i _
  · obtain ⟨j, hj, hv⟩ := hs.inner_head f hf (e ▸ hni)
    obtain rfl : i = j := hs.eq_of_start (e.trans hv.symm)
    have hi : fwd i = true := hj
    simp only [ends, hi, if_true]
    refine lt_of_suffix hth (isPreconnected_arcFrom i (k + 1))
      (hs.arcFrom_subset_image hf (.inr e) _) ?_ (mem_arcFrom_self k.2)
      (hsub (left_mem_segment ℝ _ _)) (hs.notMem_arcFrom_succ k.2)
    rw [← e, hs.start_map]
    exact end_mem_arcFrom i _

omit hf in
/-- A crossing point in the small disc is on no broken line. -/
theorem crossPoint_notMem_arcFrom {x : Fin R.numCrossings} (hx : m₀ ≤ (x : ℕ)) {p : ℝ × ℝ}
    (hp : Placement.IsCrossPoint R x p) (i : ι) (k : ℕ) : p ∉ arcFrom v n i k := fun hmem => by
  obtain ⟨q, hq, h₁, h₂, -⟩ := Placement.exists_crossPoint x
  obtain rfl := Placement.crossPoint_unique hp hq
  have hin := hs.fit₀.2.2.2 x hx
  exact hs.notMem_interior_arcFrom hmem (hs.convex₀.openSegment_subset hin.1.1 hin.1.2
    (R.tail_ne_head _) (mem_openSegment_of_ne_left_right (Ne.symm h₁) (Ne.symm h₂) hp.1))

end Stretches

end FloerLinks.Enlarging

end
