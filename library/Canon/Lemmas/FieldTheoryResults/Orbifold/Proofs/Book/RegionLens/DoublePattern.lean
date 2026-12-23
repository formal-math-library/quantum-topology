/-
The double of a region as a pattern of triangles on the surface of the rounded handlebody.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.Pattern
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.PatternGerm
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.SheetGerm
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Spanning.HandlebodyAtoms

/-!
# The double of a region

Over the disc with holes the surface of the rounded handlebody has two sheets, so the triangles of
a region pattern give twice as many triangles on the surface.  Across a shared edge a triangle
meets its neighbour on the same sheet, across an outer edge itself on the other sheet.  Above, a
triangle is positive if the increasing order of its corners runs anticlockwise, below if it runs
clockwise.

## Main definitions

* `FieldTheoryResults.Orbifold.doubleIndex`: the numbering of the triangles of the double.
* `FieldTheoryResults.Orbifold.doublePattern`: the pattern.

## Main results

* `FieldTheoryResults.Orbifold.doublePattern_tri`, `doublePattern_positive`: its triangles and signs.
* `FieldTheoryResults.Orbifold.isSmooth_doublePattern`: it is smooth at the centres.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology
open Relation (EqvGen)
open DefectTQFT.SurgeryHQFT.OpenBook.Model (Vertex)
open Canon.HandlebodyProfile (Surface edge)
open Canon.StandardSurface (lift plane InRegion continuous_lift lift_plane leftOrientation sign)
open Manifold.WhitneyPlane (planeOrientation oPlane)

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {g : ℕ} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} {h : 1 + g ≤ g + 2}
  {K : ℝ × ℝ × ℝ → ℂ}

/-- A pattern lies over the disc with holes. -/
theorem IsRegionPattern.profile_nonneg (hδ : IsRegionPattern g δ) (x : RegionIndex g)
    (q : stdSimplex ℝ (Fin 3)) : 0 ≤ planeProfile g (δ x q) :=
  (Set.ext_iff.1 hδ.cover (δ x q)).1 (mem_iUnion.2 ⟨x, mem_range_self q⟩)

/-- Shared edges of a pattern agree. -/
theorem IsRegionPattern.eq_across (hδ : IsRegionPattern g δ) {x x' : RegionIndex g} {l l' : Fin 3}
    (hx : regionAcross x l = some (x', l')) (r : stdSimplex ℝ (Fin 2)) :
    δ x (stdSimplex.map l.succAbove r) = δ x' (stdSimplex.map l'.succAbove r) := by
  refine (hδ.glue (by omega) _ _ _ _).2 ⟨regionPoint_across _ hx r, fun k b e e' => ?_⟩
  subst e e'
  simp only [regionAcross] at hx
  split_ifs at hx <;> simp at hx

/-- A point of a triangle is open, a vertex, or an open point of an edge. -/
theorem simplex_cases (q : stdSimplex ℝ (Fin 3)) :
    (∀ l, 0 < q l) ∨ (∃ l, q = stdSimplex.vertex l) ∨ ∃ l, q l = 0 ∧ ∀ m, m ≠ l → 0 < q m := by
  have hs := stdSimplex.sum_eq_one q
  have h0 := stdSimplex.zero_le q
  rw [Fin.sum_univ_three] at hs
  by_cases hv : ∃ l, q l = 1
  · obtain ⟨l, hl⟩ := hv
    refine Or.inr (Or.inl ⟨l, stdSimplex.ext (funext fun m => ?_)⟩)
    rcases eq_or_ne m l with rfl | hm
    · simpa using hl
    · simpa [Pi.single_eq_of_ne hm] using eq_zero_of_eq_one hl hm
  push Not at hv
  by_cases hz : ∃ l, q l = 0
  · obtain ⟨l, hl⟩ := hz
    refine Or.inr (Or.inr ⟨l, hl, fun m hm => (h0 m).lt_of_ne fun e => ?_⟩)
    fin_cases l <;> fin_cases m <;> simp at hl hm e <;>
      first
        | exact hv 0 (by linarith)
        | exact hv 1 (by linarith)
        | exact hv 2 (by linarith)
  push Not at hz
  exact Or.inl fun l => (h0 l).lt_of_ne (hz l).symm

/-! ### The triangles and their edges -/

/-- The edge glued to an edge of the double. -/
def doubleMate : (RegionIndex g × Bool) × Fin 3 → (RegionIndex g × Bool) × Fin 3
  | ((x, c), l) =>
    match regionAcross x l with
    | none => ((x, !c), l)
    | some (x', l') => ((x', c), l')

/-- An outer edge is glued to itself on the other sheet. -/
theorem doubleMate_none {x : RegionIndex g} {l : Fin 3} (hx : regionAcross x l = none) (c : Bool) :
    doubleMate ((x, c), l) = ((x, !c), l) := by
  simp [doubleMate, hx]

/-- A shared edge is glued to the neighbour's on the same sheet. -/
theorem doubleMate_some {x x' : RegionIndex g} {l l' : Fin 3}
    (hx : regionAcross x l = some (x', l')) (c : Bool) :
    doubleMate ((x, c), l) = ((x', c), l') := by
  simp [doubleMate, hx]

/-- The gluing of the double is mutual. -/
theorem doubleMate_doubleMate (a : (RegionIndex g × Bool) × Fin 3) :
    doubleMate (doubleMate a) = a := by
  obtain ⟨⟨x, c⟩, l⟩ := a
  rcases hx : regionAcross x l with _ | ⟨x', l'⟩
  · rw [doubleMate_none hx, doubleMate_none hx, Bool.not_not]
  · rw [doubleMate_some hx, doubleMate_some (regionAcross_symm hx)]

/-- No edge of the double is glued to itself. -/
theorem doubleMate_ne (a : (RegionIndex g × Bool) × Fin 3) : doubleMate a ≠ a := by
  obtain ⟨⟨x, c⟩, l⟩ := a
  rcases hx : regionAcross x l with _ | ⟨x', l'⟩
  · rw [doubleMate_none hx]
    simp
  · rw [doubleMate_some hx]
    simp [regionAcross_ne hx]

/-- A point of an edge and the point on the glued edge. -/
def DoubleStep (z z' : (RegionIndex g × Bool) × stdSimplex ℝ (Fin 3)) : Prop :=
  ∃ k q, z.2 = stdSimplex.map (Fin.succAbove k) q ∧
    z' = ((doubleMate (z.1, k)).1, stdSimplex.map (doubleMate (z.1, k)).2.succAbove q)

/-- Two corners of the double are one point by steps. -/
def CornerJoined (a : RegionIndex g × Bool) (m : Fin 3) (a' : RegionIndex g × Bool)
    (m' : Fin 3) : Prop :=
  EqvGen DoubleStep (a, stdSimplex.vertex m) (a', stdSimplex.vertex m')

/-- A corner on an edge is joined to the corner of that name on the glued edge. -/
theorem cornerJoined_of_mate {a a' : RegionIndex g × Bool} {m m' l : Fin 3} (hm : m ≠ l)
    (ha : (doubleMate (a, l)).1 = a') (he : regionCorner a'.1 m' = regionCorner a.1 m) :
    CornerJoined a m a' m' := by
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hm
  refine EqvGen.rel _ _ ⟨l, stdSimplex.vertex j, (stdSimplex.map_vertex _ _).symm, ?_⟩
  rw [stdSimplex.map_vertex, ha]
  refine Prod.ext rfl (congrArg stdSimplex.vertex (regionCorner_injective a'.1 (he.trans ?_)))
  obtain ⟨x, c⟩ := a
  rcases hx : regionAcross x l with _ | ⟨x', l'⟩
  · rw [doubleMate_none hx] at ha ⊢
    subst ha
    rfl
  · rw [doubleMate_some hx] at ha ⊢
    subst ha
    exact regionCorner_across hx j

/-- The gap after a slot is glued to it along the edge at the right end, on the same sheet. -/
theorem doubleMate_slot_left (k : Fin g) (b c : Bool) :
    (doubleMate ((.inl (k, b), c), leftIdx b)).1 = (.inr (k.succ, b), c) := by
  simp [doubleMate, regionAcross, (idx_ne b).1]

/-- The gap before a slot is glued to it along the edge at the left end, on the same sheet. -/
theorem doubleMate_slot_right (k : Fin g) (b c : Bool) :
    (doubleMate ((.inl (k, b), c), rightIdx b)).1 = (.inr (k.castSucc, b), c) := by
  simp [doubleMate, regionAcross, (idx_ne b).2.1, (idx_ne b).2.2]

/-- A slot changes the sheet at its slit. -/
theorem doubleMate_slot_pole (k : Fin g) (b c : Bool) :
    (doubleMate ((.inl (k, b), c), poleIdx b)).1 = (.inl (k, b), !c) := by
  simp [doubleMate, regionAcross]

/-- A gap changes sides between its two ends. -/
theorem doubleMate_gap_pole (k : Fin (g + 1)) (b c : Bool) :
    (doubleMate ((.inr (k, b), c), poleIdx b)).1 = (.inr (k, !b), c) := by
  simp [doubleMate, regionAcross]

/-- The first gap changes the sheet at its right end. -/
theorem doubleMate_first (b c : Bool) :
    (doubleMate ((.inr ((0 : Fin (g + 1)), b), c), leftIdx b)).1 = (.inr (0, b), !c) := by
  simp [doubleMate, regionAcross, (idx_ne b).1]

/-- The last gap changes the sheet at its left end. -/
theorem doubleMate_last (b c : Bool) :
    (doubleMate ((.inr (Fin.last g, b), c), rightIdx b)).1 = (.inr (Fin.last g, b), !c) := by
  simp [doubleMate, regionAcross, (idx_ne b).2.1, (idx_ne b).2.2]

/-- All corners at a pole are joined. -/
theorem cornerJoined_pole (x : RegionIndex g) (c : Bool) :
    CornerJoined (x, c) (poleIdx (regionAbove x))
      (.inr (0, regionAbove x), true) (poleIdx (regionAbove x)) := by
  have key : ∀ (b : Bool) (k : Fin (g + 1)) (c : Bool),
      CornerJoined (.inr (k, b), c) (poleIdx b) (.inr (0, b), true) (poleIdx b) := fun b k => by
    induction k using Fin.induction with
    | zero =>
      intro c
      cases c
      · exact cornerJoined_of_mate (idx_ne b).1.symm (doubleMate_first b false) rfl
      · exact EqvGen.refl _
    | succ k ih =>
      intro c
      exact ((cornerJoined_of_mate (idx_ne b).1.symm (doubleMate_slot_left k b c)
          (by simp [regionCorner, regionAbove, endCorners_idx])).symm _ _).trans _ _ _
        ((cornerJoined_of_mate (idx_ne b).2.1.symm (doubleMate_slot_right k b c)
          (by simp [regionCorner, regionAbove, endCorners_idx])).trans _ _ _ (ih c))
  rcases x with ⟨k, b⟩ | ⟨k, b⟩
  · exact (cornerJoined_of_mate (idx_ne b).2.1.symm (doubleMate_slot_right k b c)
      (by simp [regionCorner, regionAbove, endCorners_idx])).trans _ _ _ (key b k.castSucc c)
  · exact key b k c

/-- All corners at a left end are joined. -/
theorem cornerJoined_left (x : RegionIndex g) (c : Bool) :
    CornerJoined (x, c) (leftIdx (regionAbove x))
      (.inr (leftGap x, true), true) (leftIdx true) := by
  have turn : ∀ (k : Fin (g + 1)) (b c : Bool),
      CornerJoined (.inr (k, b), c) (leftIdx b) (.inr (k, true), c) (leftIdx true) := by
    rintro k (_ | _) c
    · exact cornerJoined_of_mate (idx_ne false).1 (doubleMate_gap_pole k false c)
        (by simp [regionCorner, regionAbove, leftGap, endCorners_idx])
    · exact EqvGen.refl _
  have slot : ∀ (k : Fin g) (b c : Bool),
      CornerJoined (.inl (k, b), c) (leftIdx b) (.inr (k.castSucc, b), c) (leftIdx b) :=
    fun k b c =>
    cornerJoined_of_mate (idx_ne b).2.2.symm (doubleMate_slot_right k b c)
      (by simp [regionCorner, regionAbove, leftGap, endCorners_idx])
  have key : ∀ (k : Fin (g + 1)) (c : Bool),
      CornerJoined (.inr (k, true), c) (leftIdx true) (.inr (k, true), true) (leftIdx true) := by
    rintro k (_ | _)
    · induction k using Fin.lastCases with
      | last => exact cornerJoined_of_mate (idx_ne true).2.2.symm (doubleMate_last true false) rfl
      | cast k =>
        exact ((slot k true false).symm _ _).trans _ _ _
          ((cornerJoined_of_mate (idx_ne true).1 (doubleMate_slot_pole k true false) rfl).trans
            _ _ _ (slot k true true))
    · exact EqvGen.refl _
  rcases x with ⟨k, b⟩ | ⟨k, b⟩
  · exact (slot k b c).trans _ _ _ ((turn k.castSucc b c).trans _ _ _ (key k.castSucc c))
  · exact (turn k b c).trans _ _ _ (key k c)

/-- All corners at a right end are joined. -/
theorem cornerJoined_right (x : RegionIndex g) (c : Bool) :
    CornerJoined (x, c) (rightIdx (regionAbove x))
      (.inr (rightGap x, true), true) (rightIdx true) := by
  have turn : ∀ (k : Fin (g + 1)) (b c : Bool),
      CornerJoined (.inr (k, b), c) (rightIdx b) (.inr (k, true), c) (rightIdx true) := by
    rintro k (_ | _) c
    · exact cornerJoined_of_mate (idx_ne false).2.1 (doubleMate_gap_pole k false c)
        (by simp [regionCorner, regionAbove, rightGap, endCorners_idx])
    · exact EqvGen.refl _
  have slot : ∀ (k : Fin g) (b c : Bool),
      CornerJoined (.inl (k, b), c) (rightIdx b) (.inr (k.succ, b), c) (rightIdx b) := fun k b c =>
    cornerJoined_of_mate (idx_ne b).2.2 (doubleMate_slot_left k b c)
      (by simp [regionCorner, regionAbove, rightGap, endCorners_idx])
  have key : ∀ (k : Fin (g + 1)) (c : Bool),
      CornerJoined (.inr (k, true), c) (rightIdx true) (.inr (k, true), true) (rightIdx true) := by
    rintro k (_ | _)
    · induction k using Fin.cases with
      | zero => exact cornerJoined_of_mate (idx_ne true).2.2 (doubleMate_first true false) rfl
      | succ k =>
        exact ((slot k true false).symm _ _).trans _ _ _
          ((cornerJoined_of_mate (idx_ne true).2.1 (doubleMate_slot_pole k true false) rfl).trans
            _ _ _ (slot k true true))
    · exact EqvGen.refl _
  rcases x with ⟨k, b⟩ | ⟨k, b⟩
  · exact (slot k b c).trans _ _ _ ((turn k.succ b c).trans _ _ _ (key k.succ c))
  · exact (turn k b c).trans _ _ _ (key k c)

/-- **All corners of one name are joined.** -/
theorem cornerJoined_of_eq {x x' : RegionIndex g} {m m' : Fin 3}
    (e : regionCorner x m = regionCorner x' m') (c c' : Bool) :
    CornerJoined (x, c) m (x', c') m' := by
  rcases regionCorner_cases x m with ⟨rfl, e₁⟩ | ⟨rfl, e₁⟩ | ⟨rfl, e₁⟩ <;>
    rcases regionCorner_cases x' m' with ⟨rfl, e₂⟩ | ⟨rfl, e₂⟩ | ⟨rfl, e₂⟩ <;>
    rw [e₁, e₂] at e <;>
    first
      | (cases hb : regionAbove x <;> simp [hb, poleVertex] at e; done)
      | (cases hb : regionAbove x' <;> simp [hb, poleVertex] at e; done)
      | skip
  · have hb : regionAbove x = regionAbove x' := by
      cases h₁ : regionAbove x <;> cases h₂ : regionAbove x' <;> simp [h₁, h₂, poleVertex] at e ⊢
    have h₂ := cornerJoined_pole x' c'
    rw [← hb] at h₂ ⊢
    exact (cornerJoined_pole x c).trans _ _ _ (h₂.symm _ _)
  · have hk : leftGap x = leftGap x' := by simpa using e
    have h₂ := cornerJoined_left x' c'
    rw [← hk] at h₂
    exact (cornerJoined_left x c).trans _ _ _ (h₂.symm _ _)
  · have hk : rightGap x = rightGap x' := by simpa using e
    have h₂ := cornerJoined_right x' c'
    rw [← hk] at h₂
    exact (cornerJoined_right x c).trans _ _ _ (h₂.symm _ _)

/-! ### The gluing -/

variable (hδ : IsRegionPattern g δ) (hK : IsRegionChart h δ K)

/-- A triangle of the double. -/
def doubleTri (a : RegionIndex g × Bool) : C(stdSimplex ℝ (Fin 3), Surface g) :=
  ⟨fun q => lift g a.2 (δ a.1 q),
    continuous_lift a.2 (δ a.1).continuous fun q => inRegion_of_nonneg (hδ.profile_nonneg a.1 q)⟩

include hK in
/-- **Glued edges agree.** -/
theorem doubleTri_edge (a : RegionIndex g × Bool) (l : Fin 3) (r : stdSimplex ℝ (Fin 2)) :
    doubleTri hδ a (stdSimplex.map l.succAbove r) =
      doubleTri hδ (doubleMate (a, l)).1 (stdSimplex.map (doubleMate (a, l)).2.succAbove r) := by
  obtain ⟨x, c⟩ := a
  rcases hx : regionAcross x l with _ | ⟨x', l'⟩
  · rw [doubleMate_none hx]
    have hnn := hδ.profile_nonneg x (stdSimplex.map l.succAbove r)
    refine (lift_eq_lift_iff hnn hnn).2 ⟨rfl, Or.inr (hnn.antisymm' (le_of_not_gt fun hp => ?_))⟩
    refine regionPoint_notMem_of_outer h hx ?_ ((hK.profile_pos_iff x _).1 hp)
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    exact Finset.sum_eq_zero fun j hj =>
      absurd (Finset.mem_filter.1 hj).2 (Fin.succAbove_ne l j)
  · rw [doubleMate_some hx]
    exact congrArg (lift g c) (hδ.eq_across hx r)

include hK in
/-- **Equal points are joined by steps.** -/
theorem doubleTri_glued {a a' : RegionIndex g × Bool} {q q' : stdSimplex ℝ (Fin 3)}
    (e : doubleTri hδ a q = doubleTri hδ a' q') : EqvGen DoubleStep (a, q) (a', q') := by
  obtain ⟨x, c⟩ := a
  obtain ⟨x', c'⟩ := a'
  obtain ⟨hu, hc⟩ :=
    (lift_eq_lift_iff (hδ.profile_nonneg x q) (hδ.profile_nonneg x' q')).1 e
  obtain ⟨hpt, hside⟩ := (hδ.glue h x x' q q').1 hu
  rcases simplex_cases q with hq | ⟨m, rfl⟩ | ⟨l, hl, hq⟩
  · obtain ⟨rfl, rfl⟩ := hδ.eq_of_eq x x' q q' hq hu
    obtain rfl : c = c' := hc.resolve_right (hδ.pos x q hq).ne'
    exact EqvGen.refl _
  · obtain ⟨m', hm', hq'⟩ := mem_range_regionCorner h hpt (m := m) (by simp)
    have e' : q' = stdSimplex.vertex m' := stdSimplex.ext <| funext fun j => by
      have h1 : q' m' = 1 := hq'.trans (by simp)
      rcases eq_or_ne j m' with rfl | hj
      · simpa using h1
      · simpa [Pi.single_eq_of_ne hj] using eq_zero_of_eq_one h1 hj
    rw [e']
    exact cornerJoined_of_eq hm'.symm c c'
  · have hshare : ∀ m, m ≠ l → regionCorner x m ∈ range (regionCorner x') := fun m hm => by
      obtain ⟨m', hm', -⟩ := mem_range_regionCorner h hpt (hq m hm).ne'
      exact ⟨m', hm'⟩
    obtain ⟨r, rfl⟩ := stdSimplex.exists_map_succAbove_eq l q hl
    have hinner : ∀ {y l'}, regionAcross x l = some (y, l') → c = c' := fun hy =>
      hc.resolve_right
        ((hK.profile_pos_iff x _).2 (regionPoint_mem_of_inner h hy hl hq)).ne'
    rcases regionAcross_of_share hshare with rfl | ⟨l', hx⟩ | ⟨k, b, rfl, rfl, rfl⟩
    · obtain rfl := regionPoint_injective h x' hpt
      rcases eq_or_ne c c' with rfl | hne
      · exact EqvGen.refl _
      rcases hy : regionAcross x' l with _ | ⟨y, l'⟩
      · refine EqvGen.rel _ _ ⟨l, r, rfl, ?_⟩
        rw [doubleMate_none hy]
        cases c <;> cases c' <;> simp at hne ⊢
      · exact absurd (hinner hy) hne
    · obtain rfl := hinner hx
      refine EqvGen.rel _ _ ⟨l, r, rfl, ?_⟩
      rw [doubleMate_some hx]
      rw [regionPoint_across h hx] at hpt
      exact Prod.ext rfl (regionPoint_injective h x' hpt).symm
    · obtain ⟨j, hj⟩ := hside k b rfl rfl
      rcases eq_or_ne j (poleIdx b) with rfl | hjp
      · rw [hl] at hj
        exact absurd hj zero_ne_one
      · obtain ⟨n₁, n₂, n₃⟩ := idx_ne b
        rcases idx_cases b j with rfl | rfl | rfl
        · exact absurd rfl hjp
        · exact absurd (eq_zero_of_eq_one hj n₃) (hq _ n₂).ne'
        · exact absurd (eq_zero_of_eq_one hj n₃.symm) (hq _ n₁).ne'

/-! ### The pattern -/

/-- The numbering of the triangles of the double. -/
def doubleIndex (g : ℕ) : RegionIndex g × Bool ≃ Fin (Fintype.card (RegionIndex g × Bool)) :=
  Fintype.equivFin _

include hK in
/-- **The double of a region pattern.** -/
def doublePattern : SurfacePattern (atomSurface g).surface where
  card := Fintype.card (RegionIndex g × Bool)
  tri i := doubleTri hδ ((doubleIndex g).symm i)
  positive i := regionClockwise ((doubleIndex g).symm i).1 ^^ ((doubleIndex g).symm i).2
  mate a := (doubleIndex g (doubleMate ((doubleIndex g).symm a.1, a.2)).1,
    (doubleMate ((doubleIndex g).symm a.1, a.2)).2)
  mate_mate a := by simp [doubleMate_doubleMate]
  mate_ne a e := doubleMate_ne ((doubleIndex g).symm a.1, a.2) <| Prod.ext
    ((doubleIndex g).injective
      ((congrArg Prod.fst e).trans ((doubleIndex g).apply_symm_apply _).symm))
    (congrArg Prod.snd e :)
  tri_edge a q := by
    simp only [Equiv.symm_apply_apply]
    exact doubleTri_edge hδ hK ((doubleIndex g).symm a.1) a.2 q
  direction a := by
    obtain ⟨⟨x, c⟩, ha⟩ : ∃ y, y = (doubleIndex g).symm a.1 := ⟨_, rfl⟩
    simp only [← ha, Equiv.symm_apply_apply]
    rcases hx : regionAcross x a.2 with _ | ⟨x', l'⟩
    · rw [doubleMate_none hx]
      cases regionClockwise x <;> cases c <;> cases (a.2 == 1) <;> rfl
    · rw [doubleMate_some hx]
      have := regionClockwise_across hx
      revert this
      cases regionClockwise x <;> cases regionClockwise x' <;> cases c <;>
        cases (a.2 == 1) <;> cases (l' == 1) <;> simp
  glued z z' e := by
    have key := doubleTri_glued hδ hK e
    let f : (RegionIndex g × Bool) × stdSimplex ℝ (Fin 3) →
        Fin (Fintype.card (RegionIndex g × Bool)) × stdSimplex ℝ (Fin 3) :=
      fun y => (doubleIndex g y.1, y.2)
    have hf : ∀ {R : Fin (Fintype.card (RegionIndex g × Bool)) × stdSimplex ℝ (Fin 3) →
        Fin (Fintype.card (RegionIndex g × Bool)) × stdSimplex ℝ (Fin 3) → Prop},
        (∀ y y', DoubleStep y y' → R (f y) (f y')) →
          ∀ {y y'}, EqvGen DoubleStep y y' → EqvGen R (f y) (f y') := fun {R} hR {y y'} hy => by
      induction hy with
      | rel y y' hs => exact EqvGen.rel _ _ (hR y y' hs)
      | refl y => exact EqvGen.refl _
      | symm _ _ _ ih => exact ih.symm _ _
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂
    have hz : ∀ w : Fin (Fintype.card (RegionIndex g × Bool)) × stdSimplex ℝ (Fin 3),
        f ((doubleIndex g).symm w.1, w.2) = w := fun w => by simp [f]
    rw [← hz z, ← hz z']
    refine hf ?_ key
    rintro y y' ⟨k, r, hr, rfl⟩
    exact ⟨k, r, hr, by simp only [f, Equiv.symm_apply_apply]⟩
  surjective p₀ := by
    obtain ⟨p, rfl⟩ : ∃ p : Surface g, p = p₀ := ⟨p₀, rfl⟩
    have hnn : 0 ≤ planeProfile g (plane p) := by
      rw [planeProfile_eq, Canon.HandlebodyProfile.profile_congr
        (q' := Canon.RegularFunction.incl p) (by simp [plane]) (by simp [plane]),
        ← Canon.StandardSurface.sq_height]
      positivity
    obtain ⟨x, q, hq⟩ := mem_iUnion.1 ((Set.ext_iff.1 hδ.cover (plane p)).2 hnn)
    obtain ⟨c, hc⟩ : ∃ c, 0 ≤ sign c * Canon.RegularFunction.incl p 2 := by
      rcases le_total 0 (Canon.RegularFunction.incl p 2) with hz | hz
      · exact ⟨true, by simpa [sign] using hz⟩
      · exact ⟨false, by simpa [sign] using hz⟩
    refine ⟨doubleIndex g (x, c), q, ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact (congrArg (lift g c) hq).trans (lift_plane hc)
  vertex_injective i l m e := by
    have hu := ((lift_eq_lift_iff (hδ.profile_nonneg _ _) (hδ.profile_nonneg _ _)).1 e).1
    exact stdSimplex.vertex_injective (regionPoint_injective h _ ((hδ.glue h _ _ _ _).1 hu).1)

/-- A triangle of the double is a triangle of the pattern read on a sheet. -/
theorem doublePattern_tri (x : RegionIndex g) (c : Bool) (q : stdSimplex ℝ (Fin 3)) :
    (doublePattern hδ hK).tri (doubleIndex g (x, c)) q = lift g c (δ x q) := by
  show doubleTri hδ ((doubleIndex g).symm (doubleIndex g (x, c))) q = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The sign of a triangle of the double. -/
theorem doublePattern_positive (x : RegionIndex g) (c : Bool) :
    (doublePattern hδ hK).positive (doubleIndex g (x, c)) = (regionClockwise x ^^ c) := by
  simp [doublePattern]

/-- The surface has the orientation of its collar. -/
theorem atomSurface_orientation (g : ℕ) :
    (atomSurface g).surface.orientation = leftOrientation g :=
  congrArg Manifold.Orientation.ofOther (DefectTQFT.AGS.boundarySurface_reverse_orientation g)

/-- **The double is smooth at the centres of its triangles.** -/
theorem isSmooth_doublePattern : (doublePattern hδ hK).IsSmooth := by
  have germ : ∀ x c, (doublePattern hδ hK).centreGerm (doubleIndex g (x, c)) =
      lift g c ∘ centreMap (δ x) := fun x c => funext fun z => by
    simp only [SurfacePattern.centreGerm, centreMap, comp_apply]
    split_ifs with h₁ h₂ h₂
    · exact doublePattern_tri hδ hK x c _
    · exact absurd h₁ h₂
    · exact absurd h₂ h₁
    · exact doublePattern_tri hδ hK x c _
  have main : ∀ x c, ∃ (f : ℝ × ℝ → ℝ × ℝ) (D : ℝ × ℝ →L[ℝ] ℝ × ℝ),
      (doublePattern hδ hK).centreGerm (doubleIndex g (x, c)) = lift g c ∘ f ∧
      (∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ f z) ∧ HasFDerivAt f D 0 ∧
      (∀ᶠ v in 𝓝 (f 0), planeProfile g v = edge) ∧
      0 < (bif !regionClockwise x then 1 else -1) * LinearMap.det (D : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) :=
    fun x c => by
      obtain ⟨D, hsm, hD, hdet⟩ := exists_hasFDerivAt_centreMap hδ hK x
      exact ⟨_, D, germ x c, hsm, hD, (continuousAt_centreMap (δ x)).2 ▸ hδ.flat x, hdet⟩
  refine ⟨fun i => ?_, fun i => ?_⟩
  · obtain ⟨⟨x, c⟩, rfl⟩ := (doubleIndex g).surjective i
    obtain ⟨f, D, e, hsm, hD, hflat, hdet⟩ := main x c
    rw [e]
    exact isLocalDiffeomorphAt_lift_comp hsm hD hflat _ hdet c
  · obtain ⟨⟨x, c⟩, rfl⟩ := (doubleIndex g).surjective i
    obtain ⟨f, D, e, hsm, hD, hflat, hdet⟩ := main x c
    have hp := preservesAt_lift_comp hsm hD hflat _ hdet c
    have hb : (regionClockwise x ^^ c) = ((!regionClockwise x) == c) := by
      cases regionClockwise x <;> cases c <;> rfl
    rw [doublePattern_positive, atomSurface_orientation, e, hb]
    exact hp

end FieldTheoryResults.Orbifold

end
