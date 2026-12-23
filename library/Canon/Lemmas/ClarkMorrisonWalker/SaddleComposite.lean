/-
Two successive saddles glue to the surface between the outer states.
-/
import Canon.ClarkMorrisonWalker.Composition
import Canon.Lemmas.ClarkMorrisonWalker.SaddleClass

/-!
# Composites of saddles

If every crossing changes its resolution at most once on the way through a middle state, the two
saddles glue to the surface between the outer states: seams and classes of points correspond, and
the Euler characteristic of a glued region is half the number of its darts at crossings that the
outer states both resolve in the disoriented way.

## Main results

* `Diagram.PD.saddleSurface_comp_isHomeomorphic`.
-/

noncomputable section

open scoped Classical

namespace Diagram.PD

open ClarkMorrisonWalker Function Sum

variable {D : PD} {o : D.Orientation} {s t u : D.State}

/-- The seam over a crossing that both states resolve in the disoriented way joins the marks of
one kind. -/
theorem seamOf_vertical {c : D.Crossing} (hs : D.IsDisorientedAt o s c)
    (hu : D.IsDisorientedAt o u c) (k : Bool) :
    (D.saddleSurface o s u).seamOf (.inl (D.markEquiv o s (⟨c, hs⟩, k))) =
      (D.saddleSurface o s u).seamOf (.inr (D.markEquiv o u (⟨c, hu⟩, k))) := by
  have e := seamOf_stateMate (u := u) (.inl (D.markEquiv o s (⟨c, hs⟩, k)))
  rw [stateMate_inl, dif_pos hu] at e
  exact e.symm

/-- The seam of a crossing that only the first state resolves in the disoriented way joins its two
marks. -/
theorem seamOf_turn_left {c : D.Crossing} (hs : D.IsDisorientedAt o s c)
    (hu : ¬ D.IsDisorientedAt o u c) (k : Bool) :
    (D.saddleSurface o s u).seamOf (.inl (D.markEquiv o s (⟨c, hs⟩, k))) =
      (D.saddleSurface o s u).seamOf (.inl (D.markEquiv o s (⟨c, hs⟩, !k))) := by
  have e := seamOf_stateMate (u := u) (.inl (D.markEquiv o s (⟨c, hs⟩, k)))
  rw [stateMate_inl, dif_neg hu] at e
  exact e.symm

/-- The seam of a crossing that only the second state resolves in the disoriented way joins its
two marks. -/
theorem seamOf_turn_right {c : D.Crossing} (hs : ¬ D.IsDisorientedAt o s c)
    (hu : D.IsDisorientedAt o u c) (k : Bool) :
    (D.saddleSurface o s u).seamOf (.inr (D.markEquiv o u (⟨c, hu⟩, k))) =
      (D.saddleSurface o s u).seamOf (.inr (D.markEquiv o u (⟨c, hu⟩, !k))) := by
  have e := seamOf_stateMate (s := s) (.inr (D.markEquiv o u (⟨c, hu⟩, k)))
  rw [stateMate_inr, dif_neg hs] at e
  exact e.symm

variable (D o) in
/-- Every crossing changes its resolution at most once on the way through the middle state. -/
def ChangesOnce (s t u : D.State) : Prop :=
  ∀ c, (D.IsDisorientedAt o t c ↔ D.IsDisorientedAt o s c) ∨
    (D.IsDisorientedAt o t c ↔ D.IsDisorientedAt o u c)

variable (h : D.ChangesOnce o s t u)

include h in
/-- A crossing disoriented in both outer states is so in the lower two. -/
theorem ChangesOnce.left (c : D.Crossing)
    (hc : D.IsDisorientedAt o s c ∧ D.IsDisorientedAt o u c) :
    D.IsDisorientedAt o s c ∧ D.IsDisorientedAt o t c := by
  rcases h c with h | h
  · exact ⟨hc.1, h.2 hc.1⟩
  · exact ⟨hc.1, h.2 hc.2⟩

include h in
/-- A crossing disoriented in both outer states is so in the upper two. -/
theorem ChangesOnce.right (c : D.Crossing)
    (hc : D.IsDisorientedAt o s c ∧ D.IsDisorientedAt o u c) :
    D.IsDisorientedAt o t c ∧ D.IsDisorientedAt o u c :=
  ⟨(h.left c hc).2, hc.2⟩

variable (D o s t u) in
/-- The glued region at a point, read on the lower surface. -/
def glueLower (p : D.Dart ⊕ Fin D.loops) :
    Quot ((D.saddleSurface o s t).RegionJoined (D.saddleSurface o t u)) :=
  Quot.mk _ (.inl ((D.saddleRegionEquiv o s t).symm (D.cutClass o _ p)))

variable (D o s t u) in
/-- The glued region at a point, read on the upper surface. -/
def glueUpper (p : D.Dart ⊕ Fin D.loops) :
    Quot ((D.saddleSurface o s t).RegionJoined (D.saddleSurface o t u)) :=
  Quot.mk _ (.inr ((D.saddleRegionEquiv o t u).symm (D.cutClass o _ p)))

/-- A point is in one glued region, whether it is read below or above the middle state. -/
theorem glueLower_eq_glueUpper (p : D.Dart ⊕ Fin D.loops) :
    D.glueLower o s t u p = D.glueUpper o s t u p := by
  obtain ⟨a, ha⟩ := exists_liesOn (o := o) (s := t) p
  have hl : (D.saddleRegionEquiv o s t).symm (D.cutClass o _ p) =
      (D.saddleSurface o s t).regionOf (endPiece (D.saddleSurface o s t).seamOf (.inr a)) :=
    (Equiv.symm_apply_eq _).2 (boundaryClass_endPiece (p := .inr p) (.inr ha)).symm
  have hu : (D.saddleRegionEquiv o t u).symm (D.cutClass o _ p) =
      (D.saddleSurface o t u).regionOf (endPiece (D.saddleSurface o t u).seamOf (.inl a)) :=
    (Equiv.symm_apply_eq _).2 (boundaryClass_endPiece (p := .inl p) (.inl ha)).symm
  rw [glueLower, glueUpper, hl, hu]
  rcases a with C | x
  · exact Quot.sound (.inl ⟨C, rfl, rfl⟩)
  · exact Quot.sound (.inr ⟨.inl x.1, x.2, rfl, rfl⟩)

/-- The class of a glued region. -/
def glueClass :
    Quot ((D.saddleSurface o s t).RegionJoined (D.saddleSurface o t u)) →
    D.CutClass o fun c => D.IsDisorientedAt o s c ∧ D.IsDisorientedAt o u c :=
  Quot.lift
    (Sum.elim (fun r => D.coarsen o h.left (D.saddleRegionEquiv o s t r))
      fun r => D.coarsen o h.right (D.saddleRegionEquiv o t u r))
    (by
      rintro _ _ (⟨C, rfl, rfl⟩ | ⟨m, i, rfl, rfl⟩)
      · show D.coarsen o h.left (D.cutClass o _ _) = D.coarsen o h.right (D.cutClass o _ _)
        rw [coarsen_cutClass, coarsen_cutClass]
      · simp only [Sum.elim_inl, Sum.elim_inr, saddleRegionEquiv_regionOf]
        rw [boundaryClass_sidePiece, boundaryClass_sidePiece, markClass, markClass,
          coarsen_cutClass, coarsen_cutClass]
        rcases m with m | m <;> rfl)

include h in
/-- The class of the glued region at a point is the class of the point. -/
theorem glueClass_glueLower (p : D.Dart ⊕ Fin D.loops) :
    glueClass h (D.glueLower o s t u p) = D.cutClass o _ p := by
  show D.coarsen o h.left (D.saddleRegionEquiv o s t _) = _
  rw [Equiv.apply_symm_apply, coarsen_cutClass]

/-- The glued regions are the classes of points cut where both outer states are disoriented. -/
theorem glueClass_bijective : Bijective (glueClass h) := by
  have hrep : ∀ r, ∃ p, D.glueLower o s t u p = r := by
    refine Quot.ind ?_
    rintro (r | r)
    · obtain ⟨p, hp⟩ := cutClass_surjective (D.saddleRegionEquiv o s t r)
      exact ⟨p, by rw [glueLower, hp, Equiv.symm_apply_apply]⟩
    · obtain ⟨p, hp⟩ := cutClass_surjective (D.saddleRegionEquiv o t u r)
      exact ⟨p, by rw [glueLower_eq_glueUpper, glueUpper, hp, Equiv.symm_apply_apply]⟩
  refine ⟨fun r r' hrr' => ?_, fun C => ?_⟩
  · obtain ⟨p, rfl⟩ := hrep r
    obtain ⟨q, rfl⟩ := hrep r'
    rw [glueClass_glueLower h, glueClass_glueLower h] at hrr'
    refine apply_eq_of_cutClass_eq (D.glueLower o s t u) (fun d => ?_) (fun c k b hc => ?_) hrr'
    · rw [glueLower, glueLower, cutClass_edge]
    · by_cases h1 : D.IsDisorientedAt o s c ∧ D.IsDisorientedAt o t c
      · have h2 : ¬ (D.IsDisorientedAt o t c ∧ D.IsDisorientedAt o u c) :=
          fun h2 => hc ⟨h1.1, h2.2⟩
        rw [glueLower_eq_glueUpper, glueLower_eq_glueUpper, glueUpper, glueUpper,
          cutClass_sideDart h2]
      · rw [glueLower, glueLower, cutClass_sideDart h1]
  · obtain ⟨p, rfl⟩ := cutClass_surjective C
    exact ⟨_, glueClass_glueLower h p⟩

variable (D o s u) in
/-- The crossing of a seam, and the kind of its marks if both outer states have them. -/
def seamKey (x : D.Crossing × Bool) : D.Crossing × Bool :=
  (x.1, x.2 && decide (D.IsDisorientedAt o s x.1 ∧ D.IsDisorientedAt o u x.1))

theorem seamKey_not {c : D.Crossing} (hc : ¬ (D.IsDisorientedAt o s c ∧ D.IsDisorientedAt o u c))
    (k : Bool) : D.seamKey o s u (c, !k) = D.seamKey o s u (c, k) := by
  simp [seamKey, hc]

/-- A seam of a saddle keeps its key if it turns only where the key forgets the kind. -/
theorem seamKey_stateMate {v w : D.State}
    (himp : ∀ c, D.IsDisorientedAt o s c ∧ D.IsDisorientedAt o u c →
      D.IsDisorientedAt o v c ∧ D.IsDisorientedAt o w c)
    (m : EndMark (D.disorientedSmoothing o v) (D.disorientedSmoothing o w)) :
    D.seamKey o s u (markKey (stateMate (D.saddleMate o v w) m)) =
      D.seamKey o s u (markKey m) := by
  rcases m with m | m
  · obtain ⟨y, rfl⟩ := (D.markEquiv o v).surjective m
    rw [stateMate_inl]
    split_ifs with hw
    · rw [markKey_markEquiv_inl, markKey_markEquiv_inr]
    · rw [markKey_markEquiv_inl, markKey_markEquiv_inl]
      exact seamKey_not (fun hc => hw (himp _ hc).2) _
  · obtain ⟨y, rfl⟩ := (D.markEquiv o w).surjective m
    rw [stateMate_inr]
    split_ifs with hv
    · rw [markKey_markEquiv_inl, markKey_markEquiv_inr]
    · rw [markKey_markEquiv_inr, markKey_markEquiv_inr]
      exact seamKey_not (fun hc => hv (himp _ hc).1) _

/-- Marks with one key are the ends of one seam between the outer states. -/
theorem seamOf_eq_of_seamKey
    {m m' : EndMark (D.disorientedSmoothing o s) (D.disorientedSmoothing o u)}
    (e : D.seamKey o s u (markKey m) = D.seamKey o s u (markKey m')) :
    (D.saddleSurface o s u).seamOf m = (D.saddleSurface o s u).seamOf m' := by
  rcases m with m | m <;> rcases m' with m' | m'
  all_goals
    first
      | obtain ⟨⟨⟨c, hc⟩, k⟩, rfl⟩ := (D.markEquiv o s).surjective m
      | obtain ⟨⟨⟨c, hc⟩, k⟩, rfl⟩ := (D.markEquiv o u).surjective m
    first
      | obtain ⟨⟨⟨c', hc'⟩, k'⟩, rfl⟩ := (D.markEquiv o s).surjective m'
      | obtain ⟨⟨⟨c', hc'⟩, k'⟩, rfl⟩ := (D.markEquiv o u).surjective m'
    simp only [markKey_markEquiv_inl, markKey_markEquiv_inr, seamKey, Prod.mk.injEq] at e
    obtain ⟨rfl, e⟩ := e
  · by_cases hk : k' = k
    · rw [hk]
    · obtain rfl : k' = !k := by cases k <;> cases k' <;> simp_all
      refine seamOf_turn_left hc (fun hu => ?_) k
      simp [hc, hu] at e
  · obtain rfl : k = k' := by simpa [hc, hc'] using e
    exact seamOf_vertical hc hc' k
  · obtain rfl : k = k' := by simpa [hc, hc'] using e
    exact (seamOf_vertical hc' hc k).symm
  · by_cases hk : k' = k
    · rw [hk]
    · obtain rfl : k' = !k := by cases k <;> cases k' <;> simp_all
      refine seamOf_turn_right (fun hs => ?_) hc k
      simp [hc, hs] at e

variable (D o s t u) in
/-- The key of a glued seam. -/
def glueKey (h : D.ChangesOnce o s t u) :
    Quot ((D.saddleSurface o s t).SeamJoined (D.saddleSurface o t u)) →
      D.Crossing × Bool :=
  Quot.lift (Sum.elim (fun z => D.seamKey o s u (markKey z.1))
    fun z => D.seamKey o s u (markKey z.1))
    (by
      rintro _ _ ⟨m, rfl, rfl⟩
      have hkey : ∀ {v w : D.State},
          (∀ c, D.IsDisorientedAt o s c ∧ D.IsDisorientedAt o u c →
          D.IsDisorientedAt o v c ∧ D.IsDisorientedAt o w c) → ∀ m,
          D.seamKey o s u (markKey ((D.saddleSurface o v w).seamOf m).1) =
            D.seamKey o s u (markKey m) := by
        intro v w himp m
        rcases ((D.isSeamPairing_saddleMate o v w).seamOf_eq_iff m _).1 rfl with e | e
        · exact congrArg _ (congrArg markKey e).symm
        · exact ((congrArg (fun m => D.seamKey o s u (markKey m)) e).trans
            (seamKey_stateMate himp _)).symm
      show D.seamKey o s u (markKey ((D.saddleSurface o s t).seamOf (.inr m)).1) =
        D.seamKey o s u (markKey ((D.saddleSurface o t u).seamOf (.inl m)).1)
      rw [hkey h.left, hkey h.right]
      rcases m with m | m <;> rfl)

/-- The key of the glued seam at an outer mark. -/
theorem glueKey_glueSeamOf
    (m : EndMark (D.disorientedSmoothing o s) (D.disorientedSmoothing o u)) :
    D.glueKey o s t u h ((D.saddleSurface o s t).glueSeamOf (D.saddleSurface o t u) m)
      = D.seamKey o s u (markKey m) := by
  rcases m with m | m
  · show D.seamKey o s u (markKey ((D.saddleSurface o s t).seamOf (.inl m)).1) = _
    rcases ((D.isSeamPairing_saddleMate o s t).seamOf_eq_iff (.inl m) _).1 rfl with e | e
    · refine (congrArg (fun m => D.seamKey o s u (markKey m)) e).symm.trans ?_
      rcases m with m | m <;> rfl
    · refine ((congrArg (fun m => D.seamKey o s u (markKey m)) e).trans
        (seamKey_stateMate h.left _)).symm.trans ?_
      rcases m with m | m <;> rfl
  · show D.seamKey o s u (markKey ((D.saddleSurface o t u).seamOf (.inr m)).1) = _
    rcases ((D.isSeamPairing_saddleMate o t u).seamOf_eq_iff (.inr m) _).1 rfl with e | e
    · refine (congrArg (fun m => D.seamKey o s u (markKey m)) e).symm.trans ?_
      rcases m with m | m <;> rfl
    · refine ((congrArg (fun m => D.seamKey o s u (markKey m)) e).trans
        (seamKey_stateMate h.right _)).symm.trans ?_
      rcases m with m | m <;> rfl

/-- The seams of the two surfaces at one middle mark are one glued seam. -/
theorem mk_seam_middle (m : (D.disorientedSmoothing o t).Mark) :
    (Quot.mk _ (.inl ((D.saddleSurface o s t).seamOf (.inr m))) :
        Quot ((D.saddleSurface o s t).SeamJoined (D.saddleSurface o t u))) =
      Quot.mk _ (.inr ((D.saddleSurface o t u).seamOf (.inl m))) :=
  Quot.sound ⟨m, rfl, rfl⟩

include h in
/-- Outer marks on one seam between the outer states are on one glued seam. -/
theorem glueSeamOf_stateMate
    (m : EndMark (D.disorientedSmoothing o s) (D.disorientedSmoothing o u)) :
    (D.saddleSurface o s t).glueSeamOf (D.saddleSurface o t u)
        (stateMate (D.saddleMate o s u) m) =
      (D.saddleSurface o s t).glueSeamOf (D.saddleSurface o t u) m := by
  have across : ∀ {c} (hs : D.IsDisorientedAt o s c) (hu : D.IsDisorientedAt o u c) (k : Bool),
      (D.saddleSurface o s t).glueSeamOf (D.saddleSurface o t u)
          (.inl (D.markEquiv o s (⟨c, hs⟩, k))) =
        (D.saddleSurface o s t).glueSeamOf (D.saddleSurface o t u)
          (.inr (D.markEquiv o u (⟨c, hu⟩, k))) := by
    intro c hs hu k
    have ht := (h.left c ⟨hs, hu⟩).2
    show Quot.mk _ (Sum.inl _) = Quot.mk _ (Sum.inr _)
    rw [seamOf_vertical hs ht k, mk_seam_middle, seamOf_vertical ht hu k]
  rcases m with m | m
  · obtain ⟨⟨⟨c, hs⟩, k⟩, rfl⟩ := (D.markEquiv o s).surjective m
    rw [stateMate_inl]
    split_ifs with hu
    · exact (across hs hu k).symm
    · show Quot.mk _ (Sum.inl _) = Quot.mk _ (Sum.inl _)
      by_cases ht : D.IsDisorientedAt o t c
      · rw [seamOf_vertical hs ht (!k), mk_seam_middle, ← seamOf_turn_left ht hu k,
          ← mk_seam_middle, ← seamOf_vertical hs ht k]
      · rw [← seamOf_turn_left hs ht k]
  · obtain ⟨⟨⟨c, hu⟩, k⟩, rfl⟩ := (D.markEquiv o u).surjective m
    rw [stateMate_inr]
    split_ifs with hs
    · exact across hs hu k
    · show Quot.mk _ (Sum.inr _) = Quot.mk _ (Sum.inr _)
      by_cases ht : D.IsDisorientedAt o t c
      · rw [← seamOf_vertical ht hu (!k), ← mk_seam_middle, ← seamOf_turn_right hs ht k,
          mk_seam_middle, seamOf_vertical ht hu k]
      · rw [← seamOf_turn_right ht hu k]

include h in
/-- Every glued seam ends at an outer mark. -/
theorem glueSeamOf_surjective :
    Surjective ((D.saddleSurface o s t).glueSeamOf (D.saddleSurface o t u)) := by
  have middle : ∀ m : (D.disorientedSmoothing o t).Mark, ∃ e,
      (D.saddleSurface o s t).glueSeamOf (D.saddleSurface o t u) e =
        Quot.mk _ (.inl ((D.saddleSurface o s t).seamOf (.inr m))) := by
    intro m
    obtain ⟨⟨⟨c, ht⟩, k⟩, rfl⟩ := (D.markEquiv o t).surjective m
    by_cases hs : D.IsDisorientedAt o s c
    · exact ⟨.inl (D.markEquiv o s (⟨c, hs⟩, k)),
        congrArg (fun z => Quot.mk _ (Sum.inl z)) (seamOf_vertical hs ht k)⟩
    · have hu : D.IsDisorientedAt o u c := ((h c).resolve_left fun e => hs (e.1 ht)).1 ht
      refine ⟨.inr (D.markEquiv o u (⟨c, hu⟩, k)), ?_⟩
      rw [mk_seam_middle, seamOf_vertical ht hu k]
      rfl
  refine Quot.ind ?_
  rintro (z | z)
  · obtain ⟨m, rfl⟩ : ∃ m, (D.saddleSurface o s t).seamOf m = z :=
      ⟨z.1, ((D.isSeamPairing_saddleMate o s t).seamOf_eq_iff _ z).2 (.inl rfl)⟩
    rcases m with m | m
    · exact ⟨.inl m, rfl⟩
    · exact middle m
  · obtain ⟨m, rfl⟩ : ∃ m, (D.saddleSurface o t u).seamOf m = z :=
      ⟨z.1, ((D.isSeamPairing_saddleMate o t u).seamOf_eq_iff _ z).2 (.inl rfl)⟩
    rcases m with m | m
    · obtain ⟨e, he⟩ := middle m
      exact ⟨e, he.trans (mk_seam_middle m)⟩
    · exact ⟨.inr m, rfl⟩

include h in
/-- The glued seams are the seams between the outer states. -/
theorem glueSeam_bijective : Bijective fun z : (D.saddleSurface o s u).Seam =>
    (D.saddleSurface o s t).glueSeamOf (D.saddleSurface o t u) z.1 := by
  have hz : ∀ z : (D.saddleSurface o s u).Seam, (D.saddleSurface o s u).seamOf z.1 = z :=
    fun z => ((D.isSeamPairing_saddleMate o s u).seamOf_eq_iff _ z).2 (.inl rfl)
  refine ⟨fun z z' e => ?_, fun Z => ?_⟩
  · have := congrArg (D.glueKey o s t u h) e
    simp only [glueKey_glueSeamOf] at this
    rw [← hz z, ← hz z', seamOf_eq_of_seamKey this]
  · obtain ⟨m, rfl⟩ := glueSeamOf_surjective h Z
    refine ⟨(D.saddleSurface o s u).seamOf m, ?_⟩
    rcases ((D.isSeamPairing_saddleMate o s u).seamOf_eq_iff m _).1 rfl with e | e
    · exact congrArg _ e.symm
    · exact ((congrArg _ e).trans (glueSeamOf_stateMate h _)).symm

/-- The number of darts of a class at crossings of a kind. -/
def classCount (C : D.CutClass o fun c => D.IsDisorientedAt o s c ∧ D.IsDisorientedAt o u c)
    (P : D.Crossing → Prop) : ℤ :=
  ∑ d : D.Dart, if P d.1 ∧ D.cutClass o _ (.inl d) = C then 1 else 0

/-- The regions of one surface over a class count its darts. -/
theorem two_mul_sum_euler {v w : D.State}
    (himp : ∀ c, D.IsDisorientedAt o s c ∧ D.IsDisorientedAt o u c →
      D.IsDisorientedAt o v c ∧ D.IsDisorientedAt o w c)
    [Fintype (D.saddleSurface o v w).Region]
    (C : D.CutClass o fun c => D.IsDisorientedAt o s c ∧ D.IsDisorientedAt o u c) :
    2 * ∑ r, (if D.coarsen o himp (D.saddleRegionEquiv o v w r) = C then
      (D.saddleSurface o v w).euler r else 0) =
    classCount C fun c => D.IsDisorientedAt o v c ∧ D.IsDisorientedAt o w c := by
  have hcount : ∀ r, 2 * (D.saddleSurface o v w).euler r =
      ∑ d : D.Dart, if (D.IsDisorientedAt o v d.1 ∧ D.IsDisorientedAt o w d.1) ∧
        D.cutClass o _ (.inl d) = D.saddleRegionEquiv o v w r then (1 : ℤ) else 0 := fun r => by
    rw [two_mul_euler_saddleSurface, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Finset.sum_boole]
  rw [Finset.mul_sum, classCount]
  simp only [mul_ite, mul_zero, hcount, ← Finset.sum_filter]
  rw [Finset.sum_comm' (t' := Finset.univ)
    (s' := fun d => Finset.univ.filter fun r =>
      D.coarsen o himp (D.saddleRegionEquiv o v w r) = C ∧
        (D.IsDisorientedAt o v d.1 ∧ D.IsDisorientedAt o w d.1) ∧
          D.cutClass o _ (.inl d) = D.saddleRegionEquiv o v w r) (by simp)]
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs with hd
  · rw [Finset.sum_const, Finset.card_eq_one.2 ⟨(D.saddleRegionEquiv o v w).symm
      (D.cutClass o _ (.inl d)), ?_⟩]
    · simp
    · ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨-, -, hr⟩
        exact (Equiv.eq_symm_apply _).2 hr.symm
      · rintro rfl
        rw [Equiv.apply_symm_apply, coarsen_cutClass]
        exact ⟨hd.2, hd.1, rfl⟩
  · refine Finset.sum_eq_zero fun r hr => absurd ?_ hd
    obtain ⟨hr, hP, hdr⟩ := (Finset.mem_filter.1 hr).2
    rw [← hdr, coarsen_cutClass] at hr
    exact ⟨hP, hr⟩

/-- The intervals of the middle state over a class count its darts. -/
theorem two_mul_sum_interval (himp : ∀ c, D.IsDisorientedAt o s c ∧ D.IsDisorientedAt o u c →
      D.IsDisorientedAt o t c)
    (C : D.CutClass o fun c => D.IsDisorientedAt o s c ∧ D.IsDisorientedAt o u c) :
    2 * ∑ x : {c // D.IsDisorientedAt o t c} × Bool,
      (if D.cutClass o _ (.inl (D.sideDart o x.1.1 false x.2)) = C then (1 : ℤ) else 0) =
    classCount C (D.IsDisorientedAt o t) := by
  let e : ({c // D.IsDisorientedAt o t c} × Bool) ⊕ ({c // D.IsDisorientedAt o t c} × Bool) →
      {d : D.Dart // D.IsDisorientedAt o t d.1} :=
    Sum.elim (fun x => ⟨D.sideDart o x.1.1 false x.2, x.1.2⟩)
      (fun x => ⟨D.sideDart o x.1.1 true x.2, x.1.2⟩)
  have hinj : ∀ {c c' : D.Crossing} {k k' b b' : Bool},
      D.sideDart o c k b = D.sideDart o c' k' b' → c = c' ∧ k = k' ∧ b = b' := by
    intro c c' k k' b b' h
    refine ⟨congrArg Prod.fst h, ?_, ?_⟩
    · simpa [(D.out_sideDart o _ _ _).1] using congrArg o.out h
    · simpa [(D.out_sideDart o _ _ _).2] using congrArg (fun d => o.out (D.rot d)) h
  have he : Bijective e := by
    constructor
    · rintro (x | x) (y | y) h <;> obtain ⟨h1, h2, h3⟩ := hinj (congrArg Subtype.val h)
      · exact congrArg Sum.inl (Prod.ext (Subtype.ext h1) h3)
      · exact absurd h2 Bool.false_ne_true
      · exact absurd h2.symm Bool.false_ne_true
      · exact congrArg Sum.inr (Prod.ext (Subtype.ext h1) h3)
    · rintro ⟨d, hd⟩
      obtain ⟨k, b, hkb⟩ := D.exists_sideDart o d
      cases k
      · exact ⟨.inl (⟨d.1, hd⟩, b), Subtype.ext hkb.symm⟩
      · exact ⟨.inr (⟨d.1, hd⟩, b), Subtype.ext hkb.symm⟩
  rw [classCount, two_mul]
  refine Eq.trans ?_ (((Finset.sum_subtype
    (p := fun d : D.Dart => D.IsDisorientedAt o t d.1) (F := Subtype.fintype _)
    (Finset.univ.filter fun d : D.Dart => D.IsDisorientedAt o t d.1) (by simp)
    fun d => if D.cutClass o _ (.inl d) = C then (1 : ℤ) else 0).symm).trans
      ((Finset.sum_filter _ _).trans (Finset.sum_congr rfl fun d _ => by
        split_ifs <;> simp_all)))
  rw [← he.sum_comp, Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) rfl ?_
  refine Fintype.sum_equiv (D.stateInterval o t) _ _ fun x => ?_
  refine if_congr (Eq.congr_left ?_) rfl rfl
  exact cutClass_eq_of_liesOn himp (liesOn_sideDart_source x.2) (liesOn_sideDart_sink x)

include h in
/-- **Two saddles glue to the surface between the outer states** when every crossing changes at
most once. -/
theorem saddleSurface_comp_isHomeomorphic :
    ((D.saddleSurface o s t).comp
      (D.saddleSurface o t u)).IsHomeomorphic
        (D.saddleSurface o s u) := by
  have : Fintype (D.saddleSurface o s t).Region := Fintype.ofFinite _
  have : Fintype (D.saddleSurface o t u).Region := Fintype.ofFinite _
  let eR := (Equiv.ofBijective _ (glueClass_bijective h)).trans (D.saddleRegionEquiv o s u).symm
  let eZ := (Equiv.ofBijective _ (glueSeam_bijective h)).symm
  have heZ : ∀ m,
      eZ ((D.saddleSurface o s t).glueSeamOf (D.saddleSurface o t u) m) =
      (D.saddleSurface o s u).seamOf m := fun m => by
    refine (Equiv.symm_apply_eq _).2 ?_
    show _ = (D.saddleSurface o s t).glueSeamOf _ ((D.saddleSurface o s u).seamOf m).1
    rcases ((D.isSeamPairing_saddleMate o s u).seamOf_eq_iff m _).1 rfl with e | e
    · exact congrArg _ e
    · exact (congrArg _ e).trans (glueSeamOf_stateMate h _)
  refine ⟨eZ, eR, heZ, fun p => ?_,
    fun (r : Quot ((D.saddleSurface o s t).RegionJoined (D.saddleSurface o t u))) =>
      ?_, fun r => (fiberSum_eq_zero_of_dots r).symm⟩
  · show (D.saddleRegionEquiv o s u).symm (glueClass h _) = _
    refine (Equiv.symm_apply_eq _).2 ?_
    rw [saddleRegionEquiv_regionOf]
    rcases p with C | C | ⟨Z, b⟩
    · exact coarsen_cutClass h.left _
    · exact coarsen_cutClass h.right _
    · obtain ⟨m, rfl⟩ := glueSeamOf_surjective h Z
      refine Eq.trans ?_ ((congrArg boundaryClass (congrArg
        (fun z => Sum.inr (Sum.inr (z, b))) (heZ m))).trans (boundaryClass_sidePiece m b)).symm
      rcases m with m | m
      · show D.coarsen o h.left (D.saddleRegionEquiv o s t ((D.saddleSurface o s t).regionOf
          (sidePiece (D.saddleSurface o s t).seamOf (.inl m) b))) = _
        rw [saddleRegionEquiv_regionOf, boundaryClass_sidePiece, markClass, coarsen_cutClass]
        rcases m with m | m <;> rfl
      · show D.coarsen o h.right (D.saddleRegionEquiv o t u ((D.saddleSurface o t u).regionOf
          (sidePiece (D.saddleSurface o t u).seamOf (.inr m) b))) = _
        rw [saddleRegionEquiv_regionOf, boundaryClass_sidePiece, markClass, coarsen_cutClass]
        rcases m with m | m <;> rfl
  · obtain ⟨C, hC⟩ : ∃ C, C = glueClass h r := ⟨_, rfl⟩
    have hr : ∀ r', r' = r ↔ glueClass h r' = C := fun r' =>
      hC ▸ (glueClass_bijective h).1.eq_iff.symm
    have hrhs : 2 * (D.saddleSurface o s u).euler (eR r) =
        classCount C fun c => D.IsDisorientedAt o s c ∧ D.IsDisorientedAt o u c := by
      have e : D.saddleRegionEquiv o s u (eR r) = C :=
        ((D.saddleRegionEquiv o s u).apply_symm_apply _).trans hC.symm
      rw [two_mul_euler_saddleSurface, e, Nat.card_eq_fintype_card, Fintype.card_subtype,
        classCount]
      convert (Finset.sum_boole _ _).symm
    refine mul_left_cancel₀ (two_ne_zero : (2 : ℤ) ≠ 0) (hrhs.trans ?_)
    show _ = 2 * (fiberSum (Sum.elim (D.saddleSurface o s t).euler (D.saddleSurface o t u).euler)
      (Quot.mk _) r - fiberSum (fun _ => (1 : ℤ))
        ((D.saddleSurface o s t).middleRegion (D.saddleSurface o t u)) r)
    rw [DisorientedSurface.fiberSum_elim, mul_sub, mul_add]
    unfold fiberSum
    simp only [hr, Function.comp_apply]
    erw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
      finsum_eq_sum_of_fintype (α := {c // D.IsDisorientedAt o t c} × Bool)]
    rw [show ∑ a, (if glueClass h (Quot.mk _ (Sum.inl a)) = C then
        (D.saddleSurface o s t).euler a else 0) = ∑ a, (if D.coarsen o h.left
          (D.saddleRegionEquiv o s t a) = C then (D.saddleSurface o s t).euler a else 0) from rfl,
      two_mul_sum_euler h.left]
    rw [show ∑ a, (if glueClass h (Quot.mk _ (Sum.inr a)) = C then
        (D.saddleSurface o t u).euler a else 0) = ∑ a, (if D.coarsen o h.right
          (D.saddleRegionEquiv o t u a) = C then (D.saddleSurface o t u).euler a else 0) from rfl,
      two_mul_sum_euler h.right]
    have hmid : ∀ x : {c // D.IsDisorientedAt o t c} × Bool,
        glueClass h ((D.saddleSurface o s t).middleRegion (D.saddleSurface o t u) x) =
          D.cutClass o _ (.inl (D.sideDart o x.1.1 false x.2)) := fun x => by
      show D.coarsen o h.left (D.saddleRegionEquiv o s t ((D.saddleSurface o s t).regionOf
          (sidePiece (D.saddleSurface o s t).seamOf (.inr (.inl x.1)) x.2))) = _
      rw [saddleRegionEquiv_regionOf, boundaryClass_sidePiece, markClass, coarsen_cutClass]
      rfl
    simp only [hmid]
    rw [two_mul_sum_interval fun c hc => (h.left c hc).2]
    simp only [classCount]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    have := h d.1
    by_cases hd : D.cutClass o _ (.inl d) = C <;>
      by_cases h1 : D.IsDisorientedAt o s d.1 <;> by_cases h2 : D.IsDisorientedAt o t d.1 <;>
        by_cases h3 : D.IsDisorientedAt o u d.1 <;> simp_all
where
  fiberSum_eq_zero_of_dots (r : Quot ((D.saddleSurface o s t).RegionJoined
      (D.saddleSurface o t u))) :
      fiberSum (Sum.elim (fun _ => 0) fun _ => (0 : ℕ))
        (Quot.mk ((D.saddleSurface o s t).RegionJoined (D.saddleSurface o t u)))
          r = 0 := by
    rw [DisorientedSurface.fiberSum_elim, DisorientedSurface.fiberSum_zero, DisorientedSurface.fiberSum_zero]
    rfl

end Diagram.PD

end
