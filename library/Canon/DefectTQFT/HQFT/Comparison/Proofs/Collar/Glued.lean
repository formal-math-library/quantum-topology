/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.Union

/-!
# The cut book with its collars is glued

A collar repeats no point of the book except at its inner end, and there it is glued to the
squeezed book.  Points of the squeezed book with one image are linked through the seam: over the
edges of the segments the two sheets of a collar are one, and inside a segment each sheet is one
copy of it.  So the union is glued.

## Main results

* `FieldTheoryResults.CutExterior.Layout.isSeamLink_union`: the gluing of the union links through the seam.
* `FieldTheoryResults.CutExterior.Layout.exists_glued_bookCollarSystem`: the union is glued.
-/

open Set Function
open Relation (EqvGen)
open DefectTQFT DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Stages
open FieldTheoryResults.RimSystem FieldTheoryResults.CutBook

noncomputable section

namespace FieldTheoryResults.CutExterior.Layout

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} (L : Layout w)

attribute [local instance] t2Space_openBook t2Space_rectsBook

/-- The monodromy after the isotopy runs along the monodromy outside the segments. -/
theorem eqvGen_of_reach {a b : page n} (ha : a ∉ innerPage n) (h : Reach w L.segments a b) :
    EqvGen (fun a b => a ∉ innerPage n ∧
      pageMonodromy w ((bookSchedule w).isotopy (1, a)) = b ∧ b ∉ L.segments) a b := by
  obtain ⟨j, rfl, hj⟩ := h
  induction j with
  | zero => exact .refl _
  | succ j ih =>
    refine (ih fun i hi => hj i (Nat.lt_succ_of_lt hi)).trans _ _ _ (.rel _ _ ⟨?_, ?_, ?_⟩)
    · exact iterate_notMem_innerPage w ha j
    · rw [(bookSchedule w).isFixedIsotopy_isotopy.fixed 1 _ (iterate_notMem_innerPage w ha j),
        iterate_succ_apply']
    · exact hj j (Nat.lt_succ_self j)

/-- The classes of the squeezed book, in those of the gluing outside the segments. -/
theorem cutBookMap_eq_iff {x y : page n × Icc (0 : ℝ) 1} :
    cutBookMap w L.rects L.segmentDepth (bookSchedule w).isotopy x =
        cutBookMap w L.rects L.segmentDepth (bookSchedule w).isotopy y ↔
      EqvGen (GlueOff w L.segments) ((bookSchedule w).isotopy (x.2, x.1), x.2)
        ((bookSchedule w).isotopy (y.2, y.1), y.2) :=
  Subtype.ext_iff.trans ((cutQuot_eq_iff w L.rects).trans (eqvGen_glueOff_timeLift_iff w
    L.segmentDepth_mem L.segmentDepth_eq_zero_iff L.rects_subset_segments
    fun _ hx hb => L.mem_rects_of_notMem_innerPage hx hb))

/-- Inside the segments the ends are apart in the squeezed book. -/
theorem cutBookMap_end_ne {p : page n} (hp : p ∈ innerPage n)
    (hK : pageMonodromy w ((bookSchedule w).isotopy (1, p)) ∈ L.segments) :
    cutBookMap w L.rects L.segmentDepth (bookSchedule w).isotopy (p, 1) ≠
      cutBookMap w L.rects L.segmentDepth (bookSchedule w).isotopy
        (pageMonodromy w ((bookSchedule w).isotopy (1, p)), 0) := fun h => by
  have hH := (bookSchedule w).isFixedIsotopy_isotopy
  rcases (eqvGen_glueOff_iff w L.segments).1 (L.cutBookMap_eq_iff.1 h) with
    e | ⟨-, -, -, hn⟩ | ⟨h₁, -⟩ | ⟨hb, -⟩
  · exact one_ne_zero (congrArg (fun z : page n × Icc (0 : ℝ) 1 => (z.2 : ℝ)) e)
  · dsimp only at hn
    rw [hH.apply_zero] at hn
    exact hn hK
  · exact zero_ne_one h₁
  · exact hb ((hH.mem_innerPage_iff 1 p).2 hp)

/-- Over the boundary of the page the squeezed book identifies along the runs outside the
segments alone. -/
theorem eqvGen_of_cutBookMap_eq {p : page n} (hp : p ∉ innerPage n) (p' : page n)
    (t t' : Icc (0 : ℝ) 1)
    (h : cutBookMap w L.rects L.segmentDepth (bookSchedule w).isotopy (p, t) =
      cutBookMap w L.rects L.segmentDepth (bookSchedule w).isotopy (p', t')) :
    EqvGen (fun a b => a ∉ innerPage n ∧
      pageMonodromy w ((bookSchedule w).isotopy (1, a)) = b ∧ b ∉ L.segments) p p' := by
  have hH := (bookSchedule w).isFixedIsotopy_isotopy
  have h' := L.cutBookMap_eq_iff.1 h
  dsimp only at h'
  rw [hH.fixed t p hp] at h'
  have run : ∀ {a b : page n}, a ∉ innerPage n → pageMonodromy w a = b → b ∉ L.segments →
      Reach w L.segments a b := fun {a b} _ e hb =>
    ⟨1, e, fun i hi => by
      obtain rfl : i = 0 := by omega
      rwa [zero_add, iterate_one, e]⟩
  have key : ((bookSchedule w).isotopy (t', p') ∉ innerPage n) ∧
      (Reach w L.segments p ((bookSchedule w).isotopy (t', p')) ∨
        Reach w L.segments ((bookSchedule w).isotopy (t', p')) p) := by
    rcases (eqvGen_glueOff_iff w L.segments).1 h' with
      e | ⟨-, -, e, hb⟩ | ⟨-, -, e, hb⟩ | ⟨-, hb, hr⟩
    · have e' := (Prod.mk.inj e).1
      exact ⟨e' ▸ hp, Or.inl ⟨0, e', fun i hi => absurd hi (Nat.not_lt_zero i)⟩⟩
    · have e' : pageMonodromy w p = (bookSchedule w).isotopy (t', p') := e
      exact ⟨e' ▸ mt (monodromy_mem_pageInterior_iff w).1 hp, Or.inl (run hp e' hb)⟩
    · have e' : pageMonodromy w ((bookSchedule w).isotopy (t', p')) = p := e
      have hq : (bookSchedule w).isotopy (t', p') ∉ innerPage n := fun hin =>
        hp (e' ▸ (monodromy_mem_pageInterior_iff w).2 hin)
      exact ⟨hq, Or.inr (run hq e' hb)⟩
    · exact ⟨hb, hr⟩
  obtain ⟨hin, hr⟩ := key
  have hp' : p' ∉ innerPage n := (hH.mem_innerPage_iff t' p').not.1 hin
  rw [hH.fixed t' p' hp'] at hr
  exact hr.elim (L.eqvGen_of_reach hp) fun hr => (L.eqvGen_of_reach hp' hr).symm

section

variable {U : TetraSystem (CutBook w L.rects) L.outerEnds}
  {e : Fin L.cutPart.card ⊕ Fin L.collarPart.card ≃ Fin U.card}
  (h₁ : IsPart L.cutPart U L.cutIncl (e ∘ Sum.inl))
  (h₂ : IsPart L.collarPart U L.collarsIncl (e ∘ Sum.inr))
  (hm₁ : ∀ a b, L.cutPart.mate a = some b →
    U.mate (e (.inl a.1), a.2) = some (e (.inl b.1), b.2))
  (hm₂ : ∀ a b, L.collarPart.mate a = some b →
    U.mate (e (.inr a.1), a.2) = some (e (.inr b.1), b.2))
  (hseam : ∀ c d, U.mate (e (.inl (L.seamFace c d).1), (L.seamFace c d).2) =
    some (e (.inr (L.innerEnd c d).1), (L.innerEnd c d).2))

/-- A point of the squeezed book in the union. -/
def cutPoint (e : Fin L.cutPart.card ⊕ Fin L.collarPart.card ≃ Fin U.card)
    (a : Fin L.cutPart.card × stdSimplex ℝ (Fin 4)) : Fin U.card × stdSimplex ℝ (Fin 4) :=
  (e (.inl a.1), a.2)

/-- A point of a collar in the union. -/
def collarsPoint (e : Fin L.cutPart.card ⊕ Fin L.collarPart.card ≃ Fin U.card) (c : Fin L.coupons)
    (a : Fin (L.collarOf c).card × stdSimplex ℝ (Fin 4)) : Fin U.card × stdSimplex ℝ (Fin 4) :=
  (e (.inr (imageIndex L.collarOf ⟨c, a.1⟩)), a.2)

include hm₂ in
/-- One point of a collar is linked. -/
theorem eqvGen_collarsPoint {c : Fin L.coupons}
    {a a' : Fin (L.collarOf c).card × stdSimplex ℝ (Fin 4)}
    (h : (L.collarOf c).cell a.1 a.2 = (L.collarOf c).cell a'.1 a'.2) :
    EqvGen U.Glue (L.collarsPoint e c a) (L.collarsPoint e c a') := by
  have hc := eqvGen_imageSystem L.collarOf L.collar L.isAlone_collar
    (((L.segment c).doublePattern w).isGlued_collarSystem id a a' h)
  have lift : ∀ x x', EqvGen L.collarPart.Glue x x' →
      EqvGen U.Glue (e (.inr x.1), x.2) (e (.inr x'.1), x'.2) := by
    intro x x' hx
    induction hx with
    | rel x x' hxx =>
      obtain ⟨l, l', q, hl, hx, hx'⟩ := hxx
      exact .rel _ _ ⟨l, l', q, hm₂ _ _ hl, hx, hx'⟩
    | refl x => exact .refl _
    | symm x x' _ ih => exact ih.symm
    | trans x x' x'' _ _ ih ih' => exact ih.trans _ _ _ ih'
  exact lift _ _ hc

include hseam in
/-- A point of the seam is linked to the inner copy. -/
theorem eqvGen_seamFace (c : Fin L.coupons) (d : (L.segment c).Cell × Bool)
    (q : stdSimplex ℝ (Fin 3)) :
    EqvGen U.Glue (L.cutPoint e (CutBook.facePoint (L.seamFace c d) q))
      (e (.inr (L.innerEnd c d).1), stdSimplex.map (L.innerEnd c d).2.succAbove q) :=
  .rel _ _ ⟨_, _, q, hseam c d, rfl, rfl⟩

include hm₂ hseam in
/-- **Points of the seam over one point of a collar are linked.** -/
theorem eqvGen_seam_of_eq {c : Fin L.coupons} {d d' : (L.segment c).Cell × Bool}
    {q q' : stdSimplex ℝ (Fin 3)}
    (h : (L.segment c).doubleTri w d q = (L.segment c).doubleTri w d' q') :
    EqvGen U.Glue (L.cutPoint e (CutBook.facePoint (L.seamFace c d) q))
      (L.cutPoint e (CutBook.facePoint (L.seamFace c d') q')) := by
  refine (L.eqvGen_seamFace hseam c d q).trans _ _ _
    (EqvGen.trans _ _ _ ?_ (L.eqvGen_seamFace hseam c d' q').symm)
  let P := (L.segment c).doublePattern w
  refine L.eqvGen_collarsPoint hm₂
    (a := ((P.innerFace id ((L.segment c).doubleIndex d)).1,
      stdSimplex.map (P.innerFace id ((L.segment c).doubleIndex d)).2.succAbove q))
    (a' := ((P.innerFace id ((L.segment c).doubleIndex d')).1,
      stdSimplex.map (P.innerFace id ((L.segment c).doubleIndex d')).2.succAbove q')) ?_
  refine (P.cell_innerFace id _ q).trans (Eq.trans (congrArg P.inner ?_)
    (P.cell_innerFace id _ q').symm)
  exact ((DFunLike.congr_fun ((L.segment c).doublePattern_tri w d) q).trans h).trans
    (DFunLike.congr_fun ((L.segment c).doublePattern_tri w d') q').symm

include hm₁ hm₂ hseam in
/-- **The gluing of the union links the squeezed book through the seam.** -/
theorem isSeamLink_union : IsSeamLink (isBookMap_turnedBook w) L.isCutMap_segmentDepth L.segments
    fun a b => EqvGen U.Glue (L.cutPoint e a) (L.cutPoint e b) where
  equiv := ⟨fun _ => .refl _, fun h => h.symm, fun h h' => h.trans _ _ _ h'⟩
  glue a b := fun ⟨l, l', q, hl, ha, hb⟩ => .rel _ _ ⟨l, l', q, hm₁ _ _ hl, ha, hb⟩
  closed t t' := TetraSystem.isClosed_eqvGen_glue (T := U) (e (.inl t)) (e (.inl t'))
  edge i hi q hq := by
    obtain ⟨c, hc⟩ := hi
    obtain ⟨k, hk⟩ := (L.segment c).exists_index_eq hc
    obtain rfl : (turnedLayering w).closing.symm (number n ((L.segment c).index k)) = i :=
      (turnedLayering w).closing.symm_apply_eq.2 hk
    refine L.eqvGen_seam_of_eq hm₂ hseam (c := c) (d := (k, false)) (d' := (k, true)) ?_
    refine (L.segment c).sheet_eq_iff.2 ⟨rfl, Or.inr (le_antisymm ?_ (not_lt.1 fun h => hq ?_))⟩
    · exact ((L.segment c).gauge_coord_tri w _ q).1 ((L.segment c).index_mem k)
    · refine mem_iUnion.2 ⟨c, ?_⟩
      rw [← hk]
      exact ((L.segment c).mem_segmentOpen_iff w _).2 h
  side i hi i' hi' q q' he hq := by
    obtain ⟨c, hc⟩ := hi
    obtain ⟨c', hc'⟩ := hi'
    obtain ⟨k, hk⟩ := (L.segment c).exists_index_eq hc
    obtain ⟨k', hk'⟩ := (L.segment c').exists_index_eq hc'
    obtain rfl : (turnedLayering w).closing.symm (number n ((L.segment c).index k)) = i :=
      (turnedLayering w).closing.symm_apply_eq.2 hk
    obtain rfl : (turnedLayering w).closing.symm (number n ((L.segment c').index k')) = i' :=
      (turnedLayering w).closing.symm_apply_eq.2 hk'
    rw [← hk, ← hk'] at he
    rw [← hk] at hq
    obtain ⟨c'', hc''⟩ := mem_iUnion.1 hq
    have hx := ((L.segment c).gauge_coord_tri w _ q).1 ((L.segment c).index_mem k)
    have hx' := ((L.segment c').gauge_coord_tri w _ q').1 ((L.segment c').index_mem k')
    obtain rfl : c'' = c := by_contra fun hne => L.notMem_segmentOpen_of_ne hne hx hc''
    obtain rfl : c'' = c' := by_contra fun hne => L.notMem_segmentOpen_of_ne hne hx' (he ▸ hc'')
    have hs : ∀ b, (L.segment c'').doubleTri w (k, b) q = (L.segment c'').doubleTri w (k', b) q' :=
      fun b => (L.segment c'').sheet_eq_iff.2 ⟨Subtype.ext he, Or.inl rfl⟩
    exact ⟨L.eqvGen_seam_of_eq hm₂ hseam (d := (k, true)) (d' := (k', true)) (hs true),
      L.eqvGen_seam_of_eq hm₂ hseam (d := (k, false)) (d' := (k', false)) (hs false)⟩

include h₁ hm₁ hm₂ hseam in
/-- **Points of the squeezed book with one image are linked in the union.** -/
theorem eqvGen_cutPoint {a b : Fin L.cutPart.card × stdSimplex ℝ (Fin 4)}
    (h : U.cell (L.cutPoint e a).1 (L.cutPoint e a).2 =
      U.cell (L.cutPoint e b).1 (L.cutPoint e b).2) :
    EqvGen U.Glue (L.cutPoint e a) (L.cutPoint e b) :=
  have hH := (bookSchedule w).isFixedIsotopy_isotopy
  (L.isSeamLink_union hm₁ hm₂ hseam).rel_of_eq (isGlued_turnedLayering w)
    (Model.mapsTo_boundary hH) (fun _ hp hK => L.cutBookMap_end_ne hp hK)
    (fun _ _ _ _ e' hp => Model.eqvGen_isNear (fun i => (turnedLayering w).tri 0 i)
      (exists_turned_tri_eq w) (turnedLayering_tri_injective w)
      (fun i q hq => (turnedLayering w).tri_mem 0 (Nat.zero_le _) i q hq) e' hp)
    (fun p _ => exists_turned_tri_eq w p)
    (fun _ hp p' t t' e' => L.eqvGen_of_cutBookMap_eq hp p' t t' e')
    (h₁.injective ((h₁.cell_eq a.1 a.2).symm.trans (h.trans (h₁.cell_eq b.1 b.2))))

include h₁ h₂ hm₁ hm₂ hseam in
/-- **The union is glued.** -/
theorem isGlued_union : U.IsGlued := by
  have classify : ∀ x : Fin U.card × stdSimplex ℝ (Fin 4),
      (∃ a, EqvGen U.Glue x (L.cutPoint e a)) ∨
      ∃ c a, x = L.collarsPoint e c a ∧ ((L.collarOf c).cell a.1 a.2).1.2 ≠ 0 := by
    rintro ⟨t, y⟩
    obtain ⟨s, rfl⟩ := e.surjective t
    rcases s with t | t
    · exact Or.inl ⟨(t, y), .refl _⟩
    obtain ⟨⟨c, u⟩, rfl⟩ := (imageIndex L.collarOf).surjective t
    by_cases hp : ((L.collarOf c).cell u y).1.2 = 0
    · obtain ⟨d, q, hd⟩ := L.exists_innerEnd_eq c _ hp
      refine Or.inl ⟨CutBook.facePoint (L.seamFace c d) q, ?_⟩
      refine EqvGen.trans _ _ _ ?_ (L.eqvGen_seamFace hseam c d q).symm
      refine L.eqvGen_collarsPoint hm₂ (a := (u, y))
        (a' := ((((L.segment c).doublePattern w).innerFace id ((L.segment c).doubleIndex d)).1,
          stdSimplex.map (((L.segment c).doublePattern w).innerFace id
            ((L.segment c).doubleIndex d)).2.succAbove q)) (hd.trans ?_)
      exact ((((L.segment c).doublePattern w).cell_innerFace id _ q).trans (congrArg _
        (DFunLike.congr_fun ((L.segment c).doublePattern_tri w d) q))).symm
    · exact Or.inr ⟨c, (u, y), rfl, hp⟩
  have hcell : ∀ {c a}, U.cell (L.collarsPoint e c a).1 (L.collarsPoint e c a).2 =
      L.collar c ((L.collarOf c).cell a.1 a.2) := fun {c a} =>
    (h₂.cell_eq _ _).trans (congrArg Subtype.val
      (DFunLike.congr_fun (imageCell_index L.collarOf L.collar c a.1) a.2))
  have outside : ∀ {c a b}, ((L.collarOf c).cell a.1 a.2).1.2 ≠ 0 →
      U.cell (L.collarsPoint e c a).1 (L.collarsPoint e c a).2 ≠
        U.cell (L.cutPoint e b).1 (L.cutPoint e b).2 := fun {c a b} hp h => hp <| by
    refine (L.collar_mem_squeezedSet_iff c _).1 ?_
    rw [← hcell, h, show U.cell (L.cutPoint e b).1 (L.cutPoint e b).2 =
      L.cutIncl (L.cutPart.cell b.1 b.2) from h₁.cell_eq b.1 b.2]
    exact Subtype.coe_prop _
  intro x x' h
  rcases classify x with ⟨a, ha⟩ | ⟨c, a, rfl, hp⟩ <;>
    rcases classify x' with ⟨a', ha'⟩ | ⟨c', a', rfl, hp'⟩
  · refine ha.trans _ _ _ ((L.eqvGen_cutPoint h₁ hm₁ hm₂ hseam ?_).trans _ _ _ ha'.symm)
    exact (TetraSystem.eq_of_eqvGen_cell ha).symm.trans (h.trans (TetraSystem.eq_of_eqvGen_cell ha'))
  · exact absurd (h.symm.trans (TetraSystem.eq_of_eqvGen_cell ha)) (outside hp')
  · exact absurd (h.trans (TetraSystem.eq_of_eqvGen_cell ha')) (outside hp)
  · have h' := hcell.symm.trans (h.trans hcell)
    rcases eq_or_ne c c' with rfl | hne
    · rcases (L.segment c).eq_or_pinched (fun y hy => L.mem_rects_iff c y hy) h' with he | ⟨he, -⟩
      · exact L.eqvGen_collarsPoint hm₂ he
      · exact absurd he.1 hp
    · exact absurd ((L.segment c).pinched_of_apart (fun y hy => L.mem_rects_iff c y hy)
        (fun y hy => L.mem_rects_iff c' y hy) (L.apart c c' hne) h').1.1 hp

end

/-- **The squeezed book with the collars is a glued system on the book cut along the rectangles**,
its free faces the outer copies. -/
theorem exists_glued_bookCollarSystem :
    ∃ (U : TetraSystem (CutBook w L.rects) L.outerEnds)
      (e : Fin L.cutPart.card ⊕ Fin L.collarPart.card ≃ Fin U.card),
      U.IsGlued ∧ IsPart L.cutPart U L.cutIncl (e ∘ Sum.inl) ∧
      IsPart L.collarPart U L.collarsIncl (e ∘ Sum.inr) ∧
      (∀ c d, U.mate (e (.inl (L.seamFace c d).1), (L.seamFace c d).2) =
        some (e (.inr (L.innerEnd c d).1), (L.innerEnd c d).2)) ∧
      Orbifold.freeFaces U =
        {f | ∃ c d, f = fun q =>
          L.collar c (((L.segment c).doublePattern w).outer ((L.segment c).doubleTri w d q))} := by
  obtain ⟨U, e, h₁, h₂, hm₁, hm₂, hseam, hfree⟩ := L.exists_bookCollarSystem
  exact ⟨U, e, L.isGlued_union h₁ h₂ hm₁ hm₂ hseam, h₁, h₂, hseam, hfree⟩

end FieldTheoryResults.CutExterior.Layout

end
