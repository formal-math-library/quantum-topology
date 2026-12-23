/-
The embedded cobordisms of the steps of a movie.
-/
import Canon.Lemmas.BarNatan.DiskCob3.CompositeDrawing
import Canon.Lemmas.BarNatan.DiskCob3.PictureIsotopy
import Canon.Lemmas.BarNatan.DiskCob3.PlanarFunctors
import Canon.Lemmas.BarNatan.DiskCob3l.Underlying
import Canon.Lemmas.BarNatan.Ends.Naturality
import Canon.Lemmas.BarNatan.Ends.Relabel
import Canon.Lemmas.BarNatan.PlanarOperation

/-!
# The embedded cobordisms of the steps of a movie

A step of a movie of tangle diagrams changes a diagram in a small disc.  If the two diagrams are
drawn so that they agree outside the disc, the entries of its chain map are combinations of surfaces
in the cylinder: those of the step in the cylinder over the small disc, and vertical outside it.

## Main definitions

* `BarNatan.OrientedPlanarArcCode.diskActEntry`: these combinations of surfaces.
* `BarNatan.IsRelabelledIn`, `BarNatan.diskRelabelEntry`: the same for a new numbering of a diagram.

## Main results

* `BarNatan.PlanarArcDiagram.Drawing.underlying_coblOp_map`: the abstract cobordisms that underlie
  combinations of surfaces placed into the holes of a drawing.
* `BarNatan.OrientedPlanarArcCode.underlying_diskActEntry`, `BarNatan.underlying_diskRelabelEntry`:
  the abstract cobordisms that underlie the surfaces of a step are the entries of the step.
* `BarNatan.TangleDiagram.image_curveIn`: an isotopy from a drawing of a diagram to another one
  carries the closed curves of every smoothing to those with the same names.
-/

open CategoryTheory Set Jordan

noncomputable section

namespace BarNatan

open DiskCob3l (underlying proj homMk)

section Placing

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ} {D : PlanarArcDiagram ι ks k}
  (P : D.Drawing) {A : ArcDiagram ι ks k}
  {L : Fin A.loops → Set ℂ} (hG : ∀ x, ∃ B ∈ P.arcs, IsArc B (P.mark x) (P.mark (A.pair x)))
  (hL : BijOn L univ {B ∈ P.arcs | IsJordanCurve B}) (hA : A.IsDrawable)
  {S S' : ∀ i, DiskCob3 (circlePoints (ks i))} {O O' : ∀ i, Smoothing (ks i)}
  {c : ∀ i, (O i).Loop → Set ℂ} {c' : ∀ i, (O' i).Loop → Set ℂ}
  (hS : ∀ i, (S i).IsReading (O i) (c i)) (hS' : ∀ i, (S' i).IsReading (O' i) (c' i))

/-- **Combinations of surfaces placed into the holes of a drawing**: the underlying combination of
abstract cobordisms is composed of those that underlie the parts. -/
theorem PlanarArcDiagram.Drawing.underlying_coblOp_map
    (f : ∀ i, (proj (circlePoints (ks i))).obj (S i) ⟶ (proj (circlePoints (ks i))).obj (S' i)) :
    underlying (ArcPicture.isReading_place P.isCollared hG hS hL hA)
      (ArcPicture.isReading_place P.isCollared hG hS' hL hA)
      (P.coblOp.map (X := fun i => (proj _).obj (S i)) (Y := fun i => (proj _).obj (S' i)) f) =
        A.coblMap hA (X := fun i => Cob3l.of (O i)) (Y := fun i => Cob3l.of (O' i))
          fun i => underlying (hS i) (hS' i) (f i) := by
  let Q := fun i => CategoryTheory.Quotient.functor
    (Preadditive.idealRel (DiskCob3.LocalRelation (circlePoints (ks i))))
  let q := fun i => (Q i).mapAddHom (X := DiskCob3.freeOf (S i)) (Y := DiskCob3.freeOf (S' i))
  have key := multilinearMap_ext_embedding (C := fun i => DiskCob3 (circlePoints (ks i)))
    (X := S) (Y := S')
    (f := (underlying (ArcPicture.isReading_place P.isCollared hG hS hL hA)
      (ArcPicture.isReading_place P.isCollared hG hS' hL hA)).toIntLinearMap.compMultilinearMap
        ((P.isSlotAdditive_coblOp.multilinear (fun i => (proj _).obj (S i))
          fun i => (proj _).obj (S' i)).compLinearMap fun i => (q i).toIntLinearMap))
    (g := ((A.isSlotAdditive_coblOp hA).multilinear (fun i => Cob3l.of (O i))
      fun i => Cob3l.of (O' i)).compLinearMap fun i =>
        ((underlying (hS i) (hS' i)).comp (q i)).toIntLinearMap) ?_
  · have hf : f = fun i => (Q i).map ((Q i).preimage (X := DiskCob3.freeOf (S i))
        (Y := DiskCob3.freeOf (S' i)) (f i)) := funext fun i => ((Q i).map_preimage (f i)).symm
    rw [hf]
    exact congrArg (fun m => m fun i => (Q i).preimage (X := DiskCob3.freeOf (S i))
        (Y := DiskCob3.freeOf (S' i)) (f i)) key
  · intro f
    choose C hC hCf using fun i => DiskCob3.exists_eq_homMk (f i)
    obtain rfl : f = fun i => DiskCob3.homMk (C i) (hC i) := funext hCf
    have h1 : P.coblOp.map (X := fun i => (proj _).obj (S i)) (Y := fun i => (proj _).obj (S' i))
        (fun i => homMk (C i) (hC i)) =
          homMk (P.actSurface C) (ArcPicture.isCobordism_actSurface P.isCollared hC) :=
      (multiLift_map_embedding _ _ (ArcPicture.killsRel_act P.isCollared) S S' _).trans
        (congrArg (proj _).map (ArcPicture.placeMap_homMk P.isCollared hC))
    refine (congrArg (underlying _ _) h1).trans ((DiskCob3l.underlying_homMk _ _ _).trans ?_)
    refine Eq.trans ?_ (congrArg (A.coblMap hA (X := fun i => Cob3l.of (O i))
      (Y := fun i => Cob3l.of (O' i))) (funext fun i =>
        (DiskCob3l.underlying_homMk (hS i) (hS' i) (hC i)).symm))
    refine (congrArg Cob3l.homMk ?_).trans (A.coblOp_map hA _).symm
    exact (DiskCob3.isUnderlying_underlying _ _ _).unique (ArcPicture.isUnderlying_actSurface
      P.isCollared hL hS hS' hC (fun i => DiskCob3.isUnderlying_underlying _ _ (hC i)) hG hA)

end Placing

/-- The entries of the identity. -/
theorem TangleDiagram.underlying_cubeDelta {k : ℕ} (T : TangleDiagram k) (P : T.NumberedDrawing)
    (s s' : T.State) : underlying (T.isReading_smoothingIn P s) (T.isReading_smoothingIn P s')
      (cubeDelta (fun u => (proj (circlePoints k)).obj (T.smoothingIn P u)) s s') =
        cubeDelta (fun u => Cob3l.of (T.smoothing u)) s s' := by
  by_cases e : s = s'
  · subst e
    rw [cubeDelta_self, cubeDelta_self, DiskCob3l.underlying_id]
  · rw [cubeDelta_of_ne _ e, cubeDelta_of_ne _ e, map_zero]

/-! ### Isotopic drawings -/

namespace TangleDiagram

variable {k : ℕ} {T : TangleDiagram k} {P P' : T.NumberedDrawing} {g : ℂ ≃ₜ ℂ}
  (h : P.Carries P'.toArcPicture g) (a : T.State)
include h

/-- An isotopy from a drawing of a tangle diagram to another one carries every smoothing. -/
theorem carries_smoothingIn : DiskCob3.Carries g (T.smoothingIn P a) (T.smoothingIn P' a) :=
  h.carries_place P.isCollared P'.isCollared fun c => DiskCob3.crossing (T.oddOver c) (a c)

/-- An isotopy from a drawing of a tangle diagram to another one carries the closed curves of a
smoothing to those with the same names. -/
theorem image_curveIn (hl : ∀ l, g '' P.loop l = P'.loop l) (l) :
    g '' T.curveIn P a l = T.curveIn P' a l := by
  rcases l with l | u | γ
  · exact hl l
  · exact isEmptyElim u.2
  · obtain ⟨c, p, hc⟩ := ArcDiagram.exists_mk_inl_inr_eq_of_substLoop _ _ γ
    obtain ⟨x, hx, h1⟩ := ((T.isReading_smoothingIn P a).loop_mem (Sum.inr (Sum.inr γ))).1
    have hg : g (P.mark (Sum.inr ⟨c, p⟩)) = P'.mark (Sum.inr ⟨c, p⟩) := by
      have h2 : P.angle (Sum.inr ⟨c, p⟩) = P'.angle (Sum.inr ⟨c, p⟩) :=
        (P.isCollared.angle_eq (some c) p).trans (P'.isCollared.angle_eq (some c) p).symm
      refine (congrArg g (HoledDisc.point_eq_coord _ _ _)).trans
        ((h.coord c _ (Circle.norm_coe _).le).trans ?_)
      rw [h2]
      exact (HoledDisc.point_eq_coord _ _ _).symm
    refine Underlying.eq_of_mem_pieces (x := P'.mark (Sum.inr ⟨c, p⟩)) ?_
      ((T.isReading_smoothingIn P' a).loop_mem (Sum.inr (Sum.inr γ))).1 ?_
      (arcAt_subset_curveIn hc (ArcPicture.mark_mem_arcAt _))
    · rw [← h1, g.image_connectedComponentIn hx, (carries_smoothingIn h a).image_eq]
      exact ⟨g x, (carries_smoothingIn h a).image_eq.subset (mem_image_of_mem g hx), rfl⟩
    · rw [← hg]
      exact mem_image_of_mem g (arcAt_subset_curveIn hc (ArcPicture.mark_mem_arcAt _))

end TangleDiagram

/-! ### A change in a small disc -/

namespace OrientedPlanarArcCode

section Curves

variable {d : ℕ} {ss : Fin d → List Bool} {s : List Bool} (D : OrientedPlanarArcCode (Fin d) ss s)
  (T : ∀ i, OrientedTangleDiagram (ss i)) {m : ℕ} (J : D.PieceRegion T → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T) (hJ : D.IsRegionGluing T J)
  (a : (D.composite T J ν hJ).State)

/-- The closed curves of a smoothing of a composite, with their names in the smoothings of the
pieces. -/
def closedCurveIso : ((D.composite T J ν hJ).smoothing a).Iso
    (D.toPlanarArcCode.toArcDiagram.smoothing fun i => (T i).smoothing (pieceState T a i)) :=
  D.toPlanarArcCode.toArcDiagram.closedCurveIso D.toPlanarArcCode.isRegions.1
    (fun i => (T i).toTangleDiagram) ν a

theorem closedCurveIso_loop_eq_iff (l l') :
    (D.closedCurveIso T J ν hJ a).loop l = l' ↔ D.SameClosedCurve T J ν hJ a l l' := by
  rw [D.sameClosedCurve_eq]
  exact D.toPlanarArcCode.toArcDiagram.closedCurveIso_loop_eq_iff _ _ ν a l l'

end Curves

variable {d : ℕ} {s₀ s : List Bool} {ss : Fin d → List Bool}
  {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) s}
  {L L' : OrientedTangleDiagram s₀} {T : ∀ j, OrientedTangleDiagram (ss j)}
  {m : ℕ} {J : D.PieceRegion (withActive L T) → Fin m}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T)}
  {hJ : D.IsRegionGluing (withActive L T) J}
  {m' : ℕ} {J' : D.PieceRegion (withActive L' T) → Fin m'}
  {ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T)}
  {hJ' : D.IsRegionGluing (withActive L' T) J'}

/-- The drawings in the holes of a planar arc diagram: `p` in the hole `0`, and `q j` in the
others. -/
def activeDrawing (p : L.NumberedDrawing) (q : ∀ j, (T j).NumberedDrawing) :
    ∀ i, (withActive L T i).NumberedDrawing :=
  Fin.cases p q

variable {p : L.NumberedDrawing} {p' : L'.NumberedDrawing} {q : ∀ j, (T j).NumberedDrawing}
  {Q : D.toPlanarArcCode.Drawing} {W : (D.composite (withActive L T) J ν hJ).NumberedDrawing}
  {W' : (D.composite (withActive L' T) J' ν' hJ').NumberedDrawing}
  (h : IsDrawnIn Q (activeDrawing p q) W) (h' : IsDrawnIn Q (activeDrawing p' q) W')
  (Ψ : ∀ b b', (proj (circlePoints s₀.length)).obj (L.smoothingIn p b) ⟶
    (proj (circlePoints s₀.length)).obj (L'.smoothingIn p' b'))
  (a : (D.composite (withActive L T) J ν hJ).State)
  (a' : (D.composite (withActive L' T) J' ν' hJ').State)

/-- **The surfaces of a change in a small disc.**  Two tangle diagrams are drawn so that they agree
outside a small disc, the hole `0` of the drawing `Q`.  Let `Ψ` be combinations of surfaces in the
cylinder over the small disc.  The entry between two states is zero unless they agree outside the
disc, and then it is `Ψ` in the cylinder over the disc, together with the curtain over the rest of
the smoothing.  This is the morphism `D(Ψ, I, …, I)`, with the sign of
`BarNatan.OrientedPlanarArcCode.tangleActEntry`. -/
def diskActEntry :
    (proj (circlePoints s.length)).obj ((D.composite (withActive L T) J ν hJ).smoothingIn W a) ⟶
      (proj (circlePoints s.length)).obj
        ((D.composite (withActive L' T) J' ν' hJ').smoothingIn W' a') :=
  ((-1 : ℤ) ^ ((L.numNegative + L'.numNegative) *
      ∑ j : Fin d, cubeHeight (pieceState (withActive L T) a j.succ))) •
    (eqToHom (congrArg (proj (circlePoints s.length)).obj (h.smoothingIn_eq a)) ≫
      Q.coblOp.map
        (X := fun i => (proj _).obj ((withActive L T i).smoothingIn (activeDrawing p q i)
          (pieceState (withActive L T) a i)))
        (Y := fun i => (proj _).obj ((withActive L' T i).smoothingIn (activeDrawing p' q i)
          (pieceState (withActive L' T) a' i)))
        (Fin.cases (Ψ (pieceState (withActive L T) a 0) (pieceState (withActive L' T) a' 0))
          fun j => cubeDelta (fun u => (proj _).obj ((T j).smoothingIn (q j) u))
            (pieceState (withActive L T) a j.succ) (pieceState (withActive L' T) a' j.succ)) ≫
      eqToHom (congrArg (proj (circlePoints s.length)).obj (h'.smoothingIn_eq a').symm))

/-- **The abstract cobordisms that underlie the surfaces of a change in a small disc** are the
entries that the library composes of those that underlie the surfaces in the disc. -/
theorem underlying_diskActEntry :
    underlying ((D.composite (withActive L T) J ν hJ).isReading_smoothingIn W a)
      ((D.composite (withActive L' T) J' ν' hJ').isReading_smoothingIn W' a')
      (diskActEntry h h' Ψ a a') =
        D.tangleActEntry (fun b b' => underlying (L.isReading_smoothingIn p b)
          (L'.isReading_smoothingIn p' b') (Ψ b b')) T J ν hJ J' ν' hJ' a a' := by
  have h1 := isReading_placedCurve Q (activeDrawing p q) (pieceState (withActive L T) a)
  have h2 := isReading_placedCurve Q (activeDrawing p' q) (pieceState (withActive L' T) a')
  have e1 := D.closedCurveIso_loop_eq_iff (withActive L T) J ν hJ a
  have e2 := D.closedCurveIso_loop_eq_iff (withActive L' T) J' ν' hJ' a'
  rw [diskActEntry, map_zsmul]
  unfold tangleActEntry
  refine congrArg (_ • ·) ((DiskCob3l.underlying_comp _ h1 _ _ _).trans (congrArg₂ (· ≫ ·) ?_
    ((DiskCob3l.underlying_comp h1 h2 _ _ _).trans (congrArg₂ (· ≫ ·) ?_ ?_))))
  · exact (DiskCob3l.underlying_eqToHom _ _ (h.smoothingIn_eq a) _ fun l =>
      (h.curveIn_eq a ((e1 l _).1 rfl)).symm).trans (congrArg Cob3l.homMk
        (Cobordism.ofMatching_eq_ofIso _ fun l l' => (e1 l l').symm).symm)
  · refine (Q.underlying_coblOp_map Q.isNumbering.pair Q.isNumbering.closed_arcs
      D.toPlanarArcCode.isRegions.1
      (fun i => (withActive L T i).isReading_smoothingIn (activeDrawing p q i) _)
      (fun i => (withActive L' T i).isReading_smoothingIn (activeDrawing p' q i) _) _).trans ?_
    refine congrArg (D.toPlanarArcCode.toArcDiagram.coblMap D.toPlanarArcCode.isRegions.1)
      (funext fun i => ?_)
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact (T j).underlying_cubeDelta (q j) _ _
  · exact (DiskCob3l.underlying_eqToHom _ _ (h'.smoothingIn_eq a').symm _ fun l =>
      h'.curveIn_eq a' ((e2 _ l).1 (Equiv.apply_symm_apply _ _))).trans (congrArg Cob3l.homMk
        (Cobordism.ofMatching_swap_eq_ofIso_symm _ fun l l' => (e2 l l').symm).symm)

end OrientedPlanarArcCode

/-! ### A new numbering -/

section Relabel

variable {s : List Bool} {X Y : OrientedTangleDiagram s}
  {e : Fin X.numCrossings ≃ Fin Y.numCrossings}
  {r : Fin X.numCrossings → Fin 4} {π : Fin X.arcs.loops ≃ Fin Y.arcs.loops}

variable (e r π) in
/-- The drawing `P'` is the drawing `P` with other numbers: the crossing `c` is called `e c`, its
darts are counted from another one, as `r c` says, and the closed arc `l` is called `π l`. -/
structure IsRelabelledIn (P : X.NumberedDrawing) (P' : Y.NumberedDrawing) : Prop where
  toArcPicture_eq : P'.toArcPicture = ArcPicture.turned P.isCollared e r
  loop_eq : ∀ l, P'.loop (π l) = P.loop l

variable {P : X.NumberedDrawing} {P' : Y.NumberedDrawing} (hP : IsRelabelledIn e r π P P')

include hP in
/-- The darts are the same points. -/
theorem IsRelabelledIn.mark_eq (x) : P'.mark (TangleDiagram.relabel e r x) = P.mark x := by
  refine Eq.trans ?_ (ArcPicture.mark_turned P.isCollared e r x)
  exact congrArg (ArcPicture.mark · _) hP.toArcPicture_eq

variable (h : X.IsRelabelling Y e r π) (a : X.State) (a' : Y.State)

include hP h in
/-- The smoothings are the same curves. -/
theorem IsRelabelledIn.smoothingIn_eq :
    X.smoothingIn P a = Y.smoothingIn P' (cubeReindex e a) := by
  refine DiskCob3.eq_of_curve_eq (Eq.trans ?_ (congrArg (ArcPicture.actCurve · fun c =>
    (DiskCob3.crossing (Y.oddOver c) (cubeReindex e a c)).curve) hP.toArcPicture_eq).symm)
  exact (ArcPicture.actCurve_turned P.isCollared e r fun c w => by
    beta_reduce
    rw [DiskCob3.quarter_mul_mem_crossing, h.2.1, cubeReindex_apply]).symm

include hP in
/-- The renaming of the closed curves matches equal curves. -/
theorem IsRelabelledIn.curveIn_eq (l) :
    Y.curveIn P' (cubeReindex e a) ((TangleDiagram.relabelStateIso π e r h.1 h.2.1 a).loop l) =
      X.curveIn P a l := by
  have hl := (sameRelabelledCurve_iff e r π h.1 h.2.1 a l _).2 rfl
  generalize (TangleDiagram.relabelStateIso π e r h.1 h.2.1 a).loop l = l' at hl ⊢
  rcases l with n | u | γ
  · rcases l' with n' | u' | γ'
    · exact (congrArg P'.loop (show n' = π n from hl.symm)).trans (hP.loop_eq n)
    · exact hl.elim
    · exact hl.elim
  · exact isEmptyElim u.2
  · rcases l' with n' | u' | γ'
    · exact hl.elim
    · exact hl.elim
    · obtain ⟨c, p, h1, h2⟩ := hl
      have hY := Y.isReading_smoothingIn P' (cubeReindex e a)
      rw [← hP.smoothingIn_eq h] at hY
      refine hY.eq_of_mem (X.isReading_smoothingIn P a) (z := P.mark (Sum.inr ⟨c, p⟩)) ?_
        (TangleDiagram.arcAt_subset_curveIn h1 (ArcPicture.mark_mem_arcAt _))
      rw [← hP.mark_eq]
      exact TangleDiagram.arcAt_subset_curveIn h2 (ArcPicture.mark_mem_arcAt _)

/-- **The surfaces of a new numbering**: the curtain over a smoothing, with the sign of
`BarNatan.tangleRelabelEntry`. -/
def diskRelabelEntry : (proj (circlePoints s.length)).obj (X.smoothingIn P a) ⟶
    (proj (circlePoints s.length)).obj (Y.smoothingIn P' a') :=
  cubeInvSign inferInstance (LinearOrder.lift' e e.injective) a •
    (eqToHom (congrArg (proj (circlePoints s.length)).obj (hP.smoothingIn_eq h a)) ≫
      cubeDelta (fun u => (proj _).obj (Y.smoothingIn P' u)) (cubeReindex e a) a')

/-- The abstract cobordisms that underlie the surfaces of a new numbering are its entries. -/
theorem underlying_diskRelabelEntry :
    underlying (X.isReading_smoothingIn P a) (Y.isReading_smoothingIn P' a')
      (diskRelabelEntry hP h a a') = tangleRelabelEntry e r π a a' := by
  rw [diskRelabelEntry, map_zsmul]
  by_cases ha : cubeReindex e a = a'
  · subst ha
    rw [tangleRelabelEntry_cubeReindex e r π h.1 h.2.1, cubeDelta_self, Category.comp_id]
    exact congrArg (_ • ·) (DiskCob3l.underlying_eqToHom _ _ (hP.smoothingIn_eq h a) _
      (hP.curveIn_eq h a))
  · rw [cubeDelta_of_ne _ ha, tangleRelabelEntry_eq_zero e r π (Ne.symm ha), Limits.comp_zero,
      map_zero, smul_zero]

end Relabel

end BarNatan
