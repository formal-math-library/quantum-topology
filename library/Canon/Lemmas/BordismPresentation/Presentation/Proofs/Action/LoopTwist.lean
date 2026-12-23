/-
The loop of a torus of a closed row of the standard model is a Dehn twist about its longitude.
-/
import Canon.Lemmas.BordismPresentation.Generation.Proofs.BeltClass
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.AxisBands
import Canon.Lemmas.BordismPresentation.Generation.Proofs.HandlePairTwist
import Canon.Lemmas.BordismPresentation.Generation.Proofs.PieceTwist
import Canon.Lemmas.BordismPresentation.Model.TimeReverseLaws
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Insertion
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Position
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.ReopenedSegment
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.BubbleAssoc
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Action.InsertBelt
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Action.JoinCut
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Action.Twists
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws

/-!
# The loop of a torus

In a closed row the loop of a torus is an inserted torus, the inverse twist of the tube which
then joins it to the torus, and a removal on the other side.  The insertions have the longitudes
as belts and the segment cut open has the curve of the junction as belt, so the equation of the
longitude twist makes the loop a Dehn twist about the longitude, of the handedness of the tubes:
the equation is read for the two handles in the order which that handedness asks for.

## Main definitions

* `BordismPresentation.Action.rowCell`: a cell of rows inside the closed rows.

## Main results

* `BordismPresentation.Action.isTwistCell_loop`: the loop.
* `BordismPresentation.Action.exists_isDehnTwist_loopPara`: the paragraph of the loop.
-/

open Set CategoryTheory Bicategory
open scoped Manifold ContDiff
open Manifold (halfLineMk)

noncomputable section

namespace BordismPresentation.Action

open BordismB BordismB.TwoBordism Oriented Oriented.CobBicat
open BordismPresentation.Model BordismPresentation.MappingClass
open BordismPresentation.Generation (componentMeridian componentLongitude componentHandle
  handleMeridian handleLongitude closedComponentSentence dataBordism splitPiece mergePiece
  middleSeam junctionCurve IsotopicFixingEnds toSurface surfaceEquiv toClass toClass_surjective
  IsHandleCurves)

variable {I : BuildInput}

/-- A cell of rows inside the closed rows. -/
abbrev rowCell {g g' : ℕ} (x : tower I.data g ⟶ tower I.data g') :
    Class (surfaceValue I.data g) (surfaceValue I.data g') :=
  I.data.unit ◁ (x ▷ I.data.counit)

/-- Two cells of rows inside the closed rows. -/
theorem rowCell_comp {g g₁ g₂ : ℕ} (x : tower I.data g ⟶ tower I.data g₁)
    (y : tower I.data g₁ ⟶ tower I.data g₂) :
    Class.vcomp (rowCell x) (rowCell y) = rowCell (x ≫ y) :=
  (whiskerLeft_comp _ _ _).symm.trans
    (congrArg (fun z => I.data.unit ◁ z) (comp_whiskerRight _ _ _).symm)

/-- The identity of a row inside the closed row. -/
theorem rowCell_id (g : ℕ) : rowCell (𝟙 (tower I.data g)) = Class.id (surfaceValue I.data g) :=
  (congrArg (fun z => I.data.unit ◁ z) (id_whiskerRight _ _)).trans (whiskerLeft_id _ _)

/-- Three cells of rows inside the closed rows. -/
theorem rowCell_comp₃ {g g₁ g₂ g₃ : ℕ} (x : tower I.data g ⟶ tower I.data g₁)
    (y : tower I.data g₁ ⟶ tower I.data g₂) (z : tower I.data g₂ ⟶ tower I.data g₃) :
    Class.vcomp (Class.vcomp (rowCell x) (rowCell y)) (rowCell z) = rowCell (x ≫ y ≫ z) := by
  rw [rowCell_comp, rowCell_comp, Category.assoc]

/-- The handles of a closed row carry the curves of the handles, and two neighbours the curve of
their junction. -/
theorem exists_rowCurves (hI : I.IsCircleInput) {ι : I.mul.carrier → ℂ}
    (hι : IsStandardPants (I.mul : BordismB (circle.sum circle) circle) ι) {g i : ℕ}
    (hi : i + 1 < g) :
    ∃ A B V : ℕ → Set (surfaceValue I.data g).carrier,
      Surface.IsOfType (surfaceValue I.data g).carrier g 0 0 ∧
      IsHandleCurves g A B V ∧
      (∀ k : Fin g, A k = surfaceHandle I.data g k '' handleMeridian I.mul (collarWidth / 2) ∧
        B k = surfaceHandle I.data g k '' handleLongitude I.mul ι) ∧
      V i = (surfacePair I.data g i hi ∘ jointPiece) '' junctionCurve I.mul ι := by
  obtain ⟨v', hv', h⟩ := Generation.exists_isHandleCurves_axis (I := I) (g := g) hι
    (half_pos collarWidth_mem.1)
    (Generation.isSimpleClosedCurve_junctionCurve hι)
    (Generation.isInteriorPoint_junctionCurve hι)
    (Generation.crossOnce_glueL_junctionCurve hι) (Generation.crossOnce_junctionCurve_glueR hι)
    (Generation.disjoint_junctionCurve_legLevel hι _)
  obtain ⟨f, -, hl, hr, e⟩ := hv' ⟨i, by omega⟩ ⟨i + 1, hi⟩ rfl
  have key : ∀ {Q : BordismB _ _} (_ : surfaceValue I.data g = Q)
      (G : Fin g → (torusValue I.data).carrier → Q.carrier), HEq (surfaceHandle I.data g) G →
      ∀ (A B V : ℕ → Set Q.carrier) (f : (glue I.mul (BordismB.reverse I.mul)).carrier → Q.carrier),
      Surface.IsOfType Q.carrier g 0 0 → IsHandleCurves g A B V →
      (∀ k : Fin g, A k = G k '' handleMeridian I.mul (collarWidth / 2) ∧
        B k = G k '' handleLongitude I.mul ι) →
      (∀ p, f (glueL I.mul (BordismB.reverse I.mul) p) =
        G ⟨i, Nat.lt_of_succ_lt hi⟩ (glueR (BordismB.reverse I.mul) I.mul p)) →
      (∀ q, f (glueR I.mul (BordismB.reverse I.mul) q) =
        G ⟨i + 1, hi⟩ (glueL (BordismB.reverse I.mul) I.mul q)) →
      V i = f '' junctionCurve I.mul ι →
      ∃ A B V : ℕ → Set (surfaceValue I.data g).carrier,
        Surface.IsOfType (surfaceValue I.data g).carrier g 0 0 ∧
        IsHandleCurves g A B V ∧
        (∀ k : Fin g, A k = surfaceHandle I.data g k '' handleMeridian I.mul (collarWidth / 2) ∧
          B k = surfaceHandle I.data g k '' handleLongitude I.mul ι) ∧
        V i = (surfacePair I.data g i hi ∘ jointPiece) '' junctionCurve I.mul ι := by
    intro Q e G h A B V f hS hc hAB hl hr hV
    subst e
    obtain rfl := eq_of_heq h
    refine ⟨A, B, V, hS, hc, hAB, hV.trans (congrArg (· '' _) (funext fun w => ?_))⟩
    rcases glue_cases I.mul (BordismB.reverse I.mul) w with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · exact (hl u).trans ((congrArg (surfacePair I.data g i hi) (jointPiece_apply.1 u)).trans
        (congrArg (rowPiece I.data g) (towerPair_apply I.data g i hi _).1)).symm
    · exact (hr u).trans ((congrArg (surfacePair I.data g i hi) (jointPiece_apply.2 u)).trans
        (congrArg (rowPiece I.data g) (towerPair_apply I.data g i hi _).2)).symm
  exact key (surface_eq I g).1 _ (surface_eq I g).2 _ _ _ f
    (Generation.isOfType_closedComponentValue hI g) h
    (fun k => ⟨iSup_pos k.2, iSup_pos k.2⟩) hl hr e

/-- An automorphism of the torus which placed in a closed row is a Dehn twist about the longitude
of that handle. -/
theorem exists_longitudeAut {ι : I.mul.carrier → ℂ}
    (hι : IsStandardPants (I.mul : BordismB (circle.sum circle) circle) ι) :
    ∃ o : Aut (torus I.data), ∀ g (i : Fin g),
      ∃ r : CollarDiffeo (surfaceValue I.data g) (surfaceValue I.data g),
        (surfaceHom I.data g (torusAt I.data g (i + 1) o)).hom = Class.ofDiffeo r ∧
        Surface.IsDehnTwist (surfaceValue I.data g).orientation ∅
          (surfaceHandle I.data g i '' handleLongitude I.mul ι)
          (QuotientGroup.mk (toMember r)) := by
  obtain ⟨e, he, hsm, hor, hint, hm⟩ := Generation.exists_annulus_handleLongitude
    (W := I.mul) hι
  obtain ⟨s, hse, hso⟩ := Generation.exists_pieceTwist he hsm hor hint
  refine ⟨mapCyl s, fun g i => ?_⟩
  obtain ⟨r, hr, hrF, hro⟩ := isPieceAut_surfaceHom
    (isPieceAut_torusAt (D := I.data) (isPieceAut_mapCyl s) g i)
  have hF : IsOrientedPiece (torusValue I.data) (surfaceValue I.data g)
      (surfaceHandle I.data g i) :=
    (isOrientedPiece_rowPiece I.data g).comp (isOrientedPiece_towerHandle I.data g i)
  refine ⟨r, congrArg Iso.hom hr, ?_⟩
  rw [← hm]
  exact Generation.isDehnTwist_of_pieceTwist hF.piece hF.preserves he hsm hor hint hse hso hrF hro

/-- An inserted torus twisted at its first tube and removed is trivial, for both twists. -/
theorem bubble_leftTube (hA : I.data.IsAnomalyFree) :
    I.data.epsilonDagger ≫ (leftTube I.data).hom ≫ I.data.epsilon = 𝟙 _ ∧
      I.data.epsilonDagger ≫ (leftTube I.data)⁻¹.hom ≫ I.data.epsilon = 𝟙 _ := by
  refine ⟨?_, ?_⟩
  · refine Eq.trans ?_ (bubble_twist_eq_id I.data hA)
    rw [bubble_eq_inLoop]
    rfl
  · refine Eq.trans ?_ (bubble_twistInv_eq_id I.data hA)
    rw [bubble_eq_inLoop, leftTube, ← map_inv]
    rfl

variable (hI : I.IsCircleInput) {ι : I.mul.carrier → ℂ}
  (hι : IsStandardPants (I.mul : BordismB (circle.sum circle) circle) ι)
  {p : CollarDiffeo (glue (splitPiece I.mul) (mergePiece I.mul))
    (glue I.mul (BordismB.reverse I.mul))}
  (hp : I.data.frobeniusatorLeft = Class.ofDiffeo p)
  (hiso : IsotopicFixingEnds (glue I.mul (BordismB.reverse I.mul))
    (p '' middleSeam I.mul (collarWidth / 2)) (junctionCurve I.mul ι))
include hI hι hp hiso

/-- **The loop of a torus is a Dehn twist about its longitude**, of the handedness of the tubes,
for a planar model of the pants whose junction curve the left Frobeniusator carries to. -/
theorem isTwistCell_loop {g i : ℕ} (hi : i ≤ g)
    {a : Aut (torus I.data)} (ha : a.hom = I.data.dehnTwistA) :
    IsTwistCell (surfaceHom I.data (g + 1) (torusAt I.data (g + 1) (i + 1) a))
      (surfaceHandle I.data (g + 1) ⟨i, Nat.lt_succ_of_le hi⟩ '' handleLongitude I.mul ι) := by
  have hA := hI.isAnomalyFree_data
  have hD : I.data.IsRibbon := hA.1.1
  obtain ⟨A, B, V, hS, hc, hAB, hV⟩ := exists_rowCurves hI hι (g := g + 2) (i := i) (by omega)
  obtain ⟨K, k, hk, hkv, hkb⟩ := exists_joinCut hI hD hp g i hi
  -- the pair of pieces at the junction
  let f := surfacePair I.data (g + 2) i (by omega) ∘ jointPiece
  have hf : IsOrientedPiece (glue I.mul (BordismB.reverse I.mul))
      (surfaceValue I.data (g + 2)) f :=
    ((isOrientedPiece_rowPiece I.data _).comp (isOrientedPiece_towerPair I.data _ i _)).comp
      isOrientedPiece_jointPiece
  have hfiso : Surface.IsotopicWithCompactSupport (f '' (p '' middleSeam I.mul (collarWidth / 2)))
      (V i) := hV ▸ hf.piece.isotopicWithCompactSupport_image hiso
  -- the twist of the joining tube
  obtain ⟨jt, hjt, hjv⟩ := exists_isTwistCell_joinTube hI hp (g + 2) i (by omega)
  obtain rfl : jt = joinTube I.data hD :=
    Iso.ext (hjt.symm.trans (dataValue_join_loop I.data hD).1)
  obtain ⟨qv, hqv, hqvt⟩ := hjv
  obtain ⟨e, he, hsm, hor, hint, hm⟩ := Generation.exists_annulus_junctionCurve hι
  obtain ⟨τ, hτ⟩ := Generation.exists_isDehnTwist_image hf.piece he hsm hor hint
  replace hτ : Surface.IsDehnTwist (surfaceValue I.data (g + 2)).orientation ∅ (V i) τ :=
    (congrArg (fun c => Surface.IsDehnTwist _ ∅ c τ)
      (hV.trans (congrArg (f '' ·) hm.symm))).mpr hτ
  obtain rfl := Generation.eq_of_isDehnTwist_of_isotopic hS (by omega) hqvt hτ hfiso
  -- the belts
  have hnat : ∀ {j : ℕ} (hj : j ≤ g + 1) (c : CollarDiffeo (surfaceValue I.data (g + 2))
      (surfaceValue I.data (g + 2))),
      Surface.IsotopicWithCompactSupport (c '' B j) (V i) →
      ∃ q, Class.vcomp (rowCell (insertAt I.data (g + 1) j)) (Class.ofDiffeo c) =
        Class.vcomp (Class.ofDiffeo q) k := by
    intro j hj c hcV
    obtain ⟨x, hx⟩ := toClass_surjective (rowCell (insertAt I.data (g + 1) j))
    obtain ⟨W, rfl⟩ := Hom.exists_rep x
    obtain ⟨y, hy⟩ := toClass_surjective k
    obtain ⟨W', rfl⟩ := Hom.exists_rep y
    have hb := hasBelt_insertCell hI hι hj hx
    obtain ⟨b', hb', hbi'⟩ := hkb W' hy
    rw [← hx, ← hy]
    refine Generation.exists_vcomp_ofDiffeo_eq_of_hasBelt hb hb' ?_
      (hbi'.trans (hfiso.image (surfaceEquiv _).toHomeomorph)) c hcV
    rw [(hAB ⟨j, Nat.lt_succ_of_le hj⟩).2]
    exact Surface.IsotopicWithCompactSupport.refl _
  -- the meridians
  have hE : ∀ {j : ℕ} (hj : j ≤ g + 1), ∃ d : CollarDiffeo (surfaceValue I.data (g + 2))
      (surfaceValue I.data (g + 2)),
      Surface.IsDehnTwist (surfaceValue I.data (g + 2)).orientation ∅ (A j)
        (QuotientGroup.mk (toMember d)) ∧
      Class.vcomp (Class.vcomp (rowCell (insertAt I.data (g + 1) j)) (Class.ofDiffeo d))
        (classTimeReverse (rowCell (insertAt I.data (g + 1) j))) = Class.id _ := by
    intro j hj
    obtain ⟨q, hq, hqt⟩ := isTwistCell_leftTube hI (g + 2) ⟨j, Nat.lt_succ_of_le hj⟩
    rw [← (hAB ⟨j, Nat.lt_succ_of_le hj⟩).1] at hqt
    have hone : Class.vcomp (Class.vcomp (rowCell (insertAt I.data (g + 1) j))
        (Class.ofDiffeo q)) (classTimeReverse (rowCell (insertAt I.data (g + 1) j))) =
        Class.id _ := by
      rw [classTimeReverse_insertCell hI hj, show Class.ofDiffeo q = rowCell (torusAt I.data
        (g + 1 + 1) (j + 1)
        (leftTube I.data)).hom from (congrArg Iso.hom hq).symm, rowCell_comp₃,
        insertAt_torusAt_removeAt I.data (bubble_leftTube hA).1 hj, rowCell_id]
    refine ⟨if twistSign then q else q.symm, hqt, ?_⟩
    split_ifs
    exacts [hone, Generation.sandwich_symm_eq_id hone]
  -- the cut segment
  have hX : ∀ {j j' : ℕ}, j' ≤ g + 1 → insertAt I.data (g + 1) j ≫
        joinCell I.data (I.data.etaDagger ≫ I.data.eta) g i ≫ removeAt I.data (g + 1) j' = 𝟙 _ →
      Class.vcomp (Class.vcomp (rowCell (insertAt I.data (g + 1) j)) (classTimeReverse k))
        (Class.vcomp k (classTimeReverse (rowCell (insertAt I.data (g + 1) j')))) = Class.id _ := by
    intro j j' hj' h
    refine (Class.vcomp_assoc _ _ _).trans ((congrArg (Class.vcomp _)
      (Class.vcomp_assoc _ _ _).symm).trans ?_)
    refine (congrArg (Class.vcomp _) ((congrArg (Class.vcomp · _) hk).trans
      (congrArg (Class.vcomp _) (classTimeReverse_insertCell hI hj')))).trans ?_
    rw [segment_reopen I.data hD]
    refine (congrArg (Class.vcomp _) (rowCell_comp _ _)).trans ((rowCell_comp _ _).trans ?_)
    rw [h, rowCell_id]
  obtain ⟨o, ho⟩ := exists_longitudeAut hι
  obtain ⟨am, ham, hE₀⟩ := hE (show i ≤ g + 1 by omega)
  obtain ⟨am', ham', hE₁⟩ := hE (show i + 1 ≤ g + 1 by omega)
  obtain ⟨n, hnc, hn⟩ := ho (g + 2) ⟨i, by omega⟩
  obtain ⟨n', hn'c, hn'⟩ := ho (g + 2) ⟨i + 1, by omega⟩
  obtain ⟨b, hbc, hb⟩ := ho (g + 1) ⟨i, Nat.lt_succ_of_le hi⟩
  rw [← (hAB _).2] at hn hn'
  have hkb' : Class.vcomp k (Class.ofDiffeo qv) = k :=
    (congrArg (Class.vcomp k) (congrArg Iso.hom hqv).symm).trans hkv
  -- the loop
  have hloop : (surfaceHom I.data (g + 1) (torusAt I.data (g + 1) (i + 1) a)).hom =
      Class.vcomp (Class.vcomp (rowCell (insertAt I.data (g + 1) i)) (Class.ofDiffeo qv.symm))
        (classTimeReverse (rowCell (insertAt I.data (g + 1) (i + 1)))) := by
    rw [classTimeReverse_insertCell hI (show i + 1 ≤ g + 1 by omega), show Class.ofDiffeo qv.symm =
      rowCell (joinAt I.data (g + 2) (i + 1) (joinTube I.data hD)).inv from
        (congrArg Iso.inv hqv).symm, rowCell_comp₃, ← torusAt_dehnTwistA I.data hD ha hi]
    rfl
  have hmi := hc.isSimpleClosedCurve_a i (by omega)
  have hmi' := hc.isSimpleClosedCurve_a (i + 1) (by omega)
  have hci := hc.isSimpleClosedCurve_b i (by omega)
  have hci' := hc.isSimpleClosedCurve_b (i + 1) (by omega)
  have hvi := hc.isSimpleClosedCurve_v i (by omega)
  have hab := hc.crossOnce_ab i (by omega)
  have hab' := hc.crossOnce_ab (i + 1) (by omega)
  have hbv := hc.crossOnce_bv i (by omega)
  have hbv' := (hc.crossOnce_vb i (by omega)).symm
  have hav := hc.disjoint_av i (by omega) i (by omega)
  have hav' := hc.disjoint_av (i + 1) (by omega) i (by omega)
  cases hs : twistSign
  · -- the tubes are left-handed
    rw [hs] at hτ
    have hL : Class.vcomp (rowCell (insertAt I.data (g + 1) i)) (Class.ofDiffeo n') =
        Class.vcomp (Class.ofDiffeo b) (rowCell (insertAt I.data (g + 1) i)) := by
      rw [← hn'c, ← hbc]
      show Class.vcomp _ (rowCell _) = Class.vcomp (rowCell _) _
      rw [rowCell_comp, rowCell_comp, insertAt_torusAt_after I.data o le_rfl (Nat.lt_succ_of_le hi)]
    have key := Generation.ofDiffeo_symm_eq_of_adjacent hS (by omega) ham hn hτ ham' hn'
      hmi hci hmi' hci' hvi hab hbv hav hab' hbv' hav' (hnat (by omega)) (hnat (by omega))
      hE₀ hE₁ (Generation.vcomp_ofDiffeo_symm_eq_self hkb') hL
    rw [hX (show i ≤ g + 1 by omega)
        (insertAt_reopened_removeAt' I.data (biadjointLaw_of_isRibbon hD) hi),
      Class.vcomp_id] at key
    refine ⟨b.symm, Iso.ext (hloop.trans key.symm), ?_⟩
    rw [hs]
    exact hb
  · -- the tubes are right-handed
    rw [hs] at hτ
    have hL : Class.vcomp (rowCell (insertAt I.data (g + 1) (i + 1))) (Class.ofDiffeo n) =
        Class.vcomp (Class.ofDiffeo b) (rowCell (insertAt I.data (g + 1) (i + 1))) := by
      rw [← hnc, ← hbc]
      show Class.vcomp _ (rowCell _) = Class.vcomp (rowCell _) _
      rw [rowCell_comp, rowCell_comp, insertAt_torusAt_before I.data o (Nat.lt_succ_self i)
        (Nat.succ_le_succ hi)]
    have key := Generation.ofDiffeo_symm_eq_of_adjacent hS (by omega) ham' hn' hτ ham hn
      hmi' hci' hmi hci hvi hab' hbv' hav' hab hbv hav (hnat (by omega)) (hnat (by omega))
      hE₁ hE₀ hkb' hL
    rw [hX (show i + 1 ≤ g + 1 by omega)
        (insertAt_reopened_removeAt I.data (biadjointLaw_of_isRibbon hD) hi),
      Class.vcomp_id] at key
    refine ⟨b, Iso.ext (hloop.trans ?_), ?_⟩
    · have hrev := congrArg classTimeReverse key
      rw [classTimeReverse_ofDiffeo, classTimeReverse_vcomp, classTimeReverse_vcomp,
        classTimeReverse_classTimeReverse, classTimeReverse_ofDiffeo,
        show b.symm.symm = b from CollarDiffeo.ext fun _ => rfl] at hrev
      exact (Class.vcomp_assoc _ _ _).trans hrev.symm
    · rw [hs]
      exact hb

/-- **The twists of the loops are Dehn twists about the longitudes**, of the handedness of the
tubes. -/
theorem exists_isDehnTwist_loopPara {g i : ℕ} (hi : i < g) :
    ∃ q, dataValue I.data (surfacePara (torusAtPara loopPara.{0} g (i + 1))) = Class.ofDiffeo q ∧
      Surface.IsDehnTwist (dataBordism I (closedComponentSentence g)).orientation ∅
        (componentLongitude (I := I) ι g i)
        (QuotientGroup.mk (toMember (if twistSign then q else q.symm))) := by
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
  have hM := hI.isAnomalyFree_data.1
  rw [show componentLongitude (I := I) ι (n + 1) i =
    componentHandle I (n + 1) ⟨i, hi⟩ '' handleLongitude I.mul ι from iSup_pos hi]
  exact exists_isDehnTwist_of_isTwistCell
    (sentence_closedComponent.{1, 1, 1, 0} I.data (n + 1)).symm
    (isTwistCell_loop hI hι hp hiso (Nat.lt_succ_iff.1 hi) (a := Position.loopTwist hM) rfl)
    (dataValue_surfacePara_heq I.data
      (dataValue_torusAtPara_heq I.data ((dataValue_join_loop I.data hM.1).2) (n + 1) (i + 1)))
    (heq_surfaceHandle_image (n + 1) ⟨i, hi⟩ _)

end BordismPresentation.Action
