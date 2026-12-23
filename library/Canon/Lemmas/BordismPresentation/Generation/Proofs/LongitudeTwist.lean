/-
The twists about the longitudes of a standard component are realised.
-/
import Canon.Lemmas.BordismPresentation.Generation.Handle.Standard.GenusBelt
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.HandleInsert
import Canon.Lemmas.BordismPresentation.Generation.Proofs.BeltClass
import Canon.Lemmas.BordismPresentation.Generation.Proofs.HandlePairTwist
import Canon.Lemmas.BordismPresentation.Generation.Proofs.LegTwist
import Canon.Lemmas.BordismPresentation.Generation.Proofs.PieceTwist
import Canon.Lemmas.BordismPresentation.Generation.Proofs.SmoothTwistCurves
import Canon.Lemmas.BordismPresentation.Generation.Standard.BuildModel

/-!
# The twists about the longitudes

The reversed counit of the pants inserts a handle between two handles of a standard component.
Its belt is the longitude of the new handle, it cancels against its reverse over a twist of the
new meridian, and it carries the twist about the longitude after the place of insertion to that
twist.  Two neighbouring insertions and a join along the curve between the two new handles thus
meet the hypotheses of `isRealised_of_handlePair`, which realises the twist about a longitude.

## Main results

* `BordismPresentation.Generation.exists_handleInsert`: the inserted handle.
* `BordismPresentation.Generation.hasRealisedTwist_componentLongitude_of_join`: from a join, the
  twist about the longitude is realised.
-/

open Set CategoryTheory Bicategory
open scoped Manifold ContDiff
open Manifold (halfLineMk)
open CategoryTheory.Bicategory.RibbonGen₁ (A)

noncomputable section

namespace BordismPresentation.Generation

open BordismB BordismB.TwoBordism Oriented Oriented.CobBicat
open BordismPresentation.Model
open Surface (IsDehnTwist IsotopicWithCompactSupport)

section Whiskered

variable {M N P Q : ClosedOrientedManifold 1} {S : BordismB M N} {U T : BordismB N P}
  {X : BordismB P Q}

/-- A cancellation persists between two identities. -/
private theorem hglue_hglue_cancel {x : Class U T} {l : Class T T} {y : Class T U}
    (h : Class.vcomp x (Class.vcomp l y) = Class.id U) :
    Class.vcomp (Class.hglue (Class.hglue (Class.id S) x) (Class.id X))
      (Class.vcomp (Class.hglue (Class.hglue (Class.id S) l) (Class.id X))
        (Class.hglue (Class.hglue (Class.id S) y) (Class.id X))) = Class.id _ := by
  simp only [← Class.hglue_vcomp, Class.id_vcomp, h, Class.hglue_id_id]

/-- A cell in the first of two pieces commutes with an isomorphism of the second. -/
private theorem hglue_vcomp_ofDiffeo {U' T' : BordismB M P} (x : Class U' T')
    (r : CollarDiffeo X X) :
    Class.vcomp (Class.hglue x (Class.id X))
        (Class.ofDiffeo (glueDiffeo (CollarDiffeo.refl T') r)) =
      Class.vcomp (Class.ofDiffeo (glueDiffeo (CollarDiffeo.refl U') r))
        (Class.hglue x (Class.id X)) := by
  rw [← Class.hglue_ofDiffeo, ← Class.hglue_ofDiffeo, Class.ofDiffeo_refl, Class.ofDiffeo_refl,
    ← Class.hglue_vcomp, ← Class.hglue_vcomp, Class.id_vcomp, Class.id_vcomp, Class.vcomp_id,
    Class.vcomp_id]

end Whiskered

section Conjugated

variable {M N : ClosedOrientedManifold 1} {L K U T : BordismB M N} {x : Class U T}
  (eL : CollarDiffeo L U) (eK : CollarDiffeo K T)

/-- A cancellation of a cell against its reverse persists under transport along isomorphisms. -/
private theorem conj_cancel {l : Class T T}
    (h : Class.vcomp x (Class.vcomp l (classTimeReverse x)) = Class.id U) :
    Class.vcomp (Class.vcomp
        (Class.vcomp (Class.ofDiffeo eL) (Class.vcomp x (Class.ofDiffeo eK.symm)))
        (Class.vcomp (Class.ofDiffeo eK) (Class.vcomp l (Class.ofDiffeo eK.symm))))
      (classTimeReverse
        (Class.vcomp (Class.ofDiffeo eL) (Class.vcomp x (Class.ofDiffeo eK.symm)))) =
      Class.id L := by
  rw [classTimeReverse_vcomp, classTimeReverse_vcomp, classTimeReverse_ofDiffeo,
    classTimeReverse_ofDiffeo, show eK.symm.symm = eK from CollarDiffeo.ext fun _ => rfl]
  calc _ = Class.vcomp (Class.ofDiffeo eL) (Class.vcomp (Class.vcomp x (Class.vcomp
        (Class.vcomp (Class.ofDiffeo eK.symm) (Class.ofDiffeo eK)) (Class.vcomp l (Class.vcomp
          (Class.vcomp (Class.ofDiffeo eK.symm) (Class.ofDiffeo eK)) (classTimeReverse x)))))
        (Class.ofDiffeo eL.symm)) := by simp only [Class.vcomp_assoc]
    _ = _ := by
      rw [Class.vcomp_ofDiffeo_symm', Class.id_vcomp, Class.id_vcomp, h, Class.id_vcomp,
        Class.vcomp_ofDiffeo_symm]

/-- A commutation with isomorphisms persists under transport along isomorphisms. -/
private theorem conj_commute {rU : CollarDiffeo U U} {rT : CollarDiffeo T T}
    (h : Class.vcomp x (Class.ofDiffeo rT) = Class.vcomp (Class.ofDiffeo rU) x) :
    Class.vcomp (Class.vcomp (Class.ofDiffeo eL) (Class.vcomp x (Class.ofDiffeo eK.symm)))
        (Class.ofDiffeo (eK.trans (rT.trans eK.symm))) =
      Class.vcomp (Class.ofDiffeo (eL.trans (rU.trans eL.symm)))
        (Class.vcomp (Class.ofDiffeo eL) (Class.vcomp x (Class.ofDiffeo eK.symm))) := by
  simp only [← Class.vcomp_ofDiffeo, Class.vcomp_assoc]
  rw [← Class.vcomp_assoc (Class.ofDiffeo eK.symm) (Class.ofDiffeo eK),
    Class.vcomp_ofDiffeo_symm', Class.id_vcomp,
    ← Class.vcomp_assoc (Class.ofDiffeo eL.symm) (Class.ofDiffeo eL),
    Class.vcomp_ofDiffeo_symm', Class.id_vcomp, ← Class.vcomp_assoc x, h, Class.vcomp_assoc]

end Conjugated

variable {I : BuildInput} {ι : I.mul.carrier → ℂ}

/-- A longitude of a component is that of its handle. -/
theorem componentLongitude_eq {g i : ℕ} (hi : i < g) :
    componentLongitude (I := I) ι g i =
      componentHandle I g ⟨i, hi⟩ '' handleLongitude I.mul ι :=
  iSup_pos hi

/-- Every longitude carries a Dehn twist. -/
theorem exists_isDehnTwist_componentLongitude
    (hW : IsStandardPants (I.mul : BordismB (circle.sum circle) circle) ι) {g i : ℕ}
    (hi : i < g) :
    ∃ n : CollarDiffeo (dataBordism I (closedComponentSentence g))
        (dataBordism I (closedComponentSentence g)),
      IsDehnTwist (dataBordism I (closedComponentSentence g)).orientation ∅
        (componentLongitude (I := I) ι g i) (QuotientGroup.mk (toMember n)) := by
  obtain ⟨e, he, hs, ho, hint, hm⟩ := exists_annulus_handleLongitude hW
  obtain ⟨s, hse, hso⟩ := exists_pieceTwist he hs ho hint
  obtain ⟨r, hr, hro⟩ := exists_extends_componentHandle s g ⟨i, hi⟩
  refine ⟨r, ?_⟩
  rw [componentLongitude_eq hi, ← hm]
  exact isDehnTwist_of_pieceTwist (isInteriorPiece_componentHandle g _)
    (preservesAt_componentHandle g _) he hs ho hint hse hso hr hro

variable (hI : I.IsCircleInput)
  (hW : IsStandardPants (I.mul : BordismB (circle.sum circle) circle) ι)
include hI hW

/-- **The handle inserted between `p` and `q` handles.**  It is the value of a paragraph, it
cancels against its reverse over a twist about the new meridian, its belt is the new longitude,
and, if a handle follows, it carries a twist about the longitude of that handle to one. -/
theorem exists_handleInsert (p q g : ℕ) (hg : p + q = g) :
    ∃ h : Class (dataBordism I (closedComponentSentence g))
        (dataBordism I (closedComponentSentence (g + 1))),
      IsParagraphValue (BordismBicat 1) (fun _ => I.data.obj) (dataHom I.data) (dataHom₂ I.data)
        (closedComponentSentence g) (closedComponentSentence (g + 1)) h ∧
      (∃ a : CollarDiffeo (dataBordism I (closedComponentSentence (g + 1)))
          (dataBordism I (closedComponentSentence (g + 1))),
        IsDehnTwist (dataBordism I (closedComponentSentence (g + 1))).orientation ∅
          (componentMeridian (I := I) (collarWidth / 2) (g + 1) p)
          (QuotientGroup.mk (toMember a)) ∧
        Class.vcomp (Class.vcomp h (Class.ofDiffeo a)) (classTimeReverse h) = Class.id _) ∧
      (∀ W, toClass (Hom.mk W) = h → ∃ c, Handle.HasBelt W c ∧
        IsotopicWithCompactSupport c
          (surfaceEquiv (dataBordism I (closedComponentSentence (g + 1))) ''
            componentLongitude (I := I) ι (g + 1) p)) ∧
      (0 < q → ∃ o b,
        IsDehnTwist (dataBordism I (closedComponentSentence (g + 1))).orientation ∅
          (componentLongitude (I := I) ι (g + 1) (p + 1)) (QuotientGroup.mk (toMember o)) ∧
        IsDehnTwist (dataBordism I (closedComponentSentence g)).orientation ∅
          (componentLongitude (I := I) ι g p) (QuotientGroup.mk (toMember b)) ∧
        Class.vcomp h (Class.ofDiffeo o) = Class.vcomp (Class.ofDiffeo b) h) := by
  obtain ⟨eM, heM, heMp, heMj⟩ := exists_isRealised_handleSeam (I := I) (t := dataHom₂ I.data)
    p q (g + 1) (by omega)
  obtain ⟨eL, heL, heLj⟩ := exists_isRealised_circleSeam (I := I) (t := dataHom₂ I.data)
    p q g hg
  let S := dataBordism I (beforeSeam p)
  let X := dataBordism I (afterJoin q)
  let E : Class (glue (glue S (cylinder circle)) X) (glue (glue S (handleBordism I)) X) :=
    Class.hglue (Class.hglue (Class.id S) (classTimeReverse I.epsilon)) (Class.id X)
  let h : Class (dataBordism I (closedComponentSentence g))
      (dataBordism I (closedComponentSentence (g + 1))) :=
    Class.vcomp (Class.ofDiffeo eL) (Class.vcomp E (Class.ofDiffeo eM.symm))
  have hgen : IsParagraphValue (BordismBicat 1) (fun _ => I.data.obj) (dataHom I.data)
      (dataHom₂ I.data) (.id A) handleSentence I.data.epsilonDagger :=
    IsParagraphValue.gen RibbonGen₂.epsilonDagger
  refine ⟨h, heL.1.comp (((hgen.whiskerLeft (beforeSeam p)).whiskerRight (afterJoin q)).comp
    heM.2), ?_, fun W hWh => ?_, fun hq => ?_⟩
  · obtain ⟨a, b, hae, hb, hbt⟩ := exists_isDehnTwist_legTwist hI (by omega) heMp
    refine ⟨b, hbt, ?_⟩
    have hEa : Class.vcomp (Class.vcomp h (Class.ofDiffeo a)) (classTimeReverse h) =
        Class.id _ := by
      let l : Class (handleBordism I) (handleBordism I) := legCell I.data I.data.twist.hom (𝟙 _)
      let R : Class (glue (glue S (handleBordism I)) X) (glue (glue S (cylinder circle)) X) :=
        Class.hglue (Class.hglue (Class.id S) I.epsilon) (Class.id X)
      have hrE : classTimeReverse E = R :=
        (classTimeReverse_hglue _ _).trans (congrArg₂ Class.hglue
          ((classTimeReverse_hglue _ _).trans (congrArg₂ Class.hglue (classTimeReverse_id S)
            (classTimeReverse_classTimeReverse _)))
          (classTimeReverse_id X))
      have hc : Class.vcomp (classTimeReverse I.epsilon) (Class.vcomp l I.epsilon) =
          Class.id (cylinder circle) := hI.epsilonDagger_legTwist_epsilon
      have hER : Class.vcomp E (Class.vcomp
          (Class.hglue (Class.hglue (Class.id S) l) (Class.id X)) R) = Class.id _ :=
        hglue_hglue_cancel hc
      exact (congrArg (fun z => Class.vcomp (Class.vcomp h z) (classTimeReverse h)) hae).trans
        (conj_cancel eL eM (hrE ▸ hER))
    rcases hb with rfl | rfl
    exacts [hEa, sandwich_symm_eq_id hEa]
  · refine ⟨_, hasBelt_epsilonDagger hI hW S X eL eM.symm hWh, ?_⟩
    refine (congrArg (fun s => IsotopicWithCompactSupport (surfaceEquiv _ '' s) _) ?_).mpr
      (IsotopicWithCompactSupport.refl _)
    rw [componentLongitude_eq (by omega : p < g + 1)]
    refine (image_image _ _ _).trans ((image_image _ _ _).trans (image_congr fun w _ => ?_))
    exact (congrArg eM.symm (heMp w)).symm.trans (eM.symm_apply_apply _)
  · obtain ⟨e, he, hs, ho, hint, hm⟩ := exists_annulus_handleLongitude hW
    obtain ⟨s, hse, hso⟩ := exists_pieceTwist he hs ho hint
    obtain ⟨r, hr, hro⟩ := exists_extends_firstHandle (I := I) s hq
    obtain ⟨hM, hMo⟩ := glueDiffeo_refl_extends_right (S := handleBordism I)
      (glue S (handleBordism I)) hr hro
    obtain ⟨hL, hLo⟩ := glueDiffeo_refl_extends_right (S := handleBordism I)
      (glue S (cylinder circle)) hr hro
    obtain ⟨ho', hoo⟩ := extends_conj eM (j := componentHandle I (g + 1) ⟨p + 1, by omega⟩)
      (heMj ⟨0, hq⟩) hM hMo
    obtain ⟨hb', hbo⟩ := extends_conj eL (j := componentHandle I g ⟨p, by omega⟩)
      (heLj ⟨0, hq⟩) hL hLo
    have hcomm : Class.vcomp E
          (Class.ofDiffeo (glueDiffeo (CollarDiffeo.refl (glue S (handleBordism I))) r)) =
          Class.vcomp
            (Class.ofDiffeo (glueDiffeo (CollarDiffeo.refl (glue S (cylinder circle))) r)) E :=
        hglue_vcomp_ofDiffeo _ r
    refine ⟨_, _, ?_, ?_, conj_commute eL eM hcomm⟩
    · rw [componentLongitude_eq (by omega : p + 1 < g + 1), ← hm]
      exact isDehnTwist_of_pieceTwist (isInteriorPiece_componentHandle _ _)
        (preservesAt_componentHandle _ _) he hs ho hint hse hso ho' hoo
    · rw [componentLongitude_eq (by omega : p < g), ← hm]
      exact isDehnTwist_of_pieceTwist (isInteriorPiece_componentHandle _ _)
        (preservesAt_componentHandle _ _) he hs ho hint hse hso hb' hbo

variable (hA : I.data.IsAnomalyFree)

/-- **The twist about a longitude is realised**, given on the component with one more handle a
join along the curve `V i` between the handles `i` and `i + 1`: a paragraph value which absorbs a
realised twist about the curve and whose belt it is. -/
theorem hasRealisedTwist_componentLongitude_of_join {g i : ℕ} (hi : i < g)
    {V : ℕ → Set (dataBordism I (closedComponentSentence (g + 1))).carrier}
    (hV : IsHandleCurves (g + 1) (componentMeridian (I := I) (collarWidth / 2) (g + 1))
      (componentLongitude (I := I) ι (g + 1)) V)
    (hjoin : ∃ (fK : BinarySentence RibbonGen₁.{0} .unit .unit)
      (k : Class (dataBordism I fK) (dataBordism I (closedComponentSentence (g + 1))))
      (v : CollarDiffeo (dataBordism I (closedComponentSentence (g + 1)))
        (dataBordism I (closedComponentSentence (g + 1)))),
      IsParagraphValue (BordismBicat 1) (fun _ => I.data.obj) (dataHom I.data) (dataHom₂ I.data)
        fK (closedComponentSentence (g + 1)) k ∧
      IsRealised (fun _ => I.data.obj) (dataHom I.data) (dataHom₂ I.data)
        (closedComponentSentence (g + 1)) (closedComponentSentence (g + 1)) v ∧
      IsDehnTwist (dataBordism I (closedComponentSentence (g + 1))).orientation ∅ (V i)
        (QuotientGroup.mk (toMember v)) ∧
      Class.vcomp k (Class.ofDiffeo v) = k ∧
      ∀ W, toClass (Hom.mk W) = k → ∃ c, Handle.HasBelt W c ∧ IsotopicWithCompactSupport c
        (surfaceEquiv (dataBordism I (closedComponentSentence (g + 1))) '' V i)) :
    HasRealisedTwist (modelOfData.{1, 1, 1, 0} I.data hA) g
      (componentLongitude (I := I) ι g i) := by
  obtain ⟨fK, k, v, hk, hvr, hv, hB, hkb⟩ := hjoin
  obtain ⟨h, hh, ⟨a, ha, hE⟩, hhb, hL⟩ := exists_handleInsert hI hW i (g - i) g (by omega)
  obtain ⟨h', hh', ⟨a', ha', hE'⟩, hhb', -⟩ :=
    exists_handleInsert hI hW (i + 1) (g - (i + 1)) g (by omega)
  obtain ⟨o, b, ho, hb, hL⟩ := hL (by omega)
  obtain ⟨n, hn⟩ := exists_isDehnTwist_componentLongitude hW (by omega : i < g + 1)
  have hnat : ∀ {h : Class (dataBordism I (closedComponentSentence g))
      (dataBordism I (closedComponentSentence (g + 1)))}
      {B : Set (dataBordism I (closedComponentSentence (g + 1))).carrier},
      (∀ W, toClass (Hom.mk W) = h → ∃ c, Handle.HasBelt W c ∧ IsotopicWithCompactSupport c
        (surfaceEquiv (dataBordism I (closedComponentSentence (g + 1))) '' B)) →
      ∀ p : CollarDiffeo (dataBordism I (closedComponentSentence (g + 1)))
          (dataBordism I (closedComponentSentence (g + 1))),
        IsotopicWithCompactSupport (p '' B) (V i) →
          ∃ q, Class.vcomp h (Class.ofDiffeo p) = Class.vcomp (Class.ofDiffeo q) k := by
    intro h B hhb p hp
    obtain ⟨x, rfl⟩ := toClass_surjective h
    obtain ⟨W, rfl⟩ := Hom.exists_rep x
    obtain ⟨y, rfl⟩ := toClass_surjective k
    obtain ⟨W', rfl⟩ := Hom.exists_rep y
    obtain ⟨c, hc, hci⟩ := hhb W rfl
    obtain ⟨c', hc', hci'⟩ := hkb W' rfl
    exact exists_vcomp_ofDiffeo_eq_of_hasBelt hc hc' hci hci' p hp
  have hS := isOfType_closedComponentValue hI (g + 1)
  exact ⟨b, hb, isRealised_of_handlePair hS hV (by omega)
    (fun hc => isParagraphValue_classTimeReverse hI hc) hh hh' hk ha hn hv hvr ha' ho
    (hnat hhb) (hnat hhb') hE hE' hB hL⟩

end BordismPresentation.Generation
