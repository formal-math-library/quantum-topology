/-
The standard cell of a new component as a handle of index zero.
-/
import Canon.Lemmas.BordismPresentation.EmptyValues
import Canon.Lemmas.BordismPresentation.Generation.Handle.Standard.Patterns
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardPiece.Belts
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardPiece.Paragraphs

/-!
# The class of a new component

In the model of an input of the circle the class of the standard cell of a new component is a
birth, and that of the cell which removes a component is the reverse of one.

## Main results

* `BordismPresentation.StandardPiece.exists_birthHandle`: the birth.
* `BordismPresentation.StandardPiece.exists_deathHandle`: its reverse.
-/

open Set Function Topology BordismB BordismB.TwoBordism
open CategoryTheory Bicategory

noncomputable section

namespace BordismPresentation.StandardPiece

open Generation Surgery Model

variable {J : BuildInput}

/-- The handle of `ν` next to any closed surface. -/
theorem exists_zeroHandle_of_closed (hI : J.IsCircleInput)
    (C : BordismB (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1))
    {P : BordismB (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1)}
    (hP : P = glue J.unit (glue (BordismB.cylinder circle) (BordismB.reverse J.unit)))
    {y : Class C (glue P C)} {y' : Class (glue P C) C}
    (hy : HEq y (Class.vcomp (Class.ofDiffeo (leftUnitDiffeo C 1 one_pos).symm)
      (Class.vcomp (Class.hglue J.nu (Class.id C))
        (Class.ofDiffeo (glueDiffeo (glueDiffeo (CollarDiffeo.refl J.unit)
          (leftUnitDiffeo (BordismB.reverse J.unit) 1 one_pos).symm) (CollarDiffeo.refl C))))))
    (hy' : HEq y' (Class.vcomp (Class.ofDiffeo (glueDiffeo (glueDiffeo (CollarDiffeo.refl J.unit)
          (leftUnitDiffeo (BordismB.reverse J.unit) 1 one_pos).symm) (CollarDiffeo.refl C)).symm)
      (Class.vcomp (Class.hglue (classTimeReverse J.nu) (Class.id C))
        (Class.ofDiffeo (leftUnitDiffeo C 1 one_pos))))) :
    ∃ W : BordismB (toSurface C) (toSurface (glue P C)),
      toClass (Hom.mk W) = y ∧ toClass (Hom.reverse (Hom.mk W)) = y' ∧
        Handle.IsZeroHandle W := by
  subst hP
  obtain rfl := eq_of_heq hy
  obtain rfl := eq_of_heq hy'
  obtain ⟨z, hz⟩ := toClass_surjective (Class.vcomp
    (Class.ofDiffeo (leftUnitDiffeo C 1 one_pos).symm)
      (Class.vcomp (Class.hglue J.nu (Class.id C))
        (Class.ofDiffeo (glueDiffeo (glueDiffeo (CollarDiffeo.refl J.unit)
          (leftUnitDiffeo (BordismB.reverse J.unit) 1 one_pos).symm) (CollarDiffeo.refl C)))))
  obtain ⟨W, rfl⟩ := z.exists_rep
  refine ⟨W, hz, ?_, ?_⟩
  · refine (toClass_reverse _).trans ((congrArg classTimeReverse hz).trans
      ((classTimeReverse_between _ _ _).trans ?_))
    refine congrArg₂ Class.vcomp rfl (congrArg₂ Class.vcomp ?_ rfl)
    exact (classTimeReverse_hglue J.nu (Class.id C)).trans
      (congrArg (Class.hglue _) (classTimeReverse_id C))
  · exact isZeroHandle_of_hasCell
      (hz ▸ (((hasCell_nu hI).hglue_id_right C).vcomp_ofDiffeo _).ofDiffeo_vcomp _)

/-- **A new component.**  The class of the standard cell of a new component is a birth, and that
of the cell which removes it is the reverse of that birth. -/
theorem exists_birthHandle (hI : J.IsCircleInput) (hA : J.data.IsAnomalyFree) (hs : List ℕ) :
    ∃ x : standardSurface (builtModel hA) hs ⟶ standardSurface (builtModel hA) (0 :: hs),
      toClass x = (builtModel hA).paragraph (birthPara hs) ∧
      toClass (Hom.reverse x) = (builtModel hA).paragraph (deathPara hs) ∧ IsBirth x := by
  let C := value J.data (closedStandard.{0} hs)
  obtain ⟨hv, hv'⟩ := dataValue_birthPara J.data hs C rfl
  have hp := (isCylinderOf_leftUnitor C).symm
  have hq := (((isCylinderOf_leftUnitor J.data.counit).symm.whiskerLeft
    J.data.unit).whiskerRight C)
  obtain ⟨W, h1, h2, hW⟩ := exists_zeroHandle_of_closed hI
    (valueBordism (builtModel hA).obj (builtModel hA).hom (closedStandard hs))
    (P := valueBordism (builtModel hA).obj (builtModel hA).hom (closedComponentSentence 0))
    rfl (y := (builtModel hA).paragraph (birthPara hs))
    (y' := (builtModel hA).paragraph (deathPara hs))
    (hv.trans (heq_of_eq (congrArg₂ Class.vcomp hp (congrArg (Class.vcomp _) hq))))
    (hv'.trans (heq_of_eq (congrArg₂ Class.vcomp hq.inv_eq (congrArg (Class.vcomp _) hp.inv_eq))))
  exact ⟨Hom.mk W, h1, h2, W, rfl, hW⟩

/-- **A component removed.**  The class of the standard cell which removes the first component
is, reversed, a birth. -/
theorem exists_deathHandle (hI : J.IsCircleInput) (hA : J.data.IsAnomalyFree) (hs : List ℕ) :
    ∃ x : standardSurface (builtModel hA) (0 :: hs) ⟶ standardSurface (builtModel hA) hs,
      toClass x = (builtModel hA).paragraph (deathPara hs) ∧ IsBirth (Hom.reverse x) := by
  obtain ⟨x, -, hx, hb⟩ := exists_birthHandle hI hA hs
  exact ⟨Hom.reverse x, hx, by rwa [Hom.reverse_reverse]⟩

end BordismPresentation.StandardPiece
