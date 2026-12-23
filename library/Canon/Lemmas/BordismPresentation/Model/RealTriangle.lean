/-
The two sides of the triangle equation keep real points.
-/
import Canon.Bordism.BordismBicat
import Canon.Lemmas.BordismPresentation.Model.RealFixed

/-!
# The two sides of the triangle equation

For a multiplication and a unit with real points, an associator and unitors which keep the real
points make the two sides of the triangle equation keep them.  So the triangle equation holds
when only one class keeps the real points of the common target.

## Main results

* `triangleLaw_of_keeps`: the triangle equation.
-/

open CategoryTheory Bicategory
open BordismB BordismB.TwoBordism Oriented Oriented.CobBicat
open scoped CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.Model

variable {n : ℕ} {A : CobBicat n} {RA : Set A.as.carrier} {μ : A.sum A ⟶ A}
  {u : emptyObj n ⟶ A} {Rm : Set (BordismB.carrier μ)} {Ru : Set (BordismB.carrier u)}

/-- The associativity diffeomorphism carries real points to real points. -/
theorem sumAssoc_mem {X Y Z : CobBicat n} (RX : Set X.as.carrier) (RY : Set Y.as.carrier)
    (RZ : Set Z.as.carrier) (x : ((X.sum Y).sum Z).as.carrier) :
    (Tight.sumAssoc X Y Z).1 x ∈ endSum RX (endSum RY RZ) ↔ x ∈ endSum (endSum RX RY) RZ := by
  rcases x with (x | x) | x <;> rfl

/-- Removing an empty summand on the right carries real points to real points. -/
theorem sumEmpty_mem {X : CobBicat n} (RX : Set X.as.carrier)
    (x : (X.sum (emptyObj n)).as.carrier) :
    (Tight.sumEmpty X).1 x ∈ RX ↔ x ∈ endSum RX (∅ : Set (emptyObj n).as.carrier) := by
  rcases x with x | x
  · rfl
  · exact isEmptyElim x

/-- Removing an empty summand on the left carries real points to real points. -/
theorem emptySum_mem {X : CobBicat n} (RX : Set X.as.carrier)
    (x : ((emptyObj n).sum X).as.carrier) :
    (Tight.emptySum X).1 x ∈ RX ↔ x ∈ endSum (∅ : Set (emptyObj n).as.carrier) RX := by
  rcases x with x | x
  · exact isEmptyElim x
  · rfl

/-- The naturality square of the associativity equivalence at the unit keeps the real points. -/
theorem keeps_assocNat_unit (hu : IsRealSet (∅ : Set (emptyObj n).as.carrier) RA u Ru) :
    Keeps (glueSet (sumSet (sumSet (segmentSet RA) Ru) (segmentSet RA))
        (companionSet (Tight.sumAssoc A A A) (endSum (endSum RA RA) RA)))
      (glueSet (companionSet (Tight.sumAssoc A (emptyObj n) A) (endSum (endSum RA ∅) RA))
        (sumSet (segmentSet RA) (sumSet Ru (segmentSet RA))))
      ((BordismBicat n).monoidal.assocNat (𝟙 A) u (𝟙 A)).hom := by
  have hid : IsRealSet RA RA (BordismB.cylinder A.as) (segmentSet RA) := isRealSet_segmentSet RA
  change Keeps _ _ (squareCell (φ := Tight.sumAssoc A (emptyObj n) A)
    (ψ := Tight.sumAssoc A A A) (f := homSum (homSum (𝟙 A) u) (𝟙 A))
    (g := homSum (𝟙 A) (homSum u (𝟙 A))) (sumAssocBordism (𝟙 A) u (𝟙 A))
    (isOver_sumAssocBordism (𝟙 A) u (𝟙 A))).hom
  exact keeps_squareCell (φ := Tight.sumAssoc A (emptyObj n) A) (ψ := Tight.sumAssoc A A A)
    (f := homSum (homSum (𝟙 A) u) (𝟙 A)) (g := homSum (𝟙 A) (homSum u (𝟙 A)))
    (sumAssocBordism (𝟙 A) u (𝟙 A)) (isOver_sumAssocBordism (𝟙 A) u (𝟙 A))
    (sumAssoc_mem RA ∅ RA) (sumAssoc_mem RA RA RA) ((hid.sum hu).sum hid) (hid.sum (hu.sum hid))
    fun x => by rcases x with (x | x) | x <;> rfl

/-- The middle 2-unitor keeps the real points. -/
theorem keeps_middleApp (RA : Set A.as.carrier) :
    Keeps (glueSet (companionSet (Tight.sumAssoc A (emptyObj n) A)
        (endSum (endSum RA ∅) RA))
        (sumSet (segmentSet RA) (companionSet (Tight.emptySum A) (endSum ∅ RA))))
      (sumSet (companionSet (Tight.sumEmpty A) (endSum RA ∅)) (segmentSet RA))
      ((BordismBicat n).monoidal.twoUnitors.middleApp A A).hom :=
  have hid : IsRealSet RA RA (BordismB.cylinder A.as) (segmentSet RA) := isRealSet_segmentSet RA
  have hL := isRealSet_companion (Tight.emptySum A) (emptySum_mem RA)
  have ha' := isRealSet_companion (Tight.sumAssoc A (emptyObj n) A) (sumAssoc_mem RA ∅ RA)
  keeps_compareMarks (RX := endSum (endSum RA ∅) RA)
    (markComp (Iso.refl (companion (Tight.sumAssoc A (emptyObj n) A)))
      (markSum (markId A) (Iso.refl (companion (Tight.emptySum A)))))
    (markSum (Iso.refl (companion (Tight.sumEmpty A))) (markId A))
    ((monoidalCompanions n).middle_triangle_app A A)
    (keeps_markComp _ _ (sumAssoc_mem RA ∅ RA) (fun x => by
        rcases x with x | x | x
        · rfl
        · exact isEmptyElim x
        · rfl) ha' (hid.sum hL) (keeps_id _)
      (keeps_markSum (markId A) (Iso.refl _) (keeps_id _) (keeps_id _)))
    (keeps_markSum (Iso.refl _) (markId A) (keeps_id _) (keeps_id _))

/-- **The triangle equation from real points.** If the multiplication `μ` and the unit `u` have
real points over those of `A`, the associator and the unitors keep them and only one class keeps
the real points of `(r_A ⊗ 1) ≫ μ`, the triangle equation holds. -/
theorem triangleLaw_of_keeps (hμ : IsRealSet (endSum RA RA) RA μ Rm)
    (hu : IsRealSet (∅ : Set (emptyObj n).as.carrier) RA u Ru)
    (α : homSum μ (𝟙 A) ≫ μ ≅ companion (Tight.sumAssoc A A A) ≫ homSum (𝟙 A) μ ≫ μ)
    (l : homSum u (𝟙 A) ≫ μ ≅ companion (Tight.emptySum A))
    (r : homSum (𝟙 A) u ≫ μ ≅ companion (Tight.sumEmpty A))
    (hα : Keeps (glueSet (sumSet Rm (segmentSet RA)) Rm)
      (glueSet (companionSet (Tight.sumAssoc A A A) (endSum (endSum RA RA) RA))
        (glueSet (sumSet (segmentSet RA) Rm) Rm)) α.hom)
    (hl : Keeps (glueSet (sumSet Ru (segmentSet RA)) Rm)
      (companionSet (Tight.emptySum A) (endSum ∅ RA)) l.hom)
    (hr : Keeps (glueSet (sumSet (segmentSet RA) Ru) Rm)
      (companionSet (Tight.sumEmpty A) (endSum RA ∅)) r.hom)
    (huniq : ∀ (S : (A.sum (emptyObj n)).sum A ⟶ A) (RS : Set (BordismB.carrier S))
      (a b : S ⟶ homSum (companion (Tight.sumEmpty A)) (𝟙 A) ≫ μ),
      Keeps RS (glueSet (sumSet (companionSet (Tight.sumEmpty A) (endSum RA ∅)) (segmentSet RA)) Rm)
          a →
        Keeps RS (glueSet (sumSet (companionSet (Tight.sumEmpty A) (endSum RA ∅)) (segmentSet RA))
          Rm) b → a = b) :
    Pseudomonoid.TriangleLaw (BordismBicat n).monoidal.twoUnitors μ u α l r := by
  unfold Pseudomonoid.TriangleLaw
  simp only [bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.symm_hom]
  have hid : IsRealSet RA RA (BordismB.cylinder A.as) (segmentSet RA) := isRealSet_segmentSet RA
  have hU : IsRealSet (endSum (endSum RA ∅) RA) (endSum (endSum RA RA) RA)
      (homSum (homSum (𝟙 A) u) (𝟙 A))
      (sumSet (sumSet (segmentSet RA) Ru) (segmentSet RA)) := (hid.sum hu).sum hid
  have hV : IsRealSet (endSum RA (endSum ∅ RA)) (endSum RA (endSum RA RA))
      (homSum (𝟙 A) (homSum u (𝟙 A)))
      (sumSet (segmentSet RA) (sumSet Ru (segmentSet RA))) := hid.sum (hu.sum hid)
  have hM : IsRealSet (endSum RA (endSum RA RA)) (endSum RA RA) (homSum (𝟙 A) μ)
      (sumSet (segmentSet RA) Rm) := hid.sum hμ
  have hM' : IsRealSet (endSum (endSum RA RA) RA) (endSum RA RA) (homSum μ (𝟙 A))
      (sumSet Rm (segmentSet RA)) := hμ.sum hid
  have ha := isRealSet_companion (Tight.sumAssoc A A A) (sumAssoc_mem RA RA RA)
  have ha' := isRealSet_companion (Tight.sumAssoc A (emptyObj n) A) (sumAssoc_mem RA ∅ RA)
  have hL := isRealSet_companion (Tight.emptySum A) (emptySum_mem RA)
  have hR := isRealSet_companion (Tight.sumEmpty A) (sumEmpty_mem RA)
  have hY := hM.glue hμ
  refine huniq _ (glueSet (sumSet (sumSet (segmentSet RA) Ru) (segmentSet RA))
    (glueSet (sumSet Rm (segmentSet RA)) Rm)) _ _ ?_ ?_
  · refine keeps_comp (keeps_whiskerLeft hU (hM'.glue hμ) (ha.glue hY) hα) ?_
    refine keeps_comp (keeps_comp (keeps_whiskerRight hU hU (ha.glue hY) (keeps_id _))
      (keeps_inv _ (keeps_associator hU ha hY))) ?_
    refine keeps_comp (keeps_whiskerRight (hU.glue ha) (ha'.glue hV) hY (keeps_assocNat_unit hu)) ?_
    refine keeps_comp (keeps_comp (keeps_associator ha' hV hY) (keeps_whiskerLeft ha'
      (hV.glue hY) ((hV.glue hM).glue hμ) (keeps_comp (keeps_whiskerRight hV hV hY (keeps_id _))
        (keeps_inv _ (keeps_associator hV hM hμ))))) ?_
    refine keeps_comp (keeps_whiskerLeft ha' ((hV.glue hM).glue hμ) ((hid.sum hL).glue hμ)
      (keeps_whiskerRight (hV.glue hM) (hid.sum hL) hμ (keeps_comp ?_ ((keeps_id _).sum hl)))) ?_
    · exact Eq.mpr (congrArg (fun t => Keeps _ _ (Iso.inv t))
        (tensorCompLeft_eq A (homSum u (𝟙 A)) μ))
        (keeps_compLeftDiffeo (RW := RA) (hu.sum hid) hμ)
    refine keeps_comp (keeps_comp (keeps_whiskerRight ha' ha' ((hid.sum hL).glue hμ) (keeps_id _))
      (keeps_inv _ (keeps_associator ha' (hid.sum hL) hμ))) ?_
    exact keeps_whiskerRight (ha'.glue (hid.sum hL)) (hR.sum hid) hμ (keeps_middleApp RA)
  · refine keeps_comp (keeps_id _) ?_
    refine keeps_comp (keeps_comp (keeps_whiskerRight hU hU (hM'.glue hμ) (keeps_id _))
      (keeps_inv _ (keeps_associator hU hM' hμ))) ?_
    refine keeps_whiskerRight (hU.glue hM') (hR.sum hid) hμ
      (keeps_comp ?_ (hr.sum (keeps_id _)))
    exact Eq.mpr (congrArg (fun t => Keeps _ _ (Iso.inv t))
      (tensorCompRight_eq (homSum (𝟙 A) u) μ A))
      (keeps_compRightDiffeo (RW := RA) (hid.sum hu) hμ)

end BordismPresentation.Model
