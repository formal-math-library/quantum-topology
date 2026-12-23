/-
Left Kan extended members of families over finite pointed sets.
-/
import Canon.HomologyTheories.Proofs.Parametrised.Restriction
import Canon.Bridge.Proofs.InfinityCat.Rectification.SectionMap

/-!
# Maps extended by colimits from some vertices

A map over finite pointed sets is extended by colimits from the vertices with a property if it is
equivalent to a lift whose section has colimit cocones at all other vertices.  The notion does not
depend on the equivalence class, and a member of a family at a parameter is extended exactly when
the family has these colimit cocones at that parameter.

See more: Lurie, *Higher topos theory*, Definition 4.3.2.2.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.IsExtendedFrom`
* `FieldTheoryResults.DefectTriple.hasSectionColimit_iff_of_equivalent`
* `FieldTheoryResults.DefectTriple.hasSectionColimit_of_member`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.Rectification HomologyTheories
open FactorizationHomology.Bridge (HasSectionColimit)

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {X C V : SSet.{u}} {q : V ⟶ NFin.{u}} {π : X ⟶ NFin.{u}} {P : X _⦋0⦌ → Prop}

/-- The map `F` is *extended by colimits* from the vertices with the property `P`: a lift
equivalent to it has colimit cocones of sections at all the others. -/
def IsExtendedFrom (π : X ⟶ NFin.{u}) (P : X _⦋0⦌ → Prop) (q : V ⟶ NFin.{u}) (F : X ⟶ V) : Prop :=
  ∃ (b : X ⟶ elements q)
    (hb : (b ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) = π),
    AreNaturallyEquivalentOver q (b ≫ elementsToTotal q) F ∧
      ∀ x, ¬ P x → HasSectionColimit P b hb x

/-- Lifts with equivalent maps into the total space have the same colimit cocones of sections. -/
theorem hasSectionColimit_iff_of_equivalent (hq : InfinityCat.IsSymmetricMonoidal q)
    {b b' : X ⟶ elements q}
    (hb : (b ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) = π)
    (hb' : (b' ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) = π)
    (h : AreNaturallyEquivalentOver q (b ≫ elementsToTotal q) (b' ≫ elementsToTotal q))
    (x : X _⦋0⦌) : HasSectionColimit P b hb x ↔ HasSectionColimit P b' hb' x := by
  have hc := hq.isCoCartesianFibration
  have hG : ∀ i, Quasicategory ((straighten q).obj i) := fun _ ↦ quasicategory_straightenObj hc _
  have := quasicategory_relativeNerve_finPtd (straighten q) hG
  have := quasicategory_elements (I := FinPtd.{u}) hc
  have : InnerFibration (show V ⟶ nerve FinPtd.{u} from q) := hc.1
  have : Quasicategory V := quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{u} from q)
  have := innerFibration_of_quasicategory_nerve (relativeNerveBase (straighten q))
  refine isColimitCylinder_sliceCocone_iff_of_areNaturallyEquivalentOver hG hb hb' ?_ x (𝟙 _)
  refine AreNaturallyEquivalentOver.postcomp_of_quasicategory (elementsToRelativeNerve q) ?_
    (h.of_comp_rlp (rlp_elementsToTotal (I := FinPtd.{u}) hc))
  exact (elementsToRelativeNerve_base (I := FinPtd.{u}) (p := q)).trans
    (elementsToTotal_comp (I := FinPtd.{u})).symm

/-- A family whose member at a parameter is extended by colimits has colimit cocones of sections
at that parameter. -/
theorem hasSectionColimit_of_member (hq : InfinityCat.IsSymmetricMonoidal q) {b : X ⊗ C ⟶ elements q}
    (hb : (b ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) = fst X C ≫ π)
    {G : X ⊗ C ⟶ V} (hG : AreNaturallyEquivalentOver q (b ≫ elementsToTotal q) G) (c : C _⦋0⦌)
    (hext : IsExtendedFrom π P q (atVertex c ≫ G)) {x : X _⦋0⦌} (hx : ¬ P x) :
    HasSectionColimit (prodVertices P C) b hb ((x, c) : (X ⊗ C) _⦋0⦌) := by
  obtain ⟨a, ha, haG, hcol⟩ := hext
  have : InnerFibration (show V ⟶ nerve FinPtd.{u} from q) := hq.isCoCartesianFibration.1
  have : Quasicategory V := quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{u} from q)
  have hbc : ((atVertex c ≫ b) ≫ elementsToRelativeNerve q) ≫
      relativeNerveBase (straighten q) = π := by
    refine Eq.trans ?_ (atVertex_fst_comp c)
    exact (congrArg (· ≫ _) (Category.assoc _ _ _)).trans
      ((Category.assoc _ _ _).trans (congrArg (atVertex c ≫ ·) hb))
  have e : AreNaturallyEquivalentOver q ((atVertex c ≫ b) ≫ elementsToTotal q)
      (a ≫ elementsToTotal q) := by
    rw [Category.assoc]
    exact (hG.precomp_of_quasicategory (atVertex c)).trans_of_nerve haG.symm_of_nerve
  have h := (hasSectionColimit_iff_of_equivalent hq hbc ha e x).2 (hcol x hx)
  have h' := (@hasSectionColimit_atVertex_iff _ _ _ _ _ _ hq b hb c hbc x).1 h
  exact (congrArg (HasSectionColimit (prodVertices P C) b hb)
    (Prod.ext rfl ((congrArg (C.map · c) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))).trans
      (C.map_id_apply _ c)) : (atVertex c).app _ x = ((x, c) : (X ⊗ C) _⦋0⦌))).mp h'

end FieldTheoryResults.DefectTriple
