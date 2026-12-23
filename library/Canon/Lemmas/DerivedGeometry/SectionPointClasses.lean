import Canon.Lemmas.DerivedGeometry.SectionPointValues
import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.ModuleUnit.FibreTransformations

/-!
# The values of maps of sections of modules

Maps to the modules over one algebra are equivalent when they are so in the family of all modules.
A map of coCartesian sections of the family of modules over a family of algebras is invertible at a
vertex exactly when its value there is coCartesian.

## Main definitions and results

* `DerivedGeometry.areNaturallyEquivalent_of_moduleCategoryIncl`: maps to one fibre.
* `DerivedGeometry.sectionPointClass`: the value at a vertex, on homotopy categories.
* `DerivedGeometry.isIso_sectionPointClass_map_iff`: invertible values.
-/

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace InfinityCat

variable {X S D : SSet.{u}} {p : X ⟶ S}

/-- An edge of a fibre is invertible exactly when it is coCartesian. -/
theorem isIso_homMk_iff_isCoCartesianEdge [Quasicategory S] [InnerFibration p] {s : S _⦋0⦌}
    (i : (fibre p s : SSet.{u}) ≅ D) [Quasicategory D] {x y : D _⦋0⦌} (e : Edge x y) :
    IsIso (HomotopyCategory.homMk e.toTruncated) ↔
      IsCoCartesianEdge p ((fibre p s).ι.app _ (i.inv.app _ e.edge)) := by
  refine (isInvertibleEdge_iff_isIso_class e).symm.trans ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨I⟩ := h.nonempty_invStruct
    exact isCoCartesianEdge_of_isInvertibleEdge inferInstance
      ((e.map i.inv).map (fibre p s).ι) ⟨((I.map i.inv).map (fibre p s).ι).ofEq rfl⟩
  · obtain ⟨I⟩ := IsCoCartesianEdge.invStruct_fibre (e.map i.inv) h
    let J := I.map i.hom
    exact isInvertibleEdge_of_edge_eq (f := (e.map i.inv).map i.hom)
      (ConcreteCategory.congr_hom (NatTrans.congr_app i.inv_hom_id (op ⦋1⦌)) e.edge)
        ⟨J.inv, J.inv, ⟨J.homInvId⟩, ⟨J.invHomId⟩⟩

end InfinityCat

namespace DerivedGeometry

open MarkedPair

variable {k : Type u} [CommRing k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- Maps to the modules over an algebra that are equivalent in the family are equivalent. -/
theorem areNaturallyEquivalent_of_moduleCategoryIncl {A : SSet.{u + 1}}
    {F G : A ⟶ (moduleCategory R : SSet.{u + 1})}
    (h : AreNaturallyEquivalentOver (moduleFamilyProj k) (F ≫ moduleCategoryIncl R)
      (G ≫ moduleCategoryIncl R)) : AreNaturallyEquivalent F G := by
  have := h.innerFibration
  have := quasicategory_moduleCategory R
  obtain ⟨H, h₀, h₁, hq, hH⟩ := h.exists_invertibleTransformation
  have e (F : A ⟶ (moduleCategory R : SSet.{u + 1})) :
      (F ≫ (modulePointIso R).inv) ≫ (fibre (moduleFamilyProj k) (modulePoint R)).ι =
        F ≫ moduleCategoryIncl R := by
    rw [Category.assoc, modulePointIso_inv_ι]
  obtain ⟨H', h₀', h₁', hH'⟩ := areNaturallyEquivalent_fibre (q := moduleFamilyProj k)
    (F := F ≫ (modulePointIso R).inv) (G := G ≫ (modulePointIso R).inv) H (h₀.trans (e F).symm)
    (h₁.trans (e G).symm) (by
      rw [hq, ← e F, Category.assoc, Category.assoc, fibre_ι_comp, SSet.comp_const, SSet.comp_const,
        SSet.comp_const]) hH
  refine ⟨H' ≫ (modulePointIso R).hom, ?_, ?_, hH'.image _⟩
  · rw [← Category.assoc, h₀', Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · rw [← Category.assoc, h₁', Category.assoc, Iso.inv_hom_id, Category.comp_id]

variable {K : SSet.{u + 1}} {a : K ⟶ DGAlgebra k}
  {g : K ⊗ NFin.{u + 1} ⟶ DGAlgebra k ⊗ NFin.{u + 1}} (hg : a ▷ NFin.{u + 1} = g) {y : K _⦋0⦌}
  (hy : a.app _ y = algebraVertex R)

/-- The value of sections at a vertex, on homotopy categories. -/
abbrev sectionPointClass :
    ((truncation 2).obj (sectionsAt (moduleFamilyProj k) g (NFin.pt.{u + 1} 1))).HomotopyCategory ⥤
      ((truncation 2).obj (moduleCategory R)).HomotopyCategory :=
  mapHomotopyCategory ((truncation 2).map (sectionPointValue hg hy))

theorem sectionPointValue_incl_eq_eval : sectionPointValue hg hy ≫ moduleCategoryIncl R =
    (sectionsAt (moduleFamilyProj k) g (NFin.pt.{u + 1} 1)).ι ≫
      coCartesianSectionsEval (moduleFamilyProj k) g y := by
  refine (sectionPointValue_incl hg hy).trans ?_
  rw [coCartesianSectionsEval, comp_lift_assoc, comp_const, Category.comp_id]
  refine (congrArg (_ ≫ ·) (MonoidalClosed.uncurry_natural_left _ _)).trans ?_
  rw [lift_whiskerLeft_assoc, Category.id_comp]

/-- **A map of sections is invertible at a vertex when its value is coCartesian.** -/
theorem isIso_sectionPointClass_map_iff [Algebra ℚ k]
    {F G : (sectionsAt (moduleFamilyProj k) g (NFin.pt.{u + 1} 1) : SSet.{u + 1}) _⦋0⦌}
    (e : Edge F G) :
    IsIso ((sectionPointClass hg hy).map (HomotopyCategory.homMk e.toTruncated)) ↔
      IsCoCartesianEdge (moduleFamilyProj k)
        ((coCartesianSectionsEval (moduleFamilyProj k) g y).app _ e.edge.1) := by
  have := (isCoCartesianFibration_moduleFamilyProj k).1
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have := quasicategory_moduleCategory R
  have h := (congrArg (sectionPointValue hg hy ≫ ·) (modulePointIso_inv_ι R)).trans
    (sectionPointValue_incl_eq_eval hg hy)
  have h' := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋1⦌)) e.edge
  refine Iff.trans ?_ (iff_of_eq (congrArg (IsCoCartesianEdge (moduleFamilyProj k)) h'))
  exact isIso_homMk_iff_isCoCartesianEdge (modulePointIso R) (e.map (sectionPointValue hg hy))

end DerivedGeometry
