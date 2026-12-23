/-
Left modules with at most one point of each colour as small families.
-/
import Canon.ChainFactorization.HigherCentre.EndomorphismObject
import Canon.Lemmas.HigherCat.DeltaPowerTruthValues
import Canon.Lemmas.InfinityCat.NerveFullSubcategory
import Canon.Lemmas.SSet.ConeSpaceInitial
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.PointedActions
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.RestrictSections

/-!
# Pointed objects of the operad of left modules as small families

The objects of the operad of left modules with at most one point of each colour, over which an
endomorphism object is final, are the nerve of the small families.  Final relative sections are
carried along such an isomorphism of domains.

## Main definitions

* `FieldTheoryResults.DefectTriple.pointedIsoSmall`.

## Main results

* `FieldTheoryResults.DefectTriple.exists_isHomTerminal_restrict`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- Restriction along an isomorphism of domains keeps final relative sections. -/
theorem exists_isHomTerminal_restrict {A W W' V S : SSet.{u}} {q : V ⟶ S} {v : W ⟶ S} {v' : W' ⟶ S}
    {P : (W ⟶ V) → Prop} {P' : (W' ⟶ V) → Prop} {m : A ⟶ W} {m' : A ⟶ W'} {B : A ⟶ V}
    (k : W' ≅ W) (hv : k.hom ≫ v = v') (hm : m' ≫ k.hom = m)
    (hP : ∀ g : W ⟶ V, g ≫ q = v → (P g ↔ P' (k.hom ≫ g)))
    (z : (relativeSections q v P m B : SSet.{u}) _⦋0⦌) (hz : IsHomTerminal _ z) :
    ∃ z' : (relativeSections q v' P' m' B : SSet.{u}) _⦋0⦌,
      (homVertexEquiv _ V).symm z'.1 = k.hom ≫ (homVertexEquiv _ V).symm z.1 ∧
        IsHomTerminal _ z' := by
  have hv' : k.inv ≫ v' = v := by rw [← hv, k.inv_hom_id_assoc]
  have hP' : ∀ g : W' ⟶ V, g ≫ q = v' → P' g → P (k.inv ≫ g) := fun g hg h =>
    (hP _ (by rw [Category.assoc, hg, hv'])).2 (by rwa [k.hom_inv_id_assoc])
  let φ : (relativeSections q v P m B : SSet.{u}) ⟶ (relativeSections q v' P' m' B : SSet.{u}) :=
    restrictSections k.hom hv (𝟙 A) (by rw [hm, Category.id_comp]) (Category.id_comp _)
      fun g hg => (hP g hg).1
  let ψ : (relativeSections q v' P' m' B : SSet.{u}) ⟶ (relativeSections q v P m B : SSet.{u}) :=
    restrictSections k.inv hv' (𝟙 A) (by rw [← hm, Category.assoc, k.hom_inv_id, Category.comp_id,
      Category.id_comp]) (Category.id_comp _) hP'
  have hφψ : φ ≫ ψ = 𝟙 _ := by
    rw [← cancel_mono (relativeSections q v P m B).ι]
    refine uncurry_injective ?_
    rw [Category.id_comp, uncurry_natural_left, MonoidalCategory.whiskerLeft_comp_assoc,
      whiskerLeft_restrictSections, whisker_exchange_assoc, whiskerLeft_restrictSections,
      ← comp_whiskerRight_assoc, k.inv_hom_id, id_whiskerRight, Category.id_comp]
  have hψφ : ψ ≫ φ = 𝟙 _ := by
    rw [← cancel_mono (relativeSections q v' P' m' B).ι]
    refine uncurry_injective ?_
    rw [Category.id_comp, uncurry_natural_left, MonoidalCategory.whiskerLeft_comp_assoc,
      whiskerLeft_restrictSections, whisker_exchange_assoc, whiskerLeft_restrictSections,
      ← comp_whiskerRight_assoc, k.hom_inv_id, id_whiskerRight, Category.id_comp]
  refine ⟨φ.app _ z, ?_, (isHomTerminal_iff_of_iso ⟨φ, ψ, hφψ, hψφ⟩ z).2 hz⟩
  exact (homVertexEquiv_symm_app_eq_lift_comp_uncurry (Subcomplex.ι _) (φ.app _ z)).trans
    ((lift_restrictSections _ _ _ _ _ _ z).trans (congrArg (k.hom ≫ ·)
      (homVertexEquiv_symm_app_eq_lift_comp_uncurry (Subcomplex.ι _) z).symm))

/-- The objects with at most one point of each colour, as small families. -/
def pointedToSmall : (pointedModules.{u} : SSet.{u}) ⟶ nerve SmallFamily.{u} :=
  toNerveFull isSmall (toNerveFull isSplit (pointedModules.ι ≫ moduleOperad.ι)
    fun x => (vertex_mem_fullSubcomplex_iff _).1 x.1.2)
    fun x => (vertex_mem_fullSubcomplex_iff _).1 x.2

/-- Small families as objects with at most one point of each colour. -/
def smallToPointed : nerve SmallFamily.{u} ⟶ (pointedModules.{u} : SSet.{u}) :=
  Subcomplex.lift (B := pointedModules.{u}) (Subcomplex.lift (B := moduleOperad.{u})
      (smallInclusion ≫ nerveMap splitInclusion)
      (range_le_fullSubcomplex _ fun x => (nerveEquiv x).obj.property))
    (range_le_fullSubcomplex _ fun x => (nerveEquiv x).property)

/-- The objects with at most one point of each colour are the small families. -/
def pointedIsoSmall : (pointedModules.{u} : SSet.{u}) ≅ nerve SmallFamily.{u} :=
  ⟨pointedToSmall, smallToPointed, rfl, rfl⟩

end FieldTheoryResults.DefectTriple

end
