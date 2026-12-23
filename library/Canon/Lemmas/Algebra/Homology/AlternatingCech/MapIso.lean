import Canon.Lemmas.Algebra.Homology.AlternatingCech.Basic
import Mathlib.Algebra.Homology.Additive
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Finite

/-!
# The alternating Čech complex commutes with additive functors

An additive functor preserving finite products, such as tensoring with a fixed module, commutes
with total complexes of systems, naturally in the system.

## Main results

* `CategoryTheory.AlternatingCech.mapTotalIso`: the natural isomorphism.
-/

universe w v v' u u'

open CategoryTheory Limits

noncomputable section

namespace CategoryTheory.AlternatingCech

variable {ι : Type w} [LinearOrder ι] {A : Type u} [Category.{v} A] [Preadditive A]
  [HasFiniteProducts A] {B : Type u'} [Category.{v'} B] [Preadditive B] [HasFiniteProducts B]
  (F : A ⥤ B) [F.Additive] {U : Finset (Finset ι)}

variable [∀ (G : Finset ι ⥤ CochainComplex A ℤ) (n : ℤ), PreservesLimit
  (Discrete.functor fun s : U ↦ (G.obj s.1).X (n + 1 - (s.1.card : ℤ))) F]

variable (U) in
/-- The comparison in degree `n`. -/
def mapObjIso (G : Finset ι ⥤ CochainComplex A ℤ) (n : ℤ) :
    F.obj (obj G U n) ≅ obj (G ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ)) U n :=
  PreservesProduct.iso F fun s : U ↦ (G.obj s.1).X (n + 1 - (s.1.card : ℤ))

lemma mapObjIso_hom_proj (G : Finset ι ⥤ CochainComplex A ℤ) (n : ℤ) (s : Finset ι) (p : ℤ) :
    (mapObjIso F U G n).hom ≫ proj (G ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ)) U n s p =
      F.map (proj G U n s p) := by
  by_cases h : s ∈ U ∧ p + (s.card : ℤ) = n + 1
  · obtain rfl : p = n + 1 - (s.card : ℤ) := by omega
    simp only [proj, h, and_self, ↓reduceDIte, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom,
      Category.comp_id]
    exact piComparison_comp_π F _ _
  · rw [proj_eq_zero h, proj_eq_zero h, comp_zero, F.map_zero]
    rfl

/-- **An additive functor preserving finite products commutes with total complexes.** -/
def mapTotalIso (hU : IsUpperFamily U) (G : Finset ι ⥤ CochainComplex A ℤ) :
    (F.mapHomologicalComplex _).obj ((totalFunctor hU).obj G) ≅
      (totalFunctor hU).obj (G ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ)) :=
  HomologicalComplex.Hom.isoOfComponents (mapObjIso F U G) fun n m hnm ↦ by
    obtain rfl : n + 1 = m := hnm
    refine hom_ext fun s _ p _ ↦ ?_
    change ((mapObjIso F U G n).hom ≫
        d (G ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ)) U n (n + 1)) ≫ _ =
      (F.map (d G U n (n + 1)) ≫ (mapObjIso F U G (n + 1)).hom) ≫ _
    rw [Category.assoc, d_proj hU, Category.assoc, mapObjIso_hom_proj]
    erw [← F.map_comp, d_proj hU]
    rw [dComp, dComp, Preadditive.comp_add, Preadditive.comp_sum, F.map_add, F.map_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Preadditive.comp_zsmul, ← Category.assoc, mapObjIso_hom_proj, F.map_zsmul, F.map_comp]
      rfl
    · rw [Preadditive.comp_zsmul, ← Category.assoc, mapObjIso_hom_proj, F.map_zsmul, F.map_comp]
      rfl

lemma mapTotalIso_naturality (hU : IsUpperFamily U) {G G' : Finset ι ⥤ CochainComplex A ℤ}
    (α : G ⟶ G') :
    (F.mapHomologicalComplex _).map ((totalFunctor hU).map α) ≫ (mapTotalIso F hU G').hom =
      (mapTotalIso F hU G).hom ≫
        (totalFunctor hU).map (Functor.whiskerRight α (F.mapHomologicalComplex _)) := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ hom_ext fun s _ p _ ↦ ?_
  change (F.map (mapObj U α n) ≫ (mapObjIso F U G' n).hom) ≫ _ =
    ((mapObjIso F U G n).hom ≫
      mapObj U (Functor.whiskerRight α (F.mapHomologicalComplex _)) n) ≫ _
  rw [Category.assoc, mapObjIso_hom_proj, Category.assoc, mapObj_proj, ← Category.assoc,
    mapObjIso_hom_proj]
  erw [← F.map_comp, mapObj_proj, F.map_comp]
  rfl

end CategoryTheory.AlternatingCech
