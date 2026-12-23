import Canon.Lemmas.Algebra.Homology.AlternatingCech.Basic
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Total complexes of degreewise split sequences of systems

A sequence of systems that splits at every subset in every degree, without any naturality in the
subset, gives a degreewise split sequence of total complexes, so a short exact one.

## Main results

* `CategoryTheory.AlternatingCech.totalSplitting`
-/

noncomputable section

open CategoryTheory Limits

universe w v u

namespace CategoryTheory.AlternatingCech

variable {ι : Type w} [LinearOrder ι] {A : Type u} [Category.{v} A] [Preadditive A]
  [HasFiniteProducts A] {G₁ G₂ G₃ : Finset ι ⥤ CochainComplex A ℤ}
  {U : Finset (Finset ι)} (hU : IsUpperFamily U) {f : G₁ ⟶ G₂} {g : G₂ ⟶ G₃}
  {w : (totalFunctor hU).map f ≫ (totalFunctor hU).map g = 0}

/-- The splitting of the total complexes in degree `n` given by splittings at all subsets and
degrees. -/
def totalSplitting (r : ∀ s p, (G₂.obj s).X p ⟶ (G₁.obj s).X p)
    (q : ∀ s p, (G₃.obj s).X p ⟶ (G₂.obj s).X p)
    (hfr : ∀ s p, (f.app s).f p ≫ r s p = 𝟙 _) (hqg : ∀ s p, q s p ≫ (g.app s).f p = 𝟙 _)
    (hid : ∀ s p, r s p ≫ (f.app s).f p + (g.app s).f p ≫ q s p = 𝟙 _) (n : ℤ) :
    ((ShortComplex.mk _ _ w).map (HomologicalComplex.eval A (ComplexShape.up ℤ) n)).Splitting where
  r := liftHom n fun s p ↦ proj G₂ U n s p ≫ r s p
  s := liftHom n fun s p ↦ proj G₃ U n s p ≫ q s p
  f_r := hom_ext fun s hs p hp ↦ by
    change (mapObj U f n ≫ liftHom n fun s p ↦ proj G₂ U n s p ≫ r s p) ≫ proj G₁ U n s p =
      𝟙 (obj G₁ U n) ≫ proj G₁ U n s p
    rw [Category.assoc, liftHom_proj _ hs hp, ← Category.assoc, mapObj_proj, Category.assoc, hfr,
      Category.comp_id, Category.id_comp]
  s_g := hom_ext fun s hs p hp ↦ by
    change ((liftHom n fun s p ↦ proj G₃ U n s p ≫ q s p) ≫ mapObj U g n) ≫ proj G₃ U n s p =
      𝟙 (obj G₃ U n) ≫ proj G₃ U n s p
    rw [Category.assoc, mapObj_proj, ← Category.assoc, liftHom_proj _ hs hp, Category.assoc, hqg,
      Category.comp_id, Category.id_comp]
  id := hom_ext fun s hs p hp ↦ by
    change ((liftHom n fun s p ↦ proj G₂ U n s p ≫ r s p) ≫ mapObj U f n +
      mapObj U g n ≫ liftHom n fun s p ↦ proj G₃ U n s p ≫ q s p) ≫ proj G₂ U n s p =
      𝟙 (obj G₂ U n) ≫ proj G₂ U n s p
    refine (Preadditive.add_comp _ _ _ _ _ _).trans ?_
    rw [Category.assoc, mapObj_proj, ← Category.assoc,
      liftHom_proj _ hs hp, Category.assoc, Category.assoc, liftHom_proj _ hs hp,
      ← Category.assoc (mapObj U g n), mapObj_proj, Category.assoc]
    refine (Preadditive.comp_add _ _ _ _ _ _).symm.trans ?_
    rw [hid, Category.comp_id, Category.id_comp]

end CategoryTheory.AlternatingCech
