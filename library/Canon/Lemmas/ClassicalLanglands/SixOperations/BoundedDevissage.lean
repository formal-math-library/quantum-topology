import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# Dévissage of bounded complexes by their cohomology

A property of objects of a derived category that is closed under triangles and holds for the
objects of `S` placed in any single degree holds for every bounded complex with cohomology in
`S`. In particular an exact functor sending `S` to bounded complexes with cohomology in a given
class does so on all such complexes, and a natural transformation invertible on `S` is invertible
on them.

## Main results

* `DerivedCategory.prop_of_homology_mem`: the induction principle.
-/

noncomputable section

open CategoryTheory Limits Pretriangulated

universe w v u

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- An object with cohomology in at most one degree `n` is its cohomology placed in that
degree. -/
theorem nonempty_iso_single_homology (X : DerivedCategory C) (n : ℤ) [X.IsGE n] [X.IsLE n] :
    Nonempty (X ≅ (singleFunctor C n).obj ((homologyFunctor C n).obj X)) := by
  obtain ⟨Y, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE X n
  exact ⟨e ≪≫ (singleFunctor C n).mapIso
    (((homologyFunctor C n).mapIso e ≪≫ (singleFunctorCompHomologyFunctorIso C n).app Y).symm)⟩

/-- **Dévissage.** A triangulated-closed property true of the members of `S` in every degree is
true of every bounded object whose cohomology lies in `S`. -/
theorem prop_of_homology_mem (P : ObjectProperty (DerivedCategory C)) [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] (S : ObjectProperty C) [S.IsClosedUnderIsomorphisms]
    (hS : ∀ (n : ℤ) (Y : C), S Y → P ((singleFunctor C n).obj Y))
    (X : DerivedCategory C) (a b : ℤ) [hXa : X.IsGE a] [hXb : X.IsLE b]
    (hX : ∀ i, a ≤ i → i ≤ b → S ((homologyFunctor C i).obj X)) : P X := by
  suffices ∀ (m : ℕ) (b : ℤ) (K : CochainComplex C ℤ), K.IsGE a → K.IsLE b → b + 1 ≤ a + m →
      (∀ i, a ≤ i → i ≤ b → S (K.homology i)) → P (Q.obj K) by
    obtain ⟨K, _, _, ⟨e⟩⟩ := exists_iso_Q_obj_of_isGE_of_isLE X a b
    refine P.prop_of_iso e.symm (this (b + 1 - a).toNat b K inferInstance inferInstance (by omega)
      fun i h₁ h₂ => S.prop_of_iso ?_ (hX i h₁ h₂))
    exact (homologyFunctor C i).mapIso e ≪≫ (homologyFunctorFactors C i).app K
  intro m
  induction m with
  | zero =>
    intro b K hGE hLE h _
    refine P.prop_of_isZero (TStructure.t.isZero (Q.obj K) b a (by omega))
  | succ m ih =>
    intro b K hGE hLE h hK
    have hses := K.shortComplexTruncLE_shortExact (b - 1)
    have hq : IsIso (Q.map (K.shortComplexTruncLEX₃ToTruncGE (b - 1) b (by omega))) :=
      inferInstance
    refine P.ext_of_isTriangulatedClosed₂ _ (triangleOfSES_distinguished hses) ?_ ?_
    · refine ih (b - 1) _ ?_ (inferInstanceAs ((K.truncLE (b - 1)).IsLE (b - 1))) (by omega) fun i h₁ h₂ => ?_
      · rw [CochainComplex.isGE_iff]
        intro i hi
        rcases le_or_gt i (b - 1) with hle | hlt
        · have := K.quasiIsoAt_ιTruncLE (b - 1) i hle
          exact (quasiIsoAt_iff_exactAt' (K.ιTruncLE (b - 1)) i (K.exactAt_of_isGE a i hi)).1 this
        · exact (K.truncLE (b - 1)).exactAt_of_isLE (b - 1) i hlt
      · have := K.quasiIsoAt_ιTruncLE (b - 1) i h₂
        exact S.prop_of_iso (isoOfQuasiIsoAt (K.ιTruncLE (b - 1)) i).symm (hK i h₁ (by omega))
    · change P (Q.obj _)
      refine P.prop_of_iso (asIso (Q.map
        (K.shortComplexTruncLEX₃ToTruncGE (b - 1) b _))).symm ?_
      have : (K.truncGE b).IsLE b := by
        rw [CochainComplex.isLE_iff]
        intro i hi
        have := K.quasiIsoAt_πTruncGE b i hi.le
        exact (quasiIsoAt_iff_exactAt (K.πTruncGE b) i (K.exactAt_of_isLE b i hi)).1 this
      obtain ⟨e⟩ := nonempty_iso_single_homology (Q.obj (K.truncGE b)) b
      rcases lt_or_ge b a with hba | hab
      · have : (Q.obj (K.truncGE b)).IsGE a := by
            rw [isGE_Q_obj_iff, CochainComplex.isGE_iff]
            intro i hi
            rcases lt_or_ge i b with hib | hbi
            · exact (K.truncGE b).exactAt_of_isGE b i hib
            · have := K.quasiIsoAt_πTruncGE b i hbi
              exact (quasiIsoAt_iff_exactAt (K.πTruncGE b) i (K.exactAt_of_isGE a i hi)).1 this
        exact P.prop_of_isZero (TStructure.t.isZero _ b a hba)
      · refine P.prop_of_iso e.symm (hS b _ (S.prop_of_iso ?_ (hK b hab le_rfl)))
        exact isoOfQuasiIsoAt (K.πTruncGE b) b ≪≫
          ((homologyFunctorFactors C b).app (K.truncGE b)).symm

end DerivedCategory
