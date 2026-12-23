import Mathlib.CategoryTheory.Conj
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Objects whose endomorphisms are the scalars

Isomorphisms and full and faithful linear functors preserve and reflect the objects whose
endomorphisms are the scalars.

## Main results

* `CategoryTheory.Iso.bijective_algebraMap_end_iff`
* `CategoryTheory.Functor.FullyFaithful.bijective_algebraMap_end_iff`
-/

namespace CategoryTheory

universe w v₁ v₂ u₁ u₂

variable {k : Type w} [CommSemiring k] {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  [CategoryTheory.Linear k C]

/-- Isomorphic objects have scalar endomorphisms at the same time. -/
theorem Iso.bijective_algebraMap_end_iff {X Y : C} (e : X ≅ Y) :
    Function.Bijective (algebraMap k (End X)) ↔ Function.Bijective (algebraMap k (End Y)) := by
  have h : ⇑(algebraMap k (End Y)) = e.conj ∘ algebraMap k (End X) := funext fun r => by
    rw [Function.comp_apply, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    change r • 𝟙 Y = e.inv ≫ (r • 𝟙 X) ≫ e.hom
    simp
  rw [h]
  exact (e.conj.bijective.of_comp_iff' _).symm

/-- An object has scalar endomorphisms when its image under a full and faithful functor does. -/
theorem Functor.FullyFaithful.bijective_algebraMap_end_iff {D : Type u₂} [Category.{v₂} D]
    [Preadditive D] [CategoryTheory.Linear k D] {F : C ⥤ D} [F.Linear k] (hF : F.FullyFaithful)
    (X : C) : Function.Bijective (algebraMap k (End (F.obj X))) ↔
      Function.Bijective (algebraMap k (End X)) := by
  have h : ⇑(algebraMap k (End (F.obj X))) = F.map ∘ algebraMap k (End X) := funext fun r => by
    rw [Function.comp_apply, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    change r • 𝟙 (F.obj X) = F.map (r • 𝟙 X)
    simp
  rw [h]
  exact (hF.map_bijective X X).of_comp_iff' _

end CategoryTheory
