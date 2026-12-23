/-
Cells out of the identity of the vector spaces from their right module categories.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.BasePoint.VectCentred
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.CellClasses
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.InductionVect

/-!
# Cells out of the identity of the vector spaces

A 2-morphism from the identity of the vector spaces to an endomorphism `E` of them is given, up
to equivalence in the sub-4-category, by its underlying right `E`-module category.

* `BraidedDualizability.LevelOne.exists_bimodHom_of_rightLinear`: linearity on the right is all
  that is needed of a bimodule functor out of such a category.
* `BraidedDualizability.LevelOne.twoClass_eq_of_rightLinear`: two of them with linearly
  equivalent right module categories have one class.
-/

universe v u

open CategoryTheory MonoidalCategory PrTensor
open HigherCat HigherCat.NUpleSimplicialSpace

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.OplaxRightLinear

namespace BraidedDualizability.LevelOne

variable {k : Type u} [Field k]

/-- A cocontinuous linear functor of right module categories with vector spaces acting on the left
is the functor of a bimodule functor. -/
theorem exists_bimodHom_of_rightLinear {D : TensCat k}
    {M N : BimodCatB (BrTensCat.vect k).toTensCat D} (Φ : M.carrier ⥤ N.carrier)
    [Φ.RightLinear D.carrier] (hΦ : IsCocontinuousLinear k Φ) :
    ∃ G : M ⟶ N, G.toBimoduleFunctor.toFunctor = Φ := by
  let r : TensorCat.RightLinearOver (𝟭 D.carrier) Φ :=
    { iso := fun m d => (Functor.RightLinear.μᵣIso Φ m d).symm
      naturality_left := fun g d => δᵣ_naturality_left Φ g d
      naturality_right := fun m {d d'} f => δᵣ_naturality_right Φ m f
      associativity := fun m d d' => by simp
      unitality := fun m => by simp }
  obtain ⟨l⟩ := TensBridge.exists_leftLinearOver_vect (M := M) (Q := N) (F := Φ) hΦ
  let G : M ⟶ N :=
    { toBimoduleFunctor :=
        { toFunctor := Φ
          leftLinear := TensorCat.leftLinearOfLineator Φ (fun c m => l.iso c m)
            l.naturality_left l.naturality_right
            (fun c c' m => by simpa using l.associativity c c' m)
            (fun m => by simpa using l.unitality m)
          rightLinear := inferInstance
          isRightExactLinear := hΦ.isRightExactLinear k
          middle := TensBridge.isBilinearOver_vect (M := M) (Q := N) (F := Φ) hΦ l r }
      preservesColimits := hΦ.2.2 }
  exact ⟨G, rfl⟩

variable {S : SubBrTens k} (hS : S.IsBrFus)
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (P : BrTensPresentation S A)
  {E : S.One ⟨BrTensCat.vect k, S.obj_vect⟩ ⟨BrTensCat.vect k, S.obj_vect⟩}

include hS

/-- Two 2-morphisms out of the identity of the vector spaces whose right module categories are
linearly equivalent, by a cocontinuous linear functor, have one class. -/
theorem twoClass_eq_of_rightLinear
    {M N : S.Two ⟨CentralAlg.regular (BrTensCat.vect k), S.one_regular S.obj_vect⟩ E}
    (Φ : M.1.carrier ⥤ N.1.carrier) [Φ.IsEquivalence] [Φ.RightLinear E.1.carrier]
    (hΦ : IsCocontinuousLinear k Φ) : Reading.twoClass P M = Reading.twoClass P N := by
  obtain ⟨G, hG⟩ := exists_bimodHom_of_rightLinear (M := M.1.toBimodCatB) (N := N.1.toBimodCatB)
    Φ hΦ
  exact twoClass_eq_of_hom hS P M N ⟨⟨G, centering_comm_of_vect G⟩,
    (congrArg Functor.IsEquivalence hG :).mpr ‹Φ.IsEquivalence›⟩

end BraidedDualizability.LevelOne
