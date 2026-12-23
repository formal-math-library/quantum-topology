import Canon.HigherCat.MonoidalFun
import Canon.HigherCat.PicardSubgroupoid
import Canon.Lemmas.HigherCat.GammaMonoid
import Canon.Lemmas.HigherCat.InvertibleComponent
import Canon.Lemmas.HigherCat.OrderedGammaInvertible

/-!
# Invertible objects for abelian groups

For the integers with their order, the identity functor takes an invertible value at every
object.  For an abelian group `M`, with only identity morphisms, every object is invertible and
every tuple lies in the maximal Picard subgroupoid.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat TensorCat
open HigherCat.NUpleSimplicialSpace

namespace CobordismProgram

/-- The value of the identity functor of the ordered integers at an object is invertible. -/
theorem isInvertibleObj_evalAt_id_orderedGamma_int
    (x : ((orderedGamma (Multiplicative ℤ)).obj (1 : ℕ)).Obj) :
    IsInvertibleObj (orderedGamma (Multiplicative ℤ))
      ((symmMonoidalFun.evalAt (orderedGamma (Multiplicative ℤ)) (op (zeroIndex 1)) x).app
        (op ⦋0⦌) (symmMonoidalFun.ofNatTrans (𝟙 (orderedGamma (Multiplicative ℤ))))) := by
  rw [show (symmMonoidalFun.evalAt (orderedGamma (Multiplicative ℤ)) (op (zeroIndex 1)) x).app
      (op ⦋0⦌) (symmMonoidalFun.ofNatTrans (𝟙 (orderedGamma (Multiplicative ℤ)))) = x
    from coherentNat.evalAt_ofNatTrans _ _ _, ← orderedGamma.object_element x]
  exact isInvertibleObj_orderedGamma_of_mul_eq_one (mul_inv_cancel _)

variable {n : ℕ} (M : Type u) [AddCommGroup M]

/-- Every object of the `Γ`-object of an abelian group is invertible. -/
theorem isInvertibleObj_gammaConst_of_addCommGroup
    (x : (((gammaConst n).obj (AddCommMonCat.of M)).obj (1 : ℕ)).Obj) :
    IsInvertibleObj ((gammaConst n).obj (AddCommMonCat.of M)) x := by
  have h0 : objMap (((gammaConst n).obj (AddCommMonCat.of M)).map
      (SegalGamma.segalMorphism 2 0))
        (![gammaConst.toElement x, -gammaConst.toElement x] : Fin 2 → M) = x :=
    (gammaConst_map_segalMorphism 2 0 _ _ _).trans
      (funext fun i => congrArg x (Subsingleton.elim 0 i))
  have hf : objMap (((gammaConst n).obj (AddCommMonCat.of M)).map foldMorphism)
      (![gammaConst.toElement x, -gammaConst.toElement x] : Fin 2 → M) =
        objMap (((gammaConst n).obj (AddCommMonCat.of M)).map unitMorphism)
          (Fin.elim0 : Fin 0 → M) :=
    (gammaConst_map_fold _ _ _).trans
      ((funext fun _ => add_neg_cancel _).trans (gammaConst_map_fromZero _ _ _).symm)
  refine ⟨_, (![gammaConst.toElement x, -gammaConst.toElement x] : Fin 2 → M),
    (Fin.elim0 : Fin 0 → M), ?_, isEquivalentObj_self _ _, ?_⟩
  · rw [h0]
    exact isEquivalentObj_self _ _
  · rw [hf]
    exact isEquivalentObj_self _ _

/-- Every tuple of elements of an abelian group lies in its maximal Picard subgroupoid. -/
theorem mem_range_objMap_inclusion_gammaConst (m : ℕ)
    (x : (((gammaConst n).obj (AddCommMonCat.of M)).obj (m : ℕ)).Obj) :
    x ∈ Set.range (objMap
      ((picardSubgroupoid.inclusion ((gammaConst n).obj (AddCommMonCat.of M))).app (m : ℕ))) :=
  ⟨⟨x, fun _ _ => ⟨fun _ => isInvertibleObj_gammaConst_of_addCommGroup M _,
    fun _ _ _ _ => isInvertible_degenerate
      ((Functor.const _).obj (discrete.obj (Fin 1 → M))) _⟩⟩, rfl⟩

end CobordismProgram
