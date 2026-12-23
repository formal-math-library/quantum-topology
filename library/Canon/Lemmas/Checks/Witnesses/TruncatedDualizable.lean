import Canon.HigherCat.DualizableObject.Sanity
import Canon.Lemmas.Checks.Witnesses.TruncatedDuals

/-!
# 2-dualizable objects and the underlying (∞,2)-category

An object of a symmetric monoidal (∞,3)-category is 2-dualizable when it has a dual whose
coevaluation and evaluation have adjoints without end. This concerns the underlying (∞,2)-category,
the truncation to the first two directions, alone: the object is fully dualizable there.

## Main results

* `Checks.DualizableDegrees.isTwoDualizableObject_iff_truncation`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open IsTwoDualizableObject (IsDualityOf HasAdjointChain)

namespace Checks.DualizableDegrees

/-- The arrow of an edge, along an equality of simplicial spaces. -/
theorem ofEdge_heq {X X' : SimplicialObject SSet.{u}} (h : X = X') {e : (X _⦋1⦌) _⦋0⦌}
    {e' : (X' _⦋1⦌) _⦋0⦌} (he : HEq e e') : HEq (HoArrow.ofEdge e) (HoArrow.ofEdge e') := by
  subst h
  cases he
  rfl

/-- The data of a dual with adjoints along equalities of the spaces which hold them. -/
theorem exists_isDualityOf_congr {Y Y' Z Z' : SimplicialObject (SimplicialObject SSet.{u})}
    (hY : Y = Y') (hZ : Z = Z') {κ : ((Z _⦋1⦌) _⦋0⦌) _⦋0⦌ → HoArrow (Y _⦋1⦌)}
    {κ' : ((Z' _⦋1⦌) _⦋0⦌) _⦋0⦌ → HoArrow (Y' _⦋1⦌)} (hκ : ∀ c c', HEq c c' → HEq (κ c) (κ' c'))
    {f : ((Y _⦋1⦌) _⦋0⦌) _⦋0⦌} {f' : ((Y' _⦋1⦌) _⦋0⦌) _⦋0⦌} (hf : HEq f f') :
    (∃ x' ev coev, IsDualityOf Y x' f (κ coev) (κ ev) ∧ HasAdjointChain Z ev ∧
        HasAdjointChain Z coev) ↔
      ∃ x' ev coev, IsDualityOf Y' x' f' (κ' coev) (κ' ev) ∧ HasAdjointChain Z' ev ∧
        HasAdjointChain Z' coev := by
  subst hY hZ
  cases hf
  obtain rfl : κ = κ' := funext fun c => eq_of_heq (hκ c c HEq.rfl)
  rfl

/-- **Two-dualizable objects.** An object of a symmetric monoidal (∞,3)-category is 2-dualizable
exactly when it is fully dualizable in the underlying (∞,2)-category. -/
theorem isTwoDualizableObject_iff_truncation {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (2 + 1)}
    (hA : IsSymmetricMonoidalComplete A) (x : (A.obj (1 : ℕ)).Obj) :
    IsTwoDualizableObject A x ↔
      IsFullyDualizableObject (A ⋙ truncation 2 1) (truncationObj (A.obj (1 : ℕ)) x) := by
  refine (and_iff_right hA).trans (Iff.trans ?_
    (and_iff_right (isSymmetricMonoidalComplete_truncation hA)).symm)
  have h₁ := cells_deloopingSpace_truncation (k := 2) (j := 1) 1 (by omega) A
  have h₂ := cells_deloopingSpace_truncation (k := 2) (j := 2) 1 le_rfl A
  refine (exists_isDualityOf_congr h₁ h₂ (fun c c' h => ?_) ?_).symm
  · refine ofEdge_heq (congrArg (fun Y => Y _⦋1⦌) h₁) ?_
    rw [eqToHom_op, eqToHom_op]
    exact (heq_map_eqToHom (deloopingSpace (A ⋙ truncation 2 1)) _ _ c).trans
      (h.trans (heq_map_eqToHom (deloopingSpace A) _ _ c').symm)
  · have key : ∀ {K K' : Fin 3 → SimplexCategory} (_ : K = K'),
        HEq (((A.obj (1 : ℕ)).map (toZero K).op).app (op ⦋0⦌) x)
          (((A.obj (1 : ℕ)).map (toZero K').op).app (op ⦋0⦌) x) := by
      rintro K _ rfl
      rfl
    refine HEq.trans (heq_of_eq ?_) (key (K := (appendZeroFunctor 2 1).obj fun i =>
      (cellIndexFunctor 1 3).obj (⦋1⦌, ⦋0⦌) i.succ) (funext fun i => ?_))
    · let K : Fin 2 → SimplexCategory := fun i => (cellIndexFunctor 1 3).obj (⦋1⦌, ⦋0⦌) i.succ
      show ((A.obj (1 : ℕ)).map (toZero ((appendZeroFunctor 2 1).obj (zeroIndex 2))).op ≫
        (A.obj (1 : ℕ)).map ((appendZeroFunctor 2 1).map (toZero K)).op).app (op ⦋0⦌) x = _
      rw [← Functor.map_comp, ← op_comp, hom_zeroIndex_ext (_ ≫ toZero _) (toZero _)]
    · match i with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl

end Checks.DualizableDegrees
