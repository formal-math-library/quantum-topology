import Canon.CobordismLurie.Completion
import Canon.CobordismLurie.Completion.Proofs.Precomp
import Canon.CobordismLurie.Framed.Proofs.Levelwise
import Canon.CobordismLurie.FunctorMaps
import Canon.Lemmas.CobordismLurie.FunctorCategory.EssentiallyConstant

/-!
# Symmetric monoidal functors out of a completion, for targets of any size

Let `k : A ⟶ B` exhibit `B` as a completion of `A` and let `C` be a symmetric monoidal complete
`n`-fold Segal space in any universe. Restriction along `k` is a weak equivalence of functor
categories at every level, so the functors out of `B` form an `∞`-groupoid when those out of `A`
do, and they then form a complete `n`-fold Segal space whose levels are decided by its objects.

## Main results

* `CobordismLurie.Completion.isWeakEquivalence_funPrecomp_app`
* `CobordismLurie.Completion.isEssentiallyConstant_symmMonoidalFun_iff`
* `CobordismLurie.Completion.isCompleteNFoldSegal_and_isEssentiallyConstant`
* `CobordismLurie.Completion.isWeakEquivalence_evalObj_iff`
* `CobordismLurie.Completion.isWeakEquivalence_funPostcomp_app_of_core`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace CobordismLurie.Completion

variable {n : ℕ} {A B C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} {k : A ⟶ B}
  (hk : IsCompletionOfGamma k) (hC : IsSymmetricMonoidalComplete C)

section

include hk hC

/-- Restriction along a completion is a weak equivalence of functor categories into a symmetric
monoidal complete target at every level. -/
theorem isWeakEquivalence_funPrecomp_app (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((funPrecomp k C).app K) := by
  obtain ⟨P, j, i, rfl, hj, hi⟩ := hk
  exact isWeakEquivalence_symmMonoidalFun_precomp j i hj hi hC K

/-- The functors out of a completion form an `∞`-groupoid if and only if those out of the
uncompleted `Γ`-object do. -/
theorem isEssentiallyConstant_symmMonoidalFun_iff :
    IsEssentiallyConstant (symmMonoidalFun B C) ↔ IsEssentiallyConstant (symmMonoidalFun A C) :=
  isEssentiallyConstant_iff_of_levelwise _ (isWeakEquivalence_funPrecomp_app hk hC)

/-- If the functors out of the uncompleted `Γ`-object form an `∞`-groupoid, those out of the
completion form a complete `n`-fold Segal space that is an `∞`-groupoid. -/
theorem isCompleteNFoldSegal_and_isEssentiallyConstant
    (h : IsEssentiallyConstant (symmMonoidalFun A C)) :
    IsCompleteNFoldSegal (symmMonoidalFun B C) ∧ IsEssentiallyConstant (symmMonoidalFun B C) :=
  have hB := (isEssentiallyConstant_symmMonoidalFun_iff hk hC).2 h
  ⟨isCompleteNFoldSegal_of_isEssentiallyConstant hB
    fun _ => Bridge.kanComplex_coherentNat _ fun d => (hC.2 d.1).2.1 d.2.unop, hB⟩

/-- Evaluation at the image of an object is a weak equivalence if and only if evaluation at the
object is. -/
theorem isWeakEquivalence_evalObj_iff (p : (A.obj (1 : ℕ)).Obj) :
    IsWeakEquivalence
        (symmMonoidalFun.evalObj C (NUpleSimplicialSpace.objMap (k.app (1 : ℕ)) p)) ↔
      IsWeakEquivalence (symmMonoidalFun.evalObj C p) := by
  have hp := isWeakEquivalence_funPrecomp_app hk hC (op (zeroIndex n))
  rw [← Framed.precomp_app_evalObj]
  exact ⟨fun h => IsWeakEquivalence.of_comp_left hp h, fun h => hp.comp h⟩

end

include hk in
/-- Composition with a map of symmetric monoidal complete targets is a weak equivalence of
functor categories out of a completion at every level as soon as it is one on objects, when the
functors out of the uncompleted `Γ`-object into both targets form `∞`-groupoids. -/
theorem isWeakEquivalence_funPostcomp_app_of_core {D : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (hD : IsSymmetricMonoidalComplete D) (hC : IsSymmetricMonoidalComplete C) (i : D ⟶ C)
    (hAD : IsEssentiallyConstant (symmMonoidalFun A D))
    (hAC : IsEssentiallyConstant (symmMonoidalFun A C))
    (hi : IsWeakEquivalence ((funPostcomp B i).app (op (zeroIndex n))))
    (K : (Fin n → SimplexCategory)ᵒᵖ) : IsWeakEquivalence ((funPostcomp B i).app K) :=
  Framed.isWeakEquivalence_app_of_core _
    ((isEssentiallyConstant_symmMonoidalFun_iff hk hD).2 hAD)
    ((isEssentiallyConstant_symmMonoidalFun_iff hk hC).2 hAC) hi K

end CobordismLurie.Completion
