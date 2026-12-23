import Canon.HigherCat.GammaComplete
import Canon.HigherCat.MonoidalFun
import Canon.Lemmas.Bordism.Higher.ConstFunctor
import Canon.Lemmas.HigherCat.CoherentIntoCodiscrete
import Canon.Lemmas.HigherCat.DualizableExamples

/-!
# Theories with values in an indiscrete category

The indiscrete category on a nonempty set `T`, a constant functor at a contractible Kan complex
with vertices `T`, is symmetric monoidal complete, and every function on objects is the value on
objects of a theory with values in it. So such targets tell any two objects apart.

## Main results

* `CobordismLurie.isSymmetricMonoidalComplete_indiscrete`
* `CobordismLurie.exists_indiscreteTheory`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

namespace CobordismLurie

/-- The indiscrete category on a nonempty type is symmetric monoidal complete. -/
theorem isSymmetricMonoidalComplete_indiscrete (n : ℕ) (T : Type) [Nonempty T] :
    IsSymmetricMonoidalComplete (constSSetGamma n (nerve (Codiscrete T))) :=
  have := kanComplex_nerve_codiscrete T
  ⟨⟨fun _ => isNFoldSegal_const n _, fun m _ => isWeakEquivalence_diagonal_nerve_codiscrete T m⟩,
    fun _ => isCompleteNFoldSegal_const_of_kanComplex n _⟩

/-- Every function on the objects of `A⟨1⟩` is the value on objects of a theory with values in the
indiscrete category. -/
theorem exists_indiscreteTheory {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) {T : Type}
    [Nonempty T] (g : (A.obj (1 : ℕ)).Obj → T) :
    ∃ Z : (symmMonoidalFun A (constSSetGamma n (nerve (Codiscrete T)))).Obj, ∀ p,
      (symmMonoidalFun.evalObj (constSSetGamma n (nerve (Codiscrete T))) p).app (op ⦋0⦌) Z =
        nerveEquiv.symm (Codiscrete.mk (g p)) := by
  classical
  let d₀ : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ := ((1 : ℕ), op (zeroIndex n))
  obtain ⟨Z, hZ⟩ := exists_evalAt_eq_codiscrete (T := T)
    (Functor.uncurry.obj A ⊗ (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
      (NUpleSimplicialSpace.cell.{0} n).obj (zeroIndex n)))
    fun d x => if h : d = d₀ then g (h ▸ x).1 else Classical.arbitrary T
  refine ⟨Z, fun p => nerveEquiv.injective ?_⟩
  rw [Equiv.apply_symm_apply, symmMonoidalFun.evalObj_eq]
  refine (hZ d₀ _).trans ?_
  rw [dif_pos rfl]

end CobordismLurie
