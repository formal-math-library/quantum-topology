/-
Completions of the labelled part on the finite tensor categories.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Completion
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Cells.Presentation
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.TensorPart.Segal

/-!
# Completions of the labelled part on the finite tensor categories

If the part of the composite algebras on the finite tensor categories is labelled by strings of
finite tensor categories, then its completions are symmetric monoidal, and they are weakly
equivalent to the lift of a functor in the universe of `k`.

## Main results

* `ComparisonTheorems.TCPresentation.exists_isTC_of_isLabelling`: the 3-category of finite tensor
  categories exists.
-/

universe w u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge InfinityCat TensorCat
open Published2.DuskinNerve CobordismLow.DualLink
open BraidedDualizability.BrTensModel.Small (UTrans)

namespace ComparisonTheorems.TCPresentation

variable {k : Type w} [Field k] {Y C : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)}
  {ι : Y ⟶ rowsAmbient (rows (RexOp.{w} k)) 1} (h : IsAlgRowsEmbedding (rexProj k) ι)
  {P : Canon.TensorMoritaDiagram.{w}} {d : Canon.TensorMoritaCellData k P}
  {U : UTrans P.stringSpace.anchored (toGammaSpace (tensorPart ι))} (hU : IsLabelling d U)
  (h₁ : ∀ (C D : FinTensorCat.{w, w, w + 1} k) (M : FinBimodCat k C D)
    (y : ((Y.obj (1 : ℕ)).obj (op ((cellIndexFunctor 1 3).obj (⦋1⦌, ⦋0⦌)))) _⦋0⦌),
    IsEquivalentToAlgebra ι y (bimoduleAlgebra M) →
      y ∈ Set.range (((tensorPart.inclusion ι).app (1 : ℕ)).app _ |>.app (op ⦋0⦌)))
  (h₀ : ∀ (C : FinTensorCat.{w, w, w + 1} k)
    (y : ((Y.obj (1 : ℕ)).obj (op (zeroIndex 3))) _⦋0⦌),
      IsEquivalentToAlgebra ι y (tensorAlgebra C) →
        y ∈ Set.range (((tensorPart.inclusion ι).app (1 : ℕ)).app _ |>.app (op ⦋0⦌)))

include h hU h₁ h₀

variable [PerfectField k]

/-- The completions of the labelled part on the finite tensor categories are symmetric monoidal. -/
theorem isSymmetricMonoidalComplete_tensorPart (j : tensorPart ι ⋙ underlyingSegal (1 + 1 + 1) ⟶ C)
    (hj : ∀ m, IsCompletion (j.app m)) : IsSymmetricMonoidalComplete C :=
  isSymmetricMonoidalComplete_of_isCompletion_underlyingSegal j hj (kanComplex_tensorPart h)
    (isWeakEquivalence_segal_tensorPart h hU h₁ h₀)

/-- The completions of the labelled part on the finite tensor categories have labelled models. -/
theorem hasLabelledModel_tensorPart (j : tensorPart ι ⋙ underlyingSegal (1 + 1 + 1) ⟶ C)
    (hj : ∀ m, IsCompletion (j.app m)) : HasLabelledModel d C := by
  have key : ∀ (n : ℕ) (_ : n = 3) (T C : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} n)
      (j : T ⋙ underlyingSegal n ⟶ C) (_ : ∀ m, IsCompletion (j.app m))
      (T' C' : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} 3), HEq T' T → HEq C' C →
      ∃ j' : T' ⋙ underlyingSegal 3 ⟶ C', ∀ m, IsCompletion (j'.app m) := by
    rintro _ rfl T C j hj _ _ ⟨⟩ ⟨⟩
    exact ⟨j, hj⟩
  obtain ⟨j', hj'⟩ := key (1 + 1 + 1) rfl (tensorPart ι) C j hj (tensorPart ι) C HEq.rfl HEq.rfl
  exact hU.hasLabelledModel (kanComplex_tensorPart h) (isNUpleSegal_tensorPart h hU h₁) j' hj'
    (isSymmetricMonoidalComplete_tensorPart h hU h₁ h₀ j hj)

/-- A labelling of the part on the finite tensor categories makes the 3-category of finite tensor
categories exist. -/
theorem exists_isTC_of_isLabelling : ∃ A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3, IsTC k A := by
  have hY := isNUpleSegal_of_isAlgRowsEmbedding h
  have hT := isNUpleSegal_tensorPart h hU h₁
  have hF : ∀ {X : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)},
      (∀ m, IsNUpleSegal (X.obj m)) → ∀ m, IsNFoldSegal ((X ⋙ underlyingSegal (1 + 1 + 1)).obj m) :=
    fun hX m => isNFoldSegal_underlyingSegal _ _ (fun K => (hX m).kanComplex_obj 0 K.unop) (hX m)
  obtain ⟨C, B, j, i, f, hj, hi, hf⟩ := exists_completion_of_hom (hF hT) (hF hY)
    (Functor.whiskerRight (tensorPart.inclusion ι) (underlyingSegal (1 + 1 + 1)))
  obtain ⟨A, a, kA, ha⟩ := HasLabelledModel.exists_from_ulift.{w, w + 2}
    (hasLabelledModel_tensorPart h hU h₁ h₀ j hj) fun m K => (hj m).2.1.2.1 K.unop
  exact ⟨A, kA, Y, B, C, ι, i, j, f, a, ⟨h, hi⟩, hj, hf, ha⟩

end ComparisonTheorems.TCPresentation
