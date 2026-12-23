import Canon.BraidedDualizability.Invertible.Proofs.IndCompletion.Extension
import Canon.BraidedDualizability.Invertible.Proofs.IndCompletion.Model
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.Semisimple
import Canon.Other.Proofs.Lemmas.Category.TensorExtension.Braiding
import Canon.Other.Proofs.Lemmas.Category.TensorExtension.Monoidal
import Canon.PrTensor.Cells

/-!
# The ind-completion of a braided fusion category

The ind-completion of a braided fusion category over an algebraically closed field exists as a
braided tensor category in the presentable setting: it is the category of families of vector
spaces indexed by the simple objects, with the extension of the tensor product and of the
braiding.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace BraidedDualizability.Invertible

/-- The ind-completion of a braided fusion category exists as a braided tensor category. -/
theorem exists_indCompletion (k : Type u) [Field k] [IsAlgClosed k] (A₀ : Type (u + 1))
    [Category.{u} A₀] [Preadditive A₀] [Linear k A₀] [MonoidalCategory A₀] [BraidedCategory A₀]
    [TensorCat.IsFusion k A₀] :
    ∃ (X : PrTensor.BrTensCat k) (I : A₀ ⥤ X.carrier) (_ : I.Braided) (_ : I.Additive)
      (_ : I.Linear k), PrTensor.IsIndCompletion I := by
  have := TensorCat.IsMultitensor.monoidalPreadditiveB (k := k) (C := A₀)
  have := TensorCat.IsMultitensor.monoidalLinear (k := k) (C := A₀)
  obtain ⟨n, S, hS⟩ := exists_isSplitFamily k (A := A₀)
  obtain ⟨a, ha⟩ := TensorCat.IsLocallyFinite.abelian (k := k) (C := A₀)
  subst ha
  have := Abelian.hasFiniteBiproducts (C := A₀)
  have hI := hS.isIndCompletion_homFamily
  have hr := hS.isSplitSimpleFamily_homFamily
  let b := homFamily k S
  let M := Discrete (Fin n) ⥤ ModuleCat.{u} k
  have : Canon.IsIndFiniteSemisimple k M := Canon.IsIndFiniteSemisimple.discrete_functor k
  have := Canon.IsIndFiniteSemisimple.hasColimits k (M := M)
  obtain ⟨T⟩ := nonempty_tensorExtension hS (b := b) hr
  have hb := isTensorBase hS (b := b) hr
  let := T.monoidalCategory hb T.respects_none
  let := T.monoidalFunctor hb T.respects_none
  have := T.monoidalPreadditive hb T.respects_none fun _ h => h.additive
  have := T.monoidalLinear hb T.respects_none (fun _ h => h.additive) fun _ h => h.linear
  have hl : ∀ x : M, Canon.IsCocontinuousLinear k (tensorLeft x) := T.adm
  have hr' : ∀ x : M, Canon.IsCocontinuousLinear k (tensorRight x) := T.adm_flip
  obtain ⟨hβ, hμ⟩ := Canon.exists_braidedCategory hb hl hr'
  have hpr : PrTensor.IsPrTensor k M :=
    { locallyPresentable := Canon.IsIndFiniteSemisimple.isLocallyPresentable k
      monoidalPreadditiveB := inferInstance
      monoidalLinear := inferInstance
      preservesColimits_tensorLeft := fun x => (hl x).preservesColimits
      preservesColimits_tensorRight := fun x => (hr' x).preservesColimits }
  refine ⟨{ carrier := M, isPrTensor := hpr }, b, { braided := hμ }, ?_, ?_, hI⟩
  · exact (inferInstance : (homFamily k S).Additive)
  · exact (inferInstance : (homFamily k S).Linear k)

end BraidedDualizability.Invertible
