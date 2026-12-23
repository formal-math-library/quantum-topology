import Canon.BraidedDualizability.BrFus.Proofs.Closure.FiniteSemisimple
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.Semisimple
import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.Adjoint
import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.Compact

/-!
# Ind-completions of finite semisimple categories

Consequences of the other part of the library's theorems for `PrTensor.IsFiniteSemisimple`, through
`BraidedDualizability.Closure.exists_isIndFiniteSemisimple`.

## Main results

* `Export.isLocallyFinitelyPresentable_of_indCompletion`: local finite presentability.
* `Export.exists_leftAdjoint_of_preservesCompactObjects`: left adjoints of compact-preserving
  cocontinuous linear functors exist.
* `Export.isFinitelyPresentable_iff_exists_simple_cofan`: compact objects are the finite coproducts
  of simple objects.
-/

open CategoryTheory CategoryTheory.Limits

namespace Export

universe u

variable {k : Type u} [Field k] {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]

/-- The ind-completion of a finite semisimple category is locally finitely presentable. -/
theorem isLocallyFinitelyPresentable_of_indCompletion
    (h : PrTensor.IsFiniteSemisimple k M) : IsLocallyFinitelyPresentable.{u} M := by
  obtain ⟨hab, hM⟩ := BraidedDualizability.Closure.exists_isIndFiniteSemisimple h
  let := hab.abelian
  exact Canon.IsIndFiniteSemisimple.isLocallyFinitelyPresentable k

variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]

/-- A cocontinuous linear functor between ind-completions of finite semisimple categories that
preserves compact objects has a left adjoint. -/
theorem exists_leftAdjoint_of_preservesCompactObjects (hM : PrTensor.IsFiniteSemisimple k M)
    (hN : PrTensor.IsFiniteSemisimple k N) (F : M ⥤ N) [F.Additive] [F.Linear k]
    [PreservesColimitsOfSize.{u, u} F] (hF : PrTensor.PreservesCompactObjects F) :
    F.IsRightAdjoint := by
  obtain ⟨haM, hM'⟩ := BraidedDualizability.Closure.exists_isIndFiniteSemisimple hM
  obtain ⟨haN, hN'⟩ := BraidedDualizability.Closure.exists_isIndFiniteSemisimple hN
  let := haM.abelian
  let := haN.abelian
  exact Canon.IsIndFiniteSemisimple.isRightAdjoint k F hF

/-- In the ind-completion of a finite semisimple category the compact objects are the finite
coproducts of simple objects. -/
theorem isFinitelyPresentable_iff_exists_simple_cofan (hM : PrTensor.IsFiniteSemisimple k M)
    (X : M) : IsFinitelyPresentable.{u} X ↔
      ∃ (ι : Type u) (_ : Finite ι) (f : ι → M) (c : Cofan f),
        (∀ i, Simple (f i)) ∧ Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ X) := by
  obtain ⟨hab, hM'⟩ := BraidedDualizability.Closure.exists_isIndFiniteSemisimple hM
  let := hab.abelian
  exact Canon.IsIndFiniteSemisimple.isFinitelyPresentable_iff_exists_cofan k X

/-- In the ind-completion of a finite semisimple category the compact objects are the finite
biproducts of simple objects. -/
theorem isFinitelyPresentable_iff_exists_simple_bicone (hM : PrTensor.IsFiniteSemisimple k M)
    (X : M) : IsFinitelyPresentable.{u} X ↔
      ∃ (n : ℕ) (f : Fin n → M) (b : Bicone f),
        (∀ i, Simple (f i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ X) := by
  obtain ⟨hab, -⟩ := BraidedDualizability.Closure.exists_isIndFiniteSemisimple hM
  let := hab.abelian
  rw [isFinitelyPresentable_iff_exists_simple_cofan hM]
  constructor
  · rintro ⟨ι, hι, f, c, hf, ⟨hc⟩, ⟨e⟩⟩
    obtain ⟨n, ⟨σ⟩⟩ := Finite.exists_equiv_fin ι
    let := Fintype.ofFinite ι
    let b := Bicone.ofColimitCocone hc
    exact ⟨n, f ∘ σ.symm, b.whisker σ.symm, fun i ↦ hf _,
      ⟨(b.whiskerIsBilimitIff σ.symm).symm (biconeIsBilimitOfColimitCoconeOfIsColimit hc)⟩, ⟨e⟩⟩
  · rintro ⟨n, f, b, hf, ⟨hb⟩, ⟨e⟩⟩
    exact ⟨ULift.{u} (Fin n), inferInstance, f ∘ Equiv.ulift, (b.whisker Equiv.ulift).toCocone,
      fun i ↦ hf _, ⟨((b.whiskerIsBilimitIff Equiv.ulift).symm hb).isColimit⟩, ⟨e⟩⟩

end Export
