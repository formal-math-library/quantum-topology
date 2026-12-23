import Canon.Bridge.Proofs.InfinityCat.DoubleDual.FibrewiseExistence
import Canon.InfinityCat.IndSymmetricMonoidal

/-!
# Existence of symmetric monoidal Ind-completions

The fibres of a small symmetric monoidal ∞-category over pointed finite sets are small, so it has
a fibrewise Ind-completion, and that is a symmetric monoidal extension to the Ind-completion.

See more: Lurie, *Higher algebra*, Corollary 4.8.1.14.

## Main results

* `InfinityCat.exists_isIndExtension`: existence.
-/

universe w u

open CategoryTheory SSet Simplicial

namespace InfinityCat

/-- A small symmetric monoidal ∞-category has a symmetric monoidal Ind-completion whose tensor
product preserves small filtered colimits in each variable. -/
theorem exists_isIndExtension (C₀ : SymmetricMonoidalInfinityCategory.{max u (w + 1)})
    (hC : ∀ n, Small.{w} (C₀.total.obj n)) :
    ∃ (A : SymmetricMonoidalInfinityCategory.{max u (w + 1)}) (j : C₀.total ⟶ A.total),
      C₀.IsIndExtension.{w} A j := by
  have := C₀.isSymmetricMonoidal.1.1
  obtain ⟨Z, q, i, hi⟩ := exists_isFibrewiseIndCompletion.{w, u}
    C₀.isSymmetricMonoidal.1 fun s =>
      ⟨(fibre C₀.proj s : SSet.{max u (w + 1)}), fun n =>
        have := hC n
        small_of_injective.{w} Subtype.val_injective,
        𝟙 _, isEquivalence_of_isIso _⟩
  exact ⟨⟨Z, q, hi.isSymmetricMonoidal C₀.isSymmetricMonoidal⟩, i, hi.isIndExtension⟩

end InfinityCat
