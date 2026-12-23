import Canon.HigherCat.ModelObject.Proofs.UniversalPart
import Canon.FurtherNotions.FullyDualizable.Statements

/-!
# Fully dualizable objects form the essential image of the universal part with duals: proof

A proof of `ComparisonTheorems.FullyDualizable.nonempty_universalPart_and_mem_fullyDualizableSpace_iff`,
from the universal part with duals in a model of (∞,n)-categories.
-/

universe u

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.SymmMonoidalObject

namespace ComparisonTheorems.FullyDualizable

/-- A symmetric monoidal (∞,n)-category formed in a model has a universal part with duals, and the
objects in its essential image are the fully dualizable ones.

Route: the source only sketches the argument. The object `D` is rectified by a symmetric monoidal
complete n-fold Segal space, the universal part with duals of that one
(`CobordismLurie.DualizablePart.exists_universalPart`) is carried to the model in
`HigherCat.SymmMonoidalObject.exists_universalPart_of_isModel`, and
`HigherCat.SymmMonoidalObject.mem_fullyDualizableSpace_iff_of_factor` compares the objects. -/
theorem nonempty_universalPart_and_mem_fullyDualizableSpace_iff_proved {n : ℕ}
    (CSS : SSet.NerveLocalization (InftyNCat.{u} n) (levelwiseWeakEquivalences n))
    {C : SSet.{u + 1}} (e : CSS.obj ⟶ C) (he : InfinityCat.IsEquivalence e)
    (D : SymmMonoidalObject C) :
    Nonempty (UniversalPart (CSS.loc ≫ e) ⟨CSS, e, he, rfl⟩ D) ∧
      ∀ v : (objectSpace (CSS.loc ≫ e) D) _⦋0⦌,
        v ∈ (fullyDualizableSpace (CSS.loc ≫ e) ⟨CSS, e, he, rfl⟩ D).obj (op ⦋0⦌) ↔
          IsFullyDualizable (CSS.loc ≫ e) ⟨CSS, e, he, rfl⟩ D v := by
  obtain ⟨E, i, hE, hd, h, -⟩ := exists_universalPart_of_isModel ⟨CSS, e, he, rfl⟩ D
  let P : UniversalPart (CSS.loc ≫ e) ⟨CSS, e, he, rfl⟩ D :=
    ⟨E, hE, hd, i, fun A hA hAd F => (h A hA hAd F).1, fun A hA hAd F => (h A hA hAd F).2⟩
  have hP (P : UniversalPart (CSS.loc ≫ e) ⟨CSS, e, he, rfl⟩ D) :=
    mem_fullyDualizableSpace_iff_of_factor ⟨CSS, e, he, rfl⟩ P.isSymmetricMonoidal P.hasDuals
      P.functor P.exists_factor
  exact ⟨⟨P⟩, fun v => ⟨fun hv => ⟨P, (hP P v).1 hv⟩, fun ⟨Q, hv⟩ => (hP Q v).2 hv⟩⟩

end ComparisonTheorems.FullyDualizable
