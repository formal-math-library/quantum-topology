import Canon.Lemmas.Checks.PointedMorita.Objects
import Canon.Lemmas.Checks.Proofs.PointedMorita.CompletionCells

/-!
# The k-morphisms of a Morita category are iterated bimodules

A Morita category is a completion, but the completion adds no `k`-morphisms: every `k`-morphism is
given by a composite algebra, that is by a bimodule between bimodules, and so on, down to algebras
with `n` compatible multiplications.

## Main results

* `Checks.PointedMorita.exists_isComposite_isCellOf`
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat HigherCat FactorizationHomology
open ComparisonTheorems.TCPresentation StrongArrows

namespace Checks.PointedMorita

variable {m n : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} {Y B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)}
  {ι : Y ⟶ rowsAmbient 𝒱 n} {i : Y ⋙ underlyingSegal (n + 1 + m) ⟶ B}

/-- Every `k`-morphism of the Morita category is given by a composite algebra in the row at
`(0, …, 0)`. -/
theorem exists_isComposite_isCellOf (hι : IsAlgRowsEmbedding π ι)
    (hi : IsCompletion (i.app (1 : ℕ))) (k : ℕ)
    (f : ((B.obj (1 : ℕ)).obj (op (flagIndex (n + 1 + m) k))) _⦋0⦌) :
    ∃ X, DeltaAlg.IsComposite (deltaPower.proj (π.app (op (zeroIndex m))) n (1 : ℕ)) _ X ∧
      IsCellOf (K := flagIndex (n + 1 + m) k) ι i (X ≫ evalOne _ n) f := by
  obtain ⟨z, hz⟩ := hi.exists_mk_eq_flagIndex k f
  obtain ⟨G, hG⟩ := (exists_cell_iff (k := (1 : ℕ)) (K := flagIndex (n + 1 + m) k) hι _).1
    ⟨(((underlyingSegalCounit (n + 1 + m)).app (Y.obj (1 : ℕ))).app _).app _ z, rfl⟩
  obtain ⟨c, hc, e⟩ := exists_degenerate_eq
    (G.app _ (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)))
  exact ⟨c, hc, z, firstAlgebra_eq hG e, hz⟩

end Checks.PointedMorita
