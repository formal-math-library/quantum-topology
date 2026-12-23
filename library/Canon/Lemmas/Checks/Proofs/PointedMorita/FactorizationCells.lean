import Canon.Lemmas.Checks.PointedMorita.Cells
import Canon.Lemmas.Checks.PointedMorita.Presentations
import Canon.Lemmas.Checks.Proofs.PointedMorita.FlagAlgebras
import Canon.Lemmas.Checks.Proofs.PointedMorita.FlagNeighbourhoods

/-!
# Constructible factorization algebras are k-morphisms of the pointed Morita category

The pointed Morita category of a symmetric monoidal `(∞, 1 + m)`-category `S` has algebras with `n`
compatible multiplications as objects, pointed bimodules as 1-morphisms, pointed bimodules between
bimodules as 2-morphisms, and so on.  For `k ≤ n` every factorization algebra on `ℝⁿ` that is
constructible for the flag of the subspaces on which the first `r` coordinates vanish, `r ≤ k`, gives a
`k`-morphism: its values on the boxes that meet the subspace of codimension `r`, and none of the smaller
ones, are the `r`-morphisms in the boundary.

## Main definitions and results

* `HigherCat.PointedPresentation.IsCell`: a `k`-morphism is given by a factorization algebra.
* `HigherCat.PointedPresentation.exists_isCell`
* `HigherCat.IsPointedMoritaGamma.exists_isCell`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite
open InfinityCat FactorizationHomology Topology Checks.PointedMorita

namespace HigherCat

variable {m n k : ℕ} {S : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + m)}
  {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)}

/-- The `k`-morphism `f` of the pointed Morita category `B` of `S` *is the factorization algebra* `F`
on `ℝⁿ`, with the flag of the subspaces on which the first `r` coordinates vanish, `r ≤ k`, if `f` is
given by an algebra `M` in the pointed objects of `S` that has the same values as `F` on all flag grids of
boxes, naturally in the grid.  The values of `F` are pointed by the inclusions of the empty set: `F'` is
the lift of `F` to the pointed objects. -/
def PointedPresentation.IsCell (P : PointedPresentation S n B) (k : ℕ)
    (F : nerve (OpenFam (ULift.{u} (Fin n → ℝ))) ⟶ P.values.total)
    (f : ((B.obj (1 : ℕ)).obj (op (flagIndex (n + 1 + m) k))) _⦋0⦌) : Prop :=
  ∃ (M : nerve (Globular.{u} (flagIndex n k)) ⟶ P.pointedRows.obj (op (zeroIndex m)))
    (F' : nerve (OpenFam (ULift.{u} (Fin n → ℝ))) ⟶ P.pointedRows.obj (op (zeroIndex m))),
    IsCellOf P.embedding P.completion (nerveMap (toGlobular (flagIndex n k)) ≫ M) f ∧
      IsOperadMap (OpenFam.proj _) (P.pointedProj.app (op (zeroIndex m))) F' ∧
        F' ≫ P.forget.app (op (zeroIndex m)) = F ∧
          AreNaturallyEquivalentOver (P.pointedProj.app (op (zeroIndex m)))
            (nerveMap (FlagGrid.toBase : CubeFlagGrid.{u} n k ⥤ _) ≫ M)
            (nerveMap FlagGrid.toFam ≫ F')

/-- Every factorization algebra on `ℝⁿ` that is constructible for the flag is a `k`-morphism of the
pointed Morita category. -/
theorem PointedPresentation.exists_isCell (P : PointedPresentation S n B) (hk : k ≤ n)
    {F : nerve (OpenFam (ULift.{u} (Fin n → ℝ))) ⟶ P.values.total}
    (hF : IsFlagConstructible k P.values F) : ∃ f, P.IsCell k F f := by
  have h := P.isPointedMoritaRows
  obtain ⟨X, F', hX, hE⟩ := (h.1 _).exists_isComposite_of_isFlagConstructible
    P.values.isSymmetricMonoidal h.2.1 hF
  obtain ⟨f, hf⟩ := exists_isCellOf (K := flagIndex (n + 1 + m) k) P.isAlgRowsEmbedding P.completion
    (fun i hi => if_neg (hk.trans hi).not_gt) (X := X) hX
  exact ⟨f, X ≫ evalOne _ n, F', hf, hE⟩

/-- **For `k ≤ n` the constructible factorization algebras on `ℝⁿ`, stratified by the flag of the
subspaces on which the first `r ≤ k` coordinates vanish, are `k`-morphisms of the pointed Morita
category of `S`.** -/
theorem IsPointedMoritaGamma.exists_isCell (h : IsPointedMoritaGamma S n B) (hk : k ≤ n) {F}
    (hF : IsConstructibleFactorizationAlgebra (n + 1) (flagStrata n k) h.presentation.values F) :
    ∃ f, h.presentation.IsCell k F f :=
  h.presentation.exists_isCell hk (isFlagConstructible_of_isConstructible hk hF)

end HigherCat
