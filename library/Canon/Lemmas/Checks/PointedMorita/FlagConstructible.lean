import Canon.FactorizationHomology.LocallyConstant
import Canon.Lemmas.Checks.PointedMorita.FlagGrids

/-!
# Factorization algebras that are constructible for a flag of subspaces

The space `ℝⁿ` carries the flag of the subspaces on which the first `r` coordinates vanish, for
`r ≤ k`.  A factorization algebra is constructible for this flag if the inclusion of an open box in
another one that meets the same subspaces goes to an equivalence.

## Main definitions

* `FactorizationHomology.flagSubspace`: the subspace on which the first `r` coordinates vanish.
* `FactorizationHomology.IsFlagConstructible`: the factorization algebras constructible for the
  flag.
* `FactorizationHomology.flagIndex`: the shape `([1], …, [1], [0], …, [0])` of a `k`-morphism.
* `FactorizationHomology.CubeFlagGrid`: the flag grids of this shape in the cube.
-/

universe u

open CategoryTheory Opposite Simplicial TopologicalSpace InfinityCat

noncomputable section

namespace FactorizationHomology

variable {n : ℕ}

/-- The subspace of `ℝⁿ` on which the first `r` coordinates vanish. -/
def flagSubspace (n r : ℕ) : Set (ULift.{u} (Fin n → ℝ)) :=
  {x | ∀ d : Fin n, (d : ℕ) < r → x.down d = 0}

/-- An open subset of `ℝⁿ` is an *open box* if it is a product of bounded open intervals that are
not empty. -/
def IsOpenBox (U : Opens (ULift.{u} (Fin n → ℝ))) : Prop :=
  ∃ lo hi : Fin n → ℝ, (∀ d, lo d < hi d) ∧
    (U : Set (ULift.{u} (Fin n → ℝ))) = ULift.down ⁻¹' Set.univ.pi fun d => Set.Ioo (lo d) (hi d)

/-- A factorization algebra `F` on `ℝⁿ` is *constructible for the flag* of the subspaces on which
the first `r` coordinates vanish, `r ≤ k`, if `F(U) → F(W)` is an equivalence for all open boxes
`U ≤ W` that meet the same subspaces of the flag. -/
def IsFlagConstructible (k : ℕ) (C : SymmetricMonoidalInfinityCategory.{u})
    (F : nerve (OpenFam (ULift.{u} (Fin n → ℝ))) ⟶ C.total) : Prop :=
  IsFactorizationAlgebra C F ∧
    ∀ (U W : Opens (ULift.{u} (Fin n → ℝ))) (h : U ≤ W), IsOpenBox U → IsOpenBox W →
      (∀ r ≤ k, ((U : Set _) ∩ flagSubspace n r).Nonempty ↔
        ((W : Set _) ∩ flagSubspace n r).Nonempty) →
        IsInvertibleEdge
          (SSet.Edge.mk' (F.app (op ⦋1⦌) (ComposableArrows.mk₁ (OpenFam.single.map (homOfLE h)))))

/-- The shape of a `k`-morphism: `([1], …, [1], [0], …, [0])`, with `k` entries `[1]`. -/
def flagIndex (n k : ℕ) : Fin n → SimplexCategory :=
  fun d => if (d : ℕ) < k then ⦋1⦌ else ⦋0⦌

/-- The upper ends of the intervals to which the flag grids in the cube are subordinate. -/
def flagUpper (n k : ℕ) (d : Fin n) (j : Fin ((flagIndex n k d).len + 1)) : ℝ :=
  if (d : ℕ) < k then j else 1

/-- The flag grids in the cube `(-1, 1)ⁿ`: as far as the first constant direction, the ends of the
intervals in one of the first `k` directions lie in `(-1, 0)` or `(0, 1)`. -/
abbrev CubeFlagGrid (n k : ℕ) : Type u :=
  FlagGrid.{u} (flagIndex n k) (fun _ j => (j : ℝ) - 1) (flagUpper n k)

end FactorizationHomology
