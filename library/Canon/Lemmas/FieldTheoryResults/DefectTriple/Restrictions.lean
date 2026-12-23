/-
Restriction of algebras along plain cubes, marked slices and collars.
-/
import Canon.ChainFactorization.CollarAlgebra
import Canon.ChainFactorization.MarkedCubes
import Canon.Lemmas.ChainFactorization.CubeMonoidalMaps
import Canon.Lemmas.InfinityCat.FunTensorRestriction

/-!
# Restrictions of algebras over disks with a marked subspace

Restriction along a symmetric monoidal map exists as a functor between the ∞-categories of
symmetric monoidal functors.  So an algebra over disks with a marked subspace restricts to an
algebra over `n`-cubes and to one over `d`-cubes, and a functor on framed manifolds to an
algebra over the `(d + 1)`-cubes of the collar.

## Main results

* `FieldTheoryResults.DefectTriple.exists_isRestrictionAlong`: restriction along a symmetric monoidal map.
* `FieldTheoryResults.DefectTriple.exists_isRestrictionAlong_plainCubes`,
  `FieldTheoryResults.DefectTriple.exists_isRestrictionAlong_markedSlices`,
  `FieldTheoryResults.DefectTriple.exists_isRestrictionAlong_collarCubes`: the three restrictions.
-/

open CategoryTheory Simplicial MonoidalCategory InfinityCat FactorizationHomology
open ChainFactorization SSet

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- Precomposition with a symmetric monoidal map is a restriction functor between the
∞-categories of symmetric monoidal functors. -/
theorem exists_isRestrictionAlong {C D V : SSet.{1}} {p : C ⟶ NFin.{1}} {p' : D ⟶ NFin.{1}}
    {f : C ⟶ D} (hf : IsSymMonFunctor p p' f) (q : V ⟶ NFin.{1}) :
    ∃ R : (FunTensor p' q : SSet.{1}) ⟶ (FunTensor p q : SSet.{1}),
      IsRestrictionAlong p p' q f R :=
  ⟨Subcomplex.lift ((FunTensor p' q).ι ≫ (MonoidalClosed.pre f).app V)
    (range_pre_le_funTensor hf q), Subcomplex.lift_ι _ _⟩

variable (d n : ℕ) {V : SSet.{1}} (q : V ⟶ NFin.{1})

/-- An algebra over disks with a marked subspace restricts to an algebra over the plain
`n`-cubes. -/
theorem exists_isRestrictionAlong_plainCubes :
    ∃ R, IsRestrictionAlong (cubeFamilies.proj.{1} n) (markedDiskOp.proj d n) q (plainCubes d n)
      R :=
  exists_isRestrictionAlong (isSymMonFunctor_plainCubes d n) q

variable {d n}

/-- An algebra over disks with a marked subspace restricts to an algebra over the slices of the
marked cubes. -/
theorem exists_isRestrictionAlong_markedSlices (h : d ≤ n) :
    ∃ R, IsRestrictionAlong (cubeFamilies.proj.{1} d) (markedDiskOp.proj d n) q (markedSlices h)
      R :=
  exists_isRestrictionAlong (isSymMonFunctor_markedSlices h) q

/-- A symmetric monoidal functor on framed manifolds restricts to an algebra over the cubes of
the collar of the subspace. -/
theorem exists_isRestrictionAlong_collarCubes (h : d ≤ n) :
    ∃ R, IsRestrictionAlong (cubeFamilies.proj.{1} (d + 1)) (FrOp.proj.{1} n) q (collarCubes h)
      R :=
  exists_isRestrictionAlong (isSymMonFunctor_collarCubes h) q

end FieldTheoryResults.DefectTriple

end
