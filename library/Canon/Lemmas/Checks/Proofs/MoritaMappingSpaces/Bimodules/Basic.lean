import Canon.HigherCat.AlgGamma
import Canon.HigherCat.MappingSpace
import Canon.HigherCat.MoritaCell
import Canon.HigherCat.MoritaObject
import Canon.InfinityCat.DeltaEndpoint
import Canon.Lemmas.HigherCat.Proofs.IteratedAlgebra.CutProduct

/-!
# Bimodules with their remaining tensor products

Let `p` be an infinity-category with `m + 1` compatible tensor products and let `A` and `B` be
algebras in it.  The bimodules between `A` and `B`, for the first tensor product, have `m`
compatible tensor products: over an object `J` of `Δᵐ` lie the bimodules between the families
`A (-, J)` and `B (-, J)` of algebras for the first tensor product.

## Main definitions

* `Checks.MoritaMapping.deltaBimodules p A B`: the bimodules between `A` and `B`, with the map
  `Checks.MoritaMapping.deltaBimodules.proj p A B` to the nerve of the opposite of `Δᵐ`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open HigherCat InfinityCat

noncomputable section

namespace Checks.MoritaMapping

/-- The objects over the interval `[1]`. -/
abbrev interval : SSet.{u} :=
  NDelta.over.{u} fun _ : Fin 1 => ⦋1⦌

/-- The map sending an object over the interval and an object `J` of `Δᵐ` to the object of `Δᵐ⁺¹`
with the former as its first coordinate and `J` as the others. -/
def intervalBase (m : ℕ) : interval.{u} ⊗ NDelta.{u} m ⟶ NDelta.{u} (m + 1) :=
  NDelta.overProj.{u} _ ▷ NDelta.{u} m ≫ inv (NDelta.split.{u} m)

variable {m : ℕ} {C : SSet.{u}}

/-- The bimodules between the algebras `A` and `B` for the first of `m + 1` compatible tensor
products, with the `m` others.  A simplex is a simplex `σ` of the nerve of the opposite of `Δᵐ`
with a family of maps from the objects over the interval to `C`, which lies over `σ`, is given by
`A (-, σ)` and `B (-, σ)` at the two ends, and consists of bimodules. -/
def deltaBimodules (p : C ⟶ NDelta.{u} (m + 1)) (A B : NDelta.{u} (m + 1) ⟶ C) :
    ((ihom interval.{u}).obj C ⊗ NDelta.{u} m).Subcomplex :=
  eqLocus (fst _ _ ≫ (ihom interval.{u}).map p)
      (snd _ _ ≫ MonoidalClosed.curry (intervalBase.{u} m)) ⊓
    eqLocus (fst _ _ ≫ (MonoidalClosed.pre (NDelta.endpoint.{u} 0)).app C)
      (snd _ _ ≫ MonoidalClosed.curry (inv (NDelta.split.{u} m) ≫ A)) ⊓
    eqLocus (fst _ _ ≫ (MonoidalClosed.pre (NDelta.endpoint.{u} 1)).app C)
      (snd _ _ ≫ MonoidalClosed.curry (inv (NDelta.split.{u} m) ≫ B)) ⊓
    (fullSubcomplex ((ihom interval.{u}).obj C)
      {x | ∀ e : interval.{u} _⦋1⦌, NDelta.IsInertEdge ((NDelta.overProj.{u} _).app _ e) →
        IsCoCartesianEdge p (((homVertexEquiv _ C).symm x).app _ e)}).preimage (fst _ _)

/-- The projection of the bimodules between two algebras to the nerve of the opposite of `Δᵐ`. -/
def deltaBimodules.proj (p : C ⟶ NDelta.{u} (m + 1)) (A B : NDelta.{u} (m + 1) ⟶ C) :
    (deltaBimodules p A B : SSet.{u}) ⟶ NDelta.{u} m :=
  (deltaBimodules p A B).ι ≫ snd _ _

end Checks.MoritaMapping

end
