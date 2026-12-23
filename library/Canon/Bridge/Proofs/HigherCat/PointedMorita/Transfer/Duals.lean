import Canon.Bridge.Proofs.HigherCat.PointedMorita.Transfer.DualsZigzags

/-!
# Duals of algebras

In the delooping of the Morita diagram of a symmetric monoidal quasicategory with good relative
tensor products every algebra has, up to paths, both adjoints: its reversal in the first
direction of multiplication, with the cap and the cup.

## Main results

* `HigherCat.Bridge.admitsAdjointCells_deloopingSpace_moritaGamma`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

/-- Algebras have duals as soon as the snakes beside straight strands are composite. -/
theorem admitsAdjointCells_deloopingSpace_moritaGamma
    (S : Canon.SymmetricMonoidalQuasicategory.{u}) {n : ℕ} (hn : 1 ≤ n)
    (hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn n))
    (hzig : ∀ f : ZeroAlgebra S n, HasCompositeZigzags hn f) :
    AdmitsAdjointCells ((deloopingSpace (ofGammaSpace (S.moritaGamma n))).cells 1) :=
  admitsAdjointCells_of_deloopingPlane _
    (fun p k => (isNUpleSegal_moritaGamma S hn hgood p).kanComplex_obj 0 k.unop)
    fun f => hasAdjointCells_moritaPlane_of_composite hn hgood (hzig f)

end HigherCat.Bridge
