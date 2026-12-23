import Canon.DerivedGeometry.PolynomialTheory
import Mathlib.RingTheory.Kaehler.Polynomial

/-!
# The free module of differentials of a polynomial algebra

The functor `DerivedGeometry.PolynomialModuleCat.differentials` takes a polynomial algebra `R` to
the pair of `R` and its module of Kähler differentials.

## Main results

* `DerivedGeometry.PolynomialModuleCat.exists_kaehlerDifferential_equiv`
-/

universe u

open CategoryTheory MvPolynomial KaehlerDifferential

namespace DerivedGeometry.PolynomialModuleCat

/-- **The pair of a polynomial algebra and its differentials**: the free module of `differentials`
at `R` is the module of Kähler differentials of `R` over `k`, with the differentials of the
variables as its basis, and a map of algebras `f` acts on it by `d p ↦ d (f p)`. -/
theorem exists_kaehlerDifferential_equiv (k : Type u) [CommRing k] :
    ∃ e : ∀ R : PolynomialAlgebraCat k, Ω[R.Ring⁄k] ≃ₗ[R.Ring]
        (Fin ((differentials k).obj R).rank → R.Ring),
      (∀ R i, e R (D k R.Ring (X i)) = Pi.single i 1) ∧
      ∀ (R S : PolynomialAlgebraCat k) (f : R.Ring →ₐ[k] S.Ring) (p : R.Ring),
        e S (D k S.Ring (f p)) = Matrix.vecMul (f ∘ e R (D k R.Ring p))
          ((differentials k).map (X := R) (Y := S) f).matrix := by
  classical
  have key (R : PolynomialAlgebraCat k) (p : R.Ring) (i : Fin R.arity) :
      (mvPolynomialBasis k (Fin R.arity)).equivFun (D k R.Ring p) i = pderiv i p :=
    mvPolynomialBasis_repr_apply k _ p i
  refine ⟨fun R => (mvPolynomialBasis k (Fin R.arity)).equivFun, fun R i => funext fun j => ?_,
    fun R S f p => funext fun j => ?_⟩
  · exact (key R _ j).trans ((pderiv_X j i).trans (Pi.single_comm j 1 i))
  · refine (key S _ j).trans ((pderiv_algHom_apply f j p).trans ?_)
    exact Finset.sum_congr rfl fun l _ => congrArg (fun q => f q * _) (key R p l).symm

end DerivedGeometry.PolynomialModuleCat
