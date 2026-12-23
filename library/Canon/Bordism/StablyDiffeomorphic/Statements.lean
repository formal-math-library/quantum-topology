/-
Semisimple four-dimensional field theories are invariants of stable diffeomorphism.
-/
import Canon.Bordism.SemisimpleFusionAlgebra
import Canon.Bordism.StablyDiffeomorphic
import Canon.Bordism.UnitaryTQFT.Positive
import Canon.HandleCalculus.CompletedTensor
import Canon.HandleCalculus.ExtendedRestriction
import Canon.Morita.SymmetricMonoidal
import Mathlib.Analysis.Complex.Basic

/-!
# Stable diffeomorphism invariance of semisimple theories

* `BordismB.TQFT.map_eq_of_isStablyDiffeomorphic`: a semisimple theory has the same value on two
  connected bordisms which are `S² × S²`-stably diffeomorphic, and unitary theories over `ℂ` and
  restrictions of once-extended theories are semisimple.
-/

open CategoryTheory

universe u

namespace BordismB

namespace TQFT

/-- **Stable diffeomorphism invariance of semisimple theories.**  The theories of (2a) are exactly
the symmetric monoidal functors to Hilbert spaces and linear maps which preserve the adjoints
(`BordismB.TQFT.isPositiveUnitary_iff_exists_hilb`), and (2b) holds for the finite-dimensional
algebras as well (`BordismB.TQFT.isSemisimple_of_finiteAlgebras`).

(1) Let `Z` be an oriented field theory of dimension four over a field `k` whose algebras
`Z(S³)` and `Z(S² × S¹)` are semisimple.  If two connected compact oriented bordisms `W`, `W'`
between the same closed 3-manifolds (two closed 4-manifolds, if these are empty) become
diffeomorphic after connected sum with the same number of copies of `S² × S²` in their interiors,
then `Z(W) = Z(W')`.  The unit of `Z(S² × S¹)` is the vector of `D³ × S¹`; in some semisimple
theory the vector of `D² × S²` is another one (`BordismB.TQFT.exists_isSemisimple_and_unit_ne`).

(2a) Over `ℂ` a unitary theory is semisimple: here each space `Z(S)` has a positive definite
hermitian form and the bordism with the opposite orientation goes to the adjoint.

(2b) A theory is semisimple when it is the restriction to the endomorphisms of the empty surface of
a once-extended oriented theory with values in the Morita bicategory of algebras, or in the
bicategory of Cauchy complete linear categories with the completed tensor product, and such a
structure exists.

Convention: semisimple is the source's (pp. 6-9): the fusion algebra has product m₂ × S¹, where m₂ is a 3-ball less two balls, and unit D³ × S¹. Pants × S² with unit D² × S² is another algebra, not the theorem's. (2a) asks no tensor law of the forms and (2b) algebras of any dimension: both claim more.

Catalogue: qt-thm-w-stable-diffeomorphism-invariance-of-semisimple-o
First proved or stated (we believe): Reutter (2020), Semisimple 4-dimensional topological field theories cannot detect exotic smooth structure.
See more: reutter-semisimple-4-dimensional p.7 -/
theorem map_eq_of_isStablyDiffeomorphic :
    (∀ (k : Type u) [Field k] (Z : TQFT 3 (ModuleCat.{u} k)), Z.IsSemisimple →
      ∀ (A B : ClosedOrientedManifold 3) (W W' : BordismB A B) [ConnectedSpace W.carrier]
        [ConnectedSpace W'.carrier], W.IsStablyDiffeomorphic W' →
          Z.map (Hom.mk W : A ⟶ B) = Z.map (Hom.mk W' : A ⟶ B)) ∧
    (∀ (Z : TQFT 3 (ModuleCat.{0} ℂ))
      (h : ∀ S : ClosedOrientedManifold 3, Z.obj S →ₗ⋆[ℂ] Z.obj S →ₗ[ℂ] ℂ),
      Z.IsPositiveUnitary h → Z.IsSemisimple) ∧
    ∀ (k : Type u) [Field k],
      (∀ Z : TQFT 3 (ModuleCat.{u} k),
        HandleCalculus.IsOnceExtendable Z (Morita.Alg2.symMonBicat.{u} (k := k)) → Z.IsSemisimple) ∧
      Nonempty (HandleCalculus.CompletedTensor.CompletedSymMonBicat k) ∧
      ∀ (V : HandleCalculus.CompletedTensor.CompletedSymMonBicat k) (Z : TQFT 3 (ModuleCat.{u} k)),
        HandleCalculus.IsOnceExtendable Z V.toSymMonBicat → Z.IsSemisimple :=
  sorry

end TQFT

end BordismB
