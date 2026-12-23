/-
Semisimple four-dimensional field theories are invariants of stable diffeomorphism: assembly.
-/
import Canon.Bordism.StablyDiffeomorphic.Proofs.PositiveSemisimple
import Canon.Bordism.StablyDiffeomorphic.Proofs.Puncture.Dualizable
import Canon.Bordism.StablyDiffeomorphic.Proofs.SemisimpleInvariance
import Canon.Bordism.StablyDiffeomorphic.Statements
import Canon.Lemmas.HandleCalculus.CompletedMonoidal.Structure

/-!
# Stable diffeomorphism invariance of semisimple theories

* `BordismB.TQFT.map_eq_of_isStablyDiffeomorphic_proved`: a semisimple theory has the same value
  on stably diffeomorphic connected bordisms, and unitary theories over `ℂ` and restrictions of
  once-extended theories are semisimple.
-/

open CategoryTheory

universe u

namespace BordismB

namespace TQFT

/-- **Stable diffeomorphism invariance of semisimple theories.**

Route: (1) is `BordismB.TQFT.map_eq_of_isStablyDiffeomorphic_of_hasSemisimpleFusionAlgebra` and
departs from the source, which splits the theory into indecomposable ones by a theorem of Sawin,
multiplicative under connected sums, and shows with the window element of the fusion algebra and a
diffeomorphism read off handle diagrams that their values on `S² × S²` are invertible.  Here nothing
is split and no handle diagram is used: `S² × S²` without two balls is cut into two pieces round
tubes (`BordismB.exists_isTwicePunctured_of_isTwoTubeModel`).  As the fusion algebra has no
nilpotent elements, it acts bijectively
(`BordismB.TQFT.exists_bijective_twicePunctured_sphereProduct`), so sums with `S² × S²` cancel on
punctures (`BordismB.TQFT.map_puncture_eq_of_isStabilisation`).  (2a) is
`BordismB.TQFT.IsPositiveUnitary.isSemisimple`: the round models of `S³` and `S² × S¹` give commutative
Frobenius algebras, and in place of the cited theorem that such algebras with a positive form are
`C*`-algebras stands `BordismB.HandleCalculus.RoundAlgebra.isSemisimpleRing_of_separating`, as the
product after the coproduct is injective.  (2b) departs from the source, which cites that theories
with these targets factor through the finite semisimple categories and reads both algebras as
endomorphism algebras there.  Here the pair of pants is a puncture of either piece of a cut of `S³`
or `S² × S¹`, so multiplication by an element acts through the endomorphisms of a 1-cell from the
unit to the value of the cutting surface
(`BordismB.TQFT.HandleCalculus.product_eq_zero_of_isRestrictionOf`); surfaces are fully dualizable
(`HandleCalculus.isFullyDualizableObject_closedManifold`), so these endomorphisms have generalised
inverses (`HandleCalculus.DualIf.exists_genInverse_alg2`,
`HandleCalculus.DualIf.exists_genInverse_completed`) and the algebras are reduced, hence semisimple
(`BordismB.TQFT.isSemisimple_of_alg2`, `BordismB.TQFT.isSemisimple_of_completed`).  The bicategory
of completed linear categories is `HandleCalculus.CompletedTensor.nonempty_completedSymMonBicat`. -/
theorem map_eq_of_isStablyDiffeomorphic_proved :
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
  ⟨fun _ _ Z h _ _ W W' _ _ hs =>
      map_eq_of_isStablyDiffeomorphic_of_hasSemisimpleFusionAlgebra Z h.2 W W' hs,
    fun _ _ hu => hu.isSemisimple,
    fun k _ => ⟨fun _ hZ => isSemisimple_of_alg2 hZ,
      HandleCalculus.CompletedTensor.nonempty_completedSymMonBicat k,
      fun V _ hZ => isSemisimple_of_completed V hZ⟩⟩

end TQFT

end BordismB
