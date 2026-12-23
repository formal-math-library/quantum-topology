import Canon.Lemmas.FurtherTheorems.PointedHopf.ExtFinite
import Canon.Lemmas.FurtherTheorems.PointedHopf.Quotient
import Canon.FurtherTheorems.PointedHopf.Statements

/-!
# Proof of finite generation of the cohomology of `u(D, λ, μ)`

The quotient of `u(D, λ, μ)` by the central group-like elements on which all characters of the datum
are one is a quotient of a linked algebra over a lattice by a regular family of normal elements: the
powers of the root vectors and the generators of a sublattice.

The departures from the published proof are listed at
`FurtherTheorems.PointedHopf.finiteType_cohomologyAlgebra_proved`.
-/

namespace FurtherTheorems.PointedHopf

universe u

open Bialgebra
open scoped ModuleCat

/-- **The cohomology of `u(D, λ, μ)` is finitely generated**, and so is that of finitely generated
modules over it.

Route: Mastnak–Pevtsova–Schauenburg–Witherspoon pass to `μ = 0`, filter `u(D, λ, 0)` and compare
with the Nichols algebra, whose cohomology is finite over permanent cycles that the powers of the
root vectors give.  Here, by lemma: of the results of Andruskiewitsch–Schneider that they cite,
the basis of monomials in the root vectors is `Pointed.Linking.ComponentBases.linkedBasis`, with
the root vectors of `PositiveComponents` (those of the source up to scalars,
`exists_rootPower_eq`), their powers commute with the generators up to scalars by
`PositiveComponents.rootPowers`, and `u(D, λ, μ)` has finite dimension by
`PointedHopfAlgebra.moduleFinite`.  The passage to `μ = 0` is the quotient by central group-like
elements (`Pointed.exists_centralQuotient`), for which the values `u_β(μ)` have augmentation zero
(`IsRootValue.lift_one_eq_zero`).  Departures: the filtrations, their spectral sequences and the
cohomology of quantum complete intersections are replaced by a leading basis of the linked algebra
over a lattice, whose characters have finite `Ext` and in which the powers of the root vectors are
normal and regular (`PositiveComponents.regular_and_hasFiniteExt_cover`), and the permanent cycles
by the classes of these normal elements (`Pointed.hasFiniteCohomology_of_normalQuotient`).
`ExtModule.finite_of_isFiniteOver` passes to `Ext^•(k, M)`. -/
theorem finiteType_cohomologyAlgebra_proved {k Γ : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommGroup Γ] [Finite Γ] {θ : ℕ} (D : FiniteCartanDatum θ Γ k) [D.HasOddOrders]
    (h3 : ∀ i j m, D.cartan i j = -2 → m ≠ i → m ≠ j → D.component m = D.component i →
      orderOf (D.χ i (D.g i)) ≠ 3)
    (lam : D.LinkingParameters) {w : List (Fin θ)} (hw : D.IsLongestWord w)
    (μ : D.RootParameters hw) :
    Algebra.FiniteType k (CohomologyAlgebra k (PointedHopfAlgebra h3 lam μ)) ∧
      ∀ (M : ModuleCat.{u} (PointedHopfAlgebra h3 lam μ))
        [Module.Finite (PointedHopfAlgebra h3 lam μ) M],
        Module.Finite (CohomologyAlgebra k (PointedHopfAlgebra h3 lam μ))ᵐᵒᵖ
          (ExtModule (trivialModule k (PointedHopfAlgebra h3 lam μ)) M) := by
  have h := PointedHopfAlgebra.hasFiniteCohomology h3 lam μ
  refine ⟨h.finiteType, fun M _ => ?_⟩
  obtain ⟨_, χ, hχ⟩ := h
  have := PointedHopfAlgebra.moduleFinite h3 lam μ
  exact ExtModule.finite_of_isFiniteOver
    (hχ M (Module.Finite.trans (PointedHopfAlgebra h3 lam μ) M))

end FurtherTheorems.PointedHopf
