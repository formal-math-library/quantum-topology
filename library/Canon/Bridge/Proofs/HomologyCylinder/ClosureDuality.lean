/-
Cohomology and Poincaré duality of the closure of a homology cylinder.
-/
import Canon.Bridge.Proofs.AlgebraicTopology.CapDualityOther
import Canon.Bridge.Proofs.Manifold.LinkingForm.Cochain
import Canon.Lemmas.HomologyCylinder.ClosureFundamentalClass
import Canon.Lemmas.HomologyCylinder.ClosureHomology
import Canon.Lemmas.SingularCohomology.KroneckerOne

/-!
# The closure: first cohomology and duality

When the cylinder acts trivially on `H`, a homomorphism `H → ℤ` is the period homomorphism of
exactly one class of `H¹(M̂)`, and capping with a closure class is a bijection of `H²(M̂)` with
`H₁(M̂)`.

## Main results

* `HomologyCylinder.existsUnique_kronecker_closurePlus`.
* `HomologyCylinder.IsClosureClass.existsUnique_isCapProduct`,
  `HomologyCylinder.IsClosureClass.existsUnique_of_isCapProduct`.
-/

open CategoryTheory AlgebraicTopology TopManifold

noncomputable section

namespace HomologyCylinder

variable {g : ℕ} {S : Surface.OneBoundary g} {M : HomologyCylinder S}

/-- A homomorphism on `H` is the period homomorphism of exactly one class of the closure. -/
theorem existsUnique_kronecker_closurePlus (h1 : M.InJohnsonTerm 2)
    (u : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →ₗ[ℤ] ℤ) :
    ∃! U : singularCohomologyB ℤ M.Closure ℤ 1,
      ∀ h, singularCohomologyB.kronecker ℤ M.Closure ℤ 1 U (M.closurePlus h) = u h := by
  have := M.pathConnectedSpace_closure
  let e := LinearEquiv.ofBijective M.closurePlus (M.closurePlus_bijective h1)
  obtain ⟨U, hU⟩ := exists_cocycle_kronecker_eq (X := M.Closure)
    (u.toAddMonoidHom.comp e.symm.toLinearMap.toAddMonoidHom)
  have hp : ∀ h, singularCohomologyB.kronecker ℤ M.Closure ℤ 1 (Submodule.Quotient.mk U)
      (M.closurePlus h) = u h :=
    fun h => (hU _).trans (congrArg u (e.symm_apply_apply h))
  refine ⟨_, hp, fun V hV => singularCohomologyB.kronecker_one_injective ℤ M.Closure ℤ
    (LinearMap.ext fun z => ?_)⟩
  obtain ⟨h, rfl⟩ := M.closurePlus_surjective z
  exact (hV h).trans (hp h).symm

variable {w : (singularHomologyB ℤ (1 + 2)).obj (TopCat.of M.Closure)}

/-- Every class of `H²` of the closure has exactly one cap product with a closure class. -/
theorem IsClosureClass.existsUnique_isCapProduct (hw : M.IsClosureClass w)
    (m : singularCohomologyB ℤ M.Closure ℤ 2) :
    ∃! y, IsCapProduct (p := 1) (q := 2) m w y := by
  have := M.t2Space_closure
  have := M.compactSpace_closure
  have hc := isClosedManifold_iff_isTopologicalManifold.1 M.isClosedManifold_closure
  exact (existsUnique_isCapProduct_and_existsUnique_of_span_eq_top hc.1 hc.2.2 w
    hw.span_restrict_eq_top).1 m

/-- **Poincaré duality of the closure**: every class of `H₁` of the closure is the cap product of
exactly one class of `H²` with a closure class. -/
theorem IsClosureClass.existsUnique_of_isCapProduct (hw : M.IsClosureClass w)
    (y : (singularHomologyB ℤ 1).obj (TopCat.of M.Closure)) :
    ∃! m, IsCapProduct (p := 1) (q := 2) m w y := by
  have := M.t2Space_closure
  have := M.compactSpace_closure
  have hc := isClosedManifold_iff_isTopologicalManifold.1 M.isClosedManifold_closure
  exact (existsUnique_isCapProduct_and_existsUnique_of_span_eq_top hc.1 hc.2.2 w
    hw.span_restrict_eq_top).2 y

end HomologyCylinder
