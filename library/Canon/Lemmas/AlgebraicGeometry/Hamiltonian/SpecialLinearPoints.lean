/-
The points of the complex special linear group are the matrices of determinant one.
-/
import Canon.AlgebraicGeometry.Hamiltonian.SpecialLinear
import Canon.Lemmas.SatakeTheory.DerivedFoundations.AffineGroupPoints

/-!
# The points of the complex special linear group

## Main result

* `ComplexAlgebraicGroup.exists_mulEquiv_specialLinear`: the points of `SL_n` over an algebra are
  the matrices of determinant one over it.
-/

noncomputable section

open CategoryTheory DerivedGeometry HopfAlgebra SatakeTheory.DerivedFoundations

namespace ComplexAlgebraicGroup

/-- **The points of the complex algebraic group `SL_n` over a `ℂ`-algebra `R` are the matrices over
`R` of determinant one**: the map that takes a point to its values at the entries is an isomorphism
of groups, and these isomorphisms are natural in `R`. -/
theorem exists_mulEquiv_specialLinear (n : ℕ) :
    ∃ e : ∀ R : CommAlgCat.{0} ℂ, (affineGroupFunctor ℂ (specialLinear n).functions).obj R ≃*
        Matrix.SpecialLinearGroup (Fin n) R,
      (∀ (R : CommAlgCat.{0} ℂ) (p : Points ℂ (specialLinear n).functions R) (i j : Fin n),
        e R p i j = algHom p (SpecialLinearFunctions.entry ℂ n i j)) ∧
      ∀ {R S : CommAlgCat.{0} ℂ} (f : R ⟶ S)
        (p : (affineGroupFunctor ℂ (specialLinear n).functions).obj R),
        e S ((affineGroupFunctor ℂ (specialLinear n).functions).map f p) =
          Matrix.SpecialLinearGroup.map (f.hom : R →+* S) (e R p) :=
  exists_specialLinearPoints ℂ n

end ComplexAlgebraicGroup

end
