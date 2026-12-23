/-
The degree of a turned vector field and the linking numbers with its link.
-/
import Canon.AlgebraicTopology.SingularHomology.ChainsOver
import Canon.Export.Surgery.CycleLinking
import Canon.Export.Surgery.FieldTurn
import Canon.Knot.LinkingNumber
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# The degree of a turn is minus a total linking number
-/

open scoped Manifold
open CategoryTheory Simplicial Opposite

namespace Export

/-- Let `C` be a link in the open set `E` of `ℝ³` and let `ρ` turn `v` to `w` relative to `C`,
where `w` vanishes on `C` and is nondegenerate there, compatibly with the orientations.  Let `S`
be a singular 2-chain of `E` whose boundary, seen in `ℝ³`, is a 1-cycle `y` off `C`.  Then `y` has
a linking number `m j` with each component of `C`, and the degree of the turn on `S` is
`-∑ j, m j` and nothing else.

Catalogue: qt-thm-w-export-degree-eq-neg-sum-linkingcocycle
Convention: the components are smooth knots; the degree and the linking numbers being relations, the equality says that each exists and that the degree relation holds of minus the sum alone. -/
theorem turnDegree_eq_neg_sum_linking {n : ℕ}
    (C : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (E : Set (EuclideanSpace ℝ (Fin 3))) (hE : IsOpen E) (hCE : C.carrier ⊆ E)
    (v w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) (hturn : IsTurn E C.carrier v w ρ)
    (hw : ∀ x ∈ C.carrier, w x = 0)
    (hnd : ∀ (j : Fin n) (t : ℝ),
      ∃ D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3), HasFDerivAt w D (C j t) ∧
        ∀ a b : EuclideanSpace ℝ (Fin 3),
          0 < (Matrix.of ![(deriv (C j) t).ofLp, a.ofLp, b.ofLp]).det →
            0 < (Matrix.of ![(v (C j t)).ofLp, (D a).ofLp, (D b).ofLp]).det)
    (S : (TopCat.toSSet.obj (TopCat.of E)) _⦋2⦌ →₀ ℤ)
    (y : (TopCat.toSSet.obj (TopCat.of (EuclideanSpace ℝ (Fin 3)))) _⦋1⦌ →₀ ℤ)
    (hy : y = Finsupp.mapDomain
      ((TopCat.toSSet.map (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ :
        C(E, EuclideanSpace ℝ (Fin 3))))).app (op ⦋1⦌))
      ((((TopCat.singularChainComplexOver ℤ).obj (TopCat.of E)).d 2 1).hom S))
    (hyC : ∀ σ ∈ y.support,
      Set.range (TopCat.toSSetObjEquiv (TopCat.of (EuclideanSpace ℝ (Fin 3))) (op ⦋1⦌) σ) ⊆
        (C.carrier)ᶜ) :
    (∀ j, ∃ m : ℤ, IsCycleLinkingNumber (C.component j) y m) ∧
      ∀ m : Fin n → ℤ, (∀ j, IsCycleLinkingNumber (C.component j) y (m j)) →
        ∀ d : ℤ, IsTurnDegree hturn S d ↔ d = -∑ j, m j :=
  sorry

end Export
