/-
The gluing formula for the topological vertex.
-/
import Canon.AlgebraicGeometry.GromovWitten.ToricInvariant
import Canon.AlgebraicGeometry.GromovWitten.VertexGluing

/-!
# The gluing formula for the topological vertex
-/

noncomputable section

namespace GromovWitten

open SymmetricFunction TopologicalVertex

/-- For a smooth quasi-projective toric Calabi-Yau threefold: `κ` is even and changes sign under
transposition, the sum in the vertex has finitely many non-zero terms and the vertex is invariant
under cyclic permutations, the classes of the compact invariant curves lie in `H₂(X; ℤ)`, every
invariant `N_(g,β)` with `β ≠ 0` is a rational number and is zero off the monoid that these classes
generate, and for every choice of sources each coefficient of the glued vertices is a finite sum that
becomes, under `q = e^{iu}`, the coefficient of the exponential of the connected series.

Convention: the vertex is the crystal one, with prefactor q^(-(κ_λ+κ_ν)/2) at the points q^(-ν-ρ); the text has q^(+(κ_λ+κ_ν)/2) there, which looks like a misprint: as we formalise it, cyclic symmetry then fails already at ((2),∅,∅), (∅,(2),∅), where it gives q^3/((1-q)(1-q^2)) and q/((1-q)(1-q^2)), and the formula fails for local ℙ² in degree 2.

Catalogue: qt-thm-w-topological-vertex-gluing-formula-for-smooth-tor
First proved or stated (we believe): Maulik, Oblomkov, Okounkov, Pandharipande (2008), Gromov-Witten/Donaldson-Thomas correspondence for toric 3-folds. -/
theorem exponentialCoeff_eq_gluingCoeff (X : ToricTriangulation) :
    (∀ lam : YoungDiagram, Even lam.kappa ∧ lam.transpose.kappa = -lam.kappa) ∧
      (∀ μ : YoungDiagram, {η | skewSchur ℚ μ η ≠ 0}.Finite) ∧
      (∀ lam μ ν : YoungDiagram, crystalVertex lam μ ν = crystalVertex μ ν lam) ∧
      X.invariantCurveMonoid ≤ X.secondHomology.toAddSubmonoid ∧
      ∃ N : ℕ → X.secondHomology → ℚ,
        (∀ (g : ℕ) (β : X.secondHomology), β ≠ 0 →
          X.gwInvariant g β = algebraMap ℚ EquivariantField (N g β)) ∧
        (∀ (g : ℕ) (β : X.secondHomology),
          (β : ℤ × ℤ →₀ ℤ) ∉ X.invariantCurveMonoid → N g β = 0) ∧
        ∀ (S : X.SourceChoice) (β : X.secondHomology),
          {L | X.IsGluingLabelling L ∧
              ToricTriangulation.labellingClass S L = (β : ℤ × ℤ →₀ ℤ)}.Finite ∧
            HahnSeries.map (exponentialCoeff N β) (algebraMap ℚ ℂ) =
              phaseExpansion (X.gluingCoeff S β) :=
  sorry

end GromovWitten
