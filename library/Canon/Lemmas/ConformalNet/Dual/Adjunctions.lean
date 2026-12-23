/-
The adjunctions of the duality of a finite conformal net.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.AdjunctionWitnesses

/-!
# The adjunctions of the duality of a finite conformal net

For a finite conformal net the evaluation and the coevaluation over one tensor product of the net
with its opposite are ambidextrously adjoint: the counit is the vacuum circle folded over both,
the unit is the representation of the boundary algebra of their fusion on the standard space of
the inner arc, and the adjunction the other way round has both of them turned upside down.

## Main results

* `ConformalNet.Net.IsConformal.exists_adjunctions`: the two adjunctions.
-/

open FieldTheoryResults.ConformalNets

namespace ConformalNet.Net

/-- **The two adjunctions.** The evaluation and the coevaluation of a finite conformal net over a
conformal tensor product are adjoint to one another on both sides, with dualisable units and
counits. -/
theorem IsConformal.exists_adjunctions {A : Net} (hA : A.IsConformal) (hf : A.IsFinite) :
    ∃ (T : Net) (τ : TensorProduct A A.reverse T) (r : BicolouredNet T trivial)
        (s : BicolouredNet trivial T)
      (a₁ : BicolouredNet.Adjunction r s) (a₂ : BicolouredNet.Adjunction s r),
      T.IsConformal ∧ IsEvaluation τ r ∧ IsCoevaluation τ.swap s ∧ r.IsDefect ∧ s.IsDefect ∧
        (a₁.unit.IsDualizable ∧ a₁.counit.IsDualizable) ∧
          (a₂.unit.IsDualizable ∧ a₂.counit.IsDualizable) := by
  obtain ⟨T, τ, r, s, F, G, φ, ψ, η, ε, η', ε', ⟨hr, hs, hT⟩, ⟨hrD, hsD, -⟩, ⟨h₁, h₂, h₃, h₄⟩, -,
    t₁, t₂, t₃, t₄⟩ := exists_separable_adjunctions hA hf
  exact ⟨T, τ, r, s, ⟨F, G, φ, ψ, η, ε, t₁.satisfiesTriangle, t₂.satisfiesTriangle'⟩,
    ⟨G, F, ψ, φ, η', ε', t₃.satisfiesTriangle, t₄.satisfiesTriangle'⟩, hT, hr, hs,
    hrD.isDefect, hsD.isDefect, ⟨h₁, h₂⟩, h₃, h₄⟩

end ConformalNet.Net
