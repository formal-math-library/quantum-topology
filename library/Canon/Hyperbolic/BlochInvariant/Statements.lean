/-
The Bloch invariant of a hyperbolic 3-manifold.
-/
import Canon.Hyperbolic.BlochInvariant

/-!
# The Bloch invariant is well defined
-/

noncomputable section

namespace Hyperbolic

universe u v

/-- The Bloch invariant of an oriented complete hyperbolic 3-manifold `M ≅ H³/Γ` of finite volume,
closed or cusped. (0) Admissible data exist. (1) Their classes lie in the Bloch group. (2) They do
not depend on the Δ-complex structure, on the vertex map, or on the choice of `Γ` in its conjugacy
class. (3) They agree for two such manifolds related by an orientation-preserving homeomorphism.

First proved or stated (we believe): Neumann, Yang (1995), Invariants from triangulations of hyperbolic 3-manifolds (announcement); Neumann, Yang (1999), Bloch invariants of hyperbolic 3-manifolds (full proof).
See more: neumann-yang-bloch-invariants-hyperbolic p.1
Catalogue: qt-thm-w-neumannyang-the-bloch-invariant-of-a-hyperbolic -/
theorem blochInvariant_wellDefined {M : Type u} [TopologicalSpace M] (S : CompleteStructure M)
    (hS : S.IsOriented) (hvol : S.volume < ⊤) :
    Nonempty (AdmissibleData S.Γ) ∧
    (∀ D : AdmissibleData S.Γ, D.idealization.blochClass ∈ PreBloch.blochGroup) ∧
    (∀ D D' : AdmissibleData S.Γ, D.idealization.blochClass = D'.idealization.blochClass) ∧
    (∀ S' : CompleteStructure M, S.IsConjugate S' →
      ∀ (D : AdmissibleData S.Γ) (D' : AdmissibleData S'.Γ), D'.idealization.blochClass = D.idealization.blochClass) ∧
    ∀ (M' : Type v) [TopologicalSpace M'] (S' : CompleteStructure M'),
      S'.IsOriented → S'.volume < ⊤ →
      ∀ h : M ≃ₜ M', S.PreservesOrientation S' h →
        ∀ (D : AdmissibleData S.Γ) (D' : AdmissibleData S'.Γ), D'.idealization.blochClass = D.idealization.blochClass := by
  sorry

end Hyperbolic

end
