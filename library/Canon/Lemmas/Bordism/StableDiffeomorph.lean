/-
Stable diffeomorphism of bordisms does not depend on collars.
-/
import Canon.Bordism.StablyDiffeomorphic
import Canon.Lemmas.Bordism.SphereProductSum
import Canon.Lemmas.Bordism.StableInvariance.Sum
import Canon.Lemmas.Manifold.InteriorInfinite

/-!
# Stably diffeomorphic bordisms without collars

Bordisms carry collars, and their equivalences respect them near the boundary.  For stable
diffeomorphism the collars do not matter: two bordisms are stably diffeomorphic as soon as some
stabilisations by equally many copies of `S² × S²` are diffeomorphic by a map that keeps the
orientation and the identifications of the ends.
-/

open scoped Manifold ContDiff

namespace BordismB

variable {A B : ClosedOrientedManifold 3}

/-- **Two bordisms are stably diffeomorphic if and only if** their connected sums with equally many
copies of `S² × S²`, taken in the interiors, are diffeomorphic by an orientation-preserving map that
carries each end to the same end, point by point. -/
theorem isStablyDiffeomorphic_iff_exists_diffeomorph (W W' : BordismB A B) :
    W.IsStablyDiffeomorphic W' ↔ ∃ (n : ℕ) (V V' : BordismB A B),
      IsStabilisation n W V ∧ IsStabilisation n W' V' ∧
      ∃ φ : V.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ V'.carrier, V.orientation.Preserves V'.orientation φ ∧
        (∀ a, φ (V.inEnd a) = V'.inEnd a) ∧ ∀ b, φ (V.outEnd b) = V'.outEnd b := by
  constructor
  · rintro ⟨n, V, V', hV, hV', h⟩
    exact ⟨n, V, V', hV, hV', exists_boundary_fix h⟩
  · rintro ⟨n, V, V', hV, hV', φ, hφ, hi, ho⟩
    rcases isEmpty_or_nonempty V.carrier with he | hne
    · have hA : IsEmpty A.carrier := ⟨fun a => he.false (V.inEnd a)⟩
      have hB : IsEmpty B.carrier := ⟨fun b => he.false (V.outEnd b)⟩
      exact ⟨n, V, V', hV, hV', φ, hφ, ⟨1, one_pos, fun p => (hA.false p.2).elim⟩,
        ⟨1, one_pos, fun p => (hB.false p.2).elim⟩⟩
    · obtain ⟨x, hx⟩ := ((𝓡∂ 4).dense_interior (M := V.carrier)).nonempty
      obtain ⟨X, S, ψ, hψ, hs⟩ := exists_isSphereProductSum V hx
      obtain ⟨o, i₁, i₂, j₁, j₂, hd⟩ := hs.exists_sumData
      exact ⟨n + 1, X, X, ⟨V, hV, S, ψ, hψ, hs⟩,
        ⟨V', hV', S, ψ, hψ, (hd.map φ hφ hi ho).isInteriorSum⟩, Equiv.refl X⟩

end BordismB
