import Canon.Bridge.Proofs.Export.Knot.OrientedIrreducible
import Canon.Export.Knot.KuperbergIrreducible.Statements

/-!
# Irreducible representatives of links in thickened surfaces: proof
-/

open scoped Manifold ContDiff
open Virtual

namespace Export

-- This instance comes with the imports of the bridge and is tried after those of the statement.
attribute [local instance 50] NeZero.one in
/-- Irreducible representatives exist and are unique up to diffeomorphism, for unoriented and for
oriented links.

Route: every link descends by destabilisations to an irreducible one
(`Virtual.SurfaceLink.exists_descent`, `Export.SurfacePair.exists_orientedDescent`), which gives
stable equivalence and so stable diffeomorphism.  Conversely the moves of stable diffeomorphism
are diffeomorphisms of pairs, isotopies and destabilisations, so
`Virtual.SurfaceLink.exists_diffeomorph_of_eqvGen` and
`Export.SurfacePair.exists_diffeomorph_of_eqvGen` identify the irreducible links below. -/
theorem kuperberg_irreducible_representative_proved :
    ((∀ P : SurfaceLink, ∃ Q : SurfaceLink, P.StablyDiffeomorphic Q ∧ Q.IsIrreducible) ∧
      ∀ Q Q' : SurfaceLink, Q.IsIrreducible → Q'.IsIrreducible → Q.StablyDiffeomorphic Q' →
        (Q.orientation.prod (Manifold.Orientation.icc 0 1)).DiffeomorphicPairs
          (Q'.orientation.prod (Manifold.Orientation.icc 0 1)) Q.link.carrier Q'.link.carrier) ∧
    (∀ P : SurfaceLink, ∃ Q : SurfaceLink, P.OrientedStablyDiffeomorphic Q ∧ Q.IsIrreducible) ∧
      ∀ Q Q' : SurfaceLink, Q.IsIrreducible → Q'.IsIrreducible →
        Q.OrientedStablyDiffeomorphic Q' → Q.IsOrientedDiffeomorphic Q' := by
  refine ⟨⟨fun P => ?_, fun Q Q' hQ hQ' h =>
      SurfaceLink.exists_diffeomorph_of_eqvGen hQ hQ' h⟩,
    fun P => ?_, fun Q Q' hQ hQ' h => SurfacePair.exists_diffeomorph_of_eqvGen hQ hQ'
      (h.mono fun A B hs => ?_)⟩
  · obtain ⟨Q, hQ, hd⟩ := SurfaceLink.exists_descent P
    exact ⟨Q, (SurfaceLink.stablyEquivalent_of_descent hd).mono
      fun _ _ h => h.imp_left fun ⟨Φ, hΦ, _, hl⟩ => ⟨Φ, hΦ, hl⟩, hQ⟩
  · obtain ⟨Q, hQ, hd⟩ := SurfacePair.exists_orientedDescent P
    refine ⟨Q, (SurfacePair.orientedStablyEquivalent_of_descent hd).mono ?_, hQ⟩
    rintro A B (hs | ⟨f, hn, hf, hl⟩ | hs)
    · exact .inl hs
    · exact .inr (.inl ⟨f.prodCongr (Diffeomorph.refl (𝓡∂ 1) unitInterval ∞), finCongr hn,
        hf.prodMap (Manifold.Orientation.preserves_diffeomorph_refl _) (f.mdifferentiable (by simp))
          mdifferentiable_id, fun i t => (hl i t).symm⟩)
    · exact .inr (.inr hs)
  · rcases hs with hs | hs | hs
    · exact .inl (.rel _ _ (.inl hs))
    · exact .inr hs
    · exact .inl (.rel _ _ (.inr (.inr hs)))

end Export
