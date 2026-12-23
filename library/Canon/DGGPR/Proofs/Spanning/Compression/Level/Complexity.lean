/-
A compression lowers the complexity of a surface.
-/
import Canon.Bridge.Proofs.BHMV.LagrangianExists
import Canon.DGGPR.Proofs.Spanning.Compression.Level.Band
import Canon.DGGPR.Proofs.Spanning.Compression.Level.Count
import Canon.DGGPR.Proofs.Spanning.Compression.Level.Cut
import Canon.DGGPR.Proofs.Spanning.Surface.Sphere

/-!
# Compressing a surface with first cohomology

A surface with non-zero first Betti number and a projective point in each component has a band
surgery beside such a point whose cut and capped surface has the same components and a first
Betti number less by two.  So every decorated surface on it has lower complexity.

## Main results

* `DGGPR.Spanning.exists_compression`.
* `DGGPR.Spanning.complexity_lt_of_surface_eq`.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory Set Function Module AlgebraicTopology BordismB

noncomputable section

universe v u

namespace DGGPR.Spanning

variable {C : Type u} [Category.{v} C]

/-- **A band to compress along with its middle level**: beside a projective point, separating no
component, so that cutting and capping keeps the components, lowers the first Betti number by two
and leaves a surface with a Lagrangian. -/
theorem exists_compression {S : DecoratedSurface C} (hS : HasProjectivePoints S)
    (hb : betti S ≠ 0) :
    ∃ (B : BandSurgery S) (γ : Canon.SimpleClosedCurve (𝓡 2) S.surface.toOther.carrier)
      (c : γ.CutAndCap), c.band = B.band ∧ Projective B.mark.colour ∧
        Nonempty (B.LevelCut c) ∧
        Nat.card (ConnectedComponents (cutSurface c).carrier) = numComponents S ∧
        finrank ℝ (singularCohomologyB ℝ (cutSurface c).carrier ℝ 1) + 2 = betti S ∧
        ∃ L, (cutSurface c).IsLagrangianB L := by
  obtain ⟨x, hx⟩ := exists_not_simplyConnectedSpace_of_betti_ne_zero hb
  obtain ⟨p, hp, hpx, hpr⟩ := hS x
  obtain ⟨e, he, hep, hv, hoff, hsep⟩ := exists_compressionBand hp hpx hx
  obtain ⟨B, hBe, hBp⟩ := BandSurgery.exists_of_band he hp hep hv hoff
  let γ : Canon.SimpleClosedCurve (𝓡 2) S.surface.toOther.carrier := he.parallel 0
  obtain ⟨c, hc⟩ := γ.exists_cutAndCap_band (S := S.surface.toOther) he fun _ => rfl
  have hsep' : ∀ y, IsPreconnected (connectedComponent y \ γ.range) := hsep
  exact ⟨B, γ, c, hc.trans hBe.symm, hBp ▸ hpr, B.nonempty_levelCut (hc.trans hBe.symm),
    natCard_connectedComponents_cut c hsep', finrank_cut_add_two c hsep',
    (cutSurface c).exists_isLagrangianB⟩

omit [Category.{v} C] in
/-- A decorated surface on the cut and capped surface has lower complexity. -/
theorem complexity_lt_of_surface_eq {S R : DecoratedSurface C}
    {γ : Canon.SimpleClosedCurve (𝓡 2) S.surface.toOther.carrier} {c : γ.CutAndCap}
    (hR : R.surface = cutSurface c)
    (hcard : Nat.card (ConnectedComponents (cutSurface c).carrier) = numComponents S)
    (hrank : finrank ℝ (singularCohomologyB ℝ (cutSurface c).carrier ℝ 1) + 2 = betti S) :
    complexity R < complexity S := by
  unfold complexity betti numComponents at *
  rw [hR]
  omega

end DGGPR.Spanning

end
