/-
Ribbon graphs coloured by weight modules in a bordism are drawn in the cube.
-/
import Canon.Bridge.Proofs.DGGPR.EmbeddedGraph.Drawn
import Canon.Lemmas.SharedLemmasB.CobordismGraphs

/-!
# Ribbon graphs coloured by weight modules are drawn in the cube

The ribbon graphs of `CGP.CobordismGraph` are those of `DGGPR.CobordismGraph` with the tangent
vectors at the marked points reversed.  So every ribbon graph coloured by weight modules that is
embedded in a bordism between decorated surfaces, and ends at their marked points, is drawn in the
cube.

## Main results

* `CGP.exists_cobordismGraph`
-/

open scoped Manifold ContDiff
open QuantumGroup.UnrolledSl2 Set

noncomputable section

namespace CGP

open SharedLemmasB Checks.Cob
open Canon (EmbeddedRibbonGraph CouponColour)

variable {r : ℕ} [NeZero r] {S S' : DecoratedSurface r} {W : BordismB S.surface S'.surface}
  {G : EmbeddedRibbonGraph (WeightModuleB r) (CouponColour (WeightModuleB r)) (𝓡∂ (2 + 1))
    W.carrier}

/-- **Every ribbon graph coloured by weight modules in a bordism is drawn in the cube.**  Let `G` be
a ribbon graph embedded in `W` that ends, transversally, at the marked points of the two surfaces
and has no other free ends.  At a marked point it has the colour of the point, is directed upwards
exactly if the point is positive, and has the opposite of its vector on the front side of the band;
its arcs run against the edges of the graphs of Blanchet, Costantino, Geer and Patureau-Mirand.
Then there is a `CobordismGraph` whose figure is the picture of `G`, after a diffeomorphism `ψ` of
`W` that preserves the orientation and fixes the boundary. -/
theorem exists_cobordismGraph
    (hI : DGGPR.EndsAt W.orientation G W.inEnd false (colouredPoint '' S.marks))
    (hO : DGGPR.EndsAt W.orientation G W.outEnd true (colouredPoint '' S'.marks))
    (hfree : ∀ i k j, G.endpoint (i, k) = Sum.inr j →
      G.curve (Sum.inr i) ((k : ℕ) : ℝ) ∈ (𝓡∂ (2 + 1)).boundary W.carrier) :
    ∃ (T : CobordismGraph (S := S) (S' := S') W)
      (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.carrier),
      W.orientation.Preserves W.orientation ψ ∧ (∀ x, ψ (W.inEnd x) = W.inEnd x) ∧
        (∀ y, ψ (W.outEnd y) = W.outEnd y) ∧
          DGGPR.IsPictureOf W.orientation G (T.figure.map ψ) := by
  obtain ⟨T₀, ψ, hψ, hin, hout, h⟩ :=
    DGGPR.exists_cobordismGraph (S := colouredSurface S) (S' := colouredSurface S') hI hO hfree
  obtain ⟨T, rfl⟩ := (CobordismGraphs.equiv (S := S) (S' := S') (W := W)).surjective T₀
  have h1 : ((coloured T).figure.map ψ).1 = (T.figure.map ψ).1 :=
    congrArg (image _) (figure_coloured_fst T)
  refine ⟨T, ψ, hψ, hin, hout, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact h.exists_coupon _ ⟨w, figure_snd_subset T hw, rfl⟩
  · intro c
    obtain ⟨_, ⟨w, hw, rfl⟩, e, hs⟩ := h.coupon_mem c
    obtain ⟨w', hw', e', hs'⟩ := (CobordismGraphs.figure_coloured_snd T).subset hw
    exact ⟨_, ⟨w', hw', rfl⟩, e'.symm.trans e, hs.trans (hs'.symm.comp_left ψ)⟩
  · intro z hz
    exact h.exists_strand z (h1.symm ▸ hz)
  · intro e t ht hint s hs
    obtain ⟨n, hn⟩ := h.strand_mem e t ht hint s hs
    exact ⟨n, h1 ▸ hn⟩

end CGP

end
