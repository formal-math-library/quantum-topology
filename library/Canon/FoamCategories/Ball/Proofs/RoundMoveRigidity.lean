/-
Columns about round moves are rigid.
-/
import Canon.FoamCategories.Ball.Proofs.RoundMoveArcs
import Canon.FoamCategories.Ball.Proofs.RigidSlices
import Canon.FoamCategories.Ball.Proofs.EventMaps
import Canon.Lemmas.FloerLinks.TangleMaps.RigidMoves

/-!
# Rigidity of the columns about round moves

The map of a round move and its inverse are tangle maps of adapted drawings of a column about its
disc.  One of the two slices is descending arcs or has a cyclic triangle over the disc, so it is
rigid, and the equivalence passes that to the pair.

## Main definitions

* `FloerLinks.LocalMaps.HasRoundMoveEquivs`: the two inverse tangle maps exist.

## Main results

* `FloerLinks.LocalMaps.hasRoundMoveRigidity`: **columns about round moves are rigid.**
-/

noncomputable section

open CategoryTheory FoamCat Set Canon.LinkCobordism

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- Some adapted drawings of a column about the disc of a round move have tangle maps of degree
zero both ways that are inverse up to homotopy, the one back balanced. -/
def HasRoundMoveEquivs (N : ℕ) : Prop :=
  ∀ (X Y : DrawnLink) (E : Knot.LinkCobordism X.link Y.link) (U : Set (ℝ × ℝ))
    (F : GradedChainMap N X.diagram Y.diagram 0) (c : ℝ × ℝ) (r₀ r₁ : ℝ),
    EventValues.IsRoundMove X Y E U F c r₀ r₁ →
    ∀ {L₀ L₁ : Canon.Link} (G : Canon.LinkCobordism L₀ L₁) {r a b : ℝ}
      (K : G.ColumnCut c r a b (MovieUnique.placed X).drawing (MovieUnique.placed Y).drawing),
      r ∈ Ioo r₀ r₁ → G.IsColumn c r a b → E.toSlab.IsPart G a b →
      ∃ (A : Drawn (MovieUnique.placed X).link) (B : Drawn (MovieUnique.placed Y).link)
        (o : ℝ × ℝ) (ρ : ℝ) (m : ℕ), SectionsAdapted K a b A B o ρ m ∧
        ∃ (f : GradedChainMap N A.diagram B.diagram 0)
          (g : GradedChainMap N B.diagram A.diagram 0) (q : ℤ), TangleMaps.IsTangleMap (Canon.roundDisc o ρ) m f ∧
            TangleMaps.IsTangleMap (Canon.roundDisc o ρ) m g ∧
            f.IsHomotopyInverse g ∧ TangleMaps.IsRootBalanced q g

variable {N : ℕ}

/-- **The columns about round moves are rigid**, where descending slices and slices with a cyclic
triangle are. -/
theorem hasRoundMoveRigidity (hT : HasTangleAlgebra N) (hE : HasRoundMoveEquivs N)
    (hdesc : ∀ {W : Canon.DrawnDiagram} {c : ℝ × ℝ} {r : ℝ} {n : ℕ},
      W.link.DescendingArcs c r n → IsRigidSlice N W c r)
    (hcyc : ∀ {W : Canon.DrawnDiagram} {c : ℝ × ℝ} {r : ℝ} {n : ℕ},
      W.link.CyclicArcs c r n → IsRigidSlice N W c r) : HasRoundMoveRigidity N := by
  intro X Y E U F c r₀ r₁ hmove L₀ L₁ G r a b K hr hcol hpart
  obtain ⟨A, B, o, ρ, m, h, f, g, q, -, hg, hfg, hq⟩ :=
    hE X Y E U F c r₀ r₁ hmove G K hr hcol hpart
  refine ⟨A, B, o, ρ, m, h, ?_⟩
  have source (hX : IsRigidSlice N (MovieUnique.placed X) c r) :
      TangleMaps.IsRigidAt N A.diagram B.diagram (Canon.roundDisc o ρ) m ((1 - (N : ℤ)) * 0) :=
    TangleMaps.IsRigidAt.of_target (fun hu hv => hT.compose h.rim' hu hv) A.uncoloured
      B.uncoloured A.uncoloured hg hfg.symm hq (hX A o ρ m ⟨h.radius_pos, h.agree.trans h.agree.symm,
        h.rim, h.rim, h.chart_disc, h.chart_disc, fun i => i.elim, fun i => i.elim⟩)
  have target (hY : IsRigidSlice N (MovieUnique.placed Y) c r) :
      TangleMaps.IsRigidAt N A.diagram B.diagram (Canon.roundDisc o ρ) m ((1 - (N : ℤ)) * 0) :=
    TangleMaps.IsRigidAt.of_source (fun hu hv => hT.compose h.rim hu hv) A.uncoloured
      B.uncoloured hg hfg hq (hY B o ρ m ⟨h.radius_pos, h.agree.symm.trans h.agree,
        h.rim', h.rim', h.chart_disc', h.chart_disc', fun i => i.elim, fun i => i.elim⟩)
  rcases hmove.exists_arcs hr with ⟨l, ⟨d⟩⟩ | ⟨l, ⟨d⟩⟩ | ⟨l, ⟨d⟩⟩
  exacts [source (hdesc d), target (hdesc d), source (hcyc d)]

end FloerLinks.LocalMaps

end
