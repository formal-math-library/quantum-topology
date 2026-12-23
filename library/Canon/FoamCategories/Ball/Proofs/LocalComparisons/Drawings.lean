/-
Chains of moves between adapted drawings of one slice.
-/
import Canon.FoamCategories.Ball.Proofs.LocalComparisons.Conjugated
import Canon.FoamCategories.Ball.Proofs.LocalComparisons.Forwards

/-!
# Chains between adapted drawings

Two drawings of one slice adapted to a column with the same marks differ, up to sliding along free
arcs, by a homeomorphism that rests off the interior of the disc.  Moves in the disc follow it, so
they follow the two charts.

## Main results

* `FloerLinks.LocalMaps.exists_innerChain_drawings`: the chain between the drawings.
-/

noncomputable section

open Set GlFoam FoamCat FloerLinks.TraceMatching

namespace FloerLinks.LocalMaps

variable {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ}
  {X Y W : Canon.DrawnDiagram} {K : T.ColumnCut c r a b X.drawing Y.drawing} {t : ℝ}

/-- **Adapted drawings of one slice are joined by moves in the disc** whose map follows the two
charts along the free arcs. -/
theorem exists_innerChain_drawings (hS : K.Section t W) {A B : Drawn W.link} {o : ℝ × ℝ} {ρ : ℝ}
    {m : ℕ} (h : SectionsAdapted K t t A B o ρ m)
    (HA : InnerMoves.IsInner A.diagram (Canon.roundDisc o ρ) m)
    (HB : InnerMoves.IsInner B.diagram (Canon.roundDisc o ρ) m) :
    ∃ s, InnerMoves.InnerChain (Canon.roundDisc o ρ) m A.diagram B.diagram s ∧
      ∀ x ∈ freeSupport A.diagram,
        JoinedIn (freeSupport B.diagram) (s x) (B.chart.symm (A.chart x)) := by
  obtain ⟨G, hG, himage, ⟨σ, hσ⟩, hjoin, hdraw⟩ := exists_discTransition h hS
  have hfwd : InnerMoves.CarriesForwards A.diagram B.diagram G := by
    have he : A.chart.trans (G.symm.trans A.chart).symm = G :=
      Homeomorph.ext fun z => congrArg G (A.chart.symm_apply_apply z)
    exact he ▸ InnerMoves.carriesForwards_of_draws A.draws hdraw
  obtain ⟨s, hs, hfollow⟩ := InnerMoves.exists_innerChain_of_transition h.radius_pos HA HB
    h.agree G hG himage hσ hfwd
  exact ⟨s, hs, fun x hx => (hfollow x hx).trans (hjoin x hx)⟩

end FloerLinks.LocalMaps

end
