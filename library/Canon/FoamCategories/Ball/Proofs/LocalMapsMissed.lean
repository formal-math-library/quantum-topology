/-
Drawings adapted to a missed column have nothing inside the disc.
-/
import Canon.FoamCategories.Ball.Proofs.LocalMapsInputs
import Canon.Lemmas.FloerLinks.Locality.Rigid

/-!
# Missed columns

When the surface does not meet the column, drawings adapted to its two ends have no segment
meeting the round disc and all their crossings outside: the insides are empty.

## Main results

* `FloerLinks.LocalMaps.not_mem_disc`: no segment of a drawing meets a disc the link misses.
* `FloerLinks.LocalMaps.hasMissedRigidity`: rigidity over missed columns.
-/

noncomputable section

open CategoryTheory FoamCat Set Canon.LinkCobordism

namespace FloerLinks.LocalMaps

/-- No segment of a drawing meets the preimage of a set that the projection of the link misses. -/
theorem not_mem_disc {L : Canon.Link} (A : Drawn L) {U V : Set (ℝ × ℝ)} (hUV : A.chart '' U ⊆ V)
    (hmiss : ∀ i u, planeProj (L.curve i u) ∉ V) (e : Fin A.diagram.numEdges) :
    Disjoint (segment ℝ (A.diagram.tail e) (A.diagram.head e)) U := by
  obtain ⟨-, -, comp, u, hu, -, -, -⟩ := A.draws
  rw [segment_eq_image_lineMap, disjoint_left]
  rintro x ⟨s, hs, rfl⟩ hx
  refine hmiss (comp e) ((2 * Real.pi)⁻¹ * u e s) (hUV ⟨_, hx, ?_⟩)
  rw [← (hu e).2.2 s hs]
  rfl

/-- A diagram that fits a disc that none of its segments meets has all crossings outside. -/
theorem numCrossings_of_disjoint {D : GlFoam.DrawnDiagram} {U : Set (ℝ × ℝ)} {m : ℕ}
    (h : FitsDisc D U m) (hD : ∀ e, Disjoint (segment ℝ (D.tail e) (D.head e)) U) :
    D.numCrossings = m := by
  refine le_antisymm (not_lt.1 fun hm => ?_) h.1
  exact disjoint_left.1 (hD _) (left_mem_segment ℝ _ _) (h.2.2.2 ⟨m, hm⟩ le_rfl).1.1

/-- **Rigidity over missed columns.** -/
theorem hasMissedRigidity {N : ℕ} (hN : 0 < N) : HasMissedRigidity N := by
  intro L₀ L₁ T c r a b X Y hcol hX hY hout _ K A B o ρ m hAB
  have hmiss : ∀ {τ : ℝ} {L : Canon.Link}, τ ∈ Icc a b → T.IsSliceAt τ L →
      ∀ i u, planeProj (L.curve i u) ∉ Canon.roundDisc c r := fun hτ hL i u =>
    hout _ (hL.1.symm.subset (mem_iUnion.2 ⟨i, u, rfl⟩)) hτ
  have hA := not_mem_disc A hAB.chart_disc.subset (hmiss (left_mem_Icc.2 hcol.lt.le) hX)
  have hB := not_mem_disc B hAB.chart_disc'.subset (hmiss (right_mem_Icc.2 hcol.lt.le) hY)
  have hAg := hAB.agree
  exact Locality.isRigid_of_forall_not_inDisc hN hAg (numCrossings_of_disjoint hAg.2.2.2.2.2.1 hA)
    (numCrossings_of_disjoint hAg.2.2.2.2.2.2.1 hB) (fun e he => disjoint_left.1 (hA e)
      (left_mem_segment ℝ _ _) he.1) fun e he => disjoint_left.1 (hB e)
      (left_mem_segment ℝ _ _) he.1

end FloerLinks.LocalMaps

end
