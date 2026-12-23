/-
The link along a graph among stacked circles and the closed row of its slots.
-/
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.ChartNumbers
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.CircleRing
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.FingerIsotopy
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.GlueLink
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.GraphOfNodes
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.RingMoves
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.RingStart

/-!
# Rows of slots are links along trivalent graphs

For every layout there is a graph in the sphere whose attached
links, those over a given link of space, are isotopic, the names kept, to the closed row of the
slots with the motion of the finger, all run forwards.

## Main results

* `GraphLink.exists_graphClasper_row`: the graph, the link and the isotopy.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Manifold3.GraphLink

open Canon.StrandSystem (Track tripleTrack)
open Canon.YGraphModel (fingers)

variable {N d : ℕ}

/-- **Every closed row is a link along a trivalent graph.** -/
theorem exists_graphClasper_row [NeZero d] (Λ : SlotLayout d N) (hd : (0 : ℝ) < d) :
    ∃ (G : Clasper.GraphClasper (Manifold.sphereOrientation 3)
          (∅ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
      (L' : Canon.Link) (e : Fin N ≃ Fin L'.numComponents),
      G.numNodes = d ∧
      L'.IsIsotopicMatching
        ((Track.row (fun v => tripleTrack (Λ.mono v) isTripleMotion_slotMotion)
          (fun _ => rfl) fun _ => le_rfl).close d le_rfl hd).toLink e
        ((Track.row (fun v => tripleTrack (Λ.mono v) isTripleMotion_slotMotion)
          (fun _ => rfl) fun _ => le_rfl).close d le_rfl hd).componentOf ∧
      ∃ (ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
          Fin G.numEdges × Bool) (marked : Fin G.numEdges → Bool),
      ∀ (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) N) (T : Knot.Tube L),
        (∀ p, range (L p) = Knot.stereoInv '' range (L'.curve (e p))) →
        T.PreservesOrientation (Manifold.sphereOrientation 3) →
        (∀ p, T.HasFraming p 1) → G.IsTrivalentGraphLink ends marked T := by
  obtain ⟨k, ε, M, hk, hk₁, hε, hkε, htube, hnode⟩ := exists_scale
  obtain ⟨c₁, hc₁, hchart⟩ := exists_isChartData Λ (fun _ => true) hk hk₁ hε hkε htube hnode
  obtain ⟨c₂, hc₂, hfinger⟩ :=
    exists_fingerCircles Λ.pos Λ.mono (fun _ => true)
      (isFinger_narrowFinger hk (hk₁.trans (by norm_num)))
  set c := min c₁ c₂
  have hc : 0 < c := lt_min hc₁ hc₂
  obtain ⟨β, h⟩ := hchart c ⟨hc, min_le_left _ _⟩
  obtain ⟨Lc, ec, hLc, hrow⟩ := hfinger c ⟨hc, min_le_right _ _⟩
  obtain ⟨η, hη, hη₁, hinj, hdet, G, hG, ends, marked, htriv⟩ := exists_graphClasper_nodeMap h
  have hF := isHalfFamily_stageCurve (fw := fun _ : Fin d => true) hη hη₁
  obtain ⟨La, ea, ha⟩ := hF.exists_link h hinj hdet (u := 0) (by norm_num)
  obtain ⟨Lb, eb, hb⟩ := hF.exists_link h hinj hdet (u := 3) (by norm_num)
  choose θ ρ hp hmono hcurve hwin using fun p => exists_ringPath h η p
  refine ⟨G, La, ea, hG, ?_, ends, marked, fun L T hL => htriv _ (fun p => ?_) L T hL⟩
  · refine ((hF.isIsotopicMatching h hinj hdet ea ha eb hb).trans
      (isIsotopicMatching_id_of_monotone h hp hmono hwin (isRingPath_circleRadial h) eb
        (fun p => ?_) ec fun p => ?_)).trans
      (hrow (fun _ => isTripleMotion_slotMotion) hd)
    · rw [hb]; exact funext (hcurve p)
    · funext s; rw [hLc, circleCurve_eq_ringPoint h]
  · rw [ha, hF.range_glueCurve_halfCurve h (by norm_num), union_comm, Set.union_eq_iUnion]
    refine iUnion_congr fun b => ?_
    cases b <;> simp only [cond_true, cond_false, image_image] <;>
      exact image_congr fun φ _ => by simp only [halfCurve, stageCurve_zero, Bool.not_true]

end Manifold3.GraphLink
