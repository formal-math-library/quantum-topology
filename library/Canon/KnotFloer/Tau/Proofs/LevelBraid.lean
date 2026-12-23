/-
The labelled braid of a grid presentation and the closed braids of the link that it presents.
-/
import Canon.Lemmas.Grid.LabelledCromwell
import Canon.Lemmas.Grid.PresentationExists

/-!
# Grid presentations and closed braids of a numbered link

In a movie the components of every level are numbered.  A grid presentation of the link of a
level, labelled by the numbers, has the labelled braid of every closed braid of that link, up to
labelled Markov moves.

## Main results

* `Grid.Diagram.PresentsAt.exists_labelling`: the labelling of a presentation by the numbers.
* `Grid.Diagram.PresentsAt.lMarkovEquiv_closedBraid`: its labelled braid.
* `Grid.Diagram.exists_presentsAt_of_smooth`: every numbered link has a presentation.
-/

open scoped Manifold

namespace Grid

namespace Diagram

variable {n l : ℕ} {G : Diagram n} {start : Fin l → Fin n}
  {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}

/-- The columns of a presentation are labelled by the numbers of their components. -/
theorem PresentsAt.exists_labelling (h : G.PresentsAt start K) :
    ∃ e : G.Component ≃ Fin l, ∀ i, e (G.comp (start i)) = i := by
  obtain ⟨L, ⟨hb, -⟩, -⟩ := h
  exact ⟨(Equiv.ofBijective _ hb).symm, fun i => (Equiv.ofBijective _ hb).symm_apply_apply i⟩

/-- **The labelled braid of a presentation is that of every closed braid of the link.** -/
theorem PresentsAt.lMarkovEquiv_closedBraid (h : G.PresentsAt start K) {lab : Fin n → Fin l}
    (hlab : ∀ c, lab (G.next c) = lab c) (hstart : ∀ i, lab (start i) = i) {s : ℕ}
    {w : List (Fin (s - 1) × Bool)} {f : Fin l → Fin s}
    {C : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l}
    (hC : Braid.IsClosedBraidFrom w f C) (hCK : C.toSphere.IsotopicB K) {g : Fin s → Fin l}
    (hg : ∀ k, g (Braid.strandPerm w k) = g k) (hgf : ∀ c, g (f c) = c) :
    Braid.LMarkovEquiv
      (⟨G.braidStrands, Braid.BraidGroup.mk _ (FreeGroup.mk G.braidWord), G.strandLabel lab⟩ :
        (k : ℕ) × Braid.BraidGroup k × (Fin k → Fin l))
      ⟨s, Braid.BraidGroup.mk s (FreeGroup.mk w), g⟩ := by
  obtain ⟨L, hL, hiso⟩ := h
  have hLC : L.IsotopicB C := Knot.Link.isotopic_toSphere_iff.1 (hiso.trans hCK.symm)
  obtain ⟨B, b, hB, hLB, hrow⟩ := G.exists_isClosedBraidFrom_isotopic L start hL
  have hb : ∀ c, G.strandLabel lab (b c) = c := G.strandLabel_base hB.1 fun j hj => by
    obtain ⟨c, q, hjq, hcyc⟩ := hrow j hj
    refine ⟨c, ?_, hcyc⟩
    rw [hjq, Equiv.symm_apply_apply, G.lab_next_pow hlab, hstart]
  exact Braid.lMarkovEquiv_of_isotopic_closedBraids hB hC (hLB.symm.trans hLC)
    (G.strandLabel_strandPerm hlab) hb hg hgf

/-- Every numbered link of the sphere has a grid presentation at marked columns. -/
theorem exists_presentsAt_of_smooth (hl : 1 ≤ l)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l) :
    ∃ (n : ℕ) (G : Diagram n) (start : Fin l → Fin n), G.PresentsAt start K := by
  obtain ⟨n, G, -, hG⟩ := exists_presents_of_smooth hl K
  exact ⟨n, G, presents_iff_exists_presentsAt.1 hG⟩

end Diagram

end Grid
