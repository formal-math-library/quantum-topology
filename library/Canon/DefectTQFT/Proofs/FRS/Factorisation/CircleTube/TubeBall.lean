/-
The closed tubes about the new core of a surgery along a tube.
-/
import Canon.DefectTQFT.Proofs.RT.Surgery.TubeSurgery

/-!
# The tubes about the new core

The closed tubes about the new core of a surgery along a tube are, off the new core, the images of
the punctured closed tubes about the old one.

## Main definitions

* `DefectTQFT.FRS.tubeBall Sg r`: the closed tube of radius `r` about the new core.
-/

open BordismB Set Metric

noncomputable section

namespace DefectTQFT.FRS

variable {P Q : ClosedOrientedManifold 2} {W : BordismB P Q} {τ : Circle × ℂ → W.carrier}
  {Sg : RT.TubeSurgery W τ} {r : ℝ}

/-- The closed tube of radius `r` about the new core. -/
def tubeBall (Sg : RT.TubeSurgery W τ) (r : ℝ) : Set Sg.manifold.carrier :=
  Sg.newTube '' (univ ×ˢ closedBall 0 r)

theorem newTube_mem_tubeBall_iff {p : Circle × ℂ} :
    Sg.newTube p ∈ tubeBall Sg r ↔ ‖p.2‖ ≤ r := by
  rw [tubeBall, Sg.isOpenEmbedding_newTube.injective.mem_set_image]
  simp

/-- A point of the old tube off its core is carried into the new one of the same radius. -/
theorem carry_tube_mem_tubeBall {c : Circle} {v : ℂ} (hv : v ≠ 0) (hr : ‖v‖ ≤ r) :
    Sg.carry (τ (c, v)) ∈ tubeBall Sg r := by
  rw [Sg.carry_tube c v hv, newTube_mem_tubeBall_iff]
  simpa [Canon.exchangeCircles, Circle.norm_coe] using hr

/-- What is carried into a closed tube is a point of the old one of the same radius. -/
theorem exists_eq_tube_of_carry_mem_tubeBall (hinj : Function.Injective τ) {u : W.carrier}
    (hu : u ∉ Canon.coreCircle τ)
    (h : Sg.carry u ∈ tubeBall Sg r) : ∃ p : Circle × ℂ, ‖p.2‖ ≤ r ∧ τ p = u := by
  obtain ⟨⟨d, y⟩, hy, he⟩ := h
  have hy0 : y ≠ 0 := fun h0 => (Sg.image_carry.subset (mem_image_of_mem _ hu)) ⟨d, by
    rw [← h0]
    exact he⟩
  set p := Canon.exchangeCircles (d, y) with hp
  have hpn : ‖p.2‖ = ‖y‖ := Canon.norm_exchangeCircles_snd _
  have hp0 : p.2 ≠ 0 := norm_ne_zero_iff.1 (hpn ▸ norm_ne_zero_iff.2 hy0)
  refine ⟨p, hpn ▸ by simpa using hy.2, Sg.injOn_carry ?_ hu ?_⟩
  · rintro ⟨c, hc⟩
    exact hp0 (congrArg Prod.snd (hinj hc)).symm
  · rw [Sg.carry_tube p.1 p.2 hp0, Canon.exchangeCircles_exchangeCircles hy0]
    exact he

end DefectTQFT.FRS

end
