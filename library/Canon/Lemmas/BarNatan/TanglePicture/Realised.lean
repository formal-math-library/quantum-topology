/-
Tangle diagrams whose arcs off the crossings are recorded.
-/
import Canon.Lemmas.BarNatan.DiskCob3.DrawingCube
import Canon.Lemmas.BarNatan.TanglePicture.Drawing

/-!
# Tangle diagrams with a given record

Let the strands of a tangle diagram be straight in small round discs around the crossings.  Outside
these discs it is a picture of a planar arc diagram.  A record of this picture draws the tangle
diagram up to planar isotopy.

## Main results

* `BarNatan.TangleDiagram.Drawing.isotopic_of_isRecord`
-/

open Set Metric Filter Topology

noncomputable section

namespace BarNatan.TangleDiagram.Drawing

variable {k : ℕ} {T : TangleDiagram k} (P : T.Drawing) {D : TanglePicture k}
  {Q : ArcPicture (Fin T.numCrossings) (fun _ => 4) k} {ε : ℝ}

/-- A tangle diagram with straight crossings is isotopic to the picture that its record draws. -/
theorem isotopic_of_isRecord (hT : ∀ c, T.oddOver c = false) (hε : 0 < ε) (h1 : Q.start none = 1)
    (hQ : Q.IsRecord T.outside) (hX : range Q.centre = D.crossings)
    (hangle : ∀ i p, Q.angle (.inr ⟨i, p⟩) = markAngle 4 p)
    (hD : ∀ i w, ‖w‖ ≤ 1 + ε → (Q.coord i w ∈ D.curve ↔ w.re = w.im ∨ w.re = -w.im) ∧
      (Q.coord i w ∈ D.overpasses ↔ w.re = w.im))
    (harcs : ⋃₀ Q.arcs = D.curve ∩ Q.surface) : P.picture.Isotopic D := by
  obtain ⟨L, R, hN⟩ := P.isRecord
  obtain ⟨L', R', hN'⟩ := hQ
  obtain ⟨δ, hδ⟩ := P.exists_hasCollar
  obtain ⟨f, hf, hfc, -⟩ := hN.exists_isIsotopy_coord_eq hN' P.isCollared.start_none h1
    (ψ := fun _ => .refl ℂ) (fun _ => .refl _) (fun _ => image_id _) (fun _ => rfl) fun i p => by
      rw [hangle, show P.angle (.inr ⟨i, p⟩) = markAngle 4 p from P.isCollared.angle_eq (some i) p]
      rfl
  have hfc (c w) (hw : ‖w‖ ≤ 1) : f (P.coord c w) = Q.coord c w := hfc c w hw
  refine ⟨f, hf.1, hf.2.1, ?_, ?_, ?_, ?_⟩
  · have := hf.2.2.2.1 none
    simpa [HoledDisc.point, P.isCollared.start_none, h1] using this
  · let X : Set ℂ := {w | ‖w‖ ≤ 1 ∧ (w.re = w.im ∨ w.re = -w.im)}
    have h2 c : ⋃ b, P.strand c b = P.coord c '' X := by
      ext z
      simp only [mem_iUnion, Bool.exists_bool]
      constructor
      · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
        exacts [⟨w, ⟨hw.1, .inl hw.2⟩, rfl⟩, ⟨w, ⟨hw.1, .inr hw.2⟩, rfl⟩]
      · rintro ⟨w, ⟨hw, h | h⟩, rfl⟩
        exacts [.inl ⟨w, ⟨hw, h⟩, rfl⟩, .inr ⟨w, ⟨hw, h⟩, rfl⟩]
    have h3 c : f '' (P.coord c '' X) = Q.coord c '' X := by
      rw [image_image]
      exact image_congr fun w hw => hfc c w hw.1
    change f '' (⋃₀ P.arcs ∪ ⋃ c, ⋃ b, P.strand c b) = D.curve
    simp only [h2, image_union, image_iUnion, h3, image_sUnion, hf.2.2.2.2]
    rw [harcs]
    refine Subset.antisymm (union_subset inter_subset_left (iUnion_subset fun c => ?_)) fun z hz =>
      ?_
    · rintro _ ⟨w, hw, rfl⟩
      exact (hD c w (by linarith [hw.1])).1.2 hw.2
    · by_cases hs : z ∈ Q.surface
      · exact .inl ⟨hz, hs⟩
      · rw [Q.mem_surface_iff_coord, not_and, not_forall] at hs
        obtain ⟨c, hc⟩ := hs (mem_closedBall_zero_iff.1 (D.curve_subset hz))
        push Not at hc
        obtain ⟨w, hw, rfl⟩ := hc
        exact .inr (mem_iUnion.2 ⟨c, w, ⟨hw.le, (hD c w (by linarith)).1.1 hz⟩, rfl⟩)
  · refine Eq.trans ((range_comp f P.centre).symm.trans (congrArg range (funext fun c => ?_))) hX
    simpa [HoledDisc.coord] using hfc c 0 (by simp)
  · rintro _ ⟨c, rfl⟩
    have h0 : P.coordHomeo c 0 = P.centre c := by
      rw [HoledDisc.coordHomeo_apply, HoledDisc.coord, mul_zero, add_zero]
    rw [← h0, ← (P.coordHomeo c).map_nhds_eq, eventually_map]
    filter_upwards [closedBall_mem_nhds (0 : ℂ) one_pos] with w hw
    rw [mem_closedBall_zero_iff] at hw
    rw [P.coordHomeo_apply, hfc c w hw, (hD c w (by linarith)).2]
    change _ ↔ P.coord c w ∈ ⋃ c, P.strand c (T.oddOver c)
    simp [coord_mem_strand_iff hδ (show ‖w‖ ≤ 1 + δ by linarith [hδ.pos]), hT, hw]

end BarNatan.TangleDiagram.Drawing
