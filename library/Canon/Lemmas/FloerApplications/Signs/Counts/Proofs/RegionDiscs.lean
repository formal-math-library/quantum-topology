/-
Lemmas only: a region that strands of its short side cross has no disc at a vertex.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.RegionFactor

/-!
# No disc in a crossed region

In the region of a small translate the short side and the other strands of its family are two
disjoint closed sets.  So the boundary of a disc at a vertex on that side stays on it, and the disc
is constant as for a region that no strand crosses.

## Main results

* `FloerAnalysis.HS.IsTranslateRegion.mem_side_of_isPreconnected`: staying on the short side.
* `FloerAnalysis.HS.IsTranslateRegion.hasNoDisc`: the three vertices.
-/

open Set Function Filter Metric HeegaardFloer Manifold3
open scoped Manifold Topology Real

noncomputable section

namespace FloerAnalysis.HS.IsTranslateRegion

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {A₀ : Set S}
  {α β γ : Circle → S} {K E : Set S} {Φ : S → ℂ} {Ψ : ℂ → S} {φ : OpenPartialHomeomorph S ℂ}
  (h : IsTranslateRegion A₀ α β γ K E Φ Ψ φ)
include h

/-- A connected path in the region on the family of the short side that has a point on that side
stays on it. -/
theorem mem_side_of_isPreconnected {Z : Set ℂ} (hZ : IsPreconnected Z) {f : ℂ → S}
    (hf : ContinuousOn f Z) (hfK : ∀ z ∈ Z, f z ∈ A₀ ∩ K) {z₀ : ℂ} (hz₀ : z₀ ∈ Z)
    (h₀ : f z₀ ∈ E) {z : ℂ} (hz : z ∈ Z) : f z ∈ E := by
  by_contra hne
  obtain ⟨_, -, hE, hrest⟩ := isPreconnected_closed_iff.1 (hZ.image f hf) E ((A₀ ∩ K) \ E)
    h.isCompact_side.isClosed h.isClosed_rest
    (by
      rintro _ ⟨w, hw, rfl⟩
      by_cases hw' : f w ∈ E
      exacts [Or.inl hw', Or.inr ⟨hfK w hw, hw'⟩])
    ⟨_, mem_image_of_mem f hz₀, h₀⟩ ⟨_, mem_image_of_mem f hz, hfK z hz, hne⟩
  exact hrest.2 hE

/-- **No disc at the vertices.**  Let the second and third family meet the region in one curve
each, and these two in finitely many points, and let the first strand lie in its family.  Then
the region has no disc at a vertex with the two families there. -/
theorem hasNoDisc {B C₀ : Set S} (hα : range α ⊆ A₀) (hB : B ∩ K ⊆ range β)
    (hC : C₀ ∩ K ⊆ range γ) (hfin : (range β ∩ range γ).Finite) :
    HasNoDisc A₀ B K (Ψ (-Complex.I)) ∧ HasNoDisc B C₀ K (Ψ (-1)) ∧
      HasNoDisc A₀ C₀ K (Ψ Complex.I) := by
  have hF := h.isTriangleFactor (A := E) inter_subset_left hB hC hfin
  have hK : Ψ '' closedBall 0 1 = K := h.region.image_eq
  have hT := h.hasFactorTurns
  have hZ := Surgery.isPreconnected_rightArc
  have hcirc : {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ z.re} ⊆ closedBall (0 : ℂ) 1 := fun z hz =>
    mem_closedBall_zero_iff.2 hz.1.le
  have hend : ∀ {z₀ : ℂ}, z₀ = -Complex.I ∨ z₀ = Complex.I → ‖z₀‖ = 1 ∧ 0 ≤ z₀.re := by
    rintro z₀ (rfl | rfl) <;> simp
  have hvert : ∀ z₀ : ℂ, z₀ = -Complex.I ∨ z₀ = Complex.I → Ψ z₀ ∈ E := fun z₀ hz₀ =>
    h.mem_side_of_isPreconnected hZ (h.region.inv_continuousOn.mono hcirc)
      (fun z hz => ⟨hα ((hT.mem hz.1).1 hz.2), h.region.inv_mapsTo (hcirc hz)⟩)
      (hend (Or.inl rfl)) h.vertex_mem (hend hz₀)
  have key : ∀ {D : Set S} {p : S}, p ∈ E → HasNoDisc E D (Ψ '' closedBall 0 1) p →
      HasNoDisc A₀ D K p := fun {D p} hp hno f z₀ hz₀ hf hfK hfd hfp hfA hfD =>
    hno f z₀ hz₀ hf (hK ▸ hfK) hfd hfp (fun z hz hre =>
      h.mem_side_of_isPreconnected hZ (hf.mono hcirc)
        (fun w hw => ⟨hfA w hw.1 hw.2, hfK (hcirc hw)⟩) (hend hz₀) (hfp ▸ hp) ⟨hz, hre⟩) hfD
  exact ⟨key (hvert _ (Or.inl rfl)) hF.noDisc_x, hK ▸ hF.noDisc_y,
    key (hvert _ (Or.inr rfl)) hF.noDisc_v⟩

end FloerAnalysis.HS.IsTranslateRegion

end
