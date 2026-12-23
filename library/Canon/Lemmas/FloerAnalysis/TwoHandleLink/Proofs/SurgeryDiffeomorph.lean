/-
The manifold of a diagram whose circles cut the two sides of a surgery.
-/
import Canon.HeegaardFloer.AbsoluteGrading
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.CutBallImage
import Canon.Lemmas.FloerTheory.PoincareTopology.Proofs.Tube
import Canon.Lemmas.FloerAnalysis.TwoHandleLink.Proofs.CutHomeomorph
import Canon.Lemmas.FloerAnalysis.TwoHandleLink.Proofs.SurfaceOrientation
import Canon.Lemmas.FloerAnalysis.TwoHandleLink.Proofs.SurfaceSurgery

/-!
# Diagrams of surgeries

A surgery along a surface tube consists of the pushed lower handlebody and of the upper side, the
pushed upper handlebody with the new solid torus.  If the circles of a diagram cut the upper side
into a ball and its lower half is that of the first diagram, then its manifold is the surgery.

## Main results

* `FloerAnalysis.TwoHandleLink.IsSurfaceSurgery.isOrientedDehnSurgery`: **the surgery.**
-/

open Set Filter Function Metric Topology HeegaardFloer Manifold3 FloerLinks.Greene
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.TwoHandleLink

open BorderedFloer.Gluing

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

section Sides

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace E3 Y] {M : Type*}
  [TopologicalSpace M] {K : Knot.Link (𝓡 3) Y 1} {H₁ H₂ : Set Y} {U : Knot.Tube K}
  {e : K.complement → M} {g₁ g₂ : Y → M} {v : ℂ × ℝ → M}

/-- The two sides of the surgery meet at the pushed surface. -/
theorem IsSurfaceSurgery.inter_subset (h : IsSurfaceSurgery H₁ H₂ U e g₁ g₂ v)
    (hU : IsSurfaceTube H₁ H₂ U) : g₁ '' H₁ ∩ upperSide H₂ g₂ v ⊆ g₁ '' (H₁ ∩ H₂) := by
  rintro _ ⟨⟨y, hy, rfl⟩, ⟨y', hy', he⟩ | ⟨⟨z, s⟩, ⟨hz, -⟩, he⟩⟩
  · obtain rfl := h.meet y hy y' hy' he.symm
    exact mem_image_of_mem _ ⟨hy, hy'⟩
  · obtain ⟨t, x, -, rfl, -⟩ := h.lower_meet y hy z s (mem_closedBall_zero_iff.1 hz) he.symm
    exact mem_image_of_mem _ ⟨hy, (hU _ _).2.2 (by simp)⟩

/-- Far from the knot the sides of the surgery are the handlebodies. -/
theorem IsSurfaceSurgery.mem_iff (h : IsSurfaceSurgery H₁ H₂ U e g₁ g₂ v)
    (hU : IsSurfaceTube H₁ H₂ U) (hun : H₁ ∪ H₂ = univ) {y : K.complement}
    (hy : (y : Y) ∉ U 0 '' (univ ×ˢ ball 0 2)) :
    (e y ∈ g₁ '' H₁ ↔ (y : Y) ∈ H₁) ∧ (e y ∈ upperSide H₂ g₂ v ↔ (y : Y) ∈ H₂) := by
  refine ⟨⟨?_, fun h₁ => ⟨y, h₁, h.lower_far y h₁ hy⟩⟩,
    ⟨?_, fun h₂ => .inl ⟨y, h₂, h.upper_far y h₂ hy⟩⟩⟩
  · rintro ⟨y', hy', he⟩
    refine (hun.ge (mem_univ (y : Y))).elim id fun h₂ => ?_
    rw [← h.upper_far y h₂ hy] at he
    exact h.meet y' hy' y h₂ he ▸ hy'
  · rintro (⟨y', hy', he⟩ | ⟨⟨z, s⟩, ⟨hz, -⟩, he⟩) <;>
      refine (hun.ge (mem_univ (y : Y))).elim (fun h₁ => ?_) id <;>
      rw [← h.lower_far y h₁ hy] at he
    · exact h.meet y h₁ y' hy' he.symm ▸ hy'
    · obtain ⟨t, x, -, hyt, -⟩ := h.lower_meet y h₁ z s (mem_closedBall_zero_iff.1 hz) he.symm
      exact hyt ▸ (hU _ _).2.2 (by simp)

end Sides

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o} {K : Knot.Link (𝓡 3) Y 1}
  {c : Fin (D.genus + 1 - 1) → Circle → D.Surface} {Y' : Type} [TopologicalSpace Y'] [T2Space Y']
  [CompactSpace Y'] [ChartedSpace E3 Y'] [IsManifold (𝓡 3) ∞ Y']
  {o' : Manifold.Orientation (𝓡 3) Y'} {D' : AnalyticDiagram o'}
  {f : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface}

/-- **A diagram of the surgery.**  If the circles `c` cut the upper side of the surgery into a ball,
the manifold of the diagram with the upper circles `c` is the surgery. -/
theorem IsSurfaceSurgery.isOrientedDehnSurgery {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M} {U : Knot.Tube K}
    (hM : IsOrientedDehnSurgery o U (fun _ => 0) (fun _ => 1) oM)
    (hU : IsSurfaceTube D.lowerBody D.upperBody U) {e : K.complement → M}
    (he : IsOrientedComplement o oM e) {g₁ g₂ : Y → M} {v : ℂ × ℝ → M}
    (h : IsSurfaceSurgery D.lowerBody D.upperBody U e g₁ g₂ v) {G : E3 → M}
    {δ : Fin (D.genus + 1 - 1) × Bool → E2 → E3}
    (hG : IsBallCut (upperSide D.upperBody g₂ v) (range (g₁ ∘ D.inclusion))
      (fun i => range (g₁ ∘ D.inclusion ∘ c i)) G δ)
    (hf : HasSameLowerHalf D D' f)
    (hc : range (fun i => range (f ∘ c i)) = range (range ∘ D'.upper)) :
    IsOrientedDehnSurgery o U (fun _ => 0) (fun _ => 1) o' := by
  have hC := D.isDiagram.complexStructure
  have hC' := D'.isDiagram.complexStructure
  have hun := hC.isHeegaardSplitting.union_eq_univ
  obtain ⟨hes, hesm, oW, hoW, hoe⟩ := he
  -- the map of the surface
  let s : Y' → M := extend D'.inclusion (fun x => g₁ (D.inclusion (f.symm x)))
    fun _ => g₁ (D.inclusion D.basepoint)
  have hs' : ∀ x, s (D'.inclusion x) = g₁ (D.inclusion (f.symm x)) :=
    hC'.isEmbedding.injective.extend_apply _ _
  have hs : ∀ x, s (D'.inclusion (f x)) = g₁ (D.inclusion x) := fun x => by
    rw [hs', f.symm_apply_apply]
  have hmem : ∀ x, D.inclusion x ∈ D.lowerBody ∩ D.upperBody := fun x =>
    hC.range_eq ▸ mem_range_self x
  have hgc : Continuous fun x => g₁ (D.inclusion x) :=
    h.continuousOn_lower.comp_continuous hC.contMDiff.continuous fun x => (hmem x).1
  have hsb : BijOn s (D'.lowerBody ∩ D'.upperBody) (range (g₁ ∘ D.inclusion)) := by
    rw [← hC'.range_eq]
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨f.symm x, (hs' x).symm⟩
    · rintro _ ⟨x, rfl⟩ _ ⟨x', rfl⟩ hx
      rw [hs', hs'] at hx
      rw [f.symm.injective (hC.isEmbedding.injective (h.injOn_lower (hmem _).1 (hmem _).1 hx))]
    · rintro _ ⟨x, rfl⟩
      exact ⟨_, mem_range_self (f x), hs x⟩
  have hsc : ContinuousOn s (D'.lowerBody ∩ D'.upperBody) := by
    rw [← hC'.range_eq, continuousOn_iff_continuous_domRestrict,
      ← hC'.isEmbedding.toHomeomorph.comp_continuous_iff']
    exact (hgc.comp f.symm.continuous).congr fun x => (hs' x).symm
  have hcurve : ∀ {m m' : ℕ} {γ : Fin m → Circle → D.Surface} {β : Fin m' → Circle → D'.Surface},
      range (fun i => range (f ∘ γ i)) = range (range ∘ β) →
        range (fun i => s '' range (D'.inclusion ∘ β i)) =
          range fun i => range (g₁ ∘ D.inclusion ∘ γ i) := fun {m m' γ β} hr => by
    have := congrArg (image fun A => s '' (D'.inclusion '' A)) hr
    rw [← range_comp, ← range_comp] at this
    refine (congrArg range (funext fun i => ?_)).trans (this.symm.trans
      (congrArg range (funext fun i => ?_)))
    · rw [comp_apply, comp_apply, range_comp]
    · rw [comp_apply, ← range_comp, ← range_comp]
      exact congrArg range (funext fun u => hs _)
  -- the lower handlebody
  obtain ⟨G₀, d₀, h₀⟩ := exists_isBallCut_fst D.isDiagram.isPointed.isHeegaardDiagram
  have h₁ := h₀.map h.continuousOn_lower h.injOn_lower
  rw [← hC.range_eq, ← range_comp] at h₁
  obtain ⟨Φ, hΦ, hΦ₁, hΦ₂⟩ := exists_homeomorph_of_isBallCut
    D'.isDiagram.isPointed.isHeegaardDiagram h.cover
    (by rw [range_comp, hC.range_eq]; exact h.inter_subset hU) h₁ hG hsc hsb
    ((hcurve hf.2.1).trans (congrArg range (funext fun i => range_comp _ _))) (hcurve hc)
  -- the orientation, far from the knot
  have hp : tubeAnnulus U 0 3 ∈ K.complement := tube_apply_mem_complement U 0 (by norm_num)
  obtain ⟨Ψ, hΨ⟩ := exists_diffeomorph_of_surface D D' hf.1 hesm hes.injective hoW hoe Φ hΦ₁ hΦ₂
    (y₀ := ⟨_, hp⟩) (hC.range_eq ▸ ⟨(hU _ _).1.2 (by simp), (hU _ _).2.2 (by simp)⟩) (by
      have hO : ∀ᶠ y : K.complement in 𝓝 ⟨_, hp⟩, (y : Y) ∈ U 0 '' (univ ×ˢ {w | 2 < ‖w‖}) :=
        continuous_subtype_val.continuousAt.eventually ((U.isOpenMap 0 _ (isOpen_univ.prod
          (isOpen_lt continuous_const continuous_norm))).mem_nhds
            ⟨(0, ((3 : ℝ) : ℂ)), ⟨mem_univ _, by norm_num⟩, rfl⟩)
      filter_upwards [hO] with y hy
      have hfar : (y : Y) ∉ U 0 '' (univ ×ˢ ball 0 2) := by
        obtain ⟨p, hp, hpy⟩ := hy
        rintro ⟨q, hq, hqy⟩
        have := (U.apply_eq_iff.1 (hpy.trans hqy.symm)).2.1
        exact lt_irrefl _ ((mem_ball_zero_iff.1 hq.2).trans (this ▸ hp.2))
      refine ⟨(h.mem_iff hU hun hfar).1, (h.mem_iff hU hun hfar).2, fun x hx => ?_⟩
      have hm := hmem x
      rw [hx] at hm
      rw [← h.lower_far y hm.1 hfar, ← hx, ← hs, hΦ (hC'.range_eq ▸ mem_range_self _)])
  exact FloerTheory.PoincareTopology.isOrientedDehnSurgery_of_diffeomorph hM Ψ.symm
    hΨ.diffeomorph_symm

end FloerAnalysis.TwoHandleLink

end
