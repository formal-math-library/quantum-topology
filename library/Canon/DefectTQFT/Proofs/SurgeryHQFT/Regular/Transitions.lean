/-
The tetrahedra and sewn charts of a system as charts that agree smoothly.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.Face
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph

/-!
# Transitions of the charts of a system

The open tetrahedra and the sewn charts around the barycentres of common faces differ, where they
meet, by diffeomorphisms of space: the identity, the coordinates at a face, or the reflection of
the sewn chart read from the other side.

## Main definitions

* `DefectTQFT.SmoothlyRelated`: two maps that differ by a local diffeomorphism of space.
* `DefectTQFT.TetraSystem.reflectDiffeo`: the reflection in the face of a sewn chart.

## Main results

* `DefectTQFT.TetraSystem.chart_related_chart`, `DefectTQFT.TetraSystem.chart_related_sew`,
  `DefectTQFT.TetraSystem.sew_related_sew`: the transitions.
-/

open Set Filter Function Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT

/-- Near `p` the map `φ` is `ψ` after a local diffeomorphism of space that carries `p` to `q`. -/
def SmoothlyRelated {M : Type} (φ ψ : (ℝ × ℝ × ℝ) → M) (p q : ℝ × ℝ × ℝ) : Prop :=
  ∃ g : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ), IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ g p ∧
    g p = q ∧ φ =ᶠ[𝓝 p] ψ ∘ g

namespace SmoothlyRelated

variable {M : Type} {φ ψ χ : (ℝ × ℝ × ℝ) → M} {p q r : ℝ × ℝ × ℝ}

theorem apply_eq (h : SmoothlyRelated φ ψ p q) : φ p = ψ q := by
  obtain ⟨g, -, rfl, hev⟩ := h
  exact hev.eq_of_nhds

theorem of_diffeomorph (e : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ))
    (h : φ =ᶠ[𝓝 p] ψ ∘ e) :
    SmoothlyRelated φ ψ p (e p) :=
  ⟨e, e.isLocalDiffeomorph p, rfl, h⟩

theorem refl (φ : (ℝ × ℝ × ℝ) → M) (p : ℝ × ℝ × ℝ) : SmoothlyRelated φ φ p p :=
  of_diffeomorph (Diffeomorph.refl _ _ _) Filter.EventuallyEq.rfl

theorem symm (h : SmoothlyRelated φ ψ p q) : SmoothlyRelated ψ φ q p := by
  obtain ⟨g, hg, rfl, hev⟩ := h
  have hback : hg.localInverse (g p) = p := hg.localInverse_left_inv hg.localInverse_mem_target
  refine ⟨hg.localInverse, hg.localInverse_isLocalDiffeomorphAt, hback, ?_⟩
  have ht : Tendsto hg.localInverse (𝓝 (g p)) (𝓝 p) := by
    simpa only [hback] using hg.localInverse_contMDiffAt.continuousAt.tendsto
  filter_upwards [ht.eventually hev, hg.localInverse_eventuallyEq_right] with y h₁ h₂
  rw [Function.comp_apply, h₁]
  exact (congrArg ψ h₂).symm

theorem trans (h : SmoothlyRelated φ ψ p q) (h' : SmoothlyRelated ψ χ q r) :
    SmoothlyRelated φ χ p r := by
  obtain ⟨g, hg, rfl, hev⟩ := h
  obtain ⟨g', hg', rfl, hev'⟩ := h'
  refine ⟨g' ∘ g, IsLocalDiffeomorphAt.comp _ _ hg hg', rfl, ?_⟩
  filter_upwards [hev, hg.contMDiffAt.continuousAt.tendsto.eventually hev'] with x h₁ h₂
  exact h₁.trans h₂

theorem comp_left {N : Type} (f : M → N) (h : SmoothlyRelated φ ψ p q) :
    SmoothlyRelated (f ∘ φ) (f ∘ ψ) p q := by
  obtain ⟨g, hg, hq, hev⟩ := h
  exact ⟨g, hg, hq, hev.fun_comp f⟩

theorem isLocalDiffeomorphAt [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    (h : SmoothlyRelated φ ψ p q) (hψ : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞ ψ q) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞ φ p := by
  obtain ⟨g, hg, rfl, hev⟩ := h
  exact (IsLocalDiffeomorphAt.comp _ _ hg hψ).congr_of_eventuallyEq hev

end SmoothlyRelated

namespace TetraSystem

/-- The reflection in the face of a sewn chart. -/
def reflectDiffeo : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ) :=
  (((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ))) : (ℝ × ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ × ℝ)).toDiffeomorph

variable {W : Type} [TopologicalSpace W] {B : Set W} {T : TetraSystem W B}

/-- Open tetrahedra meet only in the same points. -/
theorem chart_related_chart {t t' : Fin T.card} {p q : ℝ × ℝ × ℝ}
    (hp : p ∈ DualModel.openTetrahedron)
    (hq : q ∈ DualModel.openTetrahedron) (h : T.chart t p = T.chart t' q) :
    SmoothlyRelated (T.chart t) (T.chart t') p q := by
  rcases T.eq_of_chart_eq_chart (DualModel.openTetrahedron_subset_openStar hp)
    (openTetrahedron_mem_stdSimplex hq) h with ⟨rfl, rfl⟩ | ⟨j, -, -, hj, -⟩
  · exact SmoothlyRelated.refl _ _
  · exact absurd hj (hp j).ne'

/-- An open tetrahedron misses the faces. -/
theorem chart_ne_faceMap {t : Fin T.card} {p : ℝ × ℝ × ℝ} (hp : p ∈ DualModel.openTetrahedron)
    (a : Fin T.card × Fin 4) {w : ℝ × ℝ × ℝ} (hw : w ∈ ball (0 : ℝ × ℝ × ℝ) (1 / 12))
    (h0 : w.2.2 = 0) :
    T.chart t p ≠ T.faceMap a w := fun h => by
  rcases T.eq_of_chart_eq_chart (DualModel.openTetrahedron_subset_openStar hp)
    (faceDiffeo_mem_openStar a.2 hw h0.ge).1 h with ⟨-, e⟩ | ⟨j, -, -, hj, -⟩
  · exact (hp a.2).ne' (by rw [e, bary_faceDiffeo_self, h0, zero_div])
  · exact (hp j).ne' hj

/-- Off the face the sewn chart is a tetrahedron. -/
theorem exists_chart_related_sew (a b : Fin T.card × Fin 4) {w : ℝ × ℝ × ℝ}
    (hw : w ∈ ball (0 : ℝ × ℝ × ℝ) (1 / 12)) (hs : w.2.2 ≠ 0) :
    ∃ (t : Fin T.card) (p : ℝ × ℝ × ℝ), p ∈ DualModel.openTetrahedron ∧
      SmoothlyRelated (T.sew a b) (T.chart t) w p := by
  rcases lt_or_gt_of_ne hs with hs | hs
  · exact ⟨a.1, faceDiffeo a.2 (w.1, w.2.1, -w.2.2),
      faceDiffeo_mem_openTetrahedron a.2 (reflect_mem_ball hw) (by simpa using hs),
      SmoothlyRelated.of_diffeomorph (reflectDiffeo.trans (faceDiffeo a.2))
        (T.sew_eventuallyEq_left a b hs)⟩
  · exact ⟨b.1, _, faceDiffeo_mem_openTetrahedron b.2 hw hs,
      SmoothlyRelated.of_diffeomorph (faceDiffeo b.2) (T.sew_eventuallyEq_right a b hs)⟩

/-- Where an open tetrahedron meets a sewn chart they agree smoothly. -/
theorem chart_related_sew {t : Fin T.card} {p : ℝ × ℝ × ℝ} (hp : p ∈ DualModel.openTetrahedron)
    {a b : Fin T.card × Fin 4} {w : ℝ × ℝ × ℝ} (hw : w ∈ ball (0 : ℝ × ℝ × ℝ) (1 / 12))
    (h : T.chart t p = T.sew a b w) : SmoothlyRelated (T.chart t) (T.sew a b) p w := by
  by_cases hs : w.2.2 = 0
  · rw [T.sew_of_le a b hs.le] at h
    exact absurd h (chart_ne_faceMap hp a (reflect_mem_ball hw) (by simp [hs]))
  · obtain ⟨t', p', hp', hR⟩ := exists_chart_related_sew a b hw hs
    exact (chart_related_chart hp hp' (h.trans hR.apply_eq)).trans hR.symm

/-- Where two sewn charts meet they agree smoothly. -/
theorem sew_related_sew {a b a' b' : Fin T.card × Fin 4} (hab : T.mate a = some b)
    (hab' : T.mate a' = some b') {w w' : ℝ × ℝ × ℝ} (hw : w ∈ ball (0 : ℝ × ℝ × ℝ) (1 / 12))
    (hw' : w' ∈ ball (0 : ℝ × ℝ × ℝ) (1 / 12)) (h : T.sew a b w = T.sew a' b' w') :
    SmoothlyRelated (T.sew a b) (T.sew a' b') w w' := by
  by_cases hs : w.2.2 = 0
  swap
  · obtain ⟨t, p, hp, hR⟩ := exists_chart_related_sew a b hw hs
    exact hR.trans (chart_related_sew hp hw' (hR.apply_eq.symm.trans h))
  by_cases hs' : w'.2.2 = 0
  swap
  · obtain ⟨t, p, hp, hR⟩ := exists_chart_related_sew a' b' hw' hs'
    exact ((hR.trans (chart_related_sew hp hw (hR.apply_eq.symm.trans h.symm)))).symm
  have e₀ : ∀ z : (ℝ × ℝ × ℝ), z.2.2 = 0 → (z.1, z.2.1, -z.2.2) = z := fun z hz =>
    Prod.ext rfl (Prod.ext rfl (by simp [hz]))
  rw [T.sew_of_le a b hs.le, T.sew_of_le a' b' hs'.le, e₀ w hs, e₀ w' hs'] at h
  rcases T.eq_of_faceMap_eq hw hs.ge hw' hs'.ge h with ⟨e₁, e₂⟩ | ⟨hm, rfl, -⟩
  · have hj := congrArg (fun p => DualModel.bary p a.2) e₂
    rw [bary_faceDiffeo_self, hs, zero_div] at hj
    obtain rfl : a = a' := Prod.ext e₁ (eq_of_bary_faceDiffeo_eq_zero hw' hj.symm).1
    obtain rfl : b = b' := Option.some_injective _ (hab.symm.trans hab')
    obtain rfl : w = w' := (faceDiffeo a.2).injective e₂
    exact SmoothlyRelated.refl _ _
  · obtain rfl : b = a' := Option.some_injective _ (hab.symm.trans hm)
    obtain rfl : a = b' := Option.some_injective _ ((T.mate_symm a b hab).symm.trans hab')
    have hR := SmoothlyRelated.of_diffeomorph (φ := T.sew a b) (ψ := T.sew b a) (p := w)
      reflectDiffeo (by
      filter_upwards [isOpen_ball.mem_nhds hw] with z hz
      exact (sew_symm hab hz).symm)
    rwa [show reflectDiffeo w = w from e₀ w hs] at hR

end TetraSystem

end DefectTQFT
