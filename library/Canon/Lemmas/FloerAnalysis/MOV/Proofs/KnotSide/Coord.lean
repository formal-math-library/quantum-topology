/-
A function made linear about a point of a cut, unchanged away from the chart.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.Blend

/-!
# A function linear near a point of a cut, unchanged elsewhere

As in `Bridge.Stable.exists_isSplitting_eq_coord`, the function and the cut are blended with a
multiple of a coordinate near a point of the level; recorded here is that neither changes outside
the chart, so that what depends on germs along a set missing the chart is kept.

## Main results

* `FloerAnalysis.MOV.exists_isSplitting_eq_coord_germ`.
-/

noncomputable section

open Set Metric Filter Function
open scoped Manifold ContDiff Topology

namespace FloerAnalysis.MOV

open Canon Canon.BirthModel

variable {M : ClosedOrientedManifold 3}

/-- Near a point of the level of a splitting at which the cut is the function less a constant, the
function becomes a multiple of the coordinate which cuts out the same side, with the same field,
side and germs outside the chart. -/
theorem exists_isSplitting_eq_coord_germ {f h : M.carrier → ℝ}
    {X : M.carrier → EuclideanSpace ℝ (Fin 3)} {c : ℝ} (hs : IsSplitting f X h)
    (hf : IsMorseFunction (𝓡 3) f) {e : OpenPartialHomeomorph M.carrier Space}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier) {x : M.carrier} (hx : x ∈ e.source)
    (hex : e x = 0) (hx0 : h x = 0) (hside : ∀ y ∈ e.source, h y < 0 ↔ e y 0 < 0)
    (hlevel : h =ᶠ[𝓝 x] fun y => f y - c) :
    ∃ (G k : M.carrier → ℝ) (a : ℝ) (N : Set M.carrier), IsMorseFunction (𝓡 3) G ∧
      IsSplitting G X k ∧ {y | k y < 0} = {y | h y < 0} ∧ 0 < a ∧ N ∈ 𝓝 x ∧
      (∀ y ∉ e.source, G =ᶠ[𝓝 y] f) ∧ ∀ y ∈ N, k y = G y - c ∧ k y = a * e y 0 := by
  obtain ⟨U, hUs, hU, hxU⟩ := mem_nhds_iff.1 (inter_mem (e.open_source.mem_nhds hx) hlevel)
  set e₁ := e.restrOpen U hU
  have he₁ : e₁ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier :=
    e₁.mem_maximalAtlas_of_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas he).mono inter_subset_left)
      ((contMDiffOn_symm_of_mem_maximalAtlas he).mono inter_subset_left)
  have hx₁ : x ∈ e₁.source := ⟨hx, hxU⟩
  have h0 : (0 : Space) ∈ e₁.target := hex ▸ e₁.map_source hx₁
  have hlev : ∀ y ∈ e₁.source, h y = f y - c := fun y hy => (hUs hy.2).2
  -- the cut and the field in the chart
  set F : Space → ℝ := fun z => h (e₁.symm z)
  have hF : ContDiffOn ℝ ∞ F e₁.target := contMDiffOn_iff_contDiffOn.1
    (hs.cut.contMDiff.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he₁))
  set W : Space → Space := chartVelocity e₁ X
  have hW : ContinuousAt W 0 :=
    (continuousOn_chartVelocity he₁ hs.pseudoGradient.contMDiff_field).continuousAt
      (e₁.open_target.mem_nhds h0)
  have hrate : ∀ y ∈ e₁.source, ∀ (u : M.carrier → ℝ) (g : Space → ℝ),
      DifferentiableAt ℝ g (e₁ y) → (∀ w ∈ e₁.source, u w = g (e₁ w)) →
      differential (𝓡 3) 𝓘(ℝ, ℝ) u y (X y) = fderiv ℝ g (e₁ y) (W (e₁ y)) :=
    fun y hy u g hg heq => by
      rw [MorseDynamics.differential_apply_of_eq_comp he₁ hy (g := g) hg heq]
      simp only [W, chartVelocity, e₁.left_inv hy]
  have hFd : ∀ z ∈ e₁.target, DifferentiableAt ℝ F z := fun z hz =>
    (hF.differentiableOn (by simp)).differentiableAt (e₁.open_target.mem_nhds hz)
  obtain ⟨a, r, E, C, ha, hr, hC, hCO, -, hE, hEC, hEr, hEs, hEd⟩ := Bridge.Stable.exists_blend
    e₁.open_target h0 hF (fun z hz => (hside _ (e₁.map_target hz).1).trans (by
      rw [show e (e₁.symm z) = z from e₁.right_inv hz])) hW (by
      have := hs.cut.pos x hx0
      rwa [hrate x hx₁ h F (hex ▸ hFd 0 h0 : DifferentiableAt ℝ F (e₁ x))
        (fun y hy => by simp only [F, e₁.left_inv hy]), show e₁ x = 0 from hex] at this)
  set D : M.carrier → ℝ := e₁.source.indicator fun y => E (e₁ y)
  have hD : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ D :=
    Bridge.Stable.contMDiff_indicator_comp_chart he₁ hE hC hCO hEC
  set C' := e₁.symm '' C
  have hC' : IsClosed C' := (hC.image_of_continuousOn (e₁.continuousOn_symm.mono hCO)).isClosed
  have hCs : C' ⊆ e₁.source := image_subset_iff.2 fun z hz => e₁.map_target (hCO hz)
  have hDev : ∀ (u : M.carrier → ℝ), ∀ y ∉ C', (fun z => u z + D z) =ᶠ[𝓝 y] u := fun u y hy => by
    filter_upwards [hC'.isOpen_compl.mem_nhds hy] with z hz
    by_cases hzs : z ∈ e₁.source
    · simp only [D, indicator_of_mem hzs,
        hEC _ fun h' => hz ⟨_, h', e₁.left_inv hzs⟩, add_zero]
    · simp only [D, indicator_of_notMem hzs, add_zero]
  set G : M.carrier → ℝ := fun y => f y + D y
  set k : M.carrier → ℝ := fun y => h y + D y
  have hkeq : ∀ y ∈ e₁.source, k y = F (e₁ y) + E (e₁ y) := fun y hy => by
    simp only [k, F, D, indicator_of_mem hy, e₁.left_inv hy]
  have hGeq : ∀ y ∈ e₁.source, G y = F (e₁ y) + E (e₁ y) + c := fun y hy => by
    rw [← hkeq y hy]; simp only [k, G, hlev y hy]; ring
  have hpos : ∀ y ∈ C', 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) G y (X y) ∧
      0 < differential (𝓡 3) 𝓘(ℝ, ℝ) k y (X y) := fun y hy => by
    have hys := hCs hy
    have hyC : e₁ y ∈ C := by
      obtain ⟨z, hz, rfl⟩ := hy
      rwa [e₁.right_inv (hCO hz)]
    have hd := hFd _ (e₁.map_source hys)
    have hd' : DifferentiableAt ℝ E (e₁ y) := hE.differentiable (by simp) _
    rw [hrate y hys G (fun w => F w + E w + c) ((hd.add hd').add_const c) hGeq,
      hrate y hys k (fun w => F w + E w) (hd.add hd') hkeq, fderiv_add_const,
      fderiv_fun_add hd hd']
    exact ⟨hEd _ hyC, hEd _ hyC⟩
  have hncf : ∀ y ∈ C', ¬IsCriticalPoint (𝓡 3) f y := fun y hy hc => by
    refine (hpos y hy).1.ne' ?_
    rw [hs.pseudoGradient.eq_zero y hc]
    exact map_zero _
  have hcrit : ∀ y, IsCriticalPoint (𝓡 3) G y ↔ IsCriticalPoint (𝓡 3) f y := fun y => by
    by_cases hy : y ∈ C'
    · exact iff_of_false (fun hc => (hpos y hy).1.ne' (DFunLike.congr_fun hc.2 (X y))) (hncf y hy)
    · exact isCriticalPoint_iff_of_eventuallyEq (hDev f y hy)
  have hneg : ∀ y, k y < 0 ↔ h y < 0 := fun y => by
    by_cases hy : y ∈ e₁.source
    · rw [hkeq y hy, hEs _ (e₁.map_source hy)]
      simp only [F, e₁.left_inv hy]
    · simp only [k, D, indicator_of_notMem hy, add_zero]
  have hlow : ∀ y, IsCriticalPoint (𝓡 3) f y → (IsLowCritical G y ↔ IsLowCritical f y) :=
    fun y hy => by
      have hh : chartHessian (𝓡 3) G y = chartHessian (𝓡 3) f y :=
        chartHessian_congr (hDev f y fun h' => hncf y h' hy)
      simp only [IsLowCritical, hcrit, hh]
  refine ⟨G, k, a, e₁.source ∩ e₁ ⁻¹' ball 0 r,
    ⟨hf.1.add hD, fun y hy => (hf.2 y ((hcrit y).1 hy)).congr_of_eventuallyEq
      (hDev f y fun h' => hncf y h' ((hcrit y).1 hy))⟩,
    ⟨⟨hs.pseudoGradient.contMDiff_field, fun y hy =>
      hs.pseudoGradient.eq_zero y ((hcrit y).1 hy), fun y hy => ?_⟩,
      ⟨hs.cut.contMDiff.add hD, fun y hy => ?_⟩, fun y hy => ?_⟩, Set.ext hneg, ha,
    (e₁.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hx₁, by
      show e x ∈ ball (0 : Space) r
      simp [hex, hr]⟩,
    fun y hy => hDev f y fun h' => hy (hCs h').1, fun y hy => ⟨?_, ?_⟩⟩
  · by_cases hyC : y ∈ C'
    · exact (hpos y hyC).1
    · rw [Canon.differential_congr (hDev f y hyC)]
      exact hs.pseudoGradient.pos y fun hc => hy ((hcrit y).2 hc)
  · by_cases hyC : y ∈ C'
    · exact (hpos y hyC).2
    · rw [Canon.differential_congr (hDev h y hyC)]
      exact hs.cut.pos y ((hDev h y hyC).self_of_nhds ▸ hy)
  · rw [hneg, hlow y ((hcrit y).1 hy)]
    exact hs.neg_iff y ((hcrit y).1 hy)
  · simp only [k, G, hlev y hy.1]
    ring
  · rw [hkeq y hy.1]
    exact hEr _ hy.2

end FloerAnalysis.MOV

end
