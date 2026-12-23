/-
Coordinates of the boundary of a surface in the half discs of its nodes.
-/
import Canon.Lemmas.BareCurves.BoundaryDirection
import Canon.Lemmas.BareCurves.Node.FlatTangents
import Canon.Lemmas.BareCurves.Node.Gluing

/-!
# Coordinates of the boundary

A half disc at the boundary in which a holomorphic map is linear gives a coordinate of the boundary,
which runs with the orientation.

## Main results

* `BareCurves.mfderiv_nonneg_of_eventually_le`: functions that are least at a point.
* `BareCurves.IsEdgeDisc.exists_coordinate`: the coordinate.
-/

open Filter Manifold Set SkeinCount SkeinsOnBranes Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- At a point where a function on a surface is least, it does not fall in the directions that do
not point outwards. -/
theorem mfderiv_nonneg_of_eventually_le {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] {f : S → ℝ} {p : S}
    (hf : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) f p) (hp : ∀ᶠ q in 𝓝 p, f p ≤ f q)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : 0 ≤ v 0) :
    0 ≤ (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) f p v) := by
  have h1 : IsLocalMinOn (writtenInExtChartAt (𝓡∂ 2) 𝓘(ℝ, ℝ) p f) (range (𝓡∂ 2))
      (extChartAt (𝓡∂ 2) p p) := by
    have h2 := continuousAt_extChartAt_symm (I := 𝓡∂ 2) p
    rw [ContinuousAt, extChartAt_to_inv] at h2
    refine (eventually_nhdsWithin_of_eventually_nhds (h2.eventually hp)).mono fun y hy => ?_
    show f ((extChartAt (𝓡∂ 2) p).symm (extChartAt (𝓡∂ 2) p p)) ≤ _
    rwa [extChartAt_to_inv]
  rw [hf.mfderiv]
  refine h1.hasFDerivWithinAt_nonneg ((mdifferentiableAt_iff _ _).1 hf).2.hasFDerivWithinAt
    (mem_posTangentConeAt_of_segment_subset
      ((𝓡∂ 2).convex_range.segment_subset (mem_range_self _) ?_))
  have hr := extChartAt_target_subset_range p (mem_extChartAt_target (I := 𝓡∂ 2) p)
  rw [range_modelWithCornersEuclideanHalfSpace] at hr ⊢
  exact add_nonneg (show (0 : ℝ) ≤ extChartAt (𝓡∂ 2) p p 0 from hr) hv

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {S' : Type} [TopologicalSpace S']
  [ChartedSpace (EuclideanHalfSpace 2) S'] [BorderedRiemannSurface S'] {n : ℕ} {γ : Fin n → ℝ → S}
  {j : Fin n} {s : ℝ}

/-- **The coordinate of the boundary** in a half disc in which a holomorphic map is linear. -/
theorem IsEdgeDisc.exists_coordinate (hγ : IsBoundaryLoops γ) {J : EndoField E X} {v : S' → X}
    {e : S → S'} (he : IsOrientedDiffeo e) (hv : IsEdgeHolomorphic J v) {ρ : ℝ} {α : ℂ → S}
    (hα : IsEdgeDisc ρ α) {φ : X → Fin 3 → ℂ} {x : Fin 3 → ℂ} (hx : x ≠ 0)
    (hφ : ∀ a ∈ halfDisc ρ, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) ∞ φ (v (e (α a))))
    (hφJ : ∀ a ∈ halfDisc ρ, ∀ w,
      (show Fin 3 → ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) φ (v (e (α a))) (J (v (e (α a))) w)) =
        Complex.I • (show Fin 3 → ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) φ (v (e (α a))) w))
    (hφα : ∀ a ∈ halfDisc ρ, φ (v (e (α a))) = a • x) {a : ℝ} (ha : (a : ℂ) ∈ halfDisc ρ)
    (hs : γ j s = α a) :
    ∃ b : ℝ → ℝ, b s = a ∧ ContDiffAt ℝ ∞ b s ∧ 0 < deriv b s ∧
      ∀ᶠ s' in 𝓝 s, (b s' : ℂ) ∈ halfDisc ρ ∧ γ j s' = α (b s') := by
  obtain ⟨⟨Φ, rfl⟩, ho⟩ := he
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hx
  let A : (Fin 3 → ℂ) →L[ℂ] ℂ := (x k)⁻¹ • ContinuousLinearMap.proj k
  have hA (z : ℂ) : A (z • x) = z := by
    rw [map_smul]
    simp [A, inv_mul_cancel₀ hk]
  have hb (p : S) (hp : p ∈ (𝓡∂ 2).boundary S) : Φ p ∈ (𝓡∂ 2).boundary S' :=
    (Set.ext_iff.1 (Φ.isLocalDiffeomorph.preimage_boundary (by simp)) p).2 hp
  have hvd := hv.1.mdifferentiable (by simp)
  have hΦd := Φ.mdifferentiable (by simp)
  have hφd := (hφ a ha).mdifferentiableAt (by simp)
  have hp : α a ∈ (𝓡∂ 2).boundary S := (hα.mem_boundary_iff a ha).2 rfl
  -- the derivatives
  let D : E →L[ℝ] (Fin 3 → ℂ) := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) φ (v (Φ (α a)))
  let D' : EuclideanSpace ℝ (Fin 2) →L[ℝ] E := mfderiv (𝓡∂ 2) 𝓘(ℝ, E) v (Φ (α a))
  obtain ⟨l, hl, m, c, hc, h0, h1⟩ := exists_mfderiv_boundary (hΦd (α a)) (ho _) (hb _ hp)
  have h2 : D (D' (EuclideanSpace.single 0 1)) =
      Complex.I • D (D' (EuclideanSpace.single 1 1)) :=
    (congrArg D (hv.2 _ (hb _ hp))).trans (hφJ a ha _)
  have hO : ∀ᶠ q in 𝓝 (α a), ∃ z ∈ halfDisc ρ, α z = q := by
    filter_upwards [(hα.isOpen_image isOpen_univ).mem_nhds ⟨a, ⟨ha, mem_univ _⟩, rfl⟩] with q hq
    exact ⟨_, hq.choose_spec.1.1, hq.choose_spec.2⟩
  have hΦ' : (show EuclideanSpace ℝ (Fin 2) →L[ℝ] E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (v ∘ Φ) (α a)) =
      D'.comp (show EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
        mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ (α a)) := mfderiv_comp _ (hvd _) (hΦd _)
  obtain ⟨τ, hτ0, hτ⟩ : ∃ τ : ℝ, τ ≠ 0 ∧ D (D' (EuclideanSpace.single 1 1)) = τ • x := by
    obtain ⟨c', hc'⟩ := hα.exists_smul_eq ha rfl (u := v ∘ Φ) ((hvd _).comp _ (hΦd _)) hφd (v := x)
      (by
        have h3 : ∀ᶠ s : ℝ in 𝓝 a, ‖(s : ℂ)‖ < ρ :=
          Complex.continuous_ofReal.norm.continuousAt.eventually_lt_const ha.2
        exact h3.mono fun s hs => hφα s ⟨le_rfl, hs⟩)
    have h3 : c' • D (D' (c • EuclideanSpace.single 1 1)) = x := by
      refine Eq.trans ?_ hc'
      exact congrArg (fun y => c' • D y)
        ((congrArg D' h1.symm).trans (DFunLike.congr_fun hΦ' _).symm)
    rw [map_smul, map_smul, smul_smul] at h3
    have h4 : c' * c ≠ 0 := fun h => hx (by rw [← h3, h, zero_smul])
    exact ⟨(c' * c)⁻¹, inv_ne_zero h4, by rw [← h3, inv_smul_smul₀ h4]⟩
  -- the sign
  have hτ1 : 0 < τ := by
    let L : (Fin 3 → ℂ) →L[ℝ] ℝ := Complex.imCLM.comp (A.restrictScalars ℝ)
    have h3 := L.hasMFDerivAt.comp (α a) (hφd.hasMFDerivAt.comp (α a)
      ((hvd _).hasMFDerivAt.comp (α a) (hΦd _).hasMFDerivAt))
    have h4 := mfderiv_nonneg_of_eventually_le h3.mdifferentiableAt (hO.mono fun q hq => by
      obtain ⟨z, hz, rfl⟩ := hq
      show (A (φ (v (Φ (α a))))).im ≤ (A (φ (v (Φ (α z))))).im
      rw [hφα _ ha, hφα _ hz, hA, hA]
      exact hz.1) (v := EuclideanSpace.single 0 1) (by simp)
    rw [h3.mfderiv] at h4
    have h5 : L (D (D' (l • EuclideanSpace.single 0 1 + m • EuclideanSpace.single 1 1))) =
        l * τ := by
      have h6 : L (Complex.I • τ • x) = τ := by
        show (A (Complex.I • (τ : ℂ) • x)).im = τ
        rw [smul_smul, hA]
        simp
      have h7 : L (τ • x) = 0 := (congrArg Complex.im (hA τ)).trans (Complex.ofReal_im τ)
      simp only [map_add, map_smul, h2, hτ, h6, h7, smul_eq_mul, mul_zero, add_zero]
    have h6 : 0 ≤ l * τ := (h4.trans_eq (congrArg (fun y => L (D (D' y))) h0)).trans_eq h5
    exact (nonneg_of_mul_nonneg_right h6 hl).lt_of_ne' hτ0
  let L : (Fin 3 → ℂ) →L[ℝ] ℝ := Complex.reCLM.comp (A.restrictScalars ℝ)
  have hd : ContDiffAt ℝ ∞ (fun s => L (φ (v (Φ (γ j s))))) s := by
    rw [← contMDiffAt_iff_contDiffAt]
    exact L.contMDiff.contMDiffAt.comp s (ContMDiffAt.comp s (hs ▸ hφ a ha)
      (hv.1.comp (Φ.contMDiff.comp (hγ.1 j).1)).contMDiffAt)
  refine ⟨fun s => L (φ (v (Φ (γ j s)))), ?_, hd, ?_, ?_⟩
  · show (A (φ (v (Φ (γ j s))))).re = a
    rw [hs, hφα _ ha, hA]
    rfl
  · obtain ⟨r, hr, h3⟩ := exists_mfderiv_eq_smul_of_boundary hγ isOpen_univ (mem_univ (γ j s))
      Φ.contMDiff.contMDiffOn (fun p _ => ho p) (fun p _ => hb p) hv.1
    have h4 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s => v (Φ (γ j s))) s :=
      (hv.1.comp (Φ.contMDiff.comp (hγ.1 j).1)).mdifferentiable (by simp) s
    let T : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s => v (Φ (γ j s))) s
    have h5 : HasFDerivAt (fun s => L (φ (v (Φ (γ j s))))) (L.comp (D.comp T)) s := by
      refine (L.hasMFDerivAt.comp s (HasMFDerivAt.comp s ?_ h4.hasMFDerivAt)).hasFDerivAt
      rw [hs]
      exact hφd.hasMFDerivAt
    rw [hs] at h3
    have h6 : L (D (r • D' (EuclideanSpace.single 1 1))) = r * τ := by
      rw [map_smul, hτ, map_smul]
      exact congrArg (r * ·) (congrArg Complex.re (hA τ))
    rw [h5.hasDerivAt.deriv]
    exact (mul_pos hr hτ1).trans_eq (h6.symm.trans (congrArg (fun y => L (D y)) h3.symm))
  · filter_upwards [((hγ.1 j).1.continuous.tendsto' s (α a) hs).eventually hO] with s' hs'
    obtain ⟨z, hz, hz'⟩ := hs'
    have h3 : z.im = 0 := (hα.mem_boundary_iff z hz).1 (hz' ▸ ((hγ.1 j).2 s').2.1)
    have h4 : ((L (φ (v (Φ (γ j s')))) : ℝ) : ℂ) = z := by
      rw [← hz', hφα z hz]
      exact Complex.ext (show (A (z • x)).re = z.re by rw [hA]) h3.symm
    rw [h4]
    exact ⟨hz, hz'.symm⟩

end BareCurves
