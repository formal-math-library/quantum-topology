/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Agreement.Mostow.LinearDilatation
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# The linear dilatation at a point of differentiability and under similarities

At a point where a homeomorphism of a normed space has an invertible derivative `A` the linear
dilatation is that of `A`, the ratio `‖A‖ * ‖A.symm‖` of the greatest and the least stretch, and in
an inner product space the upper limit of the diametral distortion is the same number. So at such a
point it makes no difference whether displacements are measured from the image of the centre or
between the images of opposite points. Composition with a similarity on either side leaves the
dilatation unchanged.

## Main results

* `RefAgreement.Mostow.linearDilatation_of_hasFDerivAt`
* `RefAgreement.Mostow.limsup_diametralDistortion_of_hasFDerivAt`
* `RefAgreement.Mostow.linearDilatation_eq_limsup_diametralDistortion_of_hasFDerivAt`
* `RefAgreement.Mostow.linearDilatation_trans_similarity`
* `RefAgreement.Mostow.linearDilatation_similarity_trans`
* `RefAgreement.Mostow.linearDilatation_le_one_of_similarity`
-/

open scoped ENNReal NNReal Topology
open Filter Metric

namespace RefAgreement.Mostow

section Derivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]

/-- If displacements `D t` on the unit sphere are `c * t` times a linear isomorphism `A` up to
`o(t)`, uniformly on the sphere, the ratio of the greatest and the least of their lengths tends to
the ratio of the greatest and the least stretch of `A`. -/
theorem tendsto_iSup_div_iInf_enorm (A : E ≃L[ℝ] E) {c : ℝ} (hc : 0 < c) (D : ℝ → E → E)
    (hD : ∀ ε > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ u ∈ sphere (0 : E) 1,
      ‖D t u - (c * t) • A u‖ ≤ ε * t) :
    Tendsto (fun t : ℝ => (⨆ u ∈ sphere (0 : E) 1, ‖D t u‖ₑ) /
        ⨅ u ∈ sphere (0 : E) 1, ‖D t u‖ₑ)
      (𝓝[>] 0) (𝓝 (‖(A : E →L[ℝ] E)‖ₑ * ‖(A.symm : E →L[ℝ] E)‖ₑ)) := by
  set G : ℝ → E → ℝ≥0∞ := fun t u => ‖(c * t)⁻¹ • D t u‖ₑ with hG
  have hclose : ∀ ε > 0, ε ≠ ⊤ → ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ u ∈ sphere (0 : E) 1,
      G t u ≤ ‖A u‖ₑ + ε ∧ ‖A u‖ₑ ≤ G t u + ε := by
    intro ε hε hεt
    filter_upwards [hD _ (mul_pos hc (ENNReal.toReal_pos hε.ne' hεt)),
      self_mem_nhdsWithin] with t ht (ht0 : 0 < t) u hu
    have h : ‖(c * t)⁻¹ • D t u - A u‖ₑ ≤ ε := by
      rw [← ofReal_norm, ← ENNReal.ofReal_toReal hεt]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [show (c * t)⁻¹ • D t u - A u = (c * t)⁻¹ • (D t u - (c * t) • A u) by
        rw [smul_sub, inv_smul_smul₀ (mul_pos hc ht0).ne'],
        norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
      exact (ht u hu).trans_eq (by ring)
    constructor
    · calc G t u = ‖A u + ((c * t)⁻¹ • D t u - A u)‖ₑ := by rw [add_sub_cancel]
        _ ≤ ‖A u‖ₑ + ε := (enorm_add_le _ _).trans (add_le_add le_rfl h)
    · calc ‖A u‖ₑ = ‖(c * t)⁻¹ • D t u - ((c * t)⁻¹ • D t u - A u)‖ₑ := by rw [sub_sub_cancel]
        _ ≤ G t u + ε := enorm_sub_le.trans (add_le_add le_rfl h)
  have hsup : Tendsto (fun t => ⨆ u ∈ sphere (0 : E) 1, G t u) (𝓝[>] 0)
      (𝓝 ‖(A : E →L[ℝ] E)‖ₑ) := by
    refine (ENNReal.tendsto_nhds enorm_ne_top).2 fun ε hε => ?_
    rcases eq_or_ne ε ⊤ with rfl | hεt
    · simp
    filter_upwards [hclose ε hε hεt] with t ht
    refine ⟨?_, iSup₂_le fun u hu => (ht u hu).1.trans (add_le_add ?_ le_rfl)⟩
    · rw [tsub_le_iff_right, ← iSup_enorm_sphere]
      exact iSup₂_le fun u hu => (ht u hu).2.trans
        (add_le_add (le_iSup₂ (f := fun u (_ : u ∈ sphere (0 : E) 1) => G t u) u hu) le_rfl)
    · rw [← iSup_enorm_sphere]
      exact le_iSup₂ (f := fun u (_ : u ∈ sphere (0 : E) 1) => ‖A u‖ₑ) u hu
  have hne : ‖(A.symm : E →L[ℝ] E)‖ₑ ≠ 0 := by
    rw [← ofReal_norm, ne_eq, ENNReal.ofReal_eq_zero, not_le, norm_pos_iff]
    intro h
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    exact hx (A.symm.injective (a₁ := x) (a₂ := 0) (by
      simpa using DFunLike.congr_fun h x))
  have hinf : Tendsto (fun t => ⨅ u ∈ sphere (0 : E) 1, G t u) (𝓝[>] 0)
      (𝓝 ‖(A.symm : E →L[ℝ] E)‖ₑ⁻¹) := by
    refine (ENNReal.tendsto_nhds (ENNReal.inv_ne_top.2 hne)).2 fun ε hε => ?_
    rcases eq_or_ne ε ⊤ with rfl | hεt
    · simp
    filter_upwards [hclose ε hε hεt] with t ht
    rw [← iInf_enorm_sphere]
    refine ⟨le_iInf₂ fun u hu => ?_, ?_⟩
    · rw [tsub_le_iff_right]
      exact (iInf₂_le (f := fun u (_ : u ∈ sphere (0 : E) 1) => ‖A u‖ₑ) u hu).trans (ht u hu).2
    · simp only [ENNReal.iInf_add]
      exact le_iInf₂ fun u hu =>
        (iInf₂_le (f := fun u (_ : u ∈ sphere (0 : E) 1) => G t u) u hu).trans (ht u hu).1
  have hmain := ENNReal.Tendsto.div hsup (Or.inr (ENNReal.inv_ne_zero.2 enorm_ne_top)) hinf
    (Or.inr enorm_ne_top)
  rw [div_eq_mul_inv, inv_inv] at hmain
  refine hmain.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hk : (0 : ℝ) < (c * t)⁻¹ := by positivity
  simp only [hG, enorm_smul, Real.enorm_of_nonneg hk.le, ← ENNReal.mul_iSup,
    ← ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.2 hk).ne' ENNReal.ofReal_ne_top]
  exact ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_pos.2 hk).ne' ENNReal.ofReal_ne_top

omit [Nontrivial E] in
/-- The displacements from the image of a point of differentiability are the derivative up to
`o(t)`, uniformly on the unit sphere. -/
theorem eventually_norm_sub_sub_smul_le {f : E → E} {A : E →L[ℝ] E} {p : E}
    (h : HasFDerivAt f A p) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ u ∈ sphere (0 : E) 1,
      ‖f (p + t • u) - f p - t • A u‖ ≤ ε * t ∧
        ‖f (p - t • u) - f p + t • A u‖ ≤ ε * t := by
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 (h.isLittleO.def hε)
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ⟨ht, htδ⟩ u hu
  have hn : ‖t • u‖ = t := by
    rw [norm_smul, Real.norm_of_nonneg ht.le, mem_sphere_zero_iff_norm.1 hu, mul_one]
  have h1 := hb (y := p + t • u) (by rwa [dist_self_add_left, hn])
  have h2 := hb (y := p - t • u) (by rwa [dist_self_sub_left, hn])
  rw [add_sub_cancel_left, map_smul, hn] at h1
  rw [sub_sub_cancel_left, map_neg, map_smul, sub_neg_eq_add, norm_neg, hn] at h2
  exact ⟨h1, h2⟩

omit [Nontrivial E] in
/-- **The linear dilatation at a point with invertible derivative** is the ratio of the greatest
and the least stretch of the derivative. -/
theorem linearDilatation_of_hasFDerivAt {f : E ≃ₜ E} {A : E ≃L[ℝ] E} {p : E}
    (h : HasFDerivAt f (A : E →L[ℝ] E) p) :
    linearDilatation f p = ‖(A : E →L[ℝ] E)‖ₑ * ‖(A.symm : E →L[ℝ] E)‖ₑ := by
  rcases subsingleton_or_nontrivial E with _ | _
  · rw [show f = A.toHomeomorph from Homeomorph.ext fun x => Subsingleton.elim _ _,
      linearDilatation_continuousLinearEquiv]
  refine Tendsto.limsup_eq ((tendsto_iSup_div_iInf_enorm A one_pos
    (fun t u => f (p + t • u) - f p) fun ε hε => ?_).congr' ?_)
  · filter_upwards [eventually_norm_sub_sub_smul_le h hε] with t ht u hu
    simpa using (ht u hu).1
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [iSup_sphere_eq p ht, iInf_sphere_eq p ht]
    simp only [edist_comm (f p), edist_eq_enorm_sub]

end Derivative

section Diametral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]

/-- At a point with invertible derivative the upper limit of the diametral distortion is the
ratio of the greatest and the least stretch of the derivative. -/
theorem limsup_diametralDistortion_of_hasFDerivAt {f : E ≃ₜ E} {A : E ≃L[ℝ] E} {p : E}
    (h : HasFDerivAt f (A : E →L[ℝ] E) p) :
    limsup (fun r => f.diametralDistortion p r) (𝓝[>] 0) =
      ‖(A : E →L[ℝ] E)‖ₑ * ‖(A.symm : E →L[ℝ] E)‖ₑ := by
  refine Tendsto.limsup_eq ((tendsto_iSup_div_iInf_enorm A two_pos
    (fun t u => f (p + t • u) - f (p - t • u)) fun ε hε => ?_).congr' ?_)
  · filter_upwards [eventually_norm_sub_sub_smul_le h (half_pos hε)] with t ht u hu
    obtain ⟨h1, h2⟩ := ht u hu
    rw [show f (p + t • u) - f (p - t • u) - (2 * t) • A u =
      (f (p + t • u) - f p - t • A u) - (f (p - t • u) - f p + t • A u) by
        rw [two_mul, add_smul]; abel]
    exact ((norm_sub_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [diametralDistortion_eq_iSup_div_iInf f p ht]
    simp only [edist_eq_enorm_sub]

/-- **At a point with invertible derivative the two ratios agree**: displacements from the image
of the centre and distances between the images of opposite points. -/
theorem linearDilatation_eq_limsup_diametralDistortion_of_hasFDerivAt {f : E ≃ₜ E}
    {A : E ≃L[ℝ] E} {p : E} (h : HasFDerivAt f (A : E →L[ℝ] E) p) :
    linearDilatation f p = limsup (fun r => f.diametralDistortion p r) (𝓝[>] 0) :=
  (linearDilatation_of_hasFDerivAt h).trans (limsup_diametralDistortion_of_hasFDerivAt h).symm

end Diametral

section Similarity

variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

/-- A similarity after a homeomorphism leaves the linear dilatation unchanged. -/
theorem linearDilatation_trans_similarity (f : X ≃ₜ Y) (g : Y ≃ₜ Z) {c : ℝ} (hc : 0 < c)
    (hg : ∀ x y, dist (g x) (g y) = c * dist x y) (p : X) :
    linearDilatation (f.trans g) p = linearDilatation f p := by
  have he : ∀ x y, edist (g x) (g y) = ENNReal.ofReal c * edist x y := fun x y => by
    rw [edist_dist, edist_dist, hg, ENNReal.ofReal_mul hc.le]
  unfold linearDilatation
  congr 1
  funext t
  simp only [Homeomorph.trans_apply, he, ← ENNReal.mul_iSup,
    ← ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top]
  exact ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top

/-- A similarity before a homeomorphism carries the linear dilatation to the image point. -/
theorem linearDilatation_similarity_trans (g : X ≃ₜ Y) (f : Y ≃ₜ Z) {c : ℝ} (hc : 0 < c)
    (hg : ∀ x y, dist (g x) (g y) = c * dist x y) (p : X) :
    linearDilatation (g.trans f) p = linearDilatation f (g p) := by
  have hs : ∀ t, sphere (g p) (c * t) = g '' sphere p t := fun t => by
    ext y
    obtain ⟨x, rfl⟩ := g.surjective y
    simp [g.injective.mem_set_image, hg, mul_right_inj' hc.ne']
  have hmap : map (fun t : ℝ => c * t) (𝓝[>] 0) = 𝓝[>] 0 := by
    simpa [Set.image_mul_left_Ioi hc] using
      ((Homeomorph.mulLeft₀ c hc.ne').isEmbedding.map_nhdsWithin_eq (Set.Ioi 0) 0)
  unfold linearDilatation
  conv_rhs => rw [← hmap]
  rw [← limsup_comp]
  simp only [Function.comp_def, hs, iSup_image, iInf_image, Homeomorph.trans_apply]

/-- A similarity has linear dilatation at most one. -/
theorem linearDilatation_le_one_of_similarity (g : X ≃ₜ Y) {c : ℝ} (hc : 0 < c)
    (hg : ∀ x y, dist (g x) (g y) = c * dist x y) (p : X) : linearDilatation g p ≤ 1 := by
  rw [show g = (Homeomorph.refl X).trans g from Homeomorph.ext fun _ => rfl,
    linearDilatation_trans_similarity _ g hc hg]
  refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun t => ?_)
  refine (ENNReal.div_le_div (iSup₂_le fun q hq => le_of_eq ?_)
    (le_iInf₂ fun q hq => ge_of_eq ?_)).trans (ENNReal.div_self_le_one (a := ENNReal.ofReal t))
  all_goals
    rw [Homeomorph.refl_apply, edist_dist, id, id, dist_comm, mem_sphere.1 hq]

end Similarity

end RefAgreement.Mostow
