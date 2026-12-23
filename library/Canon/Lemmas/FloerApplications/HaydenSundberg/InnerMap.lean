/-
A compactly supported diffeomorphism of space that agrees with a given map near a framed link.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.GermCorrection
import Canon.Lemmas.Knot.FramedIsotopyExtension
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Determinant

/-!
# The inner map

An isotopy of framed links of space extends to a diffeotopy with compact support.  If the last
link is the image of the first, framing included, under an orientation preserving map defined
near the first, the last stage can be corrected to be that map near the link.

## Main results

* `FarFloer.HaydenSundberg.exists_supported_diffeomorph`.
* `FarFloer.HaydenSundberg.exists_innerMap`.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The segment between two linear maps of positive determinant that agree on two independent
vectors consists of injective maps. -/
theorem injective_segment_of_det_pos {A B : E3 →L[ℝ] E3} {v f : E3}
    (hvf : LinearIndependent ℝ ![v, f]) (hv : A v = B v) (hf : A f = B f) (hA : 0 < A.det)
    (hB : 0 < B.det) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Injective ((1 - s) • A + s • B) := by
  obtain ⟨w, hw⟩ := exists_linearIndependent_cons_of_lt_finrank hvf (by simp)
  let b := basisOfLinearIndependentOfCardEqFinrank hw (by simp)
  set M : E3 →L[ℝ] E3 := (1 - s) • A + s • B
  have hdet : ∀ T : E3 →L[ℝ] E3, T v = A v → T f = A f →
      T.det = b.det (update ![0, A v, A f] 0 (T w)) := fun T h₁ h₂ => by
    have h : T.det * b.det b = b.det ((T : E3 →ₗ[ℝ] E3) ∘ b) :=
      (b.det_comp (T : E3 →ₗ[ℝ] E3) b).symm
    rw [b.det_self, mul_one] at h
    rw [h]
    congr 1
    ext i
    fin_cases i <;> simp [b, h₁, h₂]
  have hM : M v = A v ∧ M f = A f := by
    simp only [M, add_apply, smul_apply, ← hv, ← hf, ← add_smul, sub_add_cancel, one_smul,
      and_self]
  have hw' : M w = (1 - s) • A w + s • B w := by simp [M]
  have hpos : 0 < M.det := by
    rw [hdet M hM.1 hM.2, hw', b.det.map_update_add, b.det.map_update_smul, b.det.map_update_smul,
      ← hdet A rfl rfl, ← hdet B hv.symm hf.symm, smul_eq_mul, smul_eq_mul]
    rcases hs.1.eq_or_lt with h | h
    · rw [← h]; linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 hs.2) hA.le, mul_pos h hB]
  exact (LinearMap.equivOfDetNeZero (M : E3 →ₗ[ℝ] E3) hpos.ne').injective

/-- A smooth map of the product of the line and space, as manifolds, is smooth. -/
theorem contDiff_of_contMDiff_prod {F : ℝ × E3 → E3}
    (h : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ F) : ContDiff ℝ ∞ F := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact contMDiff_iff_contDiff.1 h

variable {n : ℕ} {L L' : Knot.FramedLink E3 n}

/-- **An isotopy of framed links extends to a diffeomorphism with compact support**, of positive
Jacobian, carrying velocities and framings. -/
theorem exists_supported_diffeomorph (h : L.IsotopicB L') :
    ∃ X X' : E3 → E3, ContDiff ℝ ∞ X ∧ ContDiff ℝ ∞ X' ∧ (∀ x, X' (X x) = x) ∧
      (∀ y, X (X' y) = y) ∧ (∃ C, IsCompact C ∧ ∀ x ∉ C, X x = x) ∧
      (∀ x, 0 < (fderiv ℝ X x).det) ∧
      ∀ i t, X (L.toFun i t) = L'.toFun i t ∧
        fderiv ℝ X (L.toFun i t) (deriv (L.toFun i) t) = deriv (L'.toFun i) t ∧
        fderiv ℝ X (L.toFun i t) (L.framing i t) = L'.framing i t := by
  obtain ⟨G, hc, hv, rfl, rfl⟩ := h
  obtain ⟨δ, hδ, hsm, hband⟩ := Knot.FramedLink.exists_bandFamily_of_isSmoothFamily
    (I := 𝓡 3) (M := E3) (j := id) contMDiff_id injective_id
    (fun x => by rw [mfderiv_id]; exact injective_id) hc hv
  obtain ⟨Φ, hΦ1, hΦ0, ⟨C, hC, hout⟩, hΦA⟩ := Skein.isotopyCarries_family (I := 𝓡 3) (M := E3)
    finrank_euclideanSpace_fin
    (G := fun u i q => id ((G u).toFun i q.1 + (δ * q.2) • (G u).framing i q.1)) hsm hband
  have key : ∀ t x, Φ (t, x) = (t, (Φ (t, x)).2) := fun t x => Prod.ext (hΦ1 (t, x)) rfl
  have key' : ∀ t x, Φ.symm (t, x) = (t, (Φ.symm (t, x)).2) := fun t x => by
    refine Prod.ext ?_ rfl
    have := hΦ1 (Φ.symm (t, x))
    rw [Φ.apply_symm_apply] at this
    exact this.symm
  have hF : ContDiff ℝ ∞ fun p : ℝ × E3 => (Φ p).2 :=
    contDiff_of_contMDiff_prod (contMDiff_snd.comp Φ.contMDiff)
  have hF' : ContDiff ℝ ∞ fun p : ℝ × E3 => (Φ.symm p).2 :=
    contDiff_of_contMDiff_prod (contMDiff_snd.comp Φ.symm.contMDiff)
  let X : ℝ → E3 → E3 := fun t x => (Φ (t, x)).2
  let X' : ℝ → E3 → E3 := fun t x => (Φ.symm (t, x)).2
  have hl : ∀ t x, X' t (X t x) = x := fun t x => by
    simp only [X, X', ← key t x, Φ.symm_apply_apply]
  have hr : ∀ t y, X t (X' t y) = y := fun t y => by
    simp only [X, X', ← key' t y, Φ.apply_symm_apply]
  have hX : ∀ t, ContDiff ℝ ∞ (X t) := fun t => hF.comp (contDiff_const.prodMk contDiff_id)
  have hX' : ∀ t, ContDiff ℝ ∞ (X' t) := fun t => hF'.comp (contDiff_const.prodMk contDiff_id)
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hne : ∀ t x, (fderiv ℝ (X t) x).det ≠ 0 := fun t x hd => by
    have hcomp := ((hX' t).differentiable hn (X t x)).hasFDerivAt.comp x
      ((hX t).differentiable hn x).hasFDerivAt
    rw [show X' t ∘ X t = id from funext (hl t)] at hcomp
    have h1 := congrArg ContinuousLinearMap.det (hcomp.unique (hasFDerivAt_id x))
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
      ContinuousLinearMap.coe_id, LinearMap.det_id] at h1
    rw [show LinearMap.det (fderiv ℝ (X t) x : E3 →ₗ[ℝ] E3) = 0 from hd, mul_zero] at h1
    exact zero_ne_one h1
  have hpos : ∀ x, 0 < (fderiv ℝ (X 1) x).det := fun x => by
    have hcont : Continuous fun t => (fderiv ℝ (X t) x).det := by
      have he : ∀ t, fderiv ℝ (X t) x =
          (fderiv ℝ (fun p : ℝ × E3 => (Φ p).2) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E3) :=
        fun t => ((hF.differentiable hn (t, x)).hasFDerivAt.comp x
          (hasFDerivAt_prodMk_right t x)).fderiv
      simp only [he]
      exact ContinuousLinearMap.continuous_det.comp (((hF.continuous_fderiv hn).comp
        (continuous_id.prodMk continuous_const)).clm_comp continuous_const)
    have h0 : (fderiv ℝ (X 0) x).det = 1 := by
      rw [show X 0 = id from funext fun y => by simp [X, hΦ0 y], fderiv_id]
      exact LinearMap.det_id
    rcases lt_or_gt_of_ne (hne 1 x) with hlt | hgt
    · obtain ⟨t, -, ht⟩ := intermediate_value_Icc' zero_le_one hcont.continuousOn
        (show (0 : ℝ) ∈ Icc ((fderiv ℝ (X 1) x).det) ((fderiv ℝ (X 0) x).det) from
          ⟨hlt.le, by rw [h0]; exact zero_le_one⟩)
      exact absurd ht (hne t x)
    · exact hgt
  refine ⟨X 1, X' 1, hX 1, hX' 1, hl 1, hr 1,
    ⟨C, hC, fun x hx => congrArg Prod.snd (hout 1 x hx)⟩, hpos, fun i t => ?_⟩
  have hA : ∀ (s a : ℝ), |a| ≤ δ → X 1 ((G 0).toFun i s + a • (G 0).framing i s) =
      (G 1).toFun i s + a • (G 1).framing i s := fun s a ha => by
    have hmem : |(a / δ)| ≤ 1 := by rwa [abs_div, abs_of_pos hδ, div_le_one hδ]
    have := congrArg Prod.snd (hΦA (i, s, a / δ) hmem)
    simpa [X, mul_div_cancel₀ a hδ.ne'] using this
  have h0 : ∀ s, X 1 ((G 0).toFun i s) = (G 1).toFun i s := fun s => by
    simpa using hA s 0 (by simpa using hδ.le)
  have hd := ((hX 1).differentiable hn ((G 0).toFun i t)).hasFDerivAt
  refine ⟨h0 t, ?_, ?_⟩
  · exact (hd.comp_hasDerivAt t
      (((G 0).toLink.contDiff i).differentiable hn t).hasDerivAt).unique
      ((((G 1).toLink.contDiff i).differentiable hn t).hasDerivAt.congr_of_eventuallyEq
        (Eventually.of_forall h0))
  · have hline : ∀ u : ℝ, HasDerivAt (fun a : ℝ => (G u).toFun i t + a • (G u).framing i t)
        ((G u).framing i t) 0 := fun u => by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((G u).framing i t)).const_add
        ((G u).toFun i t)
    refine (HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using hd) (hline 0)).unique
      ((hline 1).congr_of_eventuallyEq ?_)
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hδ] with a ha
    exact hA t a (by simpa [Real.dist_eq] using ha)

/-- **The inner map**: if the second link is the image of the first under an orientation
preserving map near it, some compactly supported diffeomorphism is that map near the first. -/
theorem exists_innerMap (h : L.IsotopicB L') {U : Set E3} (hU : IsOpen U) {ψ : E3 → E3}
    (hψ : ContDiffOn ℝ ∞ ψ U) (hLU : ∀ i t, L.toFun i t ∈ U)
    (hpos : ∀ i t, 0 < (fderiv ℝ ψ (L.toFun i t)).det)
    (himage : ∀ i t, ψ (L.toFun i t) = L'.toFun i t)
    (hframe : ∀ i t, fderiv ℝ ψ (L.toFun i t) (L.framing i t) = L'.framing i t) :
    ∃ Y Y' : E3 → E3, ContDiff ℝ ∞ Y ∧ ContDiff ℝ ∞ Y' ∧ (∀ x, Y' (Y x) = x) ∧
      (∀ y, Y (Y' y) = y) ∧ (∃ C, IsCompact C ∧ ∀ x ∉ C, Y x = x ∧ Y' x = x) ∧
      ∃ N, IsOpen N ∧ (∀ i t, L.toFun i t ∈ N) ∧ EqOn Y ψ N := by
  obtain ⟨X, X', hX, hX', hl, hr, ⟨C, hC, hout⟩, hdet, hmap⟩ := exists_supported_diffeomorph h
  set A : Set E3 := ⋃ i, L.toFun i '' Icc 0 (2 * Real.pi) with hAdef
  have hA : IsCompact A := isCompact_iUnion fun i =>
    isCompact_Icc.image (L.toLink.contDiff i).continuous
  have hmemA : ∀ i t, L.toFun i t ∈ A := fun i t => by
    obtain ⟨s, hs, he⟩ := (L.toLink.periodic i).exists_mem_Ico₀ Real.two_pi_pos t
    exact mem_iUnion.2 ⟨i, s, Ico_subset_Icc_self hs, he.symm⟩
  have hAU : A ⊆ U := iUnion_subset fun i => image_subset_iff.2 fun t _ => hLU i t
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨Y, Y', hY, hY', hYl, hYr, hev, D, hD, hYD⟩ := exists_diffeomorph_eq_near hA hU hAU
    hX hX' hl hr hψ (fun x hx => by
      obtain ⟨i, t, -, rfl⟩ := mem_iUnion.1 hx
      rw [himage, (hmap i t).1]) fun s hs x hx => by
      obtain ⟨i, t, -, rfl⟩ := mem_iUnion.1 hx
      refine injective_segment_of_det_pos (L.linearIndependent_deriv_framing i t) ?_ ?_
        (hdet _) (hpos i t) hs
      · have hd := (((hψ.contDiffAt (hU.mem_nhds (hLU i t))).differentiableAt hn).hasFDerivAt
          ).comp_hasDerivAt t ((L.toLink.contDiff i).differentiable hn t).hasDerivAt
        rw [(hmap i t).2.1]
        exact ((((L'.toLink.contDiff i).differentiable hn t).hasDerivAt.congr_of_eventuallyEq
          (Eventually.of_forall (himage i))).unique hd)
      · rw [(hmap i t).2.2, hframe]
  obtain ⟨N, hN, hAN, hNe⟩ := mem_nhdsSet_iff_exists.1 hev
  have hfix : ∀ x, x ∉ C ∪ D → Y x = x := fun x hx =>
    (hYD x fun h => hx (Or.inr h)).trans (hout x fun h => hx (Or.inl h))
  exact ⟨Y, Y', hY, hY', hYl, hYr, ⟨C ∪ D, hC.union hD, fun x hx =>
    ⟨hfix x hx, by conv_lhs => rw [← hfix x hx, hYl]⟩⟩, N, hN, fun i t => hAN (hmemA i t), hNe⟩

end FarFloer.HaydenSundberg

end
