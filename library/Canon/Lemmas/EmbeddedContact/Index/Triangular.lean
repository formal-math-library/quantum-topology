/-
The zeros of a function of a surface as zeros of a map of its product with a disc.
-/
import Canon.Lemmas.EmbeddedContact.Index.Homotopy

/-!
# Zeros of triangular maps

The map `(z, w) ↦ (-f z, b z + ε w)` of the product of a surface and a disc has as many zeros as the
function `f`, if `b` is small.

## Main results

* `EmbeddedContact.jacobianSign_triangular`: the signs of the zeros.
* `EmbeddedContact.hasZeroNumber_triangular`: the number of the zeros.
-/

open Metric Set SignedZeros Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

/-- The determinant of a triangular map. -/
theorem det_triangular (A B C : ℂ →L[ℝ] ℂ) :
    ((A ∘L .fst ℝ ℂ ℂ).prod (B ∘L .fst ℝ ℂ ℂ + C ∘L .snd ℝ ℂ ℂ)).det = A.det * C.det := by
  let b := Complex.basisOneI
  have h : LinearMap.toMatrix (b.prod b) (b.prod b)
      ((A ∘L .fst ℝ ℂ ℂ).prod (B ∘L .fst ℝ ℂ ℂ + C ∘L .snd ℝ ℂ ℂ)).toLinearMap =
        Matrix.fromBlocks (LinearMap.toMatrix b b A) 0 (LinearMap.toMatrix b b B)
          (LinearMap.toMatrix b b C) := by
    ext (i | i) (j | j) <;> simp [LinearMap.toMatrix_apply]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (b.prod b), h, Matrix.det_fromBlocks_zero₁₂,
    LinearMap.det_toMatrix, LinearMap.det_toMatrix]

variable {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D]

/-- The sign of a zero of a triangular map. -/
theorem jacobianSign_triangular {g b : D → ℂ} {ε : ℝ} (hε : 0 < ε) {r : D × ℂ} {L : ℂ →L[ℝ] ℂ}
    (hg : HasFDerivAt (g ∘ (chartAt ℂ r.1).symm) L (chartAt ℂ r.1 r.1))
    (hb : DifferentiableAt ℝ (b ∘ (chartAt ℂ r.1).symm) (chartAt ℂ r.1 r.1)) :
    jacobianSign pairChart (fun q : D × ℂ => (-g q.1, b q.1 + ε * q.2)) r =
      SignType.sign L.det := by
  have h1 : HasFDerivAt ((fun q : D × ℂ => (-g q.1, b q.1 + ε * q.2)) ∘ (pairChart r).symm)
      (((-L) ∘L .fst ℝ ℂ ℂ).prod (fderiv ℝ (b ∘ (chartAt ℂ r.1).symm) (chartAt ℂ r.1 r.1) ∘L
        .fst ℝ ℂ ℂ + (ε • ContinuousLinearMap.id ℝ ℂ) ∘L .snd ℝ ℂ ℂ)) (pairChart r r) := by
    have h0 : (fun q : D × ℂ => (-g q.1, b q.1 + ε * q.2)) ∘ (pairChart r).symm = fun p : ℂ × ℂ =>
        (-(g ∘ (chartAt ℂ r.1).symm) p.1, (b ∘ (chartAt ℂ r.1).symm) p.1 + ε * p.2) := by
      funext p
      simp [pairChart, chartAt_self_eq]
    rw [h0]
    have hc {k : ℂ → ℂ} {K : ℂ →L[ℝ] ℂ} (hk : HasFDerivAt k K (chartAt ℂ r.1 r.1)) :
        HasFDerivAt (fun p : ℂ × ℂ => k p.1) (K ∘L .fst ℝ ℂ ℂ) (pairChart r r) :=
      HasFDerivAt.comp (f := (Prod.fst : ℂ × ℂ → ℂ)) (pairChart r r) hk hasFDerivAt_fst
    refine (hc hg.neg).prodMk ((hc hb.hasFDerivAt).add ?_)
    exact ((ε • ContinuousLinearMap.id ℝ ℂ) ∘L .snd ℝ ℂ ℂ).hasFDerivAt.congr_of_eventuallyEq
      (.of_forall fun p => Complex.real_smul.symm)
  have h2 (a : ℝ) (A : ℂ →L[ℝ] ℂ) : (a • A).det = a ^ 2 * A.det := by
    rw [← Complex.finrank_real_complex]
    exact LinearMap.det_smul a A.toLinearMap
  rw [jacobianSign, h1.fderiv, det_triangular, ← neg_one_smul ℝ L, h2, h2, neg_one_sq, one_mul,
    sign_mul, show (ContinuousLinearMap.id ℝ ℂ).det = 1 from LinearMap.det_id, mul_one,
    sign_pos (pow_pos hε 2), mul_one]

/-- A smooth function is smooth in the charts. -/
theorem contDiffAt_comp_chartAt_symm {k : D → ℂ} {z : D}
    (hk : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ k z) :
    ContDiffAt ℝ ∞ (k ∘ (chartAt ℂ z).symm) (chartAt ℂ z z) := by
  simpa [Function.comp_def, chartAt_self_eq, contDiffWithinAt_univ] using (contMDiffAt_iff.1 hk).2

/-- **The number of zeros** of a triangular map. -/
theorem hasZeroNumber_triangular [T2Space D] [IsManifold 𝓘(ℂ) ω D] {O K : Set D} (hO : IsOpen O)
    (hK : IsCompact K) (hKO : K ⊆ O) {f g b : D → ℂ} (hf : ContinuousOn f O)
    (hg : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g O) (hb : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ b O)
    (h0 : ∀ z ∈ O \ K, g z = f z ∧ f z ≠ 0) {ε : ℝ} (hε : 0 < ε) (hbε : ∀ z ∈ O, ‖b z‖ < ε)
    {Z : Finset D} (hZ : (Z : Set D) = {z ∈ O | g z = 0}) {n : D → ℤ}
    (hn : ∀ z ∈ Z, n z ≠ 0 ∧ ∃ L : ℂ →L[ℝ] ℂ,
      HasFDerivAt (g ∘ (chartAt ℂ z).symm) L (chartAt ℂ z z) ∧ SignType.sign L.det = n z) :
    HasZeroNumber pairChart (O ×ˢ ball 0 1) (fun r => (-f r.1, b r.1 + ε * r.2))
      (∑ z ∈ Z, n z) := by
  have hκ := isOrientedAtlas_pairChart (D := D) (D' := ℂ)
  have hV := hO.prod (isOpen_ball (x := (0 : ℂ)) (ε := 1))
  have hε' : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.ne'
  let φ (z : D) : D × ℂ := (z, -b z / ε)
  have hφ {z : D} (hz : z ∈ O) : φ z ∈ O ×ˢ ball 0 1 := ⟨hz, mem_ball_zero_iff.2 (by
    rw [norm_div, norm_neg, Complex.norm_of_nonneg hε.le, div_lt_one hε]
    exact hbε z hz)⟩
  have hφ0 (r : D × ℂ) : b r.1 + ε * r.2 = 0 ↔ φ r.1 = r := by
    rw [Prod.ext_iff, and_iff_right rfl, div_eq_iff hε', neg_eq_iff_add_eq_zero, mul_comm r.2]
  have hφc : ContinuousOn φ O := continuousOn_id.prodMk (hb.continuousOn.neg.div_const _)
  let F (t : ℝ) (r : D × ℂ) : ℂ × ℂ := (-((1 - t) * g r.1 + t * f r.1), b r.1 + ε * r.2)
  have hF0 (t : ℝ) (r : D × ℂ) : F t r = 0 ↔ (1 - t) * g r.1 + t * f r.1 = 0 ∧ φ r.1 = r := by
    rw [← hφ0, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, neg_eq_zero]
  have hzero : O ×ˢ ball 0 1 ∩ F 0 ⁻¹' {0} = φ '' Z := by
    ext r
    rw [hZ, mem_inter_iff, mem_preimage, mem_singleton_iff, hF0]
    constructor
    · exact fun ⟨h1, h2, h3⟩ => ⟨r.1, ⟨h1.1, by simpa using h2⟩, h3⟩
    · rintro ⟨z, ⟨hz, h1⟩, rfl⟩
      exact ⟨hφ hz, by simpa using h1, rfl⟩
  have hF : F 0 = fun r => (-g r.1, b r.1 + ε * r.2) := funext fun r => by simp [F]
  have hbc (z) (hz : z ∈ O) := contDiffAt_comp_chartAt_symm (hb.contMDiffAt (hO.mem_nhds hz))
  have hreg (z) (hz : z ∈ Z) : (∀ᶠ r in 𝓝 (φ z), SmoothAt pairChart (F 0) r) ∧
      jacobianSign pairChart (F 0) (φ z) = n z := by
    obtain ⟨-, L, hL, hLn⟩ := hn z hz
    have hzO : z ∈ O := (hZ.le hz).1
    rw [hF]
    refine ⟨?_, (jacobianSign_triangular hε hL ((hbc z hzO).differentiableAt (by simp))).trans hLn⟩
    filter_upwards [hV.mem_nhds (hφ hzO)] with r hr
    have h1 : (fun r : D × ℂ => (-g r.1, b r.1 + ε * r.2)) ∘ (pairChart r).symm = fun p : ℂ × ℂ =>
        (-(g ∘ (chartAt ℂ r.1).symm) p.1, (b ∘ (chartAt ℂ r.1).symm) p.1 + ε * p.2) := by
      funext p
      simp [pairChart, chartAt_self_eq]
    have h2 {k : ℂ → ℂ} (hk : ContDiffAt ℝ ∞ k (chartAt ℂ r.1 r.1)) :
        ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => k p.1) (pairChart r r) :=
      ContDiffAt.comp (f := (Prod.fst : ℂ × ℂ → ℂ)) (pairChart r r) hk contDiffAt_fst
    rw [SmoothAt, h1]
    exact (h2 (contDiffAt_comp_chartAt_symm (hg.contMDiffAt (hO.mem_nhds hr.1)))).neg.prodMk
      ((h2 (hbc _ hr.1)).add (contDiffAt_const.mul contDiffAt_snd))
  have h1 : HasZeroNumber pairChart (O ×ˢ ball 0 1) (F 0) (∑ z ∈ Z, n z) := by
    convert hκ.hasZeroNumber_of_regular hV (hzero ▸ (Z.finite_toSet.image φ).isCompact)
      fun r hr h => ?_ using 1
    · rw [count, hzero, ← finsum_mem_coe_finset]
      exact finsum_mem_eq_of_bijOn φ (InjOn.bijOn_image fun z _ z' _ h => congrArg Prod.fst h)
        fun z hz => (hreg z hz).2.symm
    · obtain ⟨z, hz, rfl⟩ := hzero.le ⟨hr, h⟩
      exact ⟨(hreg z hz).1, (hreg z hz).2.trans_ne (hn z hz).1⟩
  have hs (t : ℝ) : {r | (t, r) ∈ (univ : Set ℝ) ×ˢ (O ×ˢ ball (0 : ℂ) 1)} = O ×ˢ ball 0 1 := by
    ext r
    simp
  have hfc : ContinuousOn (fun q : ℝ × D => (1 - q.1) * g q.2 + q.1 * f q.2) (univ ×ˢ O) := by
    have h2 := hf.comp continuousOn_snd fun (q : ℝ × D) (hq : q ∈ univ ×ˢ O) => hq.2
    have h3 := hg.continuousOn.comp continuousOn_snd fun (q : ℝ × D) (hq : q ∈ univ ×ˢ O) => hq.2
    have h4 := (Complex.continuous_ofReal.comp (continuous_fst (X := ℝ) (Y := D))).continuousOn
      (s := univ ×ˢ O)
    exact ((continuousOn_const.sub h4).mul h3).add (h4.mul h2)
  have h2 := hκ.hasZeroNumber_of_homotopy (F := F) (isOpen_univ.prod hV) ?_ ?_ ((hs 0).symm ▸ h1)
  · rw [hs] at h2
    simpa [F] using h2
  · have h2 := hfc.comp (f := fun q : ℝ × D × ℂ => (q.1, q.2.1)) (s := univ ×ˢ (O ×ˢ ball 0 1))
      (by fun_prop) fun q hq => ⟨hq.1, hq.2.1⟩
    have h3 := hb.continuousOn.comp (f := fun q : ℝ × D × ℂ => q.2.1) (s := univ ×ˢ (O ×ˢ ball 0 1))
      (by fun_prop) fun q hq => hq.2.1
    exact h2.neg.prodMk (h3.add (by fun_prop))
  · have h2 := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hK
    have h3 := (hfc.mono (prod_mono (subset_univ _) hKO)).preimage_isClosed_of_isClosed h2.isClosed
      (isClosed_singleton (x := (0 : ℂ)))
    convert (h2.of_isClosed_subset h3 inter_subset_left).image_of_continuousOn
      (f := fun q : ℝ × D => (q.1, φ q.2)) ((continuousOn_fst.prodMk (hφc.comp continuousOn_snd
        fun q hq => hKO hq.1.2))) using 1
    ext q
    constructor
    · rintro ⟨⟨-, hr⟩, ht, h⟩
      obtain ⟨h4, h5⟩ := (hF0 q.1 q.2).1 h
      refine ⟨(q.1, q.2.1), ⟨⟨ht, by_contra fun h6 => ?_⟩, h4⟩, congrArg (Prod.mk q.1) h5⟩
      obtain ⟨h7, h8⟩ := h0 q.2.1 ⟨hr.1, h6⟩
      rw [h7, ← add_mul, sub_add_cancel, one_mul] at h4
      exact h8 h4
    · rintro ⟨q, ⟨⟨ht, hz⟩, h⟩, rfl⟩
      exact ⟨⟨mem_univ _, hφ (hKO hz)⟩, ht, (hF0 q.1 (φ q.2)).2 ⟨h, rfl⟩⟩

end EmbeddedContact
