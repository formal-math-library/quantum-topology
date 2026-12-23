/-
The slice of a plat exterior is a planar surface.
-/
import Canon.Lemmas.Braid.PlatExterior.Model
import Canon.Lemmas.Surface.PlanarType
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# The type of the slice

* `Braid.PlatExterior.isClosed_slice`: the slice is closed.
* `Braid.PlatExterior.isOfType_slice`: the rectangle with `n` round holes is a surface of genus
  zero with `n + 1` boundary circles.
-/

open Set Metric Bornology Topology

noncomputable section

namespace Braid.PlatExterior

variable {n : ℕ}

/-- The rectangle is closed and convex. -/
theorem isClosed_box_and_convex (n : ℕ) : IsClosed (box n) ∧ Convex ℝ (box n) := by
  have h : box n = Complex.reCLM ⁻¹' Icc (-1 : ℝ) (n - 1 / 8) ∩
      Complex.imCLM ⁻¹' Icc (-3 : ℝ) 3 := rfl
  rw [h]
  exact ⟨(isClosed_Icc.preimage Complex.reCLM.continuous).inter
      (isClosed_Icc.preimage Complex.imCLM.continuous),
    ((convex_Icc _ _).linear_preimage (Complex.reCLM : ℂ →ₗ[ℝ] ℝ)).inter
      ((convex_Icc _ _).linear_preimage (Complex.imCLM : ℂ →ₗ[ℝ] ℝ))⟩

/-- The slice is closed. -/
theorem isClosed_slice (n : ℕ) : IsClosed (slice n) := by
  have h : slice n = box n ∩ ⋂ k : Fin n, {p | 1 / 8 ≤ ‖p - (k.val : ℂ)‖} := by
    ext p
    simp [slice]
  rw [h]
  exact (isClosed_box_and_convex n).1.inter
    (isClosed_iInter fun k => isClosed_le continuous_const (by fun_prop))

/-- The rectangle with `n` holes has genus zero and `n + 1` boundary circles. -/
theorem isOfType_slice (hn : 1 ≤ n) : Surface.IsOfType ↥(slice n) 0 (n + 1) 0 := by
  obtain ⟨hcl, hconv⟩ := isClosed_box_and_convex n
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hint : ∀ p : ℂ, -1 < p.re → p.re < n - 1 / 8 → -3 < p.im → p.im < 3 →
      p ∈ interior (box n) := fun p h1 h2 h3 h4 =>
    interior_maximal (s := box n)
      (t := {q : ℂ | -1 < q.re ∧ q.re < n - 1 / 8 ∧ -3 < q.im ∧ q.im < 3})
      (fun q hq => ⟨⟨hq.1.le, hq.2.1.le⟩, hq.2.2.1.le, hq.2.2.2.le⟩)
      ((isOpen_lt continuous_const Complex.continuous_re).inter
        ((isOpen_lt Complex.continuous_re continuous_const).inter
          ((isOpen_lt continuous_const Complex.continuous_im).inter
            (isOpen_lt Complex.continuous_im continuous_const)))) ⟨h1, h2, h3, h4⟩
  have hball : ∀ k : Fin n, closedBall ((k.val : ℂ)) (1 / 8) ⊆ interior (box n) := fun k p hp => by
    rw [mem_closedBall_iff_norm] at hp
    have h1 := abs_le.1 ((Complex.abs_re_le_norm _).trans hp)
    have h2 := abs_le.1 ((Complex.abs_im_le_norm _).trans hp)
    rw [Complex.sub_re, Complex.natCast_re] at h1
    rw [Complex.sub_im, Complex.natCast_im] at h2
    have hk : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.2
    have hk0 : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
    exact hint p (by linarith) (by linarith) (by linarith) (by linarith)
  have hb : IsBounded (box n) := by
    refine (isBounded_closedBall (x := (0 : ℂ)) (r := (n : ℝ) + 4)).subset fun p hp => ?_
    rw [mem_closedBall_zero_iff]
    refine (Complex.norm_le_abs_re_add_abs_im p).trans ?_
    linarith [abs_le.2 (show -((n : ℝ) + 1) ≤ p.re ∧ p.re ≤ (n : ℝ) + 1 from
      ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩), abs_le.2 hp.2]
  obtain ⟨h, hi, hc, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv
    ⟨0, hball ⟨0, hn⟩ (by simp)⟩ hb
  rw [hcl.closure_eq] at hc
  let ι := Complex.orthonormalBasisOneI.repr
  let A : Fin n → ℂ ≃ₜ ℂ := fun k =>
    (Homeomorph.smulOfNeZero (1 / 8 : ℝ) (by norm_num)).trans (Homeomorph.addLeft (k.val : ℂ))
  let f : Fin n → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun k =>
    ((ι.symm.toHomeomorph.trans (A k)).trans h).trans ι.toHomeomorph
  have hA : ∀ k : Fin n, A k '' ball 0 1 = ball (k.val : ℂ) (1 / 8) ∧
      A k '' closedBall 0 1 = closedBall (k.val : ℂ) (1 / 8) := fun k => by
    constructor <;> ext p <;> simp only [mem_image, A, Homeomorph.trans_apply,
      Homeomorph.smulOfNeZero_apply, Homeomorph.coe_addLeft]
    · constructor
      · rintro ⟨q, hq, rfl⟩
        rw [mem_ball_zero_iff] at hq
        rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul]
        norm_num
        linarith
      · intro hp
        rw [mem_ball_iff_norm] at hp
        refine ⟨(8 : ℝ) • (p - k.val), ?_, by rw [smul_smul]; norm_num⟩
        rw [mem_ball_zero_iff, norm_smul]
        norm_num
        linarith
    · constructor
      · rintro ⟨q, hq, rfl⟩
        rw [mem_closedBall_zero_iff] at hq
        rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul]
        norm_num
        linarith
      · intro hp
        rw [mem_closedBall_iff_norm] at hp
        refine ⟨(8 : ℝ) • (p - k.val), ?_, by rw [smul_smul]; norm_num⟩
        rw [mem_closedBall_zero_iff, norm_smul]
        norm_num
        linarith
  have hf : ∀ k s, f k '' s = ι '' (h '' (A k '' (ι.symm '' s))) := fun k s => by
    simp only [f, image_image]
    rfl
  have hι : ι.symm '' closedBall 0 1 = closedBall 0 1 ∧ ι.symm '' ball 0 1 = ball 0 1 := by
    rw [LinearIsometryEquiv.image_closedBall, LinearIsometryEquiv.image_ball, map_zero]
    exact ⟨rfl, rfl⟩
  have hT := Surface.isOfType_closedBall_diff_discs f
    (fun k => Homeomorph.isOpenEmbedding _)
    (fun k => by
      rw [hf, hι.1, (hA k).2]
      refine (image_mono (image_mono (hball k))).trans_eq ?_
      rw [hi, LinearIsometryEquiv.image_ball, map_zero])
    fun i j hij => by
      show Disjoint (f i '' closedBall 0 1) (f j '' closedBall 0 1)
      rw [hf, hf, hι.1, (hA i).2, (hA j).2, disjoint_image_iff ι.injective,
        disjoint_image_iff h.injective]
      refine closedBall_disjoint_closedBall ?_
      rw [dist_eq_norm, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
      have : (1 : ℝ) ≤ |((i.val : ℝ)) - j.val| := by
        rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hl | hl
        · exact le_trans (by linarith [(by exact_mod_cast hl : (i.val : ℝ) + 1 ≤ j.val)])
            (neg_le_abs _)
        · exact le_trans (by linarith [(by exact_mod_cast hl : (j.val : ℝ) + 1 ≤ i.val)])
            (le_abs_self _)
      linarith
  have hs : slice n = box n \ ⋃ k : Fin n, ball (k.val : ℂ) (1 / 8) := by
    ext p
    simp [slice, dist_eq_norm]
  refine hT.of_homeomorph (((h.trans ι.toHomeomorph).image (slice n)).trans
    (Homeomorph.setCongr ?_)).symm
  rw [show ⇑(h.trans ι.toHomeomorph) = ι ∘ h from rfl, image_comp, hs,
    image_sdiff h.injective, image_sdiff ι.injective, hc, LinearIsometryEquiv.image_closedBall,
    map_zero, image_iUnion, image_iUnion]
  congr 1
  exact iUnion_congr fun k => by rw [hf, hι.2, (hA k).1]

end Braid.PlatExterior
