/-
Germs of diffeomorphisms of a half space of a Euclidean space.
-/
import Canon.Lemmas.Lasagna.GlTwo.Coned.Join.Germ
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Germs of diffeomorphisms of a half space

* `ComplementaryLemmas.StringLink.exists_family_of_germ`: the germ at the origin of an orientation
  preserving diffeomorphism that keeps a half space and its boundary is the end of a smooth family
  of embeddings of the space that keep the half space and start with the identity.
-/

open Set ContDiff Topology Function

noncomputable section

namespace ComplementaryLemmas.StringLink

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {e : E}

/-- The coordinates of a Euclidean space in which the unit vector `e` is the last axis. -/
def wallEquiv (he : ‖e‖ = 1) : E ≃L[ℝ] (ℝ ∙ e)ᗮ × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (⟨x - inner ℝ e x • e, by
          rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
            inner_smul_right, real_inner_self_eq_norm_sq, he]
          ring⟩, inner ℝ e x)
      invFun := fun q => q.1 + q.2 • e
      map_add' := fun x y => Prod.ext (Subtype.ext (by
        change x + y - inner ℝ e (x + y) • e = x - inner ℝ e x • e + (y - inner ℝ e y • e)
        rw [inner_add_right, add_smul]
        abel)) (inner_add_right _ _ _)
      map_smul' := fun a x => Prod.ext (Subtype.ext (by
        change a • x - inner ℝ e (a • x) • e = a • (x - inner ℝ e x • e)
        rw [inner_smul_right, smul_sub, smul_smul])) (inner_smul_right _ _ _)
      left_inv := fun x => sub_add_cancel _ _
      right_inv := fun q => by
        have h : inner ℝ e ((q.1 : E) + q.2 • e) = q.2 := by
          rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, he,
            (Submodule.mem_orthogonal_singleton_iff_inner_right).1 q.1.2]
          ring
        refine Prod.ext (Subtype.ext ?_) h
        change (q.1 : E) + q.2 • e - inner ℝ e ((q.1 : E) + q.2 • e) • e = q.1
        rw [h, add_sub_cancel_right] }

/-- The last coordinate of a point. -/
theorem inner_wallEquiv_symm (he : ‖e‖ = 1) (q : (ℝ ∙ e)ᗮ × ℝ) :
    inner ℝ e ((wallEquiv he).symm q) = q.2 :=
  congrArg Prod.snd ((wallEquiv he).apply_symm_apply q)

omit [FiniteDimensional ℝ E] in
/-- The differential of a germ that keeps a half space and its boundary does not turn the inner
normal outside. -/
theorem inner_fderiv_nonneg {f : E → E} {W : Set E} (hW : W ∈ 𝓝 (0 : E))
    (hf : DifferentiableAt ℝ f 0) (hf0 : f 0 = 0)
    (hside : ∀ x ∈ W, 0 < inner ℝ e x → 0 < inner ℝ e (f x)) (he : ‖e‖ = 1) :
    0 ≤ inner ℝ e (fderiv ℝ f 0 e) := by
  have h0 : HasFDerivAt f (fderiv ℝ f 0) ((0 : ℝ) • e) := by
    rw [zero_smul]
    exact hf.hasFDerivAt
  have h1 : HasDerivAt (fun s : ℝ => inner ℝ e (f (s • e))) (inner ℝ e (fderiv ℝ f 0 e)) 0 := by
    have h := h0.comp_hasDerivAt 0 ((hasDerivAt_id (0 : ℝ)).smul_const e)
    rw [one_smul] at h
    exact (innerSL ℝ e).hasFDerivAt.comp_hasDerivAt 0 h
  have h2 := (hasDerivAt_iff_tendsto_slope_zero.1 h1).mono_left (nhdsGT_le_nhdsNE 0)
  refine ge_of_tendsto h2 ?_
  have h3 : Filter.Tendsto (fun s : ℝ => s • e) (𝓝[>] 0) (𝓝 0) :=
    ((continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℝ e)).mono_left
      nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, h3.eventually_mem hW] with s hs hsW
  have h4 : 0 < inner ℝ e (f (s • e)) := hside _ hsW (by
    rw [inner_smul_right, real_inner_self_eq_norm_sq, he]
    simpa using hs)
  rw [zero_add, zero_smul, hf0, inner_zero_right, sub_zero]
  exact mul_nonneg (inv_nonneg.2 (le_of_lt hs)) h4.le

/-- **Germs of diffeomorphisms of a half space.** The germ at the origin of an orientation
preserving diffeomorphism that keeps the half space `0 < ⟪e, x⟫` and its boundary is the end of a
smooth family of embeddings of the space that keep the half space, its boundary and its complement,
and that start with the identity. -/
theorem exists_family_of_germ (he : ‖e‖ = 1) {f : E → E} {W : Set E} (hW : IsOpen W)
    (h0 : (0 : E) ∈ W) (hf : ContDiffOn ℝ ∞ f W) (hf0 : f 0 = 0) (hdet : 0 < (fderiv ℝ f 0).det)
    (hw : ∀ x ∈ W, inner ℝ e x = 0 → inner ℝ e (f x) = 0)
    (hside : ∀ x ∈ W, 0 < inner ℝ e x → 0 < inner ℝ e (f x)) :
    ∃ Θ : ℝ → E → E, ContDiff ℝ ∞ (uncurry Θ) ∧ (∀ x, Θ 0 x = x) ∧ (∀ t, Injective (Θ t)) ∧
      (∀ t x, Bijective (fderiv ℝ (Θ t) x)) ∧
      (∀ t x, (0 < inner ℝ e (Θ t x) ↔ 0 < inner ℝ e x) ∧
        (inner ℝ e (Θ t x) < 0 ↔ inner ℝ e x < 0)) ∧ ∀ᶠ x in 𝓝 0, Θ 1 x = f x := by
  set T := wallEquiv he
  have hT0 : T.symm 0 = 0 := map_zero T.symm
  have hfd : HasFDerivAt f (fderiv ℝ f 0) (T.symm 0) := by
    rw [hT0]
    exact ((hf.contDiffAt (hW.mem_nhds h0)).differentiableAt (by simp)).hasFDerivAt
  have hgd : fderiv ℝ (fun q => T (f (T.symm q))) 0 =
      (T : E →L[ℝ] (ℝ ∙ e)ᗮ × ℝ) ∘L fderiv ℝ f 0 ∘L (T.symm : (ℝ ∙ e)ᗮ × ℝ →L[ℝ] E) :=
    (T.hasFDerivAt.comp 0 (hfd.comp 0 T.symm.hasFDerivAt)).fderiv
  have hTe : T.symm (0, 1) = e := (zero_add _).trans (one_smul ℝ e)
  have hw' : ∀ q ∈ T.symm ⁻¹' W, q.2 = 0 → (T (f (T.symm q))).2 = 0 := fun q hq h =>
    hw _ hq ((inner_wallEquiv_symm he q).trans h)
  have hdet' : 0 < (fderiv ℝ (fun q => T (f (T.symm q))) 0).det := by
    rw [hgd]
    refine hdet.trans_eq ?_
    exact (LinearMap.det_conj (fderiv ℝ f 0).toLinearMap T.toLinearEquiv).symm
  have hside' : 0 < (fderiv ℝ (fun q => T (f (T.symm q))) 0 (0, 1)).2 := by
    refine lt_of_le_of_ne ?_ fun h => ?_
    · rw [hgd]
      change 0 ≤ inner ℝ e (fderiv ℝ f 0 (T.symm (0, 1)))
      rw [hTe]
      exact inner_fderiv_nonneg (hW.mem_nhds h0)
        ((hf.contDiffAt (hW.mem_nhds h0)).differentiableAt (by simp)) hf0 hside he
    · have h1 := Lasagna.GlTwo.snd_fderiv_eq_zero
        ((hW.preimage T.symm.continuous).mem_nhds (show T.symm 0 ∈ W by rwa [hT0]))
        (hgd ▸ T.hasFDerivAt.comp 0 (hfd.comp 0 T.symm.hasFDerivAt)) hw'
      exact one_ne_zero (Lasagna.GlTwo.snd_eq_zero_of_apply hdet'.ne' h1 h.symm)
  obtain ⟨φ, hφ, hk, hφ1⟩ := Lasagna.GlTwo.exists_isIsotopy_wall_germ (F := (ℝ ∙ e)ᗮ)
    (f := fun q => T (f (T.symm q))) (hW.preimage T.symm.continuous)
    (show T.symm 0 ∈ W by rwa [hT0]) (T.contDiff.comp_contDiffOn
      (hf.comp T.symm.contDiff.contDiffOn fun _ h => h)) (by simp [hT0, hf0]) hdet' hw' hside'
    one_pos
  refine ⟨fun t x => T.symm (φ t (T x)), ?_, fun x => ?_, fun t => ?_, fun t x => ?_,
    fun t x => ?_, ?_⟩
  · exact T.symm.contDiff.comp (hφ.contDiff.comp
      (contDiff_fst.prodMk (T.contDiff.comp contDiff_snd)))
  · exact (congrArg T.symm (hφ.zero (T x))).trans (T.symm_apply_apply x)
  · exact T.symm.injective.comp ((hφ.bijective t).1.comp T.injective)
  · have h1 : HasFDerivAt (φ t) (fderiv ℝ (φ t) (T x)) (T x) :=
      ((hφ.contDiff.comp (contDiff_const.prodMk contDiff_id)).differentiable
        (by simp) (T x)).hasFDerivAt
    have h2 : fderiv ℝ (fun x => T.symm (φ t (T x))) x = _ :=
      (T.symm.hasFDerivAt.comp x (h1.comp x T.hasFDerivAt)).fderiv
    change Bijective (fderiv ℝ (fun x => T.symm (φ t (T x))) x)
    rw [h2]
    exact T.symm.bijective.comp (((fderiv ℝ (φ t) (T x)).toContinuousLinearEquivOfDetNeZero
      (hφ.det_pos t (T x)).ne').bijective.comp T.bijective)
  · rw [inner_wallEquiv_symm]
    exact (hk t).2 (T x)
  · have h1 : Filter.Tendsto T (𝓝 0) (𝓝 0) := T.continuous.tendsto' 0 0 (map_zero T)
    filter_upwards [h1.eventually hφ1] with x hx
    rw [hx, T.symm_apply_apply, T.symm_apply_apply]

end ComplementaryLemmas.StringLink
