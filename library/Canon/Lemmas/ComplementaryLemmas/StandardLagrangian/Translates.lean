/-
The translates of the standard Lagrangian of an interval form a smooth family that is controlled at
infinity.
-/
import Canon.Lemmas.ComplementaryLemmas.Cotangent.Line
import Canon.Lemmas.ComplementaryLemmas.StandardLagrangian.Family
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# The translates of the standard Lagrangian of an interval

## Main definitions

* `ComplementaryLemmas.LineBrane.translate t`: the translate by `t` of the curve.
* `ComplementaryLemmas.LineBrane.translateBrane t`: the translates as branes.

## Main results

* `ComplementaryLemmas.LineBrane.isSmoothEmbedding_translate`: the translates form a smooth family.
* `ComplementaryLemmas.LineBrane.isProperMap_translate`,
  `ComplementaryLemmas.LineBrane.surjective_mfderiv_translate`: where the covectors are long the family is
  a proper submersion over the line and the lengths of the covectors.
-/

open Filter Function Manifold MicrolocalSheaf Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.LineBrane

/-- The translate by `t` of the curve `u ↦ (σ(u), -2 sinh u)`. -/
def translate (t u : ℝ) : ℝ × ℝ := (Real.sigmoid u + t, -2 * Real.sinh u)

/-- The translate by `0` is the curve. -/
theorem translate_zero : translate 0 = intervalCurve :=
  funext fun _ => Prod.ext (add_zero _) rfl

/-- The velocity of the translates. -/
theorem hasDerivAt_translate (t u : ℝ) : HasDerivAt (translate t)
    (Real.sigmoid u * (1 - Real.sigmoid u), -2 * Real.cosh u) u :=
  ((Real.hasDerivAt_sigmoid u).add_const t).prodMk ((Real.hasDerivAt_sinh u).const_mul (-2))

/-- The family of the translates is smooth. -/
theorem contDiff_uncurry_translate : ContDiff ℝ ∞ (uncurry translate) :=
  (((contDiff_sigmoid.of_le le_top).comp contDiff_snd).add contDiff_fst).prodMk
    (contDiff_const.mul (Real.contDiff_sinh.comp contDiff_snd))

/-- The translates are smooth. -/
theorem contDiff_translate (t : ℝ) : ContDiff ℝ ∞ (translate t) :=
  contDiff_uncurry_translate.comp (contDiff_const.prodMk contDiff_id)

/-- The translates are closed in the plane. -/
theorem isClosedEmbedding_translate (t : ℝ) : Topology.IsClosedEmbedding (translate t) := by
  have h : translate t = Homeomorph.addRight ((t, 0) : ℝ × ℝ) ∘ intervalCurve :=
    funext fun _ => Prod.ext rfl (add_zero _).symm
  rw [h]
  exact (Homeomorph.addRight _).isClosedEmbedding.comp
    ⟨isEmbedding_intervalCurve, isClosed_range_intervalCurve⟩

/-- The translates as branes. -/
def translateBrane (t : ℝ) : LagrangianBrane background 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
    (EuclideanSpace ℝ (Fin 1)) :=
  lagrangianBrane (contDiff_translate t) (isClosedEmbedding_translate t)
    (continuous_sigmoid.mul (continuous_const.sub continuous_sigmoid))
    (continuous_const.mul Real.continuous_cosh) deriv_sigmoid_pos (hasDerivAt_translate t)

/-- The gradings of the translates vary continuously: they do not depend on the translate. -/
theorem continuous_grading_translateBrane : Continuous
    fun q : ℝ × EuclideanSpace ℝ (Fin 1) => (translateBrane q.1).brane.grading.toFun q.2 :=
  (translateBrane 0).brane.grading.continuous_toFun.comp continuous_snd

/-- The point of the family that lies over a point of its image. -/
def translateInv (z : (ℝ × (ℝ →L[ℝ] ℝ)) × ℝ) : ℝ × EuclideanSpace ℝ (Fin 1) :=
  (z.2, lineEquiv.symm (Real.arsinh (z.1.2 1 / -2)))

/-- The inverse of the family is smooth. -/
theorem contDiff_translateInv : ContDiff ℝ ∞ translateInv :=
  contDiff_snd.prodMk (lineEquiv.symm.contDiff.comp (Real.contDiff_arsinh.comp
    ((contDiff_fst.snd.clm_apply contDiff_const).div_const _)))

/-- The translates are smoothly embedded in the product of the cotangent bundle and the line. -/
theorem isSmoothEmbedding_translate : IsSmoothEmbedding
    (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)))
    ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)).prod 𝓘(ℝ, ℝ)) ∞
    fun q : ℝ × EuclideanSpace ℝ (Fin 1) => (curve (translate q.1) q.2, q.1) := by
  set F : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ × (ℝ →L[ℝ] ℝ) :=
    fun q => planeEquiv (translate q.1 (lineEquiv q.2))
  have hF : ContDiff ℝ ∞ F := planeEquiv.contDiff.comp
    (contDiff_uncurry_translate.comp (contDiff_fst.prodMk (lineEquiv.contDiff.comp contDiff_snd)))
  have hF1 : ContDiff ℝ ∞ fun q => (F q, q.1) := hF.prodMk contDiff_fst
  have hinv : LeftInverse translateInv fun q => (F q, q.1) := fun q => by
    refine Prod.ext rfl ?_
    change lineEquiv.symm (Real.arsinh ((-2 * Real.sinh (lineEquiv q.2) * 1) / -2)) = q.2
    rw [mul_one, mul_div_cancel_left₀ _ (by norm_num), Real.arsinh_sinh, lineEquiv.symm_apply_apply]
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  refine isSmoothEmbedding_ofPair_prodMk hF contDiff_fst (fun q => ?_)
    (hinv.isEmbedding contDiff_translateInv.continuous hF1.continuous)
  have h1 := ((contDiff_translateInv.differentiable (by simp) _).hasFDerivAt).comp q
    (hF1.differentiable (by simp) q).hasFDerivAt
  rw [hinv.comp_eq_id] at h1
  have h2 := h1.unique (hasFDerivAt_id q)
  exact LeftInverse.injective (g := fderiv ℝ translateInv (F q, q.1)) fun v =>
    DFunLike.congr_fun h2 v

/-- The length of the covector of a translate. -/
theorem covectorNorm_translate (t : ℝ) (v : EuclideanSpace ℝ (Fin 1)) :
    CotangentSpace.covectorNorm (flatMetric (curve (translate t) v).proj)
      (curve (translate t) v).2 = |-2 * Real.sinh (lineEquiv v)| := by
  rw [CotangentLine.covectorNorm_eq_abs_coeff]
  exact congrArg abs (mul_one _)

/-- The part of a proper map over an open half plane is proper. -/
theorem isProperMap_restrict {X : Type*} [TopologicalSpace X] {a b : X → ℝ}
    (h : IsProperMap fun x => (a x, b x)) (r : ℝ) :
    IsProperMap fun x : {x // r < b x} => (a x, (⟨b x, x.2⟩ : Ioi r)) := by
  rw [isProperMap_iff_ultrafilter] at h ⊢
  refine ⟨?_, fun U y hU => ?_⟩
  · exact (h.1.fst.comp continuous_subtype_val).prodMk
      ((h.1.snd.comp continuous_subtype_val).subtype_mk _)
  · obtain ⟨x, hx, hx1⟩ := h.2 (𝒰 := U.map Subtype.val) (y := (y.1, y.2)) (by
      have h1 := ((continuous_id.prodMap continuous_subtype_val).tendsto y).comp hU
      exact h1)
    obtain ⟨hxa, hxb⟩ := Prod.mk.inj hx
    refine ⟨⟨x, y.2.2.trans_eq hxb.symm⟩, Prod.ext hxa (Subtype.ext hxb), ?_⟩
    rw [nhds_subtype_eq_comap]
    exact map_le_iff_le_comap.1 hx1

/-- The translates form a proper family over the line and the lengths of the covectors. -/
theorem isProperMap_translate (r : ℝ) : IsProperMap fun q : {q : ℝ × EuclideanSpace ℝ (Fin 1) //
    r < CotangentSpace.covectorNorm (flatMetric (curve (translate q.1) q.2).proj)
      (curve (translate q.1) q.2).2} => (q.1.1, (⟨_, q.2⟩ : Ioi r)) := by
  refine isProperMap_restrict ?_ r
  simp only [covectorNorm_translate]
  refine isProperMap_id.prodMap (g := fun v => |-2 * Real.sinh (lineEquiv v)|) ?_
  have h1 : IsProperMap fun x : ℝ => |x| := isProperMap_iff_tendsto_cocompact.2
    ⟨continuous_abs, tendsto_norm_cocompact_atTop.mono_right atTop_le_cocompact⟩
  exact h1.comp ((lineEquiv.toHomeomorph.trans (Real.sinhHomeomorph.trans
    (Homeomorph.mulLeft₀ (-2) (by norm_num)))).isProperMap)

/-- The family of the translates is a submersion where the covectors do not vanish. -/
theorem surjective_mfderiv_translate {q : ℝ × EuclideanSpace ℝ (Fin 1)}
    (h : 0 < CotangentSpace.covectorNorm (flatMetric (curve (translate q.1) q.2).proj)
      (curve (translate q.1) q.2).2) :
    Surjective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))) 𝓘(ℝ, ℝ × ℝ)
      (fun q : ℝ × EuclideanSpace ℝ (Fin 1) => (q.1, CotangentSpace.covectorNorm
        (flatMetric (curve (translate q.1) q.2).proj) (curve (translate q.1) q.2).2)) q) := by
  have hf : (fun q : ℝ × EuclideanSpace ℝ (Fin 1) => (q.1, CotangentSpace.covectorNorm
      (flatMetric (curve (translate q.1) q.2).proj) (curve (translate q.1) q.2).2)) =
      fun q => (q.1, |-2 * Real.sinh (lineEquiv q.2)|) :=
    funext fun q => Prod.ext rfl (covectorNorm_translate q.1 q.2)
  rw [covectorNorm_translate, abs_pos] at h
  set c : ℝ := SignType.sign (-2 * Real.sinh (lineEquiv q.2)) * (-2 * Real.cosh (lineEquiv q.2))
  have hc : c ≠ 0 := by
    refine mul_ne_zero ?_ (mul_ne_zero (by norm_num) (Real.cosh_pos (lineEquiv q.2)).ne')
    rcases h.lt_or_gt with h | h
    · rw [sign_neg h]
      simp
    · rw [sign_pos h]
      simp
  have h1 : HasDerivAt (fun u => |-2 * Real.sinh u|) c (lineEquiv q.2) :=
    HasDerivAt.comp (h := fun u => -2 * Real.sinh u) _ (hasDerivAt_abs h)
      ((Real.hasDerivAt_sinh _).const_mul (-2))
  have h2 : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin 1) =>
      (q.1, |-2 * Real.sinh (lineEquiv q.2)|)) ((ContinuousLinearMap.fst ℝ ℝ _).prod
        (c • (lineEquiv : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ _))) q :=
    hasFDerivAt_fst.prodMk (HasDerivAt.comp_hasFDerivAt
      (f := fun q : ℝ × EuclideanSpace ℝ (Fin 1) => lineEquiv q.2) q h1
        (lineEquiv.hasFDerivAt.comp q hasFDerivAt_snd))
  rw [hf, ← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv, h2.fderiv]
  refine fun z => ⟨(z.1, lineEquiv.symm (c⁻¹ * z.2)), Prod.ext rfl ?_⟩
  change c * lineEquiv (lineEquiv.symm (c⁻¹ * z.2)) = z.2
  rw [lineEquiv.apply_symm_apply, mul_inv_cancel_left₀ hc]

end ComplementaryLemmas.LineBrane
