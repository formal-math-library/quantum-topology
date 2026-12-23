/-
Diffeomorphisms of space coordinate by coordinate and the radicals of handlebodies.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Cylinder
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalVector
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Diffeomorphisms of space acting on each coordinate

A diffeomorphism of the line may press a bounded interval into any small neighbourhood of a
closed subinterval and fix that subinterval.  Products of such maps of the three coordinates move
standard handlebodies, and a vector of the radical of a handlebody gives zero beside every link
outside the moved handlebody.

## Main definitions

* `Canon.BHMVPlanar.axisMap`: a map of space given on each coordinate.

## Main results

* `Canon.BHMVPlanar.exists_lineSqueeze`;
* `Canon.BHMVPlanar.unionMap_eq_zero_of_mem_pairingRadical`.
-/

noncomputable section

open Set Function Real Filter
open Canon.Skein.LineKink (Space)
open scoped Manifold ContDiff Topology

namespace Canon.BHMVPlanar

/-- A diffeomorphism of the line that fixes an interval and presses `[-M, M]` into a small
neighbourhood of it. -/
theorem exists_lineSqueeze {a b e : ℝ} (M : ℝ) (hab : a ≤ b) (he : 0 < e) :
    ∃ φ ψ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ ψ ∧ LeftInverse ψ φ ∧ RightInverse ψ φ ∧
      (∀ t, 0 < deriv φ t) ∧ (∀ t ∈ Icc a b, φ t = t) ∧
      (∀ t, |t| ≤ M → φ t ∈ Ioo (a - e) (b + e)) ∧ (∀ t, b ≤ t → φ t ≤ t) ∧
      ∀ t ≤ a, t ≤ φ t := by
  set P : ℝ → ℝ := fun u => u * smoothTransition (u / e) with hP
  have hPs : ContDiff ℝ ∞ P :=
    contDiff_id.mul (smoothTransition.contDiff.comp (contDiff_id.div_const _))
  have hP0 : ∀ u ≤ 0, P u = 0 := fun u hu => by
    simp [P, smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hu he.le)]
  have hPd : ∀ u, 0 ≤ deriv P u := fun u => by
    refine Monotone.deriv_nonneg fun s t hst => ?_
    rcases le_total t 0 with ht | ht
    · rw [hP0 t ht, hP0 s (hst.trans ht)]
    rcases le_total s 0 with hs | hs
    · rw [hP0 s hs]
      exact mul_nonneg ht (smoothTransition.nonneg _)
    · exact mul_le_mul hst (smoothTransition.monotone (div_le_div_of_nonneg_right hst he.le))
        (smoothTransition.nonneg _) ht
  have hPnn : ∀ u, 0 ≤ P u := fun u => by
    rcases le_total u 0 with h | h
    · exact (hP0 u h).ge
    · exact mul_nonneg h (smoothTransition.nonneg _)
  set c : ℝ := (|M| + |a| + |b| + e + 1) / e with hc
  have hc0 : 0 ≤ c := by positivity
  have hce : c * e = |M| + |a| + |b| + e + 1 := div_mul_cancel₀ _ he.ne'
  set p : ℝ → ℝ := fun t => t + c * P (t - b) - c * P (a - t) with hp
  have hps : ContDiff ℝ ∞ p :=
    (contDiff_id.add (contDiff_const.mul (hPs.comp (contDiff_id.sub contDiff_const)))).sub
      (contDiff_const.mul (hPs.comp (contDiff_const.sub contDiff_id)))
  have hpd : Differentiable ℝ p := hps.differentiable (by simp)
  have hp' : ∀ t, 0 < deriv p t := fun t => by
    have h₁ := ((hPs.differentiable (by simp) (t - b)).hasDerivAt.comp t
      ((hasDerivAt_id t).sub_const b)).const_mul c
    have h₂ := ((hPs.differentiable (by simp) (a - t)).hasDerivAt.comp t
      ((hasDerivAt_id t).const_sub a)).const_mul c
    have h₃ : HasDerivAt p _ t := ((hasDerivAt_id t).add h₁).sub h₂
    rw [h₃.deriv]
    nlinarith [hPd (t - b), hPd (a - t)]
  have hge : ∀ t, b ≤ t → t ≤ p t := fun t ht => by
    simp only [p, hP0 (a - t) (by linarith), mul_zero, sub_zero]
    linarith [mul_nonneg hc0 (hPnn (t - b))]
  have hle : ∀ t ≤ a, p t ≤ t := fun t ht => by
    simp only [p, hP0 (t - b) (by linarith), mul_zero, add_zero]
    linarith [mul_nonneg hc0 (hPnn (a - t))]
  have hrange : range p = univ := (Continuous.surjective hpd.continuous
    (tendsto_atTop_mono' _ ((eventually_ge_atTop b).mono hge) tendsto_id)
    (tendsto_atBot_mono' _ ((eventually_le_atBot a).mono hle) tendsto_id)).range_eq
  set Q := Manifold.linePartialHomeomorph p hpd hp'
  have hs : ContDiff ℝ ∞ Q.symm := by
    rw [← contDiffOn_univ, ← hrange]
    exact Manifold.contDiffOn_linePartialHomeomorph_symm hps
  have hqp : ∀ t, Q.symm (p t) = t := Manifold.linePartialHomeomorph_symm_apply_self
  have hpq : ∀ t, p (Q.symm t) = t := fun t => by
    obtain ⟨x, rfl⟩ := (hrange.symm ▸ mem_univ t : t ∈ range p)
    rw [hqp]
  have hm : StrictMono p := strictMono_of_deriv_pos hp'
  refine ⟨Q.symm, p, hs, hps, hpq, hqp, fun t => ?_, fun t ht => ?_, fun t ht => ?_,
    fun t ht => ?_, fun t ht => ?_⟩
  · have h := ((hpd (Q.symm t)).hasDerivAt.comp t
      (hs.differentiable (by simp) t).hasDerivAt).unique
      ((hasDerivAt_id t).congr_of_eventuallyEq (Eventually.of_forall hpq))
    exact pos_of_mul_pos_right (a := deriv p (Q.symm t)) (h ▸ one_pos) (hp' _).le
  · refine (congrArg Q.symm (?_ : t = p t)).trans (hqp t)
    simp [p, hP0 (t - b) (by linarith [ht.2]), hP0 (a - t) (by linarith [ht.1])]
  · have hPe : P e = e := by
      simp [P, div_self he.ne', smoothTransition.one_of_one_le le_rfl]
    obtain ⟨ht₁, ht₂⟩ := abs_le.1 (ht.trans (le_abs_self M))
    constructor <;> rw [← hm.lt_iff_lt, hpq]
    · simp only [p, hP0 (a - e - b) (by linarith), sub_sub_cancel, hPe, mul_zero, add_zero]
      linarith [le_abs_self a, abs_nonneg b]
    · simp only [p, hP0 (a - (b + e)) (by linarith), add_sub_cancel_left, hPe, mul_zero, sub_zero]
      linarith [neg_abs_le b, abs_nonneg a]
  · rw [← hm.le_iff_le, hpq]
    exact hge t ht
  · rw [← hm.le_iff_le, hpq]
    exact hle t ht

/-- A map of space given on each coordinate. -/
def axisMap (u v w : ℝ → ℝ) (p : Space) : Space := !₂[u (p 0), v (p 1), w (p 2)]

@[simp] lemma axisMap_zero (u v w : ℝ → ℝ) (p : Space) : axisMap u v w p 0 = u (p 0) := rfl

@[simp] lemma axisMap_one (u v w : ℝ → ℝ) (p : Space) : axisMap u v w p 1 = v (p 1) := rfl

@[simp] lemma axisMap_two (u v w : ℝ → ℝ) (p : Space) : axisMap u v w p 2 = w (p 2) := rfl

lemma axisMap_leftInverse {u v w u' v' w' : ℝ → ℝ} (hu : LeftInverse u' u) (hv : LeftInverse v' v)
    (hw : LeftInverse w' w) : LeftInverse (axisMap u' v' w') (axisMap u v w) := fun p => by
  ext i
  fin_cases i
  exacts [hu (p 0), hv (p 1), hw (p 2)]

variable {u v w : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w)
include hu hv hw

lemma contDiff_axisMap : ContDiff ℝ ∞ (axisMap u v w) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  exacts [hu.comp (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).contDiff,
    hv.comp (EuclideanSpace.proj (1 : Fin 3) : Space →L[ℝ] ℝ).contDiff,
    hw.comp (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).contDiff]

lemma fderiv_axisMap (p x : Space) :
    fderiv ℝ (axisMap u v w) p x =
      !₂[deriv u (p 0) * x 0, deriv v (p 1) * x 1, deriv w (p 2) * x 2] := by
  have hd := ((contDiff_axisMap hu hv hw).differentiable (by simp) p).hasFDerivAt
  have key : ∀ (i : Fin 3) (f : ℝ → ℝ), ContDiff ℝ ∞ f →
      (∀ q, axisMap u v w q i = f (q i)) →
      fderiv ℝ (axisMap u v w) p x i = deriv f (p i) * x i := fun i f hf hi => by
    have h₁ := (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp p hd
    have h₂ := (hf.differentiable (by simp) (p i)).hasDerivAt.hasFDerivAt.comp p
      (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt
    have e := DFunLike.congr_fun (h₁.unique (h₂.congr_of_eventuallyEq
      (Eventually.of_forall hi))) x
    simpa [mul_comm] using e
  ext i
  fin_cases i
  exacts [key 0 u hu fun _ => rfl, key 1 v hv fun _ => rfl, key 2 w hw fun _ => rfl]

lemma isOrientationPreserving_axisMap
    (h : ∀ r s t, 0 < deriv u r * deriv v s * deriv w t) :
    IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) (axisMap u v w) :=
  fun p => by
  rw [Skein.Closure.differential_eq_fderiv]
  refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three]
  simpa [LinearMap.toMatrix_apply, fderiv_axisMap hu hv hw] using h (p 0) (p 1) (p 2)

omit hu hv hw

/-- A vector of the radical of a handlebody gives zero beside every link outside the handlebody
moved by a diffeomorphism of space. -/
theorem unionMap_eq_zero_of_mem_pairingRadical {genera : List ℕ} {R : Type*} [CommRing R]
    {A : Rˣ} {F G : Space → Space} (hF : ContMDiff (𝓡 3) (𝓡 3) ∞ F)
    (hG : ContMDiff (𝓡 3) (𝓡 3) ∞ G) (hGF : LeftInverse G F) (hFG : RightInverse G F)
    (hFo : IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) F)
    {f : standardHandlebodyUnion genera → Space} (hf : f = F ∘ Subtype.val)
    (hfs : ContMDiff (𝓡 3) (𝓡 3) ∞ f) (hfi : Injective f)
    (hfo : IsOrientationPreserving (standardHandlebodyOrientation genera) (standardOrientation 3) f)
    (C : FramedLink (𝓡 3) Space) (hC : Disjoint C.image (range f))
    {x : SkeinModule (standardHandlebodyOrientation genera) R A}
    (hx : x ∈ pairingRadical R A
      (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion genera))
      Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation genera)) :
    SkeinModule.unionMap R A hfs hfi hfo C hC x = 0 := by
  subst hf
  have hGi : Injective G := hFG.injective
  have hGd : ∀ y, Injective (mfderiv (𝓡 3) (𝓡 3) G y) := fun y =>
    (bijective_differential_of_leftInverse (hG.mdifferentiableAt (by simp))
      (hF.mdifferentiableAt (by simp)) hFG).1
  set C' := C.map hG hGi hGd
  have hC' : Disjoint C'.image
      (range (Subtype.val : standardHandlebodyUnion genera → Space)) := by
    rw [FramedLink.image_map, Set.disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ ⟨z, hz⟩
    exact Set.disjoint_left.1 hC hy ⟨z, by rw [comp_apply, hz, hFG y]⟩
  have h := mem_pairingRadical.1 hx C' hC'
  have hcomp : (SkeinModule.map R A hF hGF.injective hFo).comp
      (SkeinModule.unionMap R A contMDiff_subtype_val Subtype.val_injective
        (isOrientationPreserving_standardHandlebodyOrientation genera) C' hC') =
      SkeinModule.unionMap R A hfs hfi hfo C hC := SkeinModule.hom_ext fun L => by
    rw [LinearMap.comp_apply, SkeinModule.unionMap_mk, SkeinModule.map_mk,
      SkeinModule.unionMap_mk]
    refine SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)
    simp only [FramedLink.support_map, FramedLink.support_union, C', image_union, image_image]
    refine congrArg₂ (· ∪ ·) (image_congr fun z _ => (tangentMap_comp_at z
      (hF.mdifferentiableAt (by simp)) (contMDiff_subtype_val.mdifferentiableAt (n := ∞)
        (by simp))).symm) ?_
    refine (image_congr fun z _ => (tangentMap_comp_at z (hF.mdifferentiableAt (by simp))
      (hG.mdifferentiableAt (by simp))).symm).trans ?_
    rw [hFG.comp_eq_id, tangentMap_id, image_id]
  rw [← hcomp, LinearMap.comp_apply, h, map_zero]

end Canon.BHMVPlanar

end
