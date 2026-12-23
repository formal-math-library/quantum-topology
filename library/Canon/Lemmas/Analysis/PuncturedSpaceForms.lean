/-
Closed forms on a punctured Euclidean space, read along the radial projection.
-/
import Canon.Lemmas.Analysis.CompactPoincare
import Canon.Lemmas.Analysis.StarConvexPrimitive
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Closed forms on a punctured Euclidean space

A closed form `ξ` on `ℝᵐ ∖ 0` of positive degree becomes, pulled back by the radial projection
`x ↦ x / ‖x‖`, exact: always if its degree is not `m - 1`, and up to one linear condition if it
is.  A cut-off extends it to `ℝᵐ`; the derivative of the extension is closed with compact support,
and its primitive with compact support makes the extension closed on the whole space.

## Main results

* `PuncturedSpaceForms.exists_primitive_normalize`: the degrees other than `m - 1`.
* `PuncturedSpaceForms.exists_combination_normalize`: two forms of degree `m - 1`.
-/

open Set Filter
open scoped Topology ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace PuncturedSpaceForms

variable {m k : ℕ}

/-- The pull-back of a form by the radial projection. -/
def alongNormalize (ξ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) [⋀^Fin k]→L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) [⋀^Fin k]→L[ℝ] ℝ :=
  (ξ (NormedSpace.normalize x)).compContinuousLinearMap (fderiv ℝ NormedSpace.normalize x)

/-- The radial projection is smooth off the origin. -/
theorem contDiffAt_normalize {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x : E}
    (hx : x ≠ 0) : ContDiffAt ℝ ∞ (NormedSpace.normalize : E → E) x :=
  ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.2 hx)).smul contDiffAt_id

/-- The pull-back by the radial projection is smooth off the origin. -/
theorem contDiffAt_alongNormalize
    {ξ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) [⋀^Fin k]→L[ℝ] ℝ}
    (hξ : ∀ x ≠ 0, ContDiffAt ℝ ∞ ξ x) {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (alongNormalize ξ) x := by
  have hn := contDiffAt_normalize hx
  have h : ContDiffAt ℝ ∞ (fun y => (ξ (NormedSpace.normalize y), fderiv ℝ NormedSpace.normalize y)) x :=
    ((hξ _ (by simpa using hx)).comp x hn).prodMk (hn.fderiv_right (by simp))
  exact Manifold.contDiff_alternating_compContinuousLinearMap.contDiffAt.comp x h

/-- Smooth maps are twice differentiable. -/
theorem two_le_top : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out

/-- The pull-back of a closed form by the radial projection is closed. -/
theorem extDeriv_alongNormalize
    {ξ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) [⋀^Fin k]→L[ℝ] ℝ}
    (hξ : ∀ x ≠ 0, ContDiffAt ℝ ∞ ξ x) (hc : ∀ x ≠ 0, extDeriv ξ x = 0)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) : extDeriv (alongNormalize ξ) x = 0 := by
  have h := extDeriv_pullback ((hξ (NormedSpace.normalize x) (by simpa using hx)).differentiableAt
    (by simp)) (contDiffAt_normalize hx) two_le_top
  refine h.trans ?_
  rw [hc _ (by simpa using hx)]
  ext v
  rfl

/-- Pulling back twice by the radial projection is pulling back once. -/
theorem alongNormalize_comp_scale
    (ξ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) [⋀^Fin k]→L[ℝ] ℝ) {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) :
    (alongNormalize ξ (R • NormedSpace.normalize x)).compContinuousLinearMap
      (fderiv ℝ (fun y => R • NormedSpace.normalize y) x) = alongNormalize ξ x := by
  have hne : R • NormedSpace.normalize x ≠ 0 := smul_ne_zero hR.ne' (by simpa using hx)
  have hcomp : NormedSpace.normalize ∘ (fun y : EuclideanSpace ℝ (Fin m) => R • NormedSpace.normalize y) = NormedSpace.normalize := by
    funext y
    show NormedSpace.normalize (R • NormedSpace.normalize y) = NormedSpace.normalize y
    rw [NormedSpace.normalize_smul_of_pos hR, NormedSpace.normalize_normalize]
  have hf : DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin m) => R • NormedSpace.normalize y) x :=
    ((contDiffAt_normalize hx).differentiableAt (by simp)).const_smul R
  have hd := fderiv_comp x ((contDiffAt_normalize hne).differentiableAt (by simp)) hf
  rw [hcomp] at hd
  ext v
  show ξ (NormedSpace.normalize (R • NormedSpace.normalize x)) _ = ξ (NormedSpace.normalize x) _
  rw [NormedSpace.normalize_smul_of_pos hR, NormedSpace.normalize_normalize]
  refine congrArg (ξ (NormedSpace.normalize x)) (funext fun i => ?_)
  exact (DFunLike.congr_fun hd (v i)).symm

/-- The cut-off which is zero on the ball of radius `1` and one outside that of radius `√2`. -/
def puncture (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  Real.smoothTransition (‖x‖ ^ 2 - 1)

open Classical in
/-- The cut-off pull-back by the radial projection, zero at the origin. -/
def puncturedExtension
    (ξ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) [⋀^Fin k]→L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) [⋀^Fin k]→L[ℝ] ℝ :=
  if x = 0 then 0 else puncture x • alongNormalize ξ x

/-- The cut-off pull-back is smooth. -/
theorem contDiff_puncturedExtension
    {ξ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) [⋀^Fin k]→L[ℝ] ℝ}
    (hξ : ∀ x ≠ 0, ContDiffAt ℝ ∞ ξ x) : ContDiff ℝ ∞ (puncturedExtension ξ) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · refine (contDiffAt_const (c := (0 : EuclideanSpace ℝ (Fin m) [⋀^Fin k]→L[ℝ] ℝ))
      ).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin m)) one_pos] with y hy
    rw [mem_ball_zero_iff] at hy
    simp only [puncturedExtension]
    split_ifs
    · rfl
    · rw [puncture, Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg y]), zero_smul]
  · have hp : ContDiff ℝ ∞ (puncture (m := m)) :=
      Real.smoothTransition.contDiff.comp ((contDiff_norm_sq ℝ).sub contDiff_const)
    refine (hp.contDiffAt.smul (contDiffAt_alongNormalize hξ hx)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact if_neg hy

/-- Away from the ball of radius `√2` it is the pull-back. -/
theorem puncturedExtension_eventuallyEq
    (ξ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) [⋀^Fin k]→L[ℝ] ℝ)
    {x : EuclideanSpace ℝ (Fin m)} (hx : 2 < ‖x‖ ^ 2) :
    puncturedExtension ξ =ᶠ[𝓝 x] alongNormalize ξ := by
  filter_upwards [((continuous_norm.pow 2).continuousAt).eventually (Ioi_mem_nhds hx)] with y hy
  have hy' : 2 < ‖y‖ ^ 2 := hy
  have hy0 : y ≠ 0 := fun h => by
    rw [h] at hy'
    norm_num at hy'
  rw [puncturedExtension, if_neg hy0, puncture,
    Real.smoothTransition.one_of_one_le (by linarith), one_smul]

/-- The derivative of the extension of a closed form has its support in the cube of side `6`. -/
theorem supportedInBox_extDeriv_puncturedExtension
    {ξ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) [⋀^Fin k]→L[ℝ] ℝ}
    (hξ : ∀ x ≠ 0, ContDiffAt ℝ ∞ ξ x) (hc : ∀ x ≠ 0, extDeriv ξ x = 0) :
    CompactPoincare.SupportedInBox univ 0 (fun _ => -3) (fun _ => 3)
      (extDeriv (puncturedExtension ξ)) := by
  intro x _ i _ hi
  have h1 : |x i| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x i
  have h2 : 3 < |x i| := by
    rw [lt_abs]
    by_contra h
    push Not at h
    exact hi ⟨by linarith [h.2], h.1⟩
  have hx : 2 < ‖x‖ ^ 2 := by nlinarith
  rw [(puncturedExtension_eventuallyEq ξ hx).extDeriv_eq]
  exact extDeriv_alongNormalize hξ hc fun h => by simp [h] at hx; linarith

/-- A form of which the derivative of the extension has a primitive with compact support is exact
after the radial projection. -/
theorem exists_primitive_of_isExactInBox
    {ξ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    (hξ : ∀ x ≠ 0, ContDiffAt ℝ ∞ ξ x)
    (h : CompactPoincare.IsExactInBox 0 (fun _ => -3) (fun _ => 3)
      (extDeriv (puncturedExtension ξ))) :
    ∃ θ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) [⋀^Fin k]→L[ℝ] ℝ,
      (∀ x ≠ 0, ContDiffAt ℝ ∞ θ x) ∧ ∀ x ≠ 0, extDeriv θ x = alongNormalize ξ x := by
  obtain ⟨β, hβ, hβs, hβd⟩ := h
  have hχ := contDiff_puncturedExtension hξ
  have hγ : ContDiff ℝ ∞ (puncturedExtension ξ - β) := hχ.sub hβ
  have hγd : ∀ x, extDeriv (puncturedExtension ξ - β) x = 0 := fun x => by
    have h := extDeriv_add ((hγ.differentiable (by simp)) x) ((hβ.differentiable (by simp)) x)
    rw [sub_add_cancel, hβd] at h
    exact (add_eq_right.1 h.symm)
  obtain ⟨α, hα, hαd⟩ := StarConvexPrimitive.exists_extDeriv_eq_of_starConvex isOpen_univ
    (starConvex_univ (0 : EuclideanSpace ℝ (Fin m))) hγ.contDiffOn fun x _ => hγd x
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, fun x hx => absurd (Subsingleton.elim x 0) hx,
      fun x hx => absurd (Subsingleton.elim x 0) hx⟩
  set R : ℝ := 4 * m with hR
  have hR4 : 4 ≤ R := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  refine ⟨fun x => (α (R • NormedSpace.normalize x)).compContinuousLinearMap
    (fderiv ℝ (fun y => R • NormedSpace.normalize y) x), fun x hx => ?_, fun x hx => ?_⟩
  · have hn : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin m) => R • NormedSpace.normalize y) x :=
      (contDiffAt_normalize hx).const_smul R
    exact Manifold.contDiff_alternating_compContinuousLinearMap.contDiffAt.comp x
      (((hα.contDiffAt univ_mem).comp x hn).prodMk (hn.fderiv_right (by simp)))
  · have hn : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin m) => R • NormedSpace.normalize y) x :=
      (contDiffAt_normalize hx).const_smul R
    have hnorm : ‖R • NormedSpace.normalize x‖ = R := by
      rw [norm_smul, NormedSpace.norm_normalize hx, mul_one, Real.norm_of_nonneg (by linarith)]
    have hout : ∃ i, (R • NormedSpace.normalize x) i ∉ Icc (-3 : ℝ) 3 := by
      by_contra h
      push Not at h
      have hsq := EuclideanSpace.real_norm_sq_eq (R • NormedSpace.normalize x)
      have hle : ∑ i, (R • NormedSpace.normalize x) i ^ 2 ≤ ∑ _i : Fin m, (9 : ℝ) :=
        Finset.sum_le_sum fun i _ => by nlinarith [(h i).1, (h i).2]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      rw [hnorm] at hsq
      nlinarith
    obtain ⟨i, hi⟩ := hout
    refine (extDeriv_pullback ((hα.differentiableOn (by simp)).differentiableAt univ_mem) hn
      two_le_top).trans ?_
    rw [hαd _ (mem_univ _), show (puncturedExtension ξ - β) (R • NormedSpace.normalize x) =
      alongNormalize ξ (R • NormedSpace.normalize x) by
        rw [Pi.sub_apply, hβs _ (mem_univ _) i (Nat.zero_le _) hi, sub_zero,
          (puncturedExtension_eventuallyEq ξ (by rw [hnorm]; nlinarith)).self_of_nhds]]
    exact alongNormalize_comp_scale ξ (by linarith) hx

/-- The class of the derivative of the extension: zero off the degree `m - 1`. -/
theorem exists_puncturedClass (m k : ℕ) :
    ∃ Ω : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) [⋀^Fin (k + 2)]→L[ℝ] ℝ,
      (k + 2 ≠ m → Ω = 0) ∧
      ∀ ξ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) [⋀^Fin (k + 1)]→L[ℝ] ℝ,
        (∀ x ≠ 0, ContDiffAt ℝ ∞ ξ x) → (∀ x ≠ 0, extDeriv ξ x = 0) →
        ∃ c : ℝ, CompactPoincare.IsExactInBox 0 (fun _ => -3) (fun _ => 3)
          (extDeriv (puncturedExtension ξ) - c • Ω) := by
  obtain ⟨Ω, -, hΩ0, hΩ⟩ := CompactPoincare.exists_isExactInBox_sub_smul
    (l := fun _ : Fin m => (-3 : ℝ)) (r := fun _ => 3) (fun _ => by norm_num) 0 (k + 2)
    (Nat.zero_le m)
  refine ⟨Ω, fun h => hΩ0 (by omega), fun ξ hξ hc => ?_⟩
  have hχ := contDiff_puncturedExtension hξ
  exact hΩ _ ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ
      (EuclideanSpace ℝ (Fin m)) ℝ).contDiff.comp (hχ.fderiv_right (by simp)))
    (fun x => extDeriv_extDeriv_apply hχ.contDiffAt two_le_top)
    (supportedInBox_extDeriv_puncturedExtension hξ hc) fun x _ v j i hi => absurd hi (by simp)

/-- **Degrees other than `m - 1`**: closed forms of positive degree are exact after the radial
projection. -/
theorem exists_primitive_normalize (hk : k + 2 ≠ m)
    {ξ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    (hξ : ∀ x ≠ 0, ContDiffAt ℝ ∞ ξ x) (hc : ∀ x ≠ 0, extDeriv ξ x = 0) :
    ∃ θ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) [⋀^Fin k]→L[ℝ] ℝ,
      (∀ x ≠ 0, ContDiffAt ℝ ∞ θ x) ∧ ∀ x ≠ 0, extDeriv θ x = alongNormalize ξ x := by
  obtain ⟨Ω, hΩ0, hΩ⟩ := exists_puncturedClass m k
  obtain ⟨c, hc'⟩ := hΩ ξ hξ hc
  rw [hΩ0 hk, smul_zero, sub_zero] at hc'
  exact exists_primitive_of_isExactInBox hξ hc'

/-- **Two closed forms** of the same positive degree have a non-trivial combination which is exact
after the radial projection. -/
theorem exists_combination_normalize
    {ξ ξ' : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    (hξ : ∀ x ≠ 0, ContDiffAt ℝ ∞ ξ x) (hc : ∀ x ≠ 0, extDeriv ξ x = 0)
    (hξ' : ∀ x ≠ 0, ContDiffAt ℝ ∞ ξ' x) (hc' : ∀ x ≠ 0, extDeriv ξ' x = 0) :
    ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      ∃ θ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) [⋀^Fin k]→L[ℝ] ℝ,
        (∀ x ≠ 0, ContDiffAt ℝ ∞ θ x) ∧
          ∀ x ≠ 0, extDeriv θ x = a • alongNormalize ξ x + b • alongNormalize ξ' x := by
  obtain ⟨Ω, -, hΩ⟩ := exists_puncturedClass m k
  obtain ⟨c, hcx⟩ := hΩ ξ hξ hc
  obtain ⟨c', hcx'⟩ := hΩ ξ' hξ' hc'
  obtain ⟨a, b, hab, hsum⟩ : ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a * c + b * c' = 0 := by
    by_cases h : c' = 0 ∧ c = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [h.2]⟩
    · refine ⟨c', -c, ?_, by ring⟩
      by_contra hne
      push Not at hne
      exact h ⟨hne.1, neg_eq_zero.1 hne.2⟩
  refine ⟨a, b, hab, ?_⟩
  set ν := a • ξ + b • ξ'
  have hν : ∀ x ≠ 0, ContDiffAt ℝ ∞ ν x := fun x hx =>
    ((hξ x hx).const_smul a).add ((hξ' x hx).const_smul b)
  have hval : ∀ x, alongNormalize ν x = a • alongNormalize ξ x + b • alongNormalize ξ' x :=
    fun x => by ext v; rfl
  have hext : puncturedExtension ν = a • puncturedExtension ξ + b • puncturedExtension ξ' := by
    funext x
    simp only [puncturedExtension, Pi.add_apply, Pi.smul_apply, hval]
    split_ifs
    · simp
    · rw [smul_add, smul_comm a, smul_comm b]
  have hd : extDeriv (puncturedExtension ν) =
      a • extDeriv (puncturedExtension ξ) + b • extDeriv (puncturedExtension ξ') := by
    funext x
    rw [hext, extDeriv_add
      (((contDiff_puncturedExtension hξ).differentiable (by simp) x).const_smul a)
      (((contDiff_puncturedExtension hξ').differentiable (by simp) x).const_smul b),
      extDeriv_smul, extDeriv_smul]
    rfl
  obtain ⟨β, hβ, hβs, hβd⟩ := hcx
  obtain ⟨β', hβ', hβs', hβd'⟩ := hcx'
  have hex : CompactPoincare.IsExactInBox 0 (fun _ => -3) (fun _ => 3)
      (extDeriv (puncturedExtension ν)) := by
    refine ⟨a • β + b • β', (hβ.const_smul a).add (hβ'.const_smul b), fun x hx i hi hxi => ?_,
      funext fun x => ?_⟩
    · simp [hβs x hx i hi hxi, hβs' x hx i hi hxi]
    · rw [extDeriv_add ((hβ.differentiable (by simp) x).const_smul a)
        ((hβ'.differentiable (by simp) x).const_smul b), extDeriv_smul, extDeriv_smul, hβd,
        hβd', hd]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_sub, smul_smul]
      rw [sub_add_sub_comm, ← add_smul, hsum, zero_smul, sub_zero]
  obtain ⟨θ, hθ, hθd⟩ := exists_primitive_of_isExactInBox hν hex
  exact ⟨θ, hθ, fun x hx => (hθd x hx).trans (hval x)⟩

end PuncturedSpaceForms
