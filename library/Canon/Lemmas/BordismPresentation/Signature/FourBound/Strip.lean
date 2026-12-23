/-
A strip from a puncture of four-space to the top, which turns radial maps into vertical ones.
-/
import Canon.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Manifold.Orientation.Euclidean
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# The strip above a puncture

In `ℝ × ℝ³ = ℝ⁴` the curves `s ↦ strip (s, w)` run from the origin along the rays through
`(1, w)` and become vertical from height `exp 3` on, the point at height `exp s` being
`(exp s, w)`.  The strip is a diffeomorphism of `ℝ × ℝ³` onto the upper half space.  A
diffeomorphism `h` of `ℝ³` with compact support, carried over by it, is a diffeomorphism of the
punctured space which is the cone of `h` near the puncture and `h` itself high up: the Alexander
trick away from the puncture.

## Main definitions

* `BordismPresentation.Signature.Strip.split`, `BordismPresentation.Signature.Strip.gnomonic`,
  `BordismPresentation.Signature.Strip.strip`.

## Main results

* `BordismPresentation.Signature.Strip.exists_punctureMap`: the map carried over.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric

noncomputable section

namespace BordismPresentation.Signature.Strip

/-- The first coordinate and the rest. -/
def splitLinear : (ℝ × EuclideanSpace ℝ (Fin 3)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun p := WithLp.toLp 2 (Fin.cons p.1 p.2.ofLp)
  invFun z := (z.ofLp 0, WithLp.toLp 2 (Fin.tail z.ofLp))
  map_add' p q := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  map_smul' c p := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  left_inv p := by simp
  right_inv z := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.tail]

/-- Four-space as the line times three-space. -/
def split : (ℝ × EuclideanSpace ℝ (Fin 3)) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  splitLinear.toContinuousLinearEquiv

/-- The height of a point. -/
@[simp]
theorem split_apply_zero (p : ℝ × EuclideanSpace ℝ (Fin 3)) : (split p).ofLp 0 = p.1 := by
  show (WithLp.toLp 2 (Fin.cons p.1 p.2.ofLp) : EuclideanSpace ℝ (Fin 4)).ofLp 0 = _
  simp

/-- The height read on the inverse. -/
theorem split_symm_fst (z : EuclideanSpace ℝ (Fin 4)) : (split.symm z).1 = z.ofLp 0 := by
  conv_rhs => rw [← split.apply_symm_apply z, split_apply_zero]

/-- The vector `(1, w)`, of norm at least one. -/
theorem one_le_norm_split_one (w : EuclideanSpace ℝ (Fin 3)) : 1 ≤ ‖split (1, w)‖ := by
  have h := PiLp.norm_apply_le (p := 2) (split (1, w)) 0
  simpa using h

/-- The direction of `(1, w)`: the gnomonic chart of the upper hemisphere. -/
def gnomonic (w : EuclideanSpace ℝ (Fin 3)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨‖split (1, w)‖⁻¹ • split (1, w), by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (zero_lt_one.trans_le (one_le_norm_split_one w)).ne']⟩

/-- The height of the direction. -/
theorem gnomonic_zero (w : EuclideanSpace ℝ (Fin 3)) :
    (gnomonic w).1.ofLp 0 = ‖split (1, w)‖⁻¹ := by
  simp [gnomonic]

/-- A direction which points up is a gnomonic one. -/
theorem exists_gnomonic {u : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hu : 0 < u.1.ofLp 0) :
    ∃ w, gnomonic w = u := by
  refine ⟨(u.1.ofLp 0)⁻¹ • (split.symm u.1).2, Subtype.ext ?_⟩
  have h : split (1, (u.1.ofLp 0)⁻¹ • (split.symm u.1).2) = (u.1.ofLp 0)⁻¹ • u.1 := by
    conv_rhs => arg 2; rw [← split.apply_symm_apply u.1]
    rw [← map_smul, Prod.smul_def, split_symm_fst, smul_eq_mul, inv_mul_cancel₀ hu.ne']
  show ‖split _‖⁻¹ • split _ = u.1
  rw [h, norm_smul, mem_sphere_zero_iff_norm.1 u.2, mul_one, norm_inv,
    Real.norm_of_nonneg hu.le, inv_inv, smul_smul, mul_inv_cancel₀ hu.ne', one_smul]

/-- The factor of the height: the cosine of the ray below, one above. -/
def heightFactor (s : ℝ) (w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖split (1, w)‖⁻¹ + Real.smoothTransition s * (1 - ‖split (1, w)‖⁻¹)

/-- The narrowing of the rays: one below, the inverse of the height above. -/
def narrowing (s : ℝ) : ℝ :=
  1 + Real.smoothTransition (s - 2) * (Real.exp (-s) - 1)

/-- The strip. -/
def strip (p : ℝ × EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  (Real.exp p.1 * heightFactor p.1 p.2) • split (1, narrowing p.1 • p.2)

/-- The factor of the height is positive. -/
theorem heightFactor_pos (s : ℝ) (w : EuclideanSpace ℝ (Fin 3)) : 0 < heightFactor s w := by
  have h := zero_lt_one.trans_le (one_le_norm_split_one w)
  have h1 : ‖split (1, w)‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_norm_split_one w)
  have := mul_nonneg (Real.smoothTransition.nonneg s) (sub_nonneg.2 h1)
  unfold heightFactor
  linarith [inv_pos.2 h]

/-- The factor of the height is at most one. -/
theorem heightFactor_le_one (s : ℝ) (w : EuclideanSpace ℝ (Fin 3)) : heightFactor s w ≤ 1 := by
  have h1 : ‖split (1, w)‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_norm_split_one w)
  have := mul_le_of_le_one_left (sub_nonneg.2 h1) (Real.smoothTransition.le_one s)
  unfold heightFactor
  linarith

/-- The narrowing is positive. -/
theorem narrowing_pos (s : ℝ) : 0 < narrowing s := by
  rcases le_or_gt (Real.exp (-s)) 1 with h | h
  · have := mul_le_mul_of_nonpos_right (Real.smoothTransition.le_one (s - 2)) (sub_nonpos.2 h)
    unfold narrowing
    linarith [Real.exp_pos (-s)]
  · have := mul_nonneg (Real.smoothTransition.nonneg (s - 2)) (sub_pos.2 h).le
    unfold narrowing
    linarith

/-- The narrowing is at most one. -/
theorem narrowing_le_one (s : ℝ) : narrowing s ≤ 1 := by
  rcases le_or_gt s 2 with h | h
  · simp [narrowing, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 h)]
  · have he : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have := mul_nonpos_of_nonneg_of_nonpos (Real.smoothTransition.nonneg (s - 2)) (sub_nonpos.2 he)
    unfold narrowing
    linarith

/-- Below the level two the rays are not narrowed. -/
theorem narrowing_of_le {s : ℝ} (hs : s ≤ 2) : narrowing s = 1 := by
  simp [narrowing, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hs)]

/-- Above the level one the height is exponential. -/
theorem heightFactor_of_ge {s : ℝ} (hs : 1 ≤ s) (w : EuclideanSpace ℝ (Fin 3)) :
    heightFactor s w = 1 := by
  simp [heightFactor, Real.smoothTransition.one_of_one_le hs]

/-- The height of a point of the strip. -/
theorem strip_zero (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    (strip p).ofLp 0 = Real.exp p.1 * heightFactor p.1 p.2 := by
  simp [strip]

/-- Below the level zero the strip is the cone. -/
theorem strip_of_nonpos {s : ℝ} (hs : s ≤ 0) (w : EuclideanSpace ℝ (Fin 3)) :
    strip (s, w) = Real.exp s • (gnomonic w).1 := by
  simp [strip, gnomonic, heightFactor, Real.smoothTransition.zero_of_nonpos hs,
    narrowing_of_le (hs.trans two_pos.le), smul_smul]

/-- Above the level three the strip is vertical. -/
theorem strip_of_ge {s : ℝ} (hs : 3 ≤ s) (w : EuclideanSpace ℝ (Fin 3)) :
    strip (s, w) = split (Real.exp s, w) := by
  have hn : narrowing s = Real.exp (-s) := by
    rw [narrowing, Real.smoothTransition.one_of_one_le (by linarith), one_mul, add_sub_cancel]
  rw [strip, heightFactor_of_ge (by linarith), hn, mul_one, ← map_smul, Prod.smul_mk,
    smul_eq_mul, mul_one, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]

/-- The height grows along every curve of the strip. -/
theorem strictMono_height (w : EuclideanSpace ℝ (Fin 3)) :
    StrictMono fun s => Real.exp s * heightFactor s w := fun a b hab => by
  have h1 : ‖split (1, w)‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_norm_split_one w)
  have h2 : heightFactor a w ≤ heightFactor b w := by
    have := mul_le_mul_of_nonneg_right (Real.smoothTransition.monotone hab.le) (sub_nonneg.2 h1)
    unfold heightFactor
    linarith
  exact mul_lt_mul (Real.exp_lt_exp.2 hab) h2 (heightFactor_pos a w) (Real.exp_pos b).le

/-- The strip is injective. -/
theorem injective_strip : Injective strip := by
  rintro ⟨s, w⟩ ⟨s', w'⟩ h
  have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z.ofLp 0) h
  simp only [strip_zero] at h0
  simp only [strip] at h
  rw [h0] at h
  have hk : narrowing s • w = narrowing s' • w' := (Prod.ext_iff.1 (split.injective
    (smul_right_injective _ (mul_pos (Real.exp_pos _) (heightFactor_pos _ _)).ne' h))).2
  have key : s = s' → (s, w) = (s', w') := by
    rintro rfl
    exact Prod.ext rfl (smul_right_injective _ (narrowing_pos s).ne' hk)
  have low : ∀ {a b : ℝ} {v v' : EuclideanSpace ℝ (Fin 3)},
      Real.exp a * heightFactor a v = Real.exp b * heightFactor b v' → a ≤ 1 → 2 < b → False :=
    fun {a b v v'} he ha hb => by
      rw [heightFactor_of_ge (by linarith : 1 ≤ b), mul_one] at he
      have h3 : Real.exp a * heightFactor a v ≤ Real.exp 1 :=
        (mul_le_of_le_one_right (Real.exp_pos a).le (heightFactor_le_one a v)).trans
          (Real.exp_le_exp.2 ha)
      linarith [Real.exp_lt_exp.2 (show (1 : ℝ) < b by linarith)]
  refine key ?_
  by_cases h2 : s ≤ 2 ∧ s' ≤ 2
  · rw [narrowing_of_le h2.1, narrowing_of_le h2.2, one_smul, one_smul] at hk
    subst hk
    exact (strictMono_height w).injective h0
  · have hs : 1 ≤ s := by
      by_contra hc
      exact low h0 (not_le.1 hc).le (not_le.1 fun hc' => h2 ⟨by linarith [not_le.1 hc], hc'⟩)
    have hs' : 1 ≤ s' := by
      by_contra hc
      exact low h0.symm (not_le.1 hc).le
        (not_le.1 fun hc' => h2 ⟨hc', by linarith [not_le.1 hc]⟩)
    rw [heightFactor_of_ge hs, heightFactor_of_ge hs', mul_one, mul_one] at h0
    exact Real.exp_injective h0

/-- The strip covers the upper half space. -/
theorem range_strip : range strip = {z | 0 < z.ofLp 0} := by
  refine subset_antisymm ?_ fun z hz => ?_
  · rintro _ ⟨p, rfl⟩
    show 0 < (strip p).ofLp 0
    rw [strip_zero]
    exact mul_pos (Real.exp_pos _) (heightFactor_pos _ _)
  replace hz : 0 < z.ofLp 0 := hz
  set T := z.ofLp 0 with hT
  set v := T⁻¹ • (split.symm z).2
  have hz' : z = T • split (1, v) := by
    rw [← map_smul, Prod.smul_mk, smul_eq_mul, mul_one, smul_smul, mul_inv_cancel₀ hz.ne',
      one_smul, hT, ← split_symm_fst, Prod.mk.eta, split.apply_symm_apply]
  rcases le_or_gt (Real.exp 1) T with hle | hlt
  · set s := Real.log T with hs
    have hs1 : 1 ≤ s := (Real.le_log_iff_exp_le hz).2 hle
    refine ⟨(s, (narrowing s)⁻¹ • v), ?_⟩
    rw [strip, heightFactor_of_ge hs1, mul_one, smul_inv_smul₀ (narrowing_pos s).ne', hs,
      Real.exp_log hz, ← hz']
  · let q : ℝ → ℝ := fun s => Real.exp s * heightFactor s v
    have hq : Continuous q := Real.continuous_exp.mul (continuous_const.add
      (Real.smoothTransition.continuous.mul continuous_const))
    have hlow : q (Real.log T) ≤ T := by
      refine (mul_le_of_le_one_right (Real.exp_pos _).le (heightFactor_le_one _ _)).trans ?_
      rw [Real.exp_log hz]
    have hhigh : T ≤ q 1 := by
      show T ≤ Real.exp 1 * heightFactor 1 v
      rw [heightFactor_of_ge le_rfl, mul_one]
      exact hlt.le
    have hlog : Real.log T ≤ 1 := (Real.log_le_iff_le_exp hz).2 hlt.le
    obtain ⟨s, hs, hqs⟩ := intermediate_value_Icc hlog hq.continuousOn ⟨hlow, hhigh⟩
    refine ⟨(s, v), ?_⟩
    rw [strip, narrowing_of_le (hs.2.trans one_le_two), one_smul]
    show q s • _ = z
    rw [hqs, ← hz']

/-- The vector `(1, w)` does not vanish. -/
theorem split_one_ne_zero (w : EuclideanSpace ℝ (Fin 3)) : split (1, w) ≠ 0 := fun h => by
  have := one_le_norm_split_one w
  rw [h, norm_zero] at this
  linarith

/-- The height is smooth. -/
theorem contDiff_height :
    ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
      Real.exp p.1 * heightFactor p.1 p.2 := by
  have hc : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => ‖split (1, p.2)‖⁻¹ :=
    ((split.contDiff.comp (contDiff_const.prodMk contDiff_snd)).norm ℝ
      fun p => split_one_ne_zero p.2).inv
      fun p => (norm_pos_iff.2 (split_one_ne_zero p.2)).ne'
  exact (Real.contDiff_exp.comp contDiff_fst).mul
    (hc.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul (contDiff_const.sub hc)))

/-- The narrowing is smooth. -/
theorem contDiff_narrowing : ContDiff ℝ ∞ narrowing :=
  contDiff_const.add ((Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).mul
    ((Real.contDiff_exp.comp contDiff_neg).sub contDiff_const))

/-- The strip is smooth. -/
theorem contDiff_strip : ContDiff ℝ ∞ strip :=
  contDiff_height.smul (split.contDiff.comp (contDiff_const.prodMk
    ((contDiff_narrowing.comp contDiff_fst).smul contDiff_snd)))

/-- The strip is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_strip (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓡 4) ∞ strip p := by
  obtain ⟨s, w⟩ := p
  set Q : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ := fun p => Real.exp p.1 * heightFactor p.1 p.2
    with hQdef
  set N : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun p => narrowing p.1 • p.2
    with hNdef
  have hQ : HasFDerivAt Q (fderiv ℝ Q (s, w)) (s, w) :=
    (contDiff_height.differentiable (by simp) _).hasFDerivAt
  have hk : HasDerivAt narrowing (deriv narrowing s) s :=
    (contDiff_narrowing.differentiable (by simp) s).hasDerivAt
  have hN : HasFDerivAt N
      (narrowing s • ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3)) +
        (deriv narrowing s • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3))).smulRight w)
      (s, w) :=
    have hk' : HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => narrowing p.1)
        (deriv narrowing s • ContinuousLinearMap.fst ℝ ℝ _) (s, w) :=
      hk.comp_hasFDerivAt (f := Prod.fst) (s, w) hasFDerivAt_fst
    hk'.smul hasFDerivAt_snd
  have hline : HasDerivAt (fun a => (a, w)) (1, (0 : EuclideanSpace ℝ (Fin 3))) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s w)
  have hq : 0 < fderiv ℝ Q (s, w) (1, 0) := by
    have hd : HasDerivAt (fun a => Real.exp a * heightFactor a w)
        (Real.exp s * heightFactor s w + Real.exp s *
          (deriv Real.smoothTransition s * (1 - ‖split (1, w)‖⁻¹))) s :=
      (Real.hasDerivAt_exp s).mul ((((Real.smoothTransition.contDiff (n := 1)).differentiable
        (by simp) s).hasDerivAt.mul_const _).const_add _)
    have hc : HasDerivAt (fun a => Real.exp a * heightFactor a w) (fderiv ℝ Q (s, w) (1, 0)) s :=
      hQ.comp_hasDerivAt (l := Q) (f := fun a => (a, w)) s hline
    rw [hc.unique hd]
    have h1 : ‖split (1, w)‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_norm_split_one w)
    have := mul_nonneg (Real.exp_pos s).le
      (mul_nonneg (Real.deriv_smoothTransition_nonneg s) (sub_nonneg.2 h1))
    nlinarith [mul_pos (Real.exp_pos s) (heightFactor_pos s w)]
  -- the height and the narrowed ray separately
  have hsplit : (s ≤ 3 / 2 → deriv narrowing s = 0) ∧
      (3 / 2 < s → ∀ v, fderiv ℝ Q (s, w) (0, v) = 0) := by
    refine ⟨fun hs => ?_, fun hs v => ?_⟩
    · have he : narrowing =ᶠ[𝓝 s] fun _ => (1 : ℝ) :=
        Filter.eventually_of_mem (Iio_mem_nhds (show s < 2 by linarith)) fun a ha =>
          narrowing_of_le ha.le
      rw [he.deriv_eq, deriv_const]
    · have he : Q =ᶠ[𝓝 (s, w)] fun q => Real.exp q.1 :=
        Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_fst).mem_nhds
          (show (1 : ℝ) < (s, w).1 by show (1 : ℝ) < s; linarith)) fun q hq => by
            simp [Q, heightFactor_of_ge (show 1 ≤ q.1 from le_of_lt hq)]
      have he' : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => Real.exp q.1)
          (Real.exp s • ContinuousLinearMap.fst ℝ ℝ _) (s, w) :=
        (Real.hasDerivAt_exp s).comp_hasFDerivAt (f := Prod.fst) (s, w) hasFDerivAt_fst
      rw [he.fderiv_eq, he'.fderiv]
      simp
  have hstrip : HasFDerivAt strip
      (Q (s, w) • split.toContinuousLinearMap.comp
        (ContinuousLinearMap.prod 0
          (narrowing s • ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3)) +
            (deriv narrowing s • ContinuousLinearMap.fst ℝ ℝ _).smulRight w)) +
        (fderiv ℝ Q (s, w)).smulRight (split (1, N (s, w)))) (s, w) :=
    hQ.smul (split.hasFDerivAt.comp (s, w) ((hasFDerivAt_const (1 : ℝ) (s, w)).prodMk hN))
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    BoundarylessManifold.isInteriorPoint
    (Filter.Eventually.of_forall fun y => contDiff_strip.contMDiff y) ?_
  rw [mfderiv_eq_fderiv, hstrip.fderiv]
  set D := Q (s, w) • split.toContinuousLinearMap.comp
      (ContinuousLinearMap.prod 0
        (narrowing s • ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3)) +
          (deriv narrowing s • ContinuousLinearMap.fst ℝ ℝ _).smulRight w)) +
      (fderiv ℝ Q (s, w)).smulRight (split (1, N (s, w)))
  have hinj : Injective D := (injective_iff_map_eq_zero D).2 fun d hd => by
    obtain ⟨a, v⟩ := d
    have h := congrArg split.symm hd
    simp [D, map_add, Prod.ext_iff] at h
    obtain ⟨h1, h2⟩ := h
    rw [h1, zero_smul, add_zero] at h2
    have h3 : narrowing s • v + (deriv narrowing s * a) • w = 0 :=
      (smul_eq_zero.1 ((smul_add (Q (s, w)) _ _).trans h2)).resolve_left
        (mul_pos (Real.exp_pos _) (heightFactor_pos _ _)).ne'
    have hav : fderiv ℝ Q (s, w) (a, v) =
        a * fderiv ℝ Q (s, w) (1, 0) + fderiv ℝ Q (s, w) (0, v) := by
      rw [← smul_eq_mul a, ← map_smul, ← map_add]
      simp
    rcases le_or_gt s (3 / 2) with hs | hs
    · rw [hsplit.1 hs, zero_mul, zero_smul, add_zero] at h3
      obtain rfl : v = 0 := (smul_eq_zero.1 h3).resolve_left (narrowing_pos s).ne'
      rw [h1, show ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin 3))) = 0 from rfl, map_zero,
        add_zero] at hav
      rw [(mul_eq_zero.1 hav.symm).resolve_right hq.ne']
      rfl
    · rw [hsplit.2 hs, add_zero, h1] at hav
      obtain rfl : a = 0 := (mul_eq_zero.1 hav.symm).resolve_right hq.ne'
      rw [mul_zero, zero_smul, add_zero] at h3
      rw [(smul_eq_zero.1 h3).resolve_left (narrowing_pos s).ne']
      rfl
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := D.toLinearMap) (by simp [Module.finrank_prod])).1 hinj⟩

/-- The points of the strip over a ball stay in a narrow cone about the vertical. -/
theorem norm_snd_split_symm_strip (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    ‖(split.symm (strip p)).2‖ ≤ (strip p).ofLp 0 * ‖p.2‖ ∧
      ‖(split.symm (strip p)).2‖ ≤ (Real.exp 3 + 1) * ‖p.2‖ := by
  have h : (split.symm (strip p)).2 =
      (Real.exp p.1 * heightFactor p.1 p.2 * narrowing p.1) • p.2 := by
    rw [strip, map_smul, split.symm_apply_apply, Prod.smul_snd, smul_smul]
  have hpos := mul_pos (Real.exp_pos p.1) (heightFactor_pos p.1 p.2)
  rw [h, norm_smul, Real.norm_of_nonneg (mul_pos hpos (narrowing_pos p.1)).le, strip_zero]
  refine ⟨mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hpos.le (narrowing_le_one _))
    (norm_nonneg _), mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)⟩
  rcases le_or_gt p.1 3 with h3 | h3
  · have h1 := Real.exp_le_exp.2 h3
    have h2 := mul_le_of_le_one_right (Real.exp_pos p.1).le (heightFactor_le_one p.1 p.2)
    linarith [mul_le_of_le_one_right hpos.le (narrowing_le_one p.1)]
  · have hn : narrowing p.1 = Real.exp (-p.1) := by
      rw [narrowing, Real.smoothTransition.one_of_one_le (by linarith), one_mul, add_sub_cancel]
    rw [heightFactor_of_ge (by linarith), hn, mul_one, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero]
    linarith [Real.exp_pos (3 : ℝ)]

/-- **The map of the punctured space**: the cone of `h` near the puncture, `h` itself high up,
the identity off the cone of the support and outside a cylinder. -/
theorem exists_punctureMap (h : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3))
    {R : ℝ} (hR : ∀ w, R < ‖w‖ → h w = w) :
    ∃ G : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4), Bijective G ∧ G 0 = 0 ∧
      (∀ z ≠ 0, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ G z ∧
        (Manifold.Orientation.euclidean 4).PreservesAt (Manifold.Orientation.euclidean 4) G z) ∧
      (∀ z, z.ofLp 0 ≤ 0 ∨ R * (Real.exp 3 + 1) < ‖(split.symm z).2‖ → G z = z) ∧
      (∀ s ≤ 0, ∀ w, G (Real.exp s • (gnomonic w).1) = Real.exp s • (gnomonic (h w)).1) ∧
      ∀ T x, Real.exp 3 ≤ T → G (split (T, x)) = split (T, h x) := by
  classical
  let F : (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) →
      EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun φ =>
    extend strip (fun p => strip (p.1, φ p.2)) id
  have hF : ∀ φ p, F φ (strip p) = strip (p.1, φ p.2) := fun φ p =>
    injective_strip.extend_apply _ _ p
  have hF' : ∀ φ z, z ∉ range strip → F φ z = z := fun φ z hz =>
    extend_apply' _ _ _ fun ⟨p, hp⟩ => hz ⟨p, hp⟩
  have hinv : ∀ φ φ' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      (∀ w, φ' (φ w) = w) → ∀ z, F φ' (F φ z) = z := fun φ φ' hφ z => by
    by_cases hz : z ∈ range strip
    · obtain ⟨p, rfl⟩ := hz
      rw [hF, hF, hφ]
    · rw [hF' φ z hz, hF' φ' z hz]
  -- the map moves only points of the strip over the ball
  have hfix : ∀ z, (∀ p, strip p = z → R < ‖p.2‖) → F h z = z := fun z hz => by
    by_cases hzr : z ∈ range strip
    · obtain ⟨p, rfl⟩ := hzr
      rw [hF, hR _ (hz p rfl)]
    · exact hF' _ z hzr
  have hnone : ∀ z : EuclideanSpace ℝ (Fin 4), z.ofLp 0 ≤ 0 → z ∉ range strip := fun z hz hr => by
    rw [range_strip] at hr
    exact not_lt.2 hz hr
  let σ : (ℝ × EuclideanSpace ℝ (Fin 3)) ≃ₘ^∞⟮𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)),
      𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))⟯ (ℝ × EuclideanSpace ℝ (Fin 3)) :=
    ⟨(Equiv.refl ℝ).prodCongr h.toEquiv,
      (contDiff_fst.prodMk ((contMDiff_iff_contDiff.1 h.contMDiff).comp contDiff_snd)).contMDiff,
      (contDiff_fst.prodMk
        ((contMDiff_iff_contDiff.1 h.symm.contMDiff).comp contDiff_snd)).contMDiff⟩
  have hid : ∀ {z}, (∀ᶠ z' in 𝓝 z, F h z' = z') →
      IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (F h) z ∧
        (Manifold.Orientation.euclidean 4).PreservesAt (Manifold.Orientation.euclidean 4)
          (F h) z := fun {z} hz =>
    ⟨Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((Diffeomorph.refl (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞).isLocalDiffeomorph z)
        (hz.mono fun z' h' => h'.symm),
      ((Manifold.Orientation.euclidean 4).preservesAt_id z).congr_of_eventuallyEq
        (hz.mono fun z' h' => h'.symm)⟩
  have hlow : ∀ z : EuclideanSpace ℝ (Fin 4), z.ofLp 0 ≤ 0 → z ≠ 0 →
      ∀ᶠ z' in 𝓝 z, F h z' = z' := fun z hz hz0 => by
    have hc0 : Continuous fun z : EuclideanSpace ℝ (Fin 4) => z.ofLp 0 := by fun_prop
    have hc : Continuous fun z : EuclideanSpace ℝ (Fin 4) => ‖(split.symm z).2‖ :=
      (continuous_snd.comp split.symm.continuous).norm
    have hmem : R * z.ofLp 0 < ‖(split.symm z).2‖ ∨ z.ofLp 0 < 0 := by
      rcases hz.lt_or_eq with h0 | h0
      · exact Or.inr h0
      · refine Or.inl ?_
        rw [h0, mul_zero, norm_pos_iff]
        intro h2
        exact hz0 (split.symm.injective (Prod.ext ((split_symm_fst z).trans
          (h0.trans (by simp))) (h2.trans (by simp))))
    refine Filter.mem_of_superset (((isOpen_lt (hc0.const_mul R |>.congr fun _ => rfl) hc).union
      (isOpen_lt hc0 continuous_const)).mem_nhds hmem) fun z' hz' => hfix z' ?_
    rintro p rfl
    rcases hz' with h' | h'
    · by_contra hp
      have := (norm_snd_split_symm_strip p).1.trans (mul_le_mul_of_nonneg_left (not_lt.1 hp)
        (by rw [strip_zero]; exact (mul_pos (Real.exp_pos _) (heightFactor_pos _ _)).le))
      exact absurd h' (not_lt.2 (this.trans_eq (mul_comm _ _)))
    · exact absurd (le_of_lt h') fun h'' => hnone _ h'' (mem_range_self p)
  have hloc : ∀ z ≠ 0, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (F h) z := fun z hz => by
    by_cases hzr : z ∈ range strip
    · obtain ⟨p, rfl⟩ := hzr
      exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (isLocalDiffeomorphAt_strip p)
        ((σ.isLocalDiffeomorph p).comp _ _ (isLocalDiffeomorphAt_strip _))
        (Filter.Eventually.of_forall fun q => hF _ q)
    · exact (hid (hlow z (le_of_not_gt fun hp => hzr (by rwa [range_strip])) hz)).1
  refine ⟨F h, ⟨fun a b hab => ?_, fun z => ⟨F h.symm z, hinv _ _ h.apply_symm_apply z⟩⟩,
    hF' _ _ (hnone 0 (by simp)), fun z hz => ⟨hloc z hz, ?_⟩, fun z hz => ?_, fun s hs w => ?_,
    fun T x hT => ?_⟩
  · rw [← hinv _ _ h.symm_apply_apply a, ← hinv _ _ h.symm_apply_apply b, hab]
  · -- orientation, by connectedness
    set o := Manifold.Orientation.euclidean 4
    let P := {z | o.PreservesAt o (F h) z}
    have hbij : ∀ z ≠ 0, Bijective (mfderiv (𝓡 4) (𝓡 4) (F h) z) := fun z hz =>
      ((hloc z hz).mfderivToContinuousLinearEquiv (by simp)).bijective
    have hP : IsOpen ({0}ᶜ ∩ P) := isOpen_iff_mem_nhds.2 fun z hz =>
      Filter.inter_mem (isOpen_compl_singleton.mem_nhds hz.1)
        (hz.2.eventually ((hloc z hz.1).contMDiffAt.of_le (by simp)))
    have hN : IsOpen ({0}ᶜ \ P) := isOpen_iff_mem_nhds.2 fun z hz => by
      refine Filter.inter_mem (isOpen_compl_singleton.mem_nhds hz.1) ?_
      have hn : o.PreservesAt (-o) (F h) z :=
        (o.preservesAt_or_neg o (hbij z hz.1)).resolve_left hz.2
      exact (hn.eventually ((hloc z hz.1).contMDiffAt.of_le (by simp))).mono
        fun z' h' h'' => h''.not_neg h'
    have hconn : IsPreconnected ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4))) :=
      (isConnected_compl_singleton_of_one_lt_rank (by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
        norm_num) 0).isPreconnected
    let z₁ : EuclideanSpace ℝ (Fin 4) := split (-1, 0)
    have hz₁ : z₁.ofLp 0 = -1 := split_apply_zero _
    have hz₁0 : z₁ ≠ 0 := fun h0 => by simp [h0] at hz₁
    exact (hconn.subset_left_of_subset_union hP hN
      (disjoint_left.2 fun x hx hx' => hx'.2 hx.2)
      (fun x hx => (Classical.em (x ∈ P)).imp (fun h' => ⟨hx, h'⟩) fun h' => ⟨hx, h'⟩)
      ⟨z₁, hz₁0, hz₁0, (hid (hlow z₁ (by linarith) hz₁0)).2⟩ hz).2
  · refine hfix z fun p hp => ?_
    subst hp
    rcases hz with h' | h'
    · exact absurd h' fun h'' => hnone _ h'' (mem_range_self p)
    · by_contra hp'
      have := (norm_snd_split_symm_strip p).2.trans (mul_le_mul_of_nonneg_left (not_lt.1 hp')
        (by positivity))
      linarith [this.trans_eq (mul_comm _ _)]
  · rw [← strip_of_nonpos hs, hF, strip_of_nonpos hs]
  · have hT0 : 0 < T := (Real.exp_pos 3).trans_le hT
    have hlog : 3 ≤ Real.log T := (Real.le_log_iff_exp_le hT0).2 hT
    rw [← Real.exp_log hT0, ← strip_of_ge hlog, hF, strip_of_ge hlog]

end BordismPresentation.Signature.Strip

end
