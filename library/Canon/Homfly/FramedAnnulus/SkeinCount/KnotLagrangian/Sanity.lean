/-
Tests for the Lagrangian of a framed knot.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.KnotLagrangian
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.Form
import Canon.Lemmas.FurtherProofs.SkeinCount.ChartTorus
import Canon.Lemmas.FurtherProofs.SkeinCount.ConifoldStructures
import Canon.Lemmas.FurtherProofs.SkeinCount.ConormalIsometry
import Canon.Lemmas.FurtherProofs.SkeinCount.ConormalMaslov
import Canon.Lemmas.FurtherProofs.SkeinCount.ConormalTransfer
import Canon.Lemmas.FurtherProofs.SkeinCount.KnotBrane
import Canon.Lemmas.FurtherProofs.SkeinCount.SlidConormal
import Canon.Lemmas.FurtherProofs.SkeinCount.SphereFraming
import Canon.Lemmas.FurtherProofs.SkeinCount.SpherePoint
import Canon.Geometry.SkeinCount.KnotLagrangian
import Canon.Homfly.FramedAnnulus.SkeinCount.Conifold.Sanity
import Canon.Lemmas.Supplements.KnotLagrangian.AdaptedForm
import Canon.Lemmas.Supplements.KnotLagrangian.DeformationSegment
import Canon.Lemmas.Geometry.Conifold.VariableShift

/-!
# Tests for the Lagrangian of a framed knot
-/

noncomputable section

namespace SkeinCount.KnotLagrangianSanity

open ConifoldTransition Filter Supplements Metric Real Set
open scoped ComplexConjugate ContDiff Manifold RealInnerProductSpace Topology

section Sphere

/-- The closed formula. -/
theorem spherePoint_apply (x : EuclideanSpace ℝ (Fin 3)) : spherePoint x =
    !₂[(‖x‖ ^ 2 - 1) / (1 + ‖x‖ ^ 2), 2 * x 0 / (1 + ‖x‖ ^ 2), 2 * x 1 / (1 + ‖x‖ ^ 2),
      2 * x 2 / (1 + ‖x‖ ^ 2)] :=
  SkeinCount.spherePoint_apply x

/-- The value is the second point of the sphere on the line from the pole through `(0, x)`. -/
theorem eq_spherePoint_iff {x : EuclideanSpace ℝ (Fin 3)} {y : EuclideanSpace ℝ (Fin 4)} :
    y = spherePoint x ↔ ‖y‖ = 1 ∧ y ≠ !₂[1, 0, 0, 0] ∧
      ∃ t : ℝ, y = (1 - t) • !₂[1, 0, 0, 0] + t • !₂[0, x 0, x 1, x 2] :=
  SkeinCount.eq_spherePoint_iff

/-- It is the inverse of the stereographic projection of Mathlib, which is twice as large. -/
theorem spherePoint_eq_stereographic_symm {v : EuclideanSpace ℝ (Fin 4)} (hv : v = !₂[1, 0, 0, 0])
    (h : ‖v‖ = 1) (x : EuclideanSpace ℝ (Fin 3)) (hx : (2 : ℝ) • !₂[0, x 0, x 1, x 2] ∈ (ℝ ∙ v)ᗮ) :
    spherePoint x = (stereographic h).symm ⟨_, hx⟩ := by
  subst hv
  have hp : 1 + ‖x‖ ^ 2 ≠ 0 := by positivity
  have hn : ‖(2 : ℝ) • (!₂[0, x 0, x 1, x 2] : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 4 * ‖x‖ ^ 2 := by
    rw [Knot.norm_sq_eq_sum_four, Knot.norm_sq_eq_sum_three]
    simp
    ring
  change _ = (stereoInvFun h _ : EuclideanSpace ℝ (Fin 4))
  rw [stereoInvFun_apply, spherePoint_apply]
  simp only [Submodule.coe_norm, hn]
  ext i
  fin_cases i <;> simp <;> field_simp <;> ring

/-- The stereographic projection `(x, v) ↦ v / (1 - x)` takes the value back. -/
theorem spherePoint_succ_div (x : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    spherePoint x k.succ / (1 - spherePoint x 0) = x k := by
  have h : 1 + ‖x‖ ^ 2 ≠ 0 := by positivity
  rw [spherePoint_apply]
  fin_cases k <;> simp <;> field_simp <;> ring

/-- The map is a smooth embedding. -/
theorem isEmbedding_spherePoint : ContDiff ℝ ∞ spherePoint ∧ Topology.IsEmbedding spherePoint := by
  have hc := SkeinCount.contDiff_spherePoint
  let g (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 fun k : Fin 3 => y k.succ / (1 - y 0)
  have hg (x) : g (spherePoint x) = x := PiLp.ext (spherePoint_succ_div x)
  refine ⟨hc, Topology.isInducing_iff_nhds.2 fun x =>
    hc.continuous.continuousAt.tendsto.le_comap.antisymm ?_, SkeinCount.injective_spherePoint⟩
  have h0 : 1 - spherePoint x 0 ≠ 0 := by
    have h : 1 + ‖x‖ ^ 2 ≠ 0 := by positivity
    simp [spherePoint_apply, sub_eq_zero, eq_div_iff h]
    linarith
  have h (k : Fin 4) : ContinuousAt (fun y : EuclideanSpace ℝ (Fin 4) => y k) (spherePoint x) := by
    fun_prop
  have h : ContinuousAt g (spherePoint x) := (PiLp.continuous_toLp 2 _).continuousAt.comp
    (continuousAt_pi.2 fun k => (h k.succ).div (continuousAt_const.sub (h 0)) h0)
  have h1 := comap_mono (m := spherePoint) h.tendsto.le_comap
  rwa [comap_comap, hg, show g ∘ spherePoint = id from funext hg, comap_id] at h1

/-- The centre of the unit ball goes to the point opposite to the pole, and the ball to the half of
the sphere about this point. -/
theorem spherePoint_zero : spherePoint 0 = !₂[-1, 0, 0, 0] ∧
    ∀ x, spherePoint x 0 ≤ 0 ↔ ‖x‖ ≤ 1 := by
  refine ⟨by simp [spherePoint_apply], fun x => ?_⟩
  have h : 0 < 1 + ‖x‖ ^ 2 := by positivity
  rw [spherePoint_apply]
  simp [div_le_iff₀ h]

/-- Different points of three-space go to different points of the sphere. -/
theorem injective_spherePoint : Function.Injective spherePoint :=
  SkeinCount.injective_spherePoint

/-- Only the pole is missed. -/
theorem range_spherePoint : range spherePoint = sphere 0 1 \ {!₂[1, 0, 0, 0]} :=
  SkeinCount.range_spherePoint

/-- The map is conformal. -/
theorem inner_fderiv_spherePoint (x u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪fderiv ℝ spherePoint x u, fderiv ℝ spherePoint x v⟫ = (2 / (1 + ‖x‖ ^ 2)) ^ 2 * ⟪u, v⟫ :=
  SkeinCount.inner_fderiv_spherePoint x u v

/-- The map takes a positive frame of three-space to one that is negative behind the outward
normal. -/
theorem det_fderiv_spherePoint (x u v w : EuclideanSpace ℝ (Fin 3)) :
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
      ![spherePoint x, fderiv ℝ spherePoint x u, fderiv ℝ spherePoint x v,
        fderiv ℝ spherePoint x w] =
      -(2 / (1 + ‖x‖ ^ 2)) ^ 3 * (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![u, v, w] :=
  SkeinCount.det_fderiv_spherePoint x u v w

end Sphere

section ShiftedConormal
variable {γ T N M : ℝ → EuclideanSpace ℝ (Fin 4)}
  {j j' : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}

/-- **Every knot of the three-sphere has a shifted conormal**, for each positive shift. -/
theorem exists_isShiftedConormal (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    {s : ℝ} (hs : 0 < s) :
    ∃ j, IsShiftedConormal (fun t => (K 0 t : EuclideanSpace ℝ (Fin 4))) j ∧
      ‖(j (0, 0)).2‖ = s := by
  obtain ⟨T, N, M, hF⟩ := exists_isKnotFrame K
  have h (t) :
      LinearIndependent ℝ ![deriv (fun t => (K 0 t : EuclideanSpace ℝ (Fin 4))) t, N t] := by
    have h : ![T t, N t] = ![(K 0 t : EuclideanSpace ℝ (Fin 4)), T t, N t, M t] ∘ ![1, 2] :=
      funext fun i => by fin_cases i <;> rfl
    have h := h ▸ (hF.orthonormal t).linearIndependent.comp ![1, 2] (by decide)
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    rw [hF.deriv_eq, smul_smul] at hab
    simpa [hF.deriv_ne_zero t] using LinearIndependent.pair_iff.1 h _ b hab
  obtain ⟨T, N, M, hF, hd, -⟩ := exists_isKnotFrame_of_framing hF.contDiff_curve
    hF.contDiff_normal₁ hF.periodic_curve hF.periodic_normal₁ (fun t => (hF.orthonormal t).1 0)
    (fun t => (hF.orthonormal t).2 (i := 0) (j := 2) (by decide)) h hF.injective
  exact ⟨_, isShiftedConormal_displacedTorus hF hd hs, by
    simp [displacedTorus, norm_smul, show ‖T 0‖ = 1 from (hF.orthonormal 0).1 1, abs_of_pos hs]⟩

/-- The curve of a shifted conormal is a knot of the three-sphere. -/
theorem exists_link_of_isShiftedConormal (h : IsShiftedConormal γ j) :
    ∃ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      ∀ t, (K 0 t : EuclideanSpace ℝ (Fin 4)) = γ t := by
  obtain ⟨T, N, M, s, -, hF, -⟩ := h.exists_isKnotFrame
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have hm (t : ℝ) : γ t ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    mem_sphere_zero_iff_norm.2 ((hF.orthonormal t).1 0)
  have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t =>
      (⟨γ t, hm t⟩ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    hF.contDiff_curve.contMDiff.codRestrict_sphere hm
  refine ⟨⟨fun _ t => ⟨γ t, hm t⟩, fun _ => hc, fun _ t => Subtype.ext (hF.periodic_curve t),
    fun _ t h0 => hF.deriv_ne_zero t ?_, fun i k t t' h => ⟨Subsingleton.elim _ _,
      hF.injective _ _ (congrArg Subtype.val h)⟩⟩, fun t => rfl⟩
  have h1 := mfderiv_comp t ((contMDiff_coe_sphere (n := 3) (E := EuclideanSpace ℝ (Fin 4))
    (m := ∞)).mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp) (x := t))
  rw [h0, ContinuousLinearMap.comp_zero] at h1
  rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv]
  exact DFunLike.congr_fun h1 (1 : ℝ)

/-- The first axis of the normal planes determines the second one and the shift. -/
theorem isShiftedConormal_unique (h : IsShiftedConormal γ j) (h' : IsShiftedConormal γ j')
    (h1 : ∀ t, j (t, 1) = j' (t, 1)) : j = j' := by
  obtain ⟨-, -, -, -, -, s, hs, h⟩ := h
  obtain ⟨-, -, -, -, -, s', hs', h'⟩ := h'
  funext ⟨t, v⟩
  obtain ⟨T, N, M, ho, hd, ⟨r, hr, hT⟩, hj⟩ := h t
  obtain ⟨T', N', M', ho', hd', ⟨r', hr', hT'⟩, hj'⟩ := h' t
  have hn := congrArg norm (hT.symm.trans hT')
  rw [norm_smul, norm_smul, show ‖T‖ = 1 from ho.1 1, show ‖T'‖ = 1 from ho'.1 1, mul_one, mul_one,
    norm_of_nonneg hr.le, norm_of_nonneg hr'.le] at hn
  obtain rfl : T = T' := smul_right_injective _ hr'.ne' ((hn ▸ hT).symm.trans hT')
  have h2 := congrArg Prod.snd (((hj 1).symm.trans (h1 t)).trans (hj' 1))
  have h3 := congrArg (fun x => ⟪T, x⟫) h2
  simp only [(inner_combination ho _ _ _).2, (inner_combination ho' _ _ _).2] at h3
  subst h3
  obtain rfl : N = N' := by simpa using h2
  rw [hj, hj', (existsUnique_frame (orthonormal_four_iff.1 ho).1).unique ⟨ho, hd⟩ ⟨ho', hd'⟩]

/-- A frame along the knot gives a shifted conormal for each positive shift. -/
theorem isShiftedConormal_displacedTorus_iff (hF : IsKnotFrame γ T N M)
    (hd : ∀ t, 0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det ![γ t, T t, N t, M t]) {s : ℝ} :
    IsShiftedConormal γ (displacedTorus γ T N M s) ↔ 0 < s := by
  refine ⟨fun ⟨_, _, _, _, _, c, hc, h⟩ => ?_, isShiftedConormal_displacedTorus hF hd⟩
  obtain ⟨T', N', M', ho, -, ⟨r, hr, hT⟩, hj⟩ := h 0
  have h1 := congrArg (fun x => ⟪x.2, deriv γ 0⟫) (hj 0)
  have h2 := norm_pos_iff.2 (hF.deriv_ne_zero 0)
  have h3 : ⟪T 0, deriv γ 0⟫ = ‖deriv γ 0‖ := by
    nth_rw 1 [hF.deriv_eq 0]
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq,
      show ‖T 0‖ = 1 from (hF.orthonormal 0).1 1, one_pow, mul_one]
  have h4 : ⟪T', deriv γ 0⟫ = r := by
    rw [hT, real_inner_smul_right, real_inner_self_eq_norm_sq, show ‖T'‖ = 1 from ho.1 1, one_pow,
      mul_one]
  simp only [displacedTorus, Complex.zero_re, Complex.zero_im, zero_smul, add_zero,
    real_inner_smul_left, h3, h4] at h1
  exact pos_of_mul_pos_left (h1 ▸ mul_pos hc hr) h2.le

/-- **The image** consists of the covectors over the knot that take a positive constant `s` on its
unit tangent vectors: it is the conormal, shifted by a multiple of the arc length of the knot. -/
theorem range_isShiftedConormal (h : IsShiftedConormal γ j) : ∃ s : ℝ, 0 < s ∧
    range j = displacedConormal γ (fun t => s * ‖deriv γ t‖) ∧ ∀ q p, (q, p) ∈ range j ↔
      (‖q‖ = 1 ∧ ⟪q, p⟫ = 0) ∧ ∃ t, q = γ t ∧ ⟪p, deriv γ t⟫ = s * ‖deriv γ t‖ := by
  obtain ⟨-, -, -, -, -, s, hs, h⟩ := h
  have hr : range j = displacedConormal γ (fun t => s * ‖deriv γ t‖) := ?_
  · exact ⟨s, hs, hr, fun q p => hr ▸ Iff.rfl⟩
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨t, v⟩, rfl⟩
    obtain ⟨T, N, M, ho, -, ⟨r, hr, hT⟩, hj⟩ := h t
    obtain ⟨h0, h1⟩ := inner_combination ho s v.re v.im
    rw [hj]
    refine ⟨⟨ho.1 0, h0⟩, t, rfl, ?_⟩
    show ⟪s • T + v.re • N + v.im • M, deriv γ t⟫ = s * ‖deriv γ t‖
    rw [hT, norm_smul, show ‖T‖ = 1 from ho.1 1, mul_one, norm_of_nonneg hr.le,
      real_inner_smul_right, real_inner_comm, h1, mul_comm]
  · rintro ⟨q, p⟩ ⟨⟨-, hp⟩, t, rfl, hv⟩
    obtain ⟨T, N, M, ho, -, ⟨r, hr, hT⟩, hj⟩ := h t
    refine ⟨(t, ⟨⟪N, p⟫, ⟪M, p⟫⟩), (hj _).trans (Prod.ext rfl ?_)⟩
    replace hv : ⟪p, deriv γ t⟫ = s * ‖deriv γ t‖ := hv
    rw [hT, norm_smul, show ‖T‖ = 1 from ho.1 1, mul_one, norm_of_nonneg hr.le,
      real_inner_smul_right, real_inner_comm, mul_comm] at hv
    have h1 := eq_combination ho p
    rw [show ⟪γ t, p⟫ = 0 from hp, zero_smul, zero_add, mul_right_cancel₀ hr.ne' hv] at h1
    exact h1.symm

/-- The central circle runs in the direction of the knot, and the torus avoids the zero section. -/
theorem snd_isShiftedConormal (h : IsShiftedConormal γ j) :
    (∃ s : ℝ, 0 < s ∧ ∀ t, (j (t, 0)).2 = (s / ‖deriv γ t‖) • deriv γ t) ∧ ∀ x, (j x).2 ≠ 0 := by
  obtain ⟨T, N, M, s, hs, hF, -, rfl⟩ := h.exists_isKnotFrame
  refine ⟨⟨s, hs, fun t => ?_⟩, fun x => ?_⟩
  · rw [hF.deriv_eq, norm_smul, norm_norm, show ‖T t‖ = 1 from (hF.orthonormal t).1 1, mul_one,
      smul_smul, div_mul_cancel₀ _ (norm_ne_zero_iff.2 (hF.deriv_ne_zero t))]
    simp [displacedTorus]
  · intro h0
    have h1 := hF.norm_sq_displacedTorus_snd s x
    rw [h0, norm_zero] at h1
    nlinarith [pow_pos hs 2, sq_nonneg ‖x.2‖]

/-- The map is a proper Lagrangian embedding for the form `ω₀`. -/
theorem isLagrangianImmersion_isShiftedConormal (h : IsShiftedConormal γ j) :
    IsProperSolidTorus j ∧ IsLagrangianImmersion cotangentSphereTangent canonicalForm j := by
  obtain ⟨T, N, M, s, -, hF, -, rfl⟩ := h.exists_isKnotFrame
  exact ⟨hF.displacedTorus_isProperSolidTorus s, hF.displacedTorus_isLagrangianImmersion s⟩

/-- The Liouville form has a positive period on it, so it is not exact. -/
theorem integral_liouvilleOneForm_pos (h : IsShiftedConormal γ j) (v : ℂ) :
    0 < ∫ t in (0)..2 * π, liouvilleOneForm (j (t, v)) ![deriv (fun t => j (t, v)) t] := by
  obtain ⟨T, N, M, s, hs, hF, -, rfl⟩ := h.exists_isKnotFrame
  have h1 : (fun t => liouvilleOneForm (displacedTorus γ T N M s (t, v))
      ![deriv (fun t => displacedTorus γ T N M s (t, v)) t]) = fun t => s * ‖deriv γ t‖ :=
    funext fun t => by
      have h2 : DifferentiableAt ℝ (fun t => displacedTorus γ T N M s (t, v)) t :=
        ((hF.contDiff_displacedTorus s).comp (contDiff_id.prodMk contDiff_const)).differentiable
          (by simp) t
      have h3 : (deriv (fun t => displacedTorus γ T N M s (t, v)) t).1 = deriv γ t :=
        ((ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.comp_hasDerivAt t h2.hasDerivAt).deriv.symm
      show ⟪s • T t + v.re • N t + v.im • M t,
        (deriv (fun t => displacedTorus γ T N M s (t, v)) t).1⟫ = _
      rw [h3, hF.deriv_eq, real_inner_smul_right, real_inner_comm,
        (inner_combination (hF.orthonormal t) _ _ _).2, norm_smul, norm_norm,
        show ‖T t‖ = 1 from (hF.orthonormal t).1 1, mul_one, mul_comm]
  rw [h1]
  refine intervalIntegral.intervalIntegral_pos_of_pos (Continuous.intervalIntegrable ?_ _ _)
    (fun t => mul_pos hs (norm_pos_iff.2 (hF.deriv_ne_zero t))) two_pi_pos
  exact continuous_const.mul (contDiff_infty_iff_deriv.1 hF.contDiff_curve).2.continuous.norm

/-- **An example**: the great circle in the first two coordinates.  The shift goes forwards along
the circle. -/
theorem isShiftedConormal_greatCircle_iff {s : ℝ} :
    IsShiftedConormal (fun t => !₂[cos t, sin t, 0, 0]) (fun x =>
      (!₂[cos x.1, sin x.1, 0, 0], !₂[-(s * sin x.1), s * cos x.1, x.2.re, x.2.im])) ↔ 0 < s := by
  change IsShiftedConormal greatCircle (fun x => (greatCircle x.1, _)) ↔ _
  refine ⟨fun ⟨_, _, _, _, _, c, hc, h⟩ => ?_, fun hs => ?_⟩
  · obtain ⟨T, N, M, -, -, ⟨r, hr, hT⟩, hj⟩ := h 0
    rw [(hasDerivAt_greatCircle 0).deriv] at hT
    have h1 := congrArg (fun x => x.2 1) (hj 0)
    have h2 := congrArg (fun x => x 1) hT
    simp at h1 h2
    exact h1 ▸ mul_pos hc (pos_of_mul_pos_right (h2 ▸ one_pos) hr.le)
  · convert isShiftedConormal_displacedTorus isKnotFrame_greatCircle (fun t => ?_) hs using 2
    · refine Prod.ext rfl (PiLp.ext fun i => ?_)
      fin_cases i <;> simp [displacedTorus]
    · rw [det_greatCircle]
      exact one_pos

/-- The normal planes are not reflected. -/
theorem not_isShiftedConormal_conj (h : IsShiftedConormal γ j) :
    ¬ IsShiftedConormal γ fun x => j (x.1, conj x.2) := fun h' => by
  have h1 := congrFun (isShiftedConormal_unique h h' fun t => by simp) (0, Complex.I)
  obtain ⟨-, -, -, -, -, s, hs, h⟩ := h
  obtain ⟨T, N, M, ho, -, -, hj⟩ := h 0
  have h2 := ho.ne_zero 3
  simp only [hj, Complex.conj_I, Complex.I_re, Complex.neg_re, neg_zero, zero_smul, add_zero,
    Complex.I_im, one_smul, Complex.neg_im, neg_smul, Prod.mk.injEq, true_and, add_right_inj] at h1
  have h3 : (2 : ℝ) • M = 0 := (two_smul ℝ M).trans (add_eq_zero_iff_eq_neg.2 h1)
  exact h2 ((smul_eq_zero.1 h3).resolve_left two_ne_zero)

/-- A curve that runs twice through its image has no shifted conormal. -/
theorem not_isShiftedConormal_double (hp : Function.Periodic γ (2 * π)) :
    ¬ IsShiftedConormal (fun t => γ (2 * t)) j := fun h => by
  obtain ⟨n, hn⟩ := h.injective_knot π 0 (by simpa using hp 0)
  have h1 : (1 : ℝ) = 2 * n := mul_right_cancel₀ pi_ne_zero (by linarith)
  have h2 : (1 : ℤ) = 2 * n := by exact_mod_cast h1
  omega

/-- An open curve has no shifted conormal. -/
theorem not_isShiftedConormal_of_injective (hi : Function.Injective γ) :
    ¬ IsShiftedConormal γ j := fun h =>
  two_pi_pos.ne' (by simpa using hi (h.periodic_knot 0))

end ShiftedConormal

section Deformation

variable {η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
    ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ}
  {γ T N M : ℝ → EuclideanSpace ℝ (Fin 4)} {δ : ℝ} {C : ℕ → ℝ}
  {F : ℝ → ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} {u : ℝ}

/-- A smooth curve in the unit circle has a smooth angle. -/
private theorem exists_angle {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c) (h1 : ∀ t, ‖c t‖ = 1) :
    ∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ (∀ t, deriv α t = (conj (c t) * deriv c t).im) ∧
      ∀ t, Complex.exp (α t * Complex.I) = c t := by
  have hd : ContDiff ℝ ∞ (deriv c) := (contDiff_infty_iff_deriv.1 hc).2
  have hc' (t) : HasDerivAt c (deriv c t) t := (hc.differentiable (by simp) t).hasDerivAt
  let β : ℝ → ℝ := fun t => (conj (c t) * deriv c t).im
  have hβ : ContDiff ℝ ∞ β :=
    Complex.imCLM.contDiff.comp ((Complex.conjCLE.contDiff.comp hc).mul hd)
  let α : ℝ → ℝ := fun t => Complex.arg (c 0) + ∫ x in (0)..t, β x
  have hα (t) : HasDerivAt α (β t) t :=
    ((hβ.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt).const_add _
  have hα' : deriv α = β := funext fun t => (hα t).deriv
  have hn (t) : conj (c t) * c t = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]; simp
  have hre (t) : (conj (c t) * deriv c t).re = 0 := by
    have h2 := ((hc' t).inner ℝ (hc' t)).unique ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
      (.of_forall fun y => by
        show ⟪c y, c y⟫ = 1
        rw [real_inner_self_eq_norm_sq, h1, one_pow]))
    rw [real_inner_comm (c t) (deriv c t)] at h2
    rw [Complex.inner, mul_comm] at h2
    linarith
  have hβ' (t) : conj (c t) * deriv c t = β t * Complex.I :=
    Complex.ext (by simp [hre t]) (by simp [β])
  refine ⟨α, contDiff_infty_iff_deriv.2 ⟨fun t => (hα t).differentiableAt, hα' ▸ hβ⟩,
    fun t => (hα t).deriv, fun t => ?_⟩
  have hf (t) : HasDerivAt (fun t => c t * Complex.exp (-(α t * Complex.I))) 0 t := by
    have h3 : deriv c t = β t * Complex.I * c t := by
      rw [← hβ', mul_right_comm, hn, one_mul]
    refine ((hc' t).mul (((hα t).ofReal_comp.mul_const Complex.I).neg.cexp)).congr_deriv ?_
    rw [h3]
    ring
  have h2 := is_const_of_deriv_eq_zero (fun t => (hf t).differentiableAt)
    (fun t => (hf t).deriv) t 0
  have h3 : α 0 = Complex.arg (c 0) := by simp [α]
  have h4 : c 0 = Complex.exp (α 0 * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I (c 0)
    rw [h1, Complex.ofReal_one, one_mul] at this
    rw [h3, this]
  rw [h4, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, Complex.exp_neg] at h2
  exact ((mul_inv_eq_one₀ (Complex.exp_ne_zero _)).1 h2).symm

/-- Turned normal vectors make a positive frame again. -/
private theorem turn_frame {g T N M : EuclideanSpace ℝ (Fin 4)} {c : ℂ} (hc : ‖c‖ = 1)
    (h : Orthonormal ℝ ![g, T, N, M])
    (hd : 0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det ![g, T, N, M]) :
    Orthonormal ℝ ![g, T, c.re • N + c.im • M, -c.im • N + c.re • M] ∧
      0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
        ![g, T, c.re • N + c.im • M, -c.im • N + c.re • M] := by
  have h1 : c.re * c.re + c.im * c.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hc, one_pow]
  constructor
  · have hgT : ⟪g, T⟫ = 0 := h.2 (i := 0) (j := 1) (by decide)
    have hgN : ⟪g, N⟫ = 0 := h.2 (i := 0) (j := 2) (by decide)
    have hgM : ⟪g, M⟫ = 0 := h.2 (i := 0) (j := 3) (by decide)
    have hTN : ⟪T, N⟫ = 0 := h.2 (i := 1) (j := 2) (by decide)
    have hTM : ⟪T, M⟫ = 0 := h.2 (i := 1) (j := 3) (by decide)
    have hNM : ⟪N, M⟫ = 0 := h.2 (i := 2) (j := 3) (by decide)
    have hN : ⟪N, N⟫ = 1 := by rw [real_inner_self_eq_norm_sq, show ‖N‖ = 1 from h.1 2, one_pow]
    have hM : ⟪M, M⟫ = 1 := by rw [real_inner_self_eq_norm_sq, show ‖M‖ = 1 from h.1 3, one_pow]
    have hn {x : EuclideanSpace ℝ (Fin 4)} (hx : ⟪x, x⟫ = 1) : ‖x‖ = 1 := by
      rw [real_inner_self_eq_norm_sq] at hx
      nlinarith [norm_nonneg x]
    simp only [orthonormal_vecCons_iff, Fin.forall_fin_succ, Matrix.cons_val_zero,
      Matrix.cons_val_succ, IsEmpty.forall_iff, and_true]
    refine ⟨h.1 0, ⟨hgT, ?_, ?_⟩, h.1 1, ⟨?_, ?_⟩, hn ?_, ?_, hn ?_, trivial,
      by simp [Orthonormal]⟩ <;>
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hgN,
        hgM, hTN, hTM, hNM, real_inner_comm N M, hN, hM] <;> linarith
  · refine hd.trans_eq ?_
    rw [← one_mul ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det ![g, T, N, M]), ← h1,
      Module.Basis.det_apply, Module.Basis.det_apply]
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Module.Basis.toMatrix_apply, Fin.succAbove]
    ring

/-- The forms between that of the cotangent bundle and that of the resolved conifold are symplectic:
they come from Kähler forms of the resolved conifold. -/
theorem exists_isKahlerForm_between (hη : IsKahlerForm η) (hu : u ∈ Ioc (0 : ℝ) 1) :
    ∃ κ, IsKahlerForm κ ∧ ∀ a ∈ cotangentSphere, a.2 ≠ 0 → ∀ v ∈ cotangentSphereTangent a,
      ∀ w ∈ cotangentSphereTangent a, (canonicalForm + u • conifoldDiscrepancy η) a ![v, w] =
        κ (conifoldMap a) ![fderiv ℝ conifoldMap a v, fderiv ℝ conifoldMap a w] := by
  refine ⟨_, isKahlerForm_coneForm_add hη (sub_nonneg.2 hu.2) hu.1, fun a ha h0 v hv w hw => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, conifoldDiscrepancy_tangent η ha h0 hv hw,
    ResolvedConifoldTest.coneForm_conifoldMap a v w ha h0 hv hw]
  ring

/-- **Every knot has a deformation**, for every Kähler form that is asymptotic to the form of the
cone.  It begins with the shifted conormal, in given coordinates up to the size of the shift. -/
theorem exists_isConormalDeformation (hη : IsKahlerForm η) (hinf : IsAsymptoticToConeForm η)
    {j : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} (hj : IsShiftedConormal γ j) :
    ∃ δ C F, IsConormalDeformation η γ δ C F ∧
      ∀ t v, (F 0 (t, v)).2 - (F 0 (t, 0)).2 = (j (t, v)).2 - (j (t, 0)).2 := by
  obtain ⟨T, N, M, s, -, hF, hd, rfl⟩ := hj.exists_isKnotFrame
  obtain ⟨δ, c, C, F, hδ, hc, h1, h2, h3⟩ := exists_lagrangianFamily hF hη hinf
  exact ⟨δ, C, F, ⟨hδ, h1, h2 ▸ isShiftedConormal_displacedTorus hF hd hc, fun u hu => (h3 u hu).1,
    fun u hu => (h3 u hu).2.1, fun u hu => (h3 u hu).2.2.1, fun k u hu => (h3 u hu).2.2.2 k⟩,
    fun t v => by simp [h2, displacedTorus, add_assoc]⟩

/-- **The coordinates do not matter**: when the normal planes are turned, the tori of a deformation
stay the same. -/
theorem exists_isConormalDeformation_turn (h : IsConormalDeformation η γ δ C F) {c : ℝ → ℂ}
    (hc : ContDiff ℝ ∞ c) (hp : Function.Periodic c (2 * π)) (h1 : ∀ t, ‖c t‖ = 1) :
    ∃ C', IsConormalDeformation η γ δ C' fun u x => F u (x.1, c x.1 * x.2) := by
  have hn (t) : c t * conj (c t) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]; simp
  let ρ : ℝ × ℂ → ℝ × ℂ := fun x => (x.1, c x.1 * x.2)
  let σ : ℝ × ℂ → ℝ × ℂ := fun x => (x.1, conj (c x.1) * x.2)
  have hρ : ContDiff ℝ ∞ ρ := contDiff_fst.prodMk ((hc.comp contDiff_fst).mul contDiff_snd)
  have hσ : ContDiff ℝ ∞ σ := contDiff_fst.prodMk
    ((Complex.conjCLE.contDiff.comp (hc.comp contDiff_fst)).mul contDiff_snd)
  have hρσ (x) : ρ (σ x) = x := Prod.ext rfl (by simp [ρ, σ, ← mul_assoc, hn])
  have hσρ (x) : σ (ρ x) = x := Prod.ext rfl (by
    simp only [ρ, σ]
    rw [← mul_assoc, mul_comm (conj _), hn, one_mul])
  have hb (x) : Function.Bijective (fderiv ℝ ρ x) := by
    have h2 : (fderiv ℝ σ (ρ x)).comp (fderiv ℝ ρ x) = .id ℝ _ := by
      rw [← fderiv_comp x (hσ.differentiable (by simp) _) (hρ.differentiable (by simp) _),
        show σ ∘ ρ = id from funext hσρ, fderiv_id]
    have h3 : (fderiv ℝ ρ x).comp (fderiv ℝ σ (ρ x)) = .id ℝ _ := by
      have h4 := fderiv_comp (ρ x) (hρ.differentiable (by simp) _) (hσ.differentiable (by simp) _)
      rwa [show ρ ∘ σ = id from funext hρσ, fderiv_id, hσρ, eq_comm] at h4
    exact ⟨Function.LeftInverse.injective fun v => DFunLike.congr_fun h2 v,
      Function.RightInverse.surjective fun v => DFunLike.congr_fun h3 v⟩
  have hd {u} (hu : u ∈ Icc (0 : ℝ) 1) (x) : fderiv ℝ (fun x => F u (ρ x)) x =
      (fderiv ℝ (F u) (ρ x)).comp (fderiv ℝ ρ x) :=
    fderiv_comp x ((h.isProperSolidTorus u hu).1.differentiable (by simp) _)
      (hρ.differentiable (by simp) _)
  obtain ⟨α, hα, hα', hαc⟩ := exists_angle hc h1
  have hαp : Function.Periodic (deriv α) (2 * π) := fun t => by
    have h2 : deriv c (t + 2 * π) = deriv c t := by
      rw [← deriv_comp_add_const, show (fun x => c (x + 2 * π)) = c from funext hp]
    rw [hα', hα', hp, h2]
  let ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x => (x.1, x.2.1 + α x.1, x.2.2)
  have hψ : ContDiff ℝ ∞ ψ :=
    contDiff_fst.prodMk ((contDiff_snd.fst.add (hα.comp contDiff_fst)).prodMk contDiff_snd.snd)
  have hψ' (k) : ∃ D, 0 ≤ D ∧ ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j (fderiv ℝ ψ) x‖ ≤ D := by
    have h2 (x : ℝ × ℝ × ℝ) : fderiv ℝ ψ x = ContinuousLinearMap.id ℝ _ +
        deriv α x.1 • (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight (0, 1, 0) := by
      have h3 := hasFDerivAt_snd (𝕜 := ℝ) (p := x)
      have h4 : HasFDerivAt ψ _ x := hasFDerivAt_fst.prodMk ((h3.fst.add
        ((hα.differentiable (by simp) x.1).hasDerivAt.comp_hasFDerivAt x hasFDerivAt_fst)).prodMk
          h3.snd)
      rw [h4.fderiv]
      ext <;> simp
    have h3 := derivBoundOn_of_periodic (f := fderiv ℝ ψ) (hψ.fderiv_right (by simp))
      (fun x => by simp [h2, hαp x.1]) (fun x => by simp [h2]) (fun t x => by simp [h2]) k
    obtain ⟨D, hD0, hD⟩ := h3.exists_le fun _ _ => zero_le_one
    exact ⟨D, hD0, fun j hj x => by simpa using hD j hj x (mem_univ x)⟩
  choose D hD0 hD using hψ'
  refine ⟨fun k => k.factorial * (∑ i ∈ Finset.range (k + 1), |C i|) * (D k + 1) ^ k, h.rate_pos,
    h.contDiff.comp (contDiff_fst.prodMk (hρ.comp contDiff_snd)), ?_, fun u hu => ?_,
    fun u hu x => h.mem_cotangentSphere u hu _, fun u hu => ?_, fun k u hu θ φ s hs => ?_⟩
  · obtain ⟨g1, g2, g3, g4, g5, s, hs, g6⟩ := h.isShiftedConormal
    refine ⟨g1, g2, g3, g4.comp hρ, fun t v => by rw [hp, g5], s, hs, fun t => ?_⟩
    obtain ⟨T, N, M, ho, hdet, hT, hj⟩ := g6 t
    obtain ⟨ho', hdet'⟩ := turn_frame (h1 t) ho hdet
    refine ⟨T, _, _, ho', hdet', hT, fun v => (hj _).trans (Prod.ext rfl ?_)⟩
    simp only [Complex.mul_re, Complex.mul_im]
    module
  · obtain ⟨g1, g2, g3, g4, g5⟩ := h.isProperSolidTorus u hu
    refine ⟨g1.comp hρ, fun t v => ?_, fun x => ?_, fun x y hxy => ?_, fun r => ?_⟩
    · beta_reduce
      rw [hp, g2]
    · rw [hd hu]
      exact (g3 _).comp (hb x).1
    · obtain ⟨h2, k, h3⟩ := g4 _ _ hxy
      have h4 : c x.1 = c y.1 := by
        rw [eq_add_of_sub_eq' h3]
        exact hp.int_mul k y.1
      refine ⟨mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (hn y.1)) (h4 ▸ h2), k, h3⟩
    · obtain ⟨R, hR⟩ := (g5 r).exists_norm_le
      refine isBounded_iff_forall_norm_le.2 ⟨R, fun x hx => ?_⟩
      simpa [ρ, Prod.norm_def, h1] using hR (ρ x) hx
  · obtain ⟨g1, g2⟩ := h.isLagrangianImmersion u hu
    refine ⟨g1.comp hρ, fun x => ?_⟩
    obtain ⟨g3, g4⟩ := g2 (ρ x)
    rw [hd hu]
    refine ⟨g3.comp (hb x).1, fun w => ?_⟩
    rw [ContinuousLinearMap.coe_comp, (hb x).2.range_comp, ← g4 w]
    refine and_congr_right fun _ => ⟨fun H v => ?_, fun H v => H _⟩
    obtain ⟨v, rfl⟩ := (hb x).2 v
    exact H v
  · have hu0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    let G : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) := fun x =>
      liouvilleFlow (-x.2.2) (F u (x.1, Complex.exp (x.2.2 + x.2.1 * Complex.I)) -
        F 0 (x.1, Complex.exp (x.2.2 + x.2.1 * Complex.I)))
    have hG : ContDiff ℝ ∞ G := by
      have h2 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => (x.1, Complex.exp (x.2.2 + x.2.1 * Complex.I)) :=
        contDiff_fst.prodMk ((Complex.ofRealCLM.contDiff.comp contDiff_snd.snd).add
          ((Complex.ofRealCLM.contDiff.comp contDiff_snd.fst).mul contDiff_const)).cexp
      have h3 := ((h.isProperSolidTorus u hu).1.comp h2).sub
        ((h.isProperSolidTorus 0 hu0).1.comp h2)
      exact h3.fst.prodMk (contDiff_snd.snd.neg.exp.smul h3.snd)
    have h2 (x : ℝ × ℝ × ℝ) : c x.1 * Complex.exp (x.2.2 + x.2.1 * Complex.I) =
        Complex.exp ((ψ x).2.2 + (ψ x).2.1 * Complex.I) := by
      rw [← hαc, ← Complex.exp_add]
      congr 1
      simp only [ψ]
      push_cast
      ring
    simp only [h2]
    refine (norm_iteratedFDeriv_comp_le hG hψ (mod_cast le_top) _
      (C := (∑ i ∈ Finset.range (k + 1), |C i|) * exp (-δ * s)) (D := D k + 1) (fun i hi => ?_)
      fun i hi hik => ?_).trans_eq (by ring)
    · exact (h.norm_le i u hu θ (φ + α θ) s hs).trans (mul_le_mul_of_nonneg_right
        ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |C i|)
          (fun i _ => abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_iff.2 hi)))) (exp_pos _).le)
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [← norm_iteratedFDeriv_fderiv]
      exact ((hD k j (by omega) _).trans (by linarith)).trans
        (le_self_pow₀ (by linarith [hD0 k]) (by omega))

/-- For the form of the cone the shift can be changed. -/
theorem isConormalDeformation_displacedTorus (hF : IsKnotFrame γ T N M)
    (hd : ∀ t, 0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det ![γ t, T t, N t, M t])
    {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (hc0 : ∀ u ∈ Icc (0 : ℝ) 1, 0 < c u) :
    ∃ C, IsConormalDeformation (ResolvedConifoldTest.standardForm 0) γ 1 C
      fun u => displacedTorus γ T N M (c u) := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (f := fun u => c u - c 0) (hc.continuous.sub continuous_const).continuousOn
  obtain ⟨D, hD⟩ := exists_norm_displacedTorus_sub_le hF
  have hf {f : ℝ → EuclideanSpace ℝ (Fin 4)} (hf : ContDiff ℝ ∞ f) :
      ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => f p.2.1 := hf.comp contDiff_snd.fst
  have h (u) (hu : u ∈ Icc (0 : ℝ) 1) :=
    covectorMap_displacedTorus_facts hF (hc0 u hu).ne' (.refl ℝ _) u
  refine ⟨fun k => B * |D k|, one_pos, ?_, isShiftedConormal_displacedTorus hF hd (hc0 0 (by simp)),
    fun u hu => (h u hu).1, fun u hu => (h u hu).2.1, fun u hu => (h u hu).2.2,
    fun k u hu θ φ s _ => ?_⟩
  · exact (hf hF.contDiff_curve).prodMk ((((hc.comp contDiff_fst).smul (hf hF.contDiff_tangent)).add
      ((Complex.reCLM.contDiff.comp contDiff_snd.snd).smul (hf hF.contDiff_normal₁))).add
      ((Complex.imCLM.contDiff.comp contDiff_snd.snd).smul (hf hF.contDiff_normal₂)))
  · refine (hD _ _ k θ φ s).trans ?_
    rw [neg_one_mul]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (le_abs_self _)
      (abs_nonneg _)).trans (mul_le_mul_of_nonneg_right (hB u hu) (abs_nonneg _))) (exp_pos _).le

/-- A conormal that turns with the sphere stays at a bounded distance from its first position.  This
is not enough. -/
theorem not_isConormalDeformation_rotate (c : ℝ) : ¬ IsConormalDeformation η greatCircle δ C
    fun u x => covectorMap (rotate u) (displacedTorus greatCircle (fun t => !₂[-sin t, cos t, 0, 0])
      (fun _ => EuclideanSpace.single 2 1) (fun _ => EuclideanSpace.single 3 1) c x) := fun h => by
  have h1 : rotate 1 (greatCircle 0) = greatCircle 0 :=
    tendsto_nhds_unique tendsto_const_nhds
      ((IsTorusDeformation.of_isConormalDeformation h).tendsto_fst (u := 1) (by simp) 0 0)
  have h2 : sin 1 = 0 := by simpa [rotate_apply, greatCircle] using congrArg (fun x => x 1) h1
  exact (sin_pos_of_pos_of_lt_pi one_pos (by linarith [two_le_pi])).ne' h2

/-- **The tori in between are Lagrangian too**: at the times between `0` and `1` the shift may not
depend on the point of the normal plane, even where it does so on a compact set only. -/
theorem not_isConormalDeformation_variableShift (hF : IsKnotFrame γ T N M) {f : ℂ → ℝ}
    (hf : ContDiff ℝ ∞ f) {v : ℂ} (hv : fderiv ℝ f v ≠ 0) :
    ¬ IsConormalDeformation (ResolvedConifoldTest.standardForm 0) γ δ C
      fun u x => displacedTorus γ T N M (1 + u * (1 - u) * f x.2) x := fun h => by
  obtain ⟨w, hw⟩ := DFunLike.ne_iff.1 hv
  have hu : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hm := h.mem_cotangentSphere _ hu (0, v)
  have h1 := (h.isLagrangianImmersion _ hu).isotropic (0, v) (1, 0) (0, w)
  have hc : ContDiff ℝ ∞ fun v => 1 + 1 / 2 * (1 - 1 / 2) * f v :=
    contDiff_const.add (contDiff_const.mul hf)
  rw [Pi.add_apply, Pi.smul_apply, ResolvedConifoldTest.conifoldDiscrepancy_coneForm _ hm.1 hm.2,
    smul_zero, add_zero, hF.canonicalForm_variableShift hc, neg_eq_zero, mul_eq_zero,
    or_iff_left (norm_ne_zero_iff.2 (hF.deriv_ne_zero _)), fderiv_const_add,
    fderiv_const_mul (hf.differentiable (by simp) v)] at h1
  exact hw ((mul_eq_zero.1 h1).resolve_left (by norm_num))

/-- **The derivatives come close too**: waves of a fixed height in the normal planes are small beside
the distance from the sphere, but their derivatives are not. -/
theorem not_isConormalDeformation_wave (hF : IsKnotFrame γ T N M) {c : ℝ} :
    ¬ IsConormalDeformation η γ δ C fun u x =>
      displacedTorus γ T N M c (x.1, x.2 + ((u * (sin x.2.re / 2) : ℝ) : ℂ)) := fun h =>
  not_norm_wave_le hF c h.rate_pos (C 1) fun s hs => by
    simpa using h.norm_le 1 1 (by simp) 0 0 s hs

/-- The base points of the end of each torus tend to the knot. -/
theorem tendsto_fst (h : IsConormalDeformation η γ δ C F) (hu : u ∈ Icc (0 : ℝ) 1) (θ φ : ℝ) :
    Tendsto (fun s : ℝ => (F u (θ, Complex.exp (s + φ * Complex.I))).1) atTop (𝓝 (γ θ)) :=
  (IsTorusDeformation.of_isConormalDeformation h).tendsto_fst hu θ φ

/-- Tori that slide along the knot on the way stay at a bounded distance from the first one.  This
is not enough. -/
theorem not_isConormalDeformation_slide (h : IsConormalDeformation η γ δ C F) {δ' : ℝ}
    {C' : ℕ → ℝ} : ¬ IsConormalDeformation η γ δ' C' fun u x => F u (x.1 + u, x.2) := fun h' => by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  obtain ⟨n, hn⟩ := h.isShiftedConormal.injective_knot _ _
    (tendsto_nhds_unique (tendsto_fst h h1 (0 + 1) 0) (tendsto_fst h' h1 0 0))
  rw [zero_add, sub_zero] at hn
  have h2 : (0 : ℝ) < n := pos_of_mul_pos_left (hn ▸ one_pos) two_pi_pos.le
  have h3 : (1 : ℝ) ≤ n := by exact_mod_cast Int.cast_pos.1 h2
  nlinarith [two_le_pi]

/-- Each torus is asymptotic to the cone over the unit conormal. -/
theorem isAsymptoticToCone (h : IsConormalDeformation η γ δ C F) (hu : u ∈ Icc (0 : ℝ) 1) :
    IsAsymptoticToCone (unitConormal γ) (F u) :=
  (IsTorusDeformation.of_isConormalDeformation h).isAsymptoticToCone hu

/-- The tori stay away from the sphere. -/
theorem exists_pos_le_norm (h : IsConormalDeformation η γ δ C F) :
    ∃ ε > 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, ε ≤ ‖(F u x).2‖ :=
  (IsTorusDeformation.of_isConormalDeformation h).exists_pos_le_norm

/-- **Each torus on the way is a Lagrangian of the same knot**, for a Kähler form for which the zero
section has less area. -/
theorem exists_isConormalDeformation_between (hη : IsKahlerForm η) (hinf : IsAsymptoticToConeForm η)
    (h : IsConormalDeformation η γ δ C F) (hu : u ∈ Ioc (0 : ℝ) 1) :
    ∃ κ, zeroSectionArea κ = u * zeroSectionArea η ∧ IsKahlerForm κ ∧ IsAsymptoticToConeForm κ ∧
      IsConormalDeformation κ γ δ C fun t => F (t * u) :=
  let ⟨κ, h1, h2, h3, h4⟩ := exists_isConormalDeformation_segment hη hinf h hu
  ⟨κ, h3, h1, h2, h4⟩

/-- **The area grows on the way**: for the form that belongs to the time `u`, the fibre sphere has
`u` times the area of the zero section. -/
theorem fibreSpherePeriod_between (hη : IsKahlerForm η) (ha : 0 < zeroSectionArea η) (u : ℝ) :
    fibreSpherePeriod (canonicalForm + u • conifoldDiscrepancy η) = u * zeroSectionArea η := by
  have h0 (f : ℝ → EuclideanSpace ℝ (Fin 4)) (c : EuclideanSpace ℝ (Fin 4)) (t : ℝ) :
      (deriv (fun t => (c, f t)) t).1 = 0 := by
    by_cases h : DifferentiableAt ℝ (fun t => (c, f t)) t
    · simpa using h.hasDerivAt.hasFDerivAt.fst.hasDerivAt.unique (hasDerivAt_const t c)
    · simp [deriv_zero_of_not_differentiableAt h]
  rw [← (transition_properties _ ha η hη rfl).2.2.2.2.2.2.1]
  simp only [fibreSpherePeriod, sphereIntegral, Pi.add_apply, Pi.smul_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, canonicalForm_apply,
    h0, inner_zero_right, sub_self, zero_add, smul_eq_mul, intervalIntegral.integral_const_mul]

/-- The conifold transition takes the last torus to one on which the form vanishes. -/
theorem isotropic_conifoldMap (h : IsConormalDeformation η γ δ C F) (x a b : ℝ × ℂ) :
    η (conifoldMap (F 1 x)) ![fderiv ℝ (fun x => conifoldMap (F 1 x)) x a,
      fderiv ℝ (fun x => conifoldMap (F 1 x)) x b] = 0 := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hm := h.mem_cotangentSphere 1 h1
  have hi := h.isLagrangianImmersion 1 h1
  have h2 := hi.isotropic x a b
  rw [one_smul, Pi.add_apply, ContinuousAlternatingMap.add_apply, conifoldDiscrepancy_tangent η
    (hm x).1 (hm x).2 (fderiv_mem_tangent hi.1 hm x a) (fderiv_mem_tangent hi.1 hm x b),
    add_sub_cancel] at h2
  rw [fderiv_conifoldMap_comp hi.1 hm]
  exact h2

end Deformation

section Lagrangian

variable {η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
    ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ}
  {γ w T N M : ℝ → EuclideanSpace ℝ (Fin 4)}
  {i : thickening Homfly.Annulus.region → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)}

/-- Each point of the thickened annulus has coordinates, which are unique up to the period of the
angle. -/
theorem surjective_torusPoint : Function.Surjective torusPoint ∧
    ∀ x x', torusPoint x = torusPoint x' ↔ ∃ k : ℤ, x' = x + (k * (2 * π), 0) :=
  ⟨torusPoint_surjective, fun _ _ => torusPoint_eq_iff⟩

/-- The coordinates of the thickened annulus are positive. -/
theorem det_fderiv_torusPoint (x : ℝ × ℂ) : 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
    ![fderiv ℝ (fun x => (torusPoint x : EuclideanSpace ℝ (Fin 3))) x (1, 0),
      fderiv ℝ (fun x => (torusPoint x : EuclideanSpace ℝ (Fin 3))) x (0, 1),
      fderiv ℝ (fun x => (torusPoint x : EuclideanSpace ℝ (Fin 3))) x (0, Complex.I)] := by
  have hσ := sigmoid_pos x.2.im
  have hσ1 := sigmoid_lt_one x.2.im
  have hr : HasFDerivAt (fun x : ℝ × ℂ => 1 + sigmoid x.2.im)
      ((sigmoid x.2.im * (1 - sigmoid x.2.im)) •
        Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) x :=
    (HasDerivAt.comp_hasFDerivAt (h₂ := sigmoid) (f := fun x : ℝ × ℂ => x.2.im) x
      (hasDerivAt_sigmoid x.2.im)
      (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt).const_add 1
  have hc := (hasDerivAt_cos x.1).comp_hasFDerivAt x (hasFDerivAt_fst (𝕜 := ℝ) (p := x))
  have hs := (hasDerivAt_sin x.1).comp_hasFDerivAt x (hasFDerivAt_fst (𝕜 := ℝ) (p := x))
  have hd := (contDiff_coe_torusPoint.differentiable (by simp) x).hasFDerivAt
  have h0 (u) : fderiv ℝ (fun x => (torusPoint x : EuclideanSpace ℝ (Fin 3))) x u 0 = _ :=
    DFunLike.congr_fun (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp x hd).unique
      (hr.mul hc)) u
  have h1 (u) : fderiv ℝ (fun x => (torusPoint x : EuclideanSpace ℝ (Fin 3))) x u 1 = _ :=
    DFunLike.congr_fun (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp x hd).unique
      (hr.mul hs)) u
  have h2 (u) : fderiv ℝ (fun x => (torusPoint x : EuclideanSpace ℝ (Fin 3))) x u 2 = _ :=
    DFunLike.congr_fun (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp x hd).unique
      (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt) u
  rw [Module.Basis.det_apply]
  simp [Matrix.det_fin_three, Module.Basis.toMatrix_apply, h0, h1, h2]
  have h3 : 0 < (1 + sigmoid x.2.im) * (sigmoid x.2.im * (1 - sigmoid x.2.im)) := by
    have := sub_pos.2 hσ1
    positivity
  refine h3.trans_eq ?_
  linear_combination -((1 + sigmoid x.2.im) * (sigmoid x.2.im * (1 - sigmoid x.2.im))) *
    sin_sq_add_cos_sq x.1

/-- The second coordinate is the height. -/
theorem coe_torusPoint_add_height (x : ℝ × ℂ) (s : ℝ) :
    (torusPoint (x + s • (0, 1)) : EuclideanSpace ℝ (Fin 3)) =
      (torusPoint x : EuclideanSpace ℝ (Fin 3)) + s • EuclideanSpace.single 2 (1 : ℝ) :=
  coe_torusPoint_add x s

/-- **Every framed knot of the sphere has a Lagrangian**, for every Kähler form that is asymptotic
to the form of the cone. -/
theorem exists_isKnotLagrangian (hη : IsKahlerForm η) (hinf : IsAsymptoticToConeForm η)
    (hγ : ContDiff ℝ ∞ γ) (hγp : Function.Periodic γ (2 * π)) (h1 : ∀ t, ‖γ t‖ = 1)
    (hi : ∀ t t', γ t = γ t' → ∃ n : ℤ, t - t' = n * (2 * π)) (hw : ContDiff ℝ ∞ w)
    (hwp : Function.Periodic w (2 * π)) (hγw : ∀ t, ⟪γ t, w t⟫ = 0)
    (h0 : ∀ t, LinearIndependent ℝ ![deriv γ t, w t]) : ∃ i, IsKnotLagrangian η γ w i := by
  obtain ⟨T, N, M, hF, hd, hN⟩ := exists_isKnotFrame_of_framing hγ hw hγp hwp h1 hγw h0 hi
  obtain ⟨δ, C, F, h, hs⟩ := exists_isConormalDeformation hη hinf
    (isShiftedConormal_displacedTorus hF hd one_pos)
  refine h.exists_isKnotLagrangian hη hinf fun t => ?_
  rw [hs]
  exact (exists_displacedTorus_framing_iff hF 1 t).2 (hN t)

/-- **The shifted conormal itself**: when the conifold transition takes it to a Lagrangian, this is
a Lagrangian of the knot, and no deformation is needed. -/
theorem isKnotLagrangian_of_isShiftedConormal (hη : IsKahlerForm η)
    (hinf : IsAsymptoticToConeForm η)
    {j : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} (hj : IsShiftedConormal γ j)
    (h : IsLagrangianImmersion resolvedConifoldTangent η fun x => conifoldMap (j x))
    (hi : ∀ x, conifoldMap (j x) = i (torusPoint x)) :
    IsKnotLagrangian η γ (fun t => (j (t, 1)).2 - (j (t, 0)).2) i :=
  ⟨hη, hinf, 1, fun _ => 0, fun _ => j, (isConormalDeformation_const_iff hη hj).2 h,
    fun _ => ⟨1, 0, one_pos, by simp⟩, hi⟩

/-- **For every knot there are such Kähler forms**, with a zero section of any small area. -/
theorem exists_isLagrangianImmersion_conormal
    {j : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hj : IsShiftedConormal γ j) :
    ∃ ε > 0, ∀ c ∈ Ioo 0 ε, ∃ η, IsKahlerForm η ∧ IsAsymptoticToConeForm η ∧
      zeroSectionArea η = zeroSectionArea (ResolvedConifoldTest.standardForm c) ∧
      IsLagrangianImmersion resolvedConifoldTangent η fun x => conifoldMap (j x) := by
  obtain ⟨ε, hε, h⟩ := exists_isConormalDeformation_const hj
  refine ⟨ε, hε, fun c hc => ?_⟩
  obtain ⟨η, h1, h2, h3, h⟩ := h c hc
  exact ⟨η, h1, h2, h3, (isConormalDeformation_const_iff h1 hj).1 h⟩

/-- For the plane circle and some Kähler forms the image of the shifted conormal is a Lagrangian. -/
theorem exists_isKnotLagrangian_unknot : ∃ κ, IsKnotLagrangian κ
    (fun t => spherePoint (Diagram.outwardUnknot.toFun 0 t))
    (fun t => fderiv ℝ spherePoint (Diagram.outwardUnknot.toFun 0 t)
      (Diagram.outwardUnknot.framing 0 t)) FurtherProofs.OoguriVafa.circleLagrangian := by
  obtain ⟨c, hc, h⟩ := FurtherProofs.OoguriVafa.exists_isKahlerForm_circleForm
  exact ⟨_, FurtherProofs.OoguriVafa.isKnotLagrangian_circleLagrangian (h c ⟨hc, le_rfl⟩)⟩

/-- For the standard form of the resolved conifold the shifted conormal of a great circle has to be
deformed: its image is not Lagrangian. -/
theorem not_isKnotLagrangian_circleConormal {c : ℝ} (hc : 0 < c)
    (hi : ∀ x, conifoldMap (circleConormal c x) = i (torusPoint x)) :
    ¬ IsKnotLagrangian (ResolvedConifoldTest.standardForm 1) γ w i := fun h => by
  have h1 := h.isLagrangianImmersion.isotropic (0, 0) (0, 1) (0, Complex.I)
  simp only [← hi] at h1
  rw [standardForm_circleConormal hc, neg_eq_zero, mul_self_eq_zero] at h1
  exact inv_ne_zero hc.ne' h1

/-- **The zero section has positive area**: for the form of the cone, which vanishes on it, a knot
has no Lagrangian. -/
theorem not_isKnotLagrangian_coneForm :
    ¬ IsKnotLagrangian (ResolvedConifoldTest.standardForm 0) γ w i := fun h => by
  have h1 := (h.1.2 (![0, 0, 1], 0) ⟨by simp [dotProduct, Fin.sum_univ_three], by
    ext i j; simp⟩).2.2 (![1, 0, 0], 0) ⟨⟨by simp [dotProduct, Fin.sum_univ_three], by
      ext i j; simp⟩, by simp [dotProduct, Fin.sum_univ_three], by ext i j; simp⟩ fun h => by
        simpa using congrFun (congrArg Prod.fst h) 0
  simp [ResolvedConifoldTest.standardForm, ResolvedConifoldTest.coneForm_apply, complexStructure]
    at h1

/-- The angle of the annulus runs along the knot.  The height and the distance from the axis run
along the positive normal frame that begins with the framing. -/
theorem exists_tendsto_torusPoint (h : IsKnotLagrangian η γ w i) {θ : ℝ}
    {T N M : EuclideanSpace ℝ (Fin 4)} (ho : Orthonormal ℝ ![γ θ, T, N, M])
    (hd : 0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det ![γ θ, T, N, M])
    (hT : ∃ r : ℝ, 0 < r ∧ deriv γ θ = r • T) (hN : ∃ r b : ℝ, 0 < r ∧ w θ = r • N + b • T)
    (φ : ℝ) : ∃ a : ℝ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4),
      (∀ s, a s ∈ cotangentSphere ∧ (a s).2 ≠ 0 ∧
        conifoldMap (a s) = i (torusPoint (θ, Complex.exp (s + φ * Complex.I)))) ∧
      Tendsto (fun s => liouvilleFlow (-s) (a s)) atTop
        (𝓝 (γ θ, cos φ • N + sin φ • M)) := by
  obtain ⟨-, -, δ, C, F, h, hw, hi⟩ := h
  obtain ⟨T', N', M', s, -, hF', hd', hs⟩ := h.isShiftedConormal.exists_isKnotFrame
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hw := hw θ
  rw [hs, exists_displacedTorus_framing_iff hF'] at hw
  obtain ⟨-, hN, hM⟩ := frame_unique ho hd hT hN (hF'.orthonormal θ) (hd' θ)
    ⟨_, norm_pos_iff.2 (hF'.deriv_ne_zero θ), hF'.deriv_eq θ⟩ hw
  refine ⟨fun s => F 1 (θ, Complex.exp (s + φ * Complex.I)), fun s =>
    ⟨(h.mem_cotangentSphere 1 h1 _).1, (h.mem_cotangentSphere 1 h1 _).2, hi _⟩, ?_⟩
  rw [hN, hM]
  exact (IsTorusDeformation.of_isConormalDeformation h).tendsto_liouvilleFlow h1 hs θ φ

/-- The knot and the direction of its framing are determined by the Lagrangian. -/
theorem eq_of_isKnotLagrangian {γ' w' : ℝ → EuclideanSpace ℝ (Fin 4)} (h : IsKnotLagrangian η γ w i)
    (h' : IsKnotLagrangian η γ' w' i) :
    γ = γ' ∧ ∀ t, ∃ r b : ℝ, 0 < r ∧ w t = r • w' t + b • deriv γ t :=
  h.eq_curve h'

/-- Only the direction of the normal part of the framing counts. -/
theorem isKnotLagrangian_framing_iff {a b : ℝ → ℝ} (ha : ∀ t, 0 < a t) :
    IsKnotLagrangian η γ (fun t => a t • w t + b t • deriv γ t) i ↔ IsKnotLagrangian η γ w i := by
  constructor
  · rintro ⟨hη, hinf, δ, C, F, h, hw, hi⟩
    refine ⟨hη, hinf, δ, C, F, h, fun t => ?_, hi⟩
    obtain ⟨r, q, hr, h1⟩ := hw t
    have ha' := ha t
    refine ⟨(a t)⁻¹ * r, (a t)⁻¹ * (q - b t), by positivity, ?_⟩
    rw [← inv_smul_smul₀ ha'.ne' (w t), eq_sub_of_add_eq h1]
    module
  · rintro ⟨hη, hinf, δ, C, F, h, hw, hi⟩
    refine ⟨hη, hinf, δ, C, F, h, fun t => ?_, hi⟩
    obtain ⟨r, q, hr, h1⟩ := hw t
    have ha' := ha t
    refine ⟨a t * r, a t * q + b t, by positivity, ?_⟩
    beta_reduce
    rw [h1]
    module

/-- **The framing only chooses the coordinates**: each `L_K` is also, as a subset of the resolved
conifold, a Lagrangian of the knot with any other framing. -/
theorem exists_isKnotLagrangian_range_eq (h : IsKnotLagrangian η γ w i)
    {w' : ℝ → EuclideanSpace ℝ (Fin 4)} (hw : ContDiff ℝ ∞ w')
    (hwp : Function.Periodic w' (2 * π)) (hγw : ∀ t, ⟪γ t, w' t⟫ = 0)
    (h0 : ∀ t, LinearIndependent ℝ ![deriv γ t, w' t]) :
    ∃ i', IsKnotLagrangian η γ w' i' ∧ range i' = range i := by
  obtain ⟨hη, hinf, δ, C, F, h, -, hi⟩ := h
  obtain ⟨T, N, M, s, -, hF, -, hs⟩ := h.isShiftedConormal.exists_isKnotFrame
  obtain ⟨T', N', M', hF', -, hN'⟩ := exists_isKnotFrame_of_framing hF.contDiff_curve hw
    hF.periodic_curve hwp (fun t => (hF.orthonormal t).1 0) hγw h0 hF.injective
  have hT (t) : T t = T' t := smul_right_injective _ (norm_ne_zero_iff.2 (hF.deriv_ne_zero t))
    ((hF.deriv_eq t).symm.trans (hF'.deriv_eq t))
  let c : ℝ → ℂ := fun t => ⟪N t, N' t⟫ + ⟪M t, N' t⟫ * Complex.I
  have hc (t) : N' t = (c t).re • N t + (c t).im • M t := by
    have h1 := eq_combination (hF.orthonormal t) (N' t)
    rw [show ⟪γ t, N' t⟫ = 0 from (hF'.orthonormal t).2 (i := 0) (j := 2) (by decide), hT,
      show ⟪T' t, N' t⟫ = 0 from (hF'.orthonormal t).2 (i := 1) (j := 2) (by decide), zero_smul,
      zero_smul, zero_add, zero_add] at h1
    simpa [c] using h1
  have hc1 (t) : ‖c t‖ = 1 := by
    have h1 : ⟪N' t, N' t⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, show ‖N' t‖ = 1 from (hF'.orthonormal t).1 2, one_pow]
    nth_rw 1 [hc t] at h1
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left] at h1
    rw [Complex.norm_eq_sqrt_sq_add_sq, sqrt_eq_one, ← h1]
    simp [c, sq]
  have hcd : ContDiff ℝ ∞ c := (Complex.ofRealCLM.contDiff.comp
    (hF.contDiff_normal₁.inner ℝ hF'.contDiff_normal₁)).add ((Complex.ofRealCLM.contDiff.comp
      (hF.contDiff_normal₂.inner ℝ hF'.contDiff_normal₁)).mul contDiff_const)
  have hcp : Function.Periodic c (2 * π) := fun t => by
    simp only [c, hF.periodic_normal₁ t, hF.periodic_normal₂ t, hF'.periodic_normal₁ t]
  obtain ⟨C', h'⟩ := exists_isConormalDeformation_turn h hcd hcp hc1
  let ρ : ℝ × ℂ → ℝ × ℂ := fun x => (x.1, c x.1 * x.2)
  have hρ (x) : torusPoint (ρ (torusCoord 0 (torusPoint x))) = torusPoint (ρ x) := by
    obtain ⟨k, hk⟩ := torusPoint_eq_iff.1 (torusPoint_torusCoord 0 (torusPoint x)).symm
    refine (torusPoint_eq_iff.2 ⟨k, ?_⟩).symm
    have h1 := hcp.int_mul k x.1
    simp [ρ, hk, h1]
  refine ⟨fun m => i (torusPoint (ρ (torusCoord 0 m))), ⟨hη, hinf, δ, C', _, h', fun t => ?_,
    fun x => (hi _).trans (congrArg i (hρ x).symm)⟩,
    Subset.antisymm (range_comp_subset_range _ i) ?_⟩
  · obtain ⟨r, b, hr, h1⟩ := hN' t
    have h2 : (F 0 (t, c t * 1)).2 - (F 0 (t, c t * 0)).2 = N' t := by
      rw [hs, hc t]
      simp [displacedTorus, add_assoc]
    refine ⟨r, b * ‖deriv γ t‖⁻¹, hr, ?_⟩
    beta_reduce
    rw [h2, mul_smul, (inv_smul_eq_iff₀ (norm_ne_zero_iff.2 (hF.deriv_ne_zero t))).2
      (hF'.deriv_eq t), h1]
  · rintro _ ⟨m, rfl⟩
    obtain ⟨y, rfl⟩ := torusPoint_surjective m
    refine ⟨torusPoint (y.1, conj (c y.1) * y.2), (congrArg i (hρ _)).trans
      (congrArg (fun x => i (torusPoint x)) (Prod.ext rfl ?_))⟩
    simp only [ρ]
    rw [← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc1]
    simp

/-- The framing is not tangent to the knot. -/
theorem linearIndependent_of_isKnotLagrangian (h : IsKnotLagrangian η γ w i) (t : ℝ) :
    LinearIndependent ℝ ![deriv γ t, w t] := by
  obtain ⟨-, -, δ, C, F, h, hw, -⟩ := h
  obtain ⟨T, N, M, s, -, hF, -, hs⟩ := h.isShiftedConormal.exists_isKnotFrame
  have hw := hw t
  rw [hs, exists_displacedTorus_framing_iff hF] at hw
  obtain ⟨r, b, hr, hw⟩ := hw
  have h1 : ![T t, N t] = ![γ t, T t, N t, M t] ∘ ![1, 2] := funext fun i => by fin_cases i <;> rfl
  have h1 := h1 ▸ (hF.orthonormal t).linearIndependent.comp ![1, 2] (by decide)
  refine LinearIndependent.pair_iff.2 fun p q hpq => ?_
  rw [hF.deriv_eq, hw] at hpq
  obtain ⟨h2, h3⟩ := LinearIndependent.pair_iff.1 h1 (p * ‖deriv γ t‖ + q * b) (q * r)
    (Eq.trans (by module) hpq)
  obtain rfl := (mul_eq_zero.1 h3).resolve_right hr.ne'
  exact ⟨by simpa [hF.deriv_ne_zero t] using h2, rfl⟩

/-- The opposite framing belongs to other coordinates. -/
theorem not_isKnotLagrangian_neg (h : IsKnotLagrangian η γ w i) :
    ¬ IsKnotLagrangian η γ (fun t => -w t) i := fun h' => by
  obtain ⟨r, b, hr, h1⟩ := (h.eq_curve h').2 0
  have h2 := LinearIndependent.pair_iff.1 (linearIndependent_of_isKnotLagrangian h 0) (-b) (1 + r)
    (by rw [add_smul, one_smul]; nth_rw 1 [h1]; module)
  linarith [h2.2]

/-- A framing that jumps has no Lagrangian. -/
theorem not_isKnotLagrangian_jump : ¬ IsKnotLagrangian η (fun t => !₂[cos t, sin t, 0, 0])
    (fun t => if cos t = 1 then !₂[0, 0, -1, 0] else !₂[0, 0, 1, 0]) i := by
  change ¬ IsKnotLagrangian η greatCircle _ i
  rintro ⟨-, -, δ, C, F, h, hw, -⟩
  obtain ⟨T, N, M, s, -, hF, -, hs⟩ := h.isShiftedConormal.exists_isKnotFrame
  have hT (t : ℝ) : T t 2 = 0 := by
    have h1 := congrArg (fun x => x 2) (hF.deriv_eq t)
    have h2 := norm_ne_zero_iff.2 (hF.deriv_ne_zero t)
    rw [(hasDerivAt_greatCircle t).deriv] at h1 h2
    simpa [h2] using h1
  have hN (t : ℝ) : N t 2 < 0 ↔ cos t = 1 := by
    have hw := hw t
    rw [hs, exists_displacedTorus_framing_iff hF] at hw
    obtain ⟨r, b, hr, h1⟩ := hw
    have h2 := congrArg (fun x => x 2) h1
    beta_reduce at h2
    split_ifs at h2 with ht
    · simp only [PiLp.add_apply, PiLp.smul_apply, hT, smul_zero, add_zero] at h2
      simp at h2
      exact ⟨fun _ => ht, fun _ => by nlinarith⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, hT, smul_zero, add_zero] at h2
      simp at h2
      exact ⟨fun h3 => by nlinarith, fun h3 => absurd h3 ht⟩
  have hc : Continuous fun t => N t 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp hF.contDiff_normal₁.continuous
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff.1
    (hc.continuousAt.eventually_lt_const ((hN 0).2 cos_zero))
  have h2 : 0 < min (ε / 2) 1 := lt_min (half_pos hε) one_pos
  have h3 := (hN _).1 (h1 (y := min (ε / 2) 1) (by
    rw [Real.dist_0_eq_abs, abs_of_pos h2]
    linarith [min_le_left (ε / 2) 1]))
  have h4 := cos_lt_cos_of_nonneg_of_le_pi le_rfl
    ((min_le_right _ (1 : ℝ)).trans (by linarith [two_le_pi])) h2
  rw [h3, cos_zero] at h4
  exact h4.false

/-- Rotations of the sphere take Lagrangians of a knot to those of the turned knot. -/
theorem isKnotLagrangian_rotate {k : ℝ}
    (h : IsKnotLagrangian (ResolvedConifoldTest.standardForm k) γ w i) (s : ℝ) :
    IsKnotLagrangian (ResolvedConifoldTest.standardForm k) (fun t => rotate s (γ t))
      (fun t => rotate s (w t)) fun m => phase ![Circle.exp s, Circle.exp (-s)] (i m) := by
  obtain ⟨hη, hinf, δ, C, F, h, hw, hi⟩ := h
  refine ⟨hη, hinf, δ, C, _, h.isometry (det_rotate_pos s) (conifoldDiscrepancy_covectorMap _
    (conifoldMap_rotate s) (standardForm_phase _ k)), fun t => ?_, fun x => by
      rw [conifoldMap_rotate, hi]⟩
  obtain ⟨r, b, hr, h1⟩ := hw t
  have h2 : deriv (fun t => rotate s (γ t)) t = rotate s (deriv γ t) := by
    simp only [← fderiv_apply_one_eq_deriv]
    exact congrArg (· (1 : ℝ)) ((rotate s).toContinuousLinearEquiv.comp_fderiv (f := γ) (x := t))
  exact ⟨r, b, hr, by simp [h1, h2, covectorMap_apply]⟩

/-- **It is a Lagrangian of the resolved conifold**, a proper solid torus that avoids the zero
section. -/
theorem isLagrangianImmersion_torusPoint (h : IsKnotLagrangian η γ w i) :
    IsProperSolidTorus (fun x => i (torusPoint x)) ∧
      IsLagrangianImmersion resolvedConifoldTangent η (fun x => i (torusPoint x)) ∧
        ∀ m, i m ∈ resolvedConifold \ zeroSection :=
  ⟨h.isProperSolidTorus, h.isLagrangianImmersion, h.mem⟩

/-- **It is embedded**: different points have different images, and the image is closed. -/
theorem injective_and_isClosed_range (h : IsKnotLagrangian η γ w i) :
    Function.Injective i ∧ IsClosed (range i) := by
  have hg := h.isProperSolidTorus
  constructor
  · intro m m' e
    obtain ⟨x, rfl⟩ := torusPoint_surjective m
    obtain ⟨y, rfl⟩ := torusPoint_surjective m'
    obtain ⟨h2, k, hk⟩ := hg.2.2.2.1 x y e
    exact torusPoint_eq_iff.2 ⟨-k, Prod.ext (by simp; linarith) (by simp [h2])⟩
  · rw [← torusPoint_surjective.range_comp i]
    refine isClosed_of_closure_subset fun z hz => ?_
    set K : Set (ℝ × ℂ) := {x | x.1 ∈ Icc 0 (2 * π) ∧ ‖i (torusPoint x)‖ ≤ ‖z‖ + 1}
    have hc : Continuous fun x => i (torusPoint x) := hg.1.continuous
    have hK : IsCompact K := isCompact_of_isClosed_isBounded
      ((isClosed_Icc.preimage continuous_fst).inter (isClosed_le hc.norm continuous_const))
      (hg.2.2.2.2 _)
    refine (image_subset_range _ K) ((hK.image hc).isClosed.closure_eq ▸ mem_closure_iff_nhds.2
      fun t ht => ?_)
    obtain ⟨y, ⟨hyt, hy⟩, x, rfl⟩ :=
      mem_closure_iff_nhds.1 hz _ (inter_mem ht (ball_mem_nhds z one_pos))
    obtain ⟨θ, hθ, e⟩ := (show Function.Periodic (fun t => i (torusPoint (t, x.2))) (2 * π) from
      fun t => hg.2.1 t x.2).exists_mem_Ico₀ two_pi_pos x.1
    refine ⟨_, hyt, (θ, x.2), ⟨Ico_subset_Icc_self hθ, ?_⟩, e.symm⟩
    have hy : ‖i (torusPoint x) - z‖ < 1 := mem_ball_iff_norm.1 hy
    rw [← show i (torusPoint x) = i (torusPoint (θ, x.2)) from e]
    linarith [norm_le_norm_add_norm_sub' (i (torusPoint x)) z]

/-- Only one multiple of a form is asymptotic to the form of the cone. -/
theorem eq_one_of_isAsymptoticToConeForm (h : IsAsymptoticToConeForm η) {c : ℝ}
    (h' : IsAsymptoticToConeForm fun x => c • η x) : c = 1 := by
  obtain ⟨ε, hε, h⟩ := h
  obtain ⟨ε', hε', h'⟩ := h'
  obtain ⟨C, hC⟩ := h 0
  obtain ⟨C', hC'⟩ := h' 0
  let e : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun i => EuclideanSpace.single i 1
  have ha : (e 0, e 1) ∈ cotangentSphere := by
    constructor <;> simp [e, EuclideanSpace.inner_single_left]
  let u : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) := (0, e 2)
  let v : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) := (e 2, 0)
  have hle (β : (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) [⋀^Fin 2]→L[ℝ] ℝ) :
      |β ![u, v]| ≤ ‖β‖ := by
    have h2 := β.le_opNorm ![u, v]
    simpa [u, v, e, Prod.norm_def, Fin.prod_univ_two] using h2
  have key (s : ℝ) (hs : 0 ≤ s) : |c - 1| * exp s ≤
      |c| * (C * exp ((1 - ε) * s)) + C' * exp ((1 - ε') * s) := by
    let L : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →L[ℝ]
        EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
      (ContinuousLinearMap.fst ℝ _ _).prod (exp s • ContinuousLinearMap.snd ℝ _ _)
    have hL : liouvilleFlow s = L := rfl
    have has : L (e 0, e 1) ∈ cotangentSphere := by
      constructor <;> simp [L, e, EuclideanSpace.inner_single_left, inner_smul_right]
    have hsp : (L (e 0, e 1)).2 ≠ 0 :=
      smul_ne_zero (exp_pos s).ne' (fun h => by simpa [e] using congrArg (fun x => x 1) h)
    have htu : L u ∈ cotangentSphereTangent (L (e 0, e 1)) := by
      simp [L, u, e, cotangentSphereTangent, EuclideanSpace.inner_single_left, inner_smul_right]
    have htv : L v ∈ cotangentSphereTangent (L (e 0, e 1)) := by
      simp [L, v, e, cotangentSphereTangent, EuclideanSpace.inner_single_left, inner_smul_right]
    have h1 := hC s hs (e 0, e 1) ha (by simp [e])
    have h2 := hC' s hs (e 0, e 1) ha (by simp [e])
    rw [norm_iteratedFDeriv_zero] at h1 h2
    have h3 := (hle _).trans h1
    have h4 := (hle _).trans h2
    rw [pullbackTwoForm_apply, hL, L.fderiv, conifoldDiscrepancy_tangent _ has hsp htu htv] at h3 h4
    have hW : canonicalForm (L (e 0, e 1)) ![L u, L v] = exp s := by
      rw [canonicalForm_apply]
      simp [L, u, v, e, inner_smul_left]
    rw [hW] at h3 h4
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul] at h4
    generalize η (conifoldMap (L (e 0, e 1))) _ = X at h3 h4
    have h5 : (c - 1) * exp s = (c * X - exp s) - c * (X - exp s) := by ring
    have h6 := abs_sub (c * X - exp s) (c * (X - exp s))
    rw [← h5, abs_mul, abs_mul, abs_exp] at h6
    have h7 := mul_le_mul_of_nonneg_left h3 (abs_nonneg c)
    linarith
  have hlim {δ : ℝ} (hδ : 0 < δ) : Tendsto (fun s : ℝ => exp (-(δ * s))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hδ)
  have h0 : |c - 1| ≤ |c| * (C * 0) + C' * 0 := by
    refine ge_of_tendsto (((hlim hε).const_mul C |>.const_mul |c|).add ((hlim hε').const_mul C'))
      (eventually_ge_atTop 0 |>.mono fun s hs => ?_)
    refine le_of_mul_le_mul_right ((key s hs).trans_eq ?_) (exp_pos s)
    rw [add_mul, mul_assoc, mul_assoc, mul_assoc, ← exp_add, ← exp_add]
    ring_nf
  rw [mul_zero, mul_zero, mul_zero, add_zero] at h0
  linarith [abs_nonpos_iff.1 h0]

/-- **The form of the cone fixes the scale**: a multiple of a Kähler form with this form at infinity
has no Lagrangians of knots. -/
theorem not_isKnotLagrangian_smul {c : ℝ} (hc : c ≠ 1) (h : IsAsymptoticToConeForm η) :
    ¬ IsKnotLagrangian (fun x => c • η x) γ w i :=
  fun h' => hc (eq_one_of_isAsymptoticToConeForm h h'.2.1)

/-- **The Maslov class of each `L_K` vanishes.** -/
theorem hasZeroMaslovClass (h : IsKnotLagrangian η γ w i) :
    HasZeroMaslovClass fun x => i (torusPoint x) := by
  obtain ⟨hη, -, δ, C, F, h, -, hi⟩ := h
  have hi' : (fun x => conifoldMap (F 1 x)) = fun x => i (torusPoint x) := funext hi
  exact hi' ▸ (IsTorusDeformation.of_isConormalDeformation h).hasZeroMaslovClass hη

/-- The plane of a solid torus may be scaled. -/
private theorem isProperSolidTorus_scale {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {j : ℝ × ℂ → V} (h : IsProperSolidTorus j) {a : ℝ} (ha : a ≠ 0) :
    IsProperSolidTorus fun x => j (x.1, a • x.2) := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := h
  let ρ : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
    (ContinuousLinearMap.fst ℝ ℝ ℂ).prod (a • ContinuousLinearMap.snd ℝ ℝ ℂ)
  have hρ : Function.Injective ρ := fun x y hxy => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hxy
    exact Prod.ext h1 (smul_right_injective _ ha h2)
  refine ⟨g1.comp ρ.contDiff, fun t v => g2 t _, fun x => ?_, fun x y hxy => ?_, fun r => ?_⟩
  · have h1 := fderiv_comp x (g1.differentiable (by simp) (ρ x)) ρ.differentiableAt
    rw [ρ.fderiv] at h1
    exact (congrArg DFunLike.coe h1 : _ = fderiv ℝ j (ρ x) ∘ ρ) ▸ (g3 (ρ x)).comp hρ
  · obtain ⟨h1, h2⟩ := g4 _ _ hxy
    exact ⟨smul_right_injective _ ha h1, h2⟩
  · obtain ⟨R, hR⟩ := (g5 r).exists_norm_le
    refine isBounded_iff_forall_norm_le.2 ⟨max R (|a|⁻¹ * R), fun x hx => ?_⟩
    have h1 := hR (ρ x) hx
    simp only [ρ, Prod.norm_def, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      smul_apply, ContinuousLinearMap.coe_snd', norm_smul, norm_eq_abs,
      sup_le_iff] at h1 ⊢
    have h2 : 0 < |a| := abs_pos.2 ha
    refine ⟨h1.1.trans (le_max_left _ _), le_trans ?_ (le_max_right _ _)⟩
    rw [← div_eq_inv_mul, le_div_iff₀ h2, mul_comm]
    exact h1.2

/-- The Lagrangians of a framed knot are Lagrangians of the knot in the wider sense, in which the
isotopy from the shifted conormal is only smooth. -/
theorem isKnotLagrangian_conifoldTransition (h : IsKnotLagrangian η γ w i) :
    ConifoldTransition.IsKnotLagrangian η γ fun x => i (torusPoint x) := by
  refine ⟨h.isProperSolidTorus, fun x => h.mem _, h.isLagrangianImmersion,
    hasZeroMaslovClass h, h.isAsymptoticToConeInConifold, ?_⟩
  obtain ⟨-, -, δ, C, F, h, -, hi⟩ := h
  obtain ⟨T, N, M, c, hc, hF, hd, h0⟩ := h.isShiftedConormal.exists_isKnotFrame
  have hu (u : ℝ) : smoothTransition u ∈ Icc (0 : ℝ) 1 :=
    ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩
  have hm (u : ℝ) (x) := h.mem_cotangentSphere _ (hu u) x
  let G : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
    fun x => displacedTorus γ T N M 1 (x.1, c⁻¹ • x.2)
  have hG (x) : liouvilleFlow (log c) (G x) = F 0 x := by
    rw [h0]
    simp [G, liouvilleFlow, displacedTorus, exp_log hc, smul_smul, mul_inv_cancel_left₀ hc.ne']
  refine ⟨G, log c, fun u x => conifoldMap (F (smoothTransition u) x), ?_, ?_, ?_, fun x => ?_,
    fun x => ?_, fun u _ => ⟨?_, ⟨_, isAsymptoticToCone h (hu u), 0, fun _ _ => rfl⟩,
      fun x => conifoldMap_mem (hm u x).1 (hm u x).2⟩⟩
  · exact isProperSolidTorus_scale (hF.displacedTorus_isProperSolidTorus 1) (inv_ne_zero hc.ne')
  · have h1 : Function.Surjective fun x : ℝ × ℂ => (x.1, c⁻¹ • x.2) := fun x =>
      ⟨(x.1, c • x.2), Prod.ext rfl (inv_smul_smul₀ hc.ne' _)⟩
    refine (h1.range_comp (displacedTorus γ T N M 1)).trans ?_
    simpa using hF.range_displacedTorus 1
  · refine contDiff_iff_contDiffAt.2 fun p => ?_
    exact (contDiffAt_conifoldMap (hm p.1 p.2).1 (hm p.1 p.2).2).comp p
      (h.contDiff.comp ((smoothTransition.contDiff.comp contDiff_fst).prodMk
        contDiff_snd)).contDiffAt
  · beta_reduce
    rw [smoothTransition.zero_of_nonpos le_rfl, hG]
  · beta_reduce
    rw [smoothTransition.one_of_one_le le_rfl, hi]
  · exact isProperSolidTorus_conifoldMap (h.isProperSolidTorus _ (hu u)) (hm u)

/-- **Every framed knot of three-space has a Lagrangian which the closed curves do not meet**: the
resolved conifold has an admissible almost complex structure, the complex structure, for which all
closed curves shrink to the zero section without meeting this Lagrangian. -/
theorem exists_isConifoldStructure_isKnotLagrangian (hinf : IsAsymptoticToConeForm η)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    {e : X → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)} {σ : SymplecticForm 𝓘(ℝ, E) X}
    (he : IsResolvedConifold η e σ) (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ (J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
      (i : thickening Homfly.Annulus.region → X), IsConifoldStructure e σ J ∧
      IsKnotLagrangian η (fun t => spherePoint (K.toFun 0 t))
        (fun t => fderiv ℝ spherePoint (K.toFun 0 t) (K.framing 0 t)) (e ∘ i) ∧
      ∀ u : BareMap (∅ : Set X), u.IsHolomorphic (fun _ => J) → ∀ p s,
        conifoldFlow s (e (u.toFun p)) ∉ range (e ∘ i) := by
  obtain ⟨J, hJ, ht, hc, hA⟩ := exists_complexStructure he.isSmoothEmbedding he.range_eq
    he.isKahlerForm he.form_apply
  obtain ⟨i, hi, -⟩ := SkeinCount.exists_isKnotLagrangian hinf he K
  exact ⟨J, i, ⟨hJ, ⟨η, he⟩, ht, hc, exists_isCompact_of he.isSmoothEmbedding he.range_eq
    (A := complexLinear) isCompact_empty (fun x _ => hA x) (r := 0)
      fun y _ _ s _ v => complexLinear_flow s y v⟩, hi,
    fun u hu p s => hi.conifoldFlow_notMem he hA hu p s⟩

end Lagrangian

end SkeinCount.KnotLagrangianSanity

end
