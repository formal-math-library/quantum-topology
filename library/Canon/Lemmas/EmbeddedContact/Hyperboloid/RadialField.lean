/-
The radial field of the contact planes of the hyperboloid form.
-/
import Canon.Lemmas.EmbeddedContact.Hyperboloid.Invariants
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# The radial field of the hyperboloid form

The radial field, projected to the contact planes along the Reeb field, is smooth and does not
wind round the orbit.  Along it the plane has relative Chern number `1` and relative
self-intersection number `0`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold3 Manifold3.RadialForm ContinuousLog
open EmbeddedContact.DiscPlane (horizontal_apply contMDiff_section)

noncomputable section

namespace EmbeddedContact.Hyperboloid

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace

/-- The radial field, projected to the contact planes along the Reeb field. -/
def radialField (p : Space3) : Space3 :=
  !₂[p 0, p 1, 0] - form p (fun _ => !₂[p 0, p 1, 0]) • reeb p

theorem form_radialField (p : Space3) : form p (fun _ => radialField p) = 0 := by
  have h := form_reeb p
  rw [form_eq] at h
  rw [radialField, form_eq, form_eq]
  simp
  linear_combination -(coeff 0 p * p 0 + coeff 1 p * p 1) * h

theorem radialField_of_two {p : Space3} (h : p 2 = 0) : radialField p = !₂[p 0, p 1, 0] := by
  have hz : form p (fun _ => !₂[p 0, p 1, 0]) = 0 := by
    simp [form_eq, coeff, h, root_zero]
    ring
  rw [radialField, hz, zero_smul, sub_zero]

theorem radialField_discMap (w : ℂ) : radialField (discMap w) = discMap w := by
  rw [radialField_of_two (discMap_two w)]
  ext i
  fin_cases i <;> simp [discMap_two]

theorem radialField_ne_zero {p : Space3} (hu : radiusSq p = 1) (h : p 2 = 0) :
    radialField p ≠ 0 := fun e => by
  rw [radialField_of_two h] at e
  have h0 : p 0 = 0 := by simpa using congrArg (fun v : Space3 => v 0) e
  have h1 : p 1 = 0 := by simpa using congrArg (fun v : Space3 => v 1) e
  simp [radiusSq, h0, h1] at hu

theorem contDiff_radialField : ContDiff ℝ ∞ radialField := by
  have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : Space3 => p i := fun i =>
    (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).contDiff
  have hN : ContDiff ℝ ∞ fun p : Space3 => root (p 2) := contDiff_root.comp (hp 2)
  have hu : ContDiff ℝ ∞ radiusSq := ((hp 0).pow 2).add ((hp 1).pow 2)
  have hX : ContDiff ℝ ∞ fun p : Space3 => (!₂[p 0, p 1, 0] : Space3) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    exacts [hp 0, hp 1, contDiff_const]
  have hR : ContDiff ℝ ∞ reeb := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact (hp 1).neg.sub (((hp 0).mul (hp 2)).div hN fun p => (root_pos _).ne')
    · exact (hp 0).sub (((hp 1).mul (hp 2)).div hN fun p => (root_pos _).ne')
    · exact (hN.mul (contDiff_const.sub hu)).div (contDiff_const.add hu) fun p =>
        (one_add_radiusSq_pos p).ne'
  have hα : ContDiff ℝ ∞ fun p => form p (fun _ => !₂[p 0, p 1, 0]) := by
    simp only [form_eq]
    exact (((contDiff_coeff 0).mul (hp 0)).add ((contDiff_coeff 1).mul (hp 1))).add
      ((contDiff_coeff 2).mul contDiff_const)
  exact hX.sub (hα.smul hR)

/-- The radial field does not wind round the orbit. -/
theorem isWinding_radialField : IsWinding radialField 0 :=
  (hasLogOn_const one_ne_zero _).congr fun z hz => by
    have hn : Complex.normSq z = 1 := by
      rw [Complex.normSq_eq_norm_sq, mem_sphere_zero_iff_norm.1 hz, one_pow]
    rw [Complex.normSq_apply] at hn
    rw [neg_zero, zpow_zero, mul_one]
    have hrf := radialField_of_two (p := point z) (by simp [point_apply])
    apply Complex.ext <;> simp [coord, hrf]
    all_goals simp [point_apply, hn]

theorem isFramedSurface_radialField : IsFramedSurface form radialField plane :=
  isFramedSurface_plane contDiff_radialField form_radialField fun _ hu h =>
    radialField_ne_zero hu h

/-- Along the radial field the plane has relative Chern number `1`. -/
theorem hasRelativeChernNumber_radialField : HasRelativeChernNumber form radialField plane 1 := by
  let s : OnePoint ℂ → Space3 := fun z => radialField (plane.map z).2
  have hd : HasFDerivAt (fun v : ℂ => s v) ((2 : ℝ)⁻¹ • point) 0 := by
    refine ((contDiff_discMap.differentiable (by simp) 0).hasFDerivAt.congr_fderiv ?_
      ).congr_of_eventuallyEq (Eventually.of_forall radialField_discMap)
    refine ContinuousLinearMap.ext fun v => ?_
    have e := congrArg Prod.snd (fderiv_planeFun 0 v)
    rw [show fderiv ℝ discMap 0 v = (fderiv ℝ planeFun 0 v).2 from
      congrArg (fun T : ℂ →L[ℝ] Space3 =>
      T v) ((contDiff_planeFun.differentiable (by simp) (0 : ℂ)).hasFDerivAt.snd).fderiv, e]
    ext i
    fin_cases i <;> simp [size_zero, point_apply] <;> norm_num
  have h0 : s (0 : ℂ) = 0 := by
    show radialField (discMap 0) = 0
    rw [radialField_discMap]
    ext i
    fin_cases i <;> simp [discMap]
  have hsign : zeroSign form (fun z => (plane.map z).2) s ((0 : ℂ) : OnePoint ℂ) = 1 := by
    rw [zeroSign_plane (s := s) (fun v => form_radialField (discMap v)) hd h0, orientationSign,
      sign_pos (by simp [planeDet, horizontal_apply, point_apply])]
    rfl
  refine ⟨isFramedSurface_radialField, s, ∅, isCompact_empty, empty_subset _, ?_,
    fun z _ => form_radialField _, fun z _ => rfl, {((0 : ℂ) : OnePoint ℂ)}, ?_,
    fun z hz => by rw [Finset.mem_singleton.1 hz, hsign]; exact one_ne_zero,
    by rw [Finset.sum_singleton, hsign]⟩
  · exact (contMDiff_section contDiff_radialField).comp_contMDiffOn
      (contMDiff_snd.comp_contMDiffOn contMDiffOn_map)
  · rw [Finset.coe_singleton]
    ext x
    constructor
    · rintro rfl
      exact ⟨coe_mem_interior _, h0⟩
    · rintro ⟨hx, hx0⟩
      obtain ⟨w, rfl⟩ := mem_interior_iff.1 hx
      have hw : discMap w = 0 := (radialField_discMap w).symm.trans hx0
      have hS := size_pos w
      have hS1 : 1 + size w ≠ 0 := by linarith
      have hre := congrArg (fun v : Space3 => v 0) hw
      have him := congrArg (fun v : Space3 => v 1) hw
      simp [discMap, hS1] at hre him
      exact Set.mem_singleton_iff.2 (congrArg _ (Complex.ext hre him))

/-- Translation along the radial field. -/
def push (t : ℝ) (p : Space3) : Space3 := p + t • radialField p

theorem push_spec :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun r : ℝ × Space3 => push r.1 r.2) ∧
    (∀ x, push 0 x = x) ∧
    ∀ x, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t => push t x) 0
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (show Space3 from radialField x)) := by
  refine ⟨?_, fun x => by simp [push], fun x => HasFDerivAt.hasMFDerivAt ?_⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiff_snd.add
      (contDiff_fst.smul (contDiff_radialField.comp contDiff_snd))).contMDiff
  · exact ((hasFDerivAt_id (0 : ℝ)).smul_const (radialField x)).const_add x

/-- Moved outwards along the radial field and downwards near the centre the plane misses
itself. -/
theorem hasRelativeIntersection_radialField :
    HasRelativeIntersection form radialField plane plane 0 := by
  refine ⟨isFramedSurface_radialField, isFramedSurface_radialField, push, push_spec.1,
    push_spec.2.1, push_spec.2.2, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  let β : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  let β' : OnePoint ℂ → ℝ := fun x => x.elim 0 β
  let g : OnePoint ℂ → ℝ × Space3 := fun z => ((plane.map z).1 - β' z, push ε (plane.map z).2)
  have hβ' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ β' plane.interior := fun x hx => by
    obtain ⟨w, rfl⟩ := mem_interior_iff.1 hx
    exact (StandardTube.contMDiffAt_of_coe
      (show ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun v : ℂ => β v) w from
        β.contDiff.contMDiff.contMDiffAt)).contMDiffWithinAt
  have hh := contMDiff_fst.comp_contMDiffOn contMDiffOn_map
  have hP : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ (fun z => push ε (plane.map z).2) plane.interior :=
    (push_spec.1.comp (contMDiff_const.prodMk contMDiff_id)).comp_contMDiffOn
      (contMDiff_snd.comp_contMDiffOn contMDiffOn_map)
  have hgs : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ g plane.interior :=
    (hh.sub hβ').prodMk hP
  refine ⟨g, ∅, ⟨hgs, (↑) '' Metric.closedBall (0 : ℂ) 2,
    fun t z => ((plane.map z).1 - t * β' z, push ε (plane.map z).2), ?_, ?_, ?_,
    fun z _ => ⟨by simp, by simp [g]⟩, ?_⟩, ?_, by simp, by simp⟩
  · exact (isCompact_closedBall 0 2).image OnePoint.continuous_coe
  · rintro _ ⟨w, -, rfl⟩
    exact coe_mem_interior w
  · exact ((hh.continuousOn.comp continuousOn_snd fun _ hq => hq.2).sub
      (continuousOn_fst.mul (hβ'.continuousOn.comp continuousOn_snd fun _ hq => hq.2))).prodMk
        (hP.continuousOn.comp continuousOn_snd fun _ hq => hq.2)
  · rintro t - x ⟨hx, hxK⟩
    obtain ⟨w, rfl⟩ := mem_interior_iff.1 hx
    have hw : β w = 0 := β.zero_of_le_dist (not_lt.1 fun h =>
      hxK ⟨w, Metric.mem_closedBall.2 h.le, rfl⟩)
    simp [β', hw]
  · rw [Finset.coe_empty, eq_comm, eq_empty_iff_forall_notMem]
    rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, h⟩
    obtain ⟨w, rfl⟩ := mem_interior_iff.1 hx
    obtain ⟨v, rfl⟩ := mem_interior_iff.1 hy
    have h0 := ((planeFun_eq_iff w _).1 h).1
    have hS := size_pos v
    have hp : push ε (discMap v) = (1 + ε) • discMap v := by
      rw [push, radialField_discMap, add_smul, one_smul]
    have hreal : (1 - (1 + ε) ^ 2 * radiusSq (discMap v)) /
        (1 + (1 + ε) ^ 2 * radiusSq (discMap v)) = Real.exp (β v) / size v := by
      have h0' : equation ((planeFun v).1 - β v, push ε (discMap v)) = 0 := h0
      have := congrArg Complex.re h0'
      simp [equation, hp, radiusSq, mul_pow, planeFun, Real.exp_sub,
        Real.exp_log hS] at this
      have e : ((1 + ε) ^ 2 * discMap v 0 ^ 2 + (1 + ε) ^ 2 * discMap v 1 ^ 2) =
          (1 + ε) ^ 2 * radiusSq (discMap v) := by simp [radiusSq]; ring
      rw [e] at this
      linarith
    have hle : (1 - (1 + ε) ^ 2 * radiusSq (discMap v)) /
        (1 + (1 + ε) ^ 2 * radiusSq (discMap v)) ≤ 1 / size v := by
      have hu := radiusSq_discMap v
      have hu0 := radiusSq_nonneg (discMap v)
      rw [div_le_div_iff₀ (by positivity) hS]
      rw [eq_div_iff (by linarith)] at hu
      nlinarith [mul_nonneg hu0 (mul_nonneg hε.le (by linarith : (0 : ℝ) ≤ 2 + ε)), one_le_size v]
    rw [hreal, div_le_div_iff_of_pos_right hS] at hle
    have hβ0 : β v ≤ 0 := by simpa using Real.exp_le_one_iff.1 hle
    have hβ : β v = 0 := le_antisymm hβ0 β.nonneg
    rw [hβ, Real.exp_zero] at hreal
    have hu := radiusSq_discMap v
    have hD : 1 + (1 + ε) ^ 2 * radiusSq (discMap v) ≠ 0 := by
      nlinarith [radiusSq_nonneg (discMap v)]
    rw [div_eq_div_iff hD hS.ne'] at hreal
    rw [eq_div_iff (by linarith)] at hu
    have hε2 : ε * (2 + ε) ≠ 0 := by positivity
    have hz : radiusSq (discMap v) = 0 := by
      have : ε * (2 + ε) * (radiusSq (discMap v) * (1 + size v)) = 0 := by
        linear_combination -hreal - hu
      simpa [hε2, (by linarith : (1 + size v) ≠ 0)] using this
    rw [hz, zero_mul] at hu
    have hS1 : size v = 1 := by linarith
    have hv : v = 0 := by
      have := sq_size v
      rw [hS1] at this
      refine Complex.ext ?_ ?_ <;> simp <;> nlinarith [sq_nonneg v.re, sq_nonneg v.im]
    rw [hv] at hβ
    exact one_ne_zero ((β.one_of_mem_closedBall (Metric.mem_closedBall_self β.rIn_pos.le)).symm.trans
      hβ)

end EmbeddedContact.Hyperboloid

end
