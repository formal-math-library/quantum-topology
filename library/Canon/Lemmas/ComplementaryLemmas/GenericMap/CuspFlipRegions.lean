/-
The two regions beside a cusp flip.
-/
import Canon.Lemmas.ComplementaryLemmas.GenericMap.CuspFlipGraphic
import Canon.Lemmas.ComplementaryLemmas.GenericMap.CuspPlaneRegions

/-!
# The two regions beside a cusp flip

The surface of `ComplementaryLemmas.CuspFlip.graphic` cuts the slab into two regions, inside and outside.
The inside lies on the side into which the folds open.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.CuspFlip

open GenericMap

/-- A function that is positive inside the surface and negative outside. -/
def depth (y : Fin 3 → ℝ) : ℝ := 4 * y 0 ^ 3 - cube y ^ 2

theorem continuous_depth : Continuous depth :=
  (continuous_const.mul ((continuous_apply 0).pow 3)).sub (continuous_cube.pow 2)

theorem mem_locus_iff_depth {y : Fin 3 → ℝ} (hy : y ∈ slab) : y ∈ locus ↔ depth y = 0 :=
  (mem_locus_iff hy).trans (eq_comm.trans sub_eq_zero.symm)

/-- The inside (`true`) or the outside of the surface. -/
def region (b : Bool) : Set (Fin 3 → ℝ) := {y ∈ slab | CuspPlane.HasSign b (depth y)}

/-- The height of the surface over the value `q` of `cube`. -/
def root (q : ℝ) : ℝ := |q / 2| ^ (2 / 3 : ℝ)

theorem continuous_root : Continuous root :=
  (continuous_id.div_const 2).abs.rpow_const fun _ => Or.inr (by norm_num)

theorem root_pow (q : ℝ) : 4 * root q ^ 3 = q ^ 2 := by
  rw [root, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
  norm_num [sq_abs]
  ring

theorem hasSign_depth_iff {b : Bool} {y : Fin 3 → ℝ} :
    CuspPlane.HasSign b (depth y) ↔ CuspPlane.HasSign b (y 0 - root (cube y)) := by
  have h (x z : ℝ) : x ^ 3 < z ^ 3 ↔ x < z := (show Odd 3 by decide).pow_lt_pow
  have e := root_pow (cube y)
  cases b
  · have := h (y 0) (root (cube y))
    simp only [CuspPlane.HasSign, Bool.false_eq_true, if_false, depth, sub_neg, ← this, ← e]
    constructor <;> intro h <;> linarith
  · have := h (root (cube y)) (y 0)
    simp only [CuspPlane.HasSign, if_true, depth, sub_pos, ← this, ← e]
    constructor <;> intro h <;> linarith

theorem isPreconnected_region (b : Bool) : IsPreconnected (region b) := by
  have e : region b = (fun u : (ℝ × ℝ) × ℝ => ![root u.1.2 + u.1.1,
      3 * u.2 * (root u.1.2 + u.1.1) - u.1.2, u.2 + 1 / 2]) ''
        (({x | CuspPlane.HasSign b x} ×ˢ univ) ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) := by
    ext y
    constructor
    · rintro ⟨hy, h⟩
      refine ⟨((y 0 - root (cube y), cube y), time y),
        ⟨⟨hasSign_depth_iff.1 h, mem_univ _⟩, mem_slab_iff.1 hy⟩, funext fun i => ?_⟩
      fin_cases i
      · exact add_sub_cancel _ _
      · show 3 * time y * (root (cube y) + (y 0 - root (cube y))) - cube y = y 1
        rw [add_sub_cancel, cube, sub_sub_cancel]
      · exact sub_add_cancel _ _
    · rintro ⟨⟨⟨x, q⟩, t⟩, ⟨⟨hx, -⟩, ht⟩, rfl⟩
      have e2 : time ![root q + x, 3 * t * (root q + x) - q, t + 1 / 2] = t :=
        add_sub_cancel_right t _
      have e1 : cube ![root q + x, 3 * t * (root q + x) - q, t + 1 / 2] = q := by
        rw [cube, e2]
        exact sub_sub_cancel _ _
      refine ⟨mem_slab_iff.2 (by rwa [e2]), hasSign_depth_iff.2 ?_⟩
      rw [e1]
      show CuspPlane.HasSign b (root q + x - root q)
      rwa [add_sub_cancel_left]
  have hb : Convex ℝ {x | CuspPlane.HasSign b x} := by
    cases b
    exacts [convex_Iio 0, convex_Ioi 0]
  rw [e]
  refine ((hb.prod convex_univ).prod (convex_Icc _ _)).isPreconnected.image _
    (Continuous.continuousOn (continuous_pi fun i => ?_))
  have hr : Continuous fun u : (ℝ × ℝ) × ℝ => root u.1.2 :=
    continuous_root.comp (continuous_snd.comp continuous_fst)
  fin_cases i
  · exact hr.add (continuous_fst.comp continuous_fst)
  · exact ((continuous_const.mul continuous_snd).mul (hr.add (continuous_fst.comp
      continuous_fst))).sub (continuous_snd.comp continuous_fst)
  · exact continuous_snd.add continuous_const

/-- A point of each region. -/
def base (b : Bool) : Fin 3 → ℝ := ![if b then 1 else -1, 0, 1 / 2]

theorem base_mem (b : Bool) : base b ∈ region b := by
  have h0 : time (base b) = 0 := sub_self (1 / 2 : ℝ)
  refine ⟨mem_slab_iff.2 (by rw [h0]; norm_num), ?_⟩
  have h : depth (base b) = 4 * (if b then 1 else -1) ^ 3 := by
    rw [depth, cube, h0]
    show 4 * (if b then (1 : ℝ) else -1) ^ 3 - (3 * 0 * _ - 0) ^ 2 = _
    ring
  rw [CuspPlane.HasSign, h]
  cases b <;> norm_num

theorem mem_region_iff {b : Bool} {y : Fin 3 → ℝ} :
    y ∈ region b ↔ y ∈ slab \ locus ∧ decide (0 < depth y) = b := by
  rw [region, mem_sep_iff, CuspPlane.hasSign_iff, ← and_assoc]
  exact and_congr_left fun _ => and_congr_right fun hy => (mem_locus_iff_depth hy).not.symm

theorem continuous_side : Continuous fun y : ↥(slab \ locus) => decide (0 < depth y) :=
  CuspPlane.continuous_sign (continuous_depth.comp continuous_subtype_val) fun y =>
    (mem_locus_iff_depth y.2.1).not.1 y.2.2

/-- The regions of the slab without the graphic are the inside and the outside. -/
def sideEquiv : ConnectedComponents ↥(slab \ locus) ≃ Bool where
  toFun := continuous_side.connectedComponentsLift
  invFun := fun b => .mk ⟨base b, (mem_region_iff.1 (base_mem b)).1⟩
  left_inv := fun C => by
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe C
    exact SelfCrossing.mk_eq_mk_of_mem (isPreconnected_region (decide (0 < depth y)))
      (fun _ h => (mem_region_iff.1 h).1) (base_mem _) (mem_region_iff.2 ⟨y.2, rfl⟩)
  right_inv := fun b => (mem_region_iff.1 (base_mem b)).2

/-- The inside is on the side into which the folds open. -/
theorem sideEquiv_eq {C : ConnectedComponents ↥(slab \ locus)} {p : Fin 3 → ℝ} {c : ℤˣ × ℤˣ}
    {σ : ℤˣ} (hp : p ∈ sheet c) (hC : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ h : p + (((σ : ℤ) : ℝ) * s) •
      Pi.single 0 1 ∈ slab \ locus, ConnectedComponents.mk ⟨_, h⟩ = C) :
    sideEquiv C = decide (σ = index c) := by
  obtain ⟨r, hr, ht, e⟩ := exists_param hp.1
  have hf : p ∈ folds (index c) := mem_iUnion₂.2 ⟨c, rfl, hp.1⟩
  rw [← e, point_mem_folds_iff] at hf
  generalize index c = ε at hf
  set t := time p
  set B : ℝ → ℝ := fun s => ((σ : ℤ) : ℝ) * ((r - t) * r) * (12 * r ^ 2) +
    s * (12 * r ^ 2 - 9 * t ^ 2) + 4 * ((σ : ℤ) : ℝ) * s ^ 2
  have hB : Continuous B := by fun_prop
  have hB0 : B 0 = ((σ : ℤ) : ℝ) * ((r - t) * r) * (12 * r ^ 2) := by simp [B]
  have hd (s : ℝ) : depth (p + (((σ : ℤ) : ℝ) * s) • Pi.single 0 1) = s * B s := by
    have e0 : p 0 = r ^ 2 := (congrFun e 0).symm
    have e1 : cube p = 2 * r ^ 3 := by rw [← e, cube_point]
    have h0 : (p + (((σ : ℤ) : ℝ) * s) • Pi.single 0 1 : Fin 3 → ℝ) 0 =
        r ^ 2 + ((σ : ℤ) : ℝ) * s := by
      simp [e0]
    have h1 : cube (p + (((σ : ℤ) : ℝ) * s) • Pi.single 0 1) =
        2 * r ^ 3 + 3 * t * (((σ : ℤ) : ℝ) * s) := by
      rw [← e1]
      simp [cube, time, t]
      ring
    rw [depth, h0, h1]
    linear_combination (12 * r ^ 2 * s ^ 2 + 4 * ((σ : ℤ) : ℝ) * s ^ 3 - 9 * t ^ 2 * s ^ 2) *
      CuspForm.units_sq σ
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      decide (0 < depth (p + (((σ : ℤ) : ℝ) * s) • Pi.single 0 1)) = decide (σ = ε) := by
    have hr2 : 0 < 12 * r ^ 2 := by positivity
    rcases eq_or_ne σ ε with rfl | hσ
    · have h : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < B s :=
        hB.continuousAt.eventually (eventually_gt_nhds (by rw [hB0]; exact mul_pos hf hr2))
      filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with s h (hs : 0 < s)
      rw [hd, decide_eq_true (mul_pos hs h), decide_eq_true rfl]
    · obtain rfl : σ = -ε := by
        rcases Int.units_eq_one_or σ with rfl | rfl <;>
          rcases Int.units_eq_one_or ε with rfl | rfl <;> simp at hσ ⊢
      have h : ∀ᶠ s in 𝓝 (0 : ℝ), B s < 0 := by
        refine hB.continuousAt.eventually (eventually_lt_nhds ?_)
        rw [hB0]
        refine mul_neg_of_neg_of_pos ?_ hr2
        push_cast
        linarith
      filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with s h (hs : 0 < s)
      rw [hd, decide_eq_false (mul_neg_of_pos_of_neg hs h).not_gt, decide_eq_false hσ]
  obtain ⟨s, ⟨h, rfl⟩, hs⟩ := (hC.and hev).exists
  exact hs

/-- The direction of the fold line through a point of the surface. -/
def tangent (r t : ℝ) : Fin 3 → ℝ := ![1, 3 * (t - r), 0]

theorem hasDerivAt_point (r t : ℝ) :
    HasDerivAt (fun s => point s t) ((2 * r) • tangent r t) r := by
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i
  · refine (hasDerivAt_pow 2 r).congr_deriv ?_
    simp [tangent]
  · refine (((hasDerivAt_pow 2 r).const_mul (3 * t)).sub
      ((hasDerivAt_pow 3 r).const_mul 2)).congr_deriv ?_
    simp [tangent]
    ring
  · refine (hasDerivAt_const r _).congr_deriv ?_
    simp [tangent]

theorem hasDerivAt_point_time (r t : ℝ) :
    HasDerivAt (fun s => point r s) ![0, 3 * r ^ 2, 1] t := by
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i
  · exact hasDerivAt_const t _
  · refine ((((hasDerivAt_id t).const_mul 3).mul_const (r ^ 2)).sub_const
      (2 * r ^ 3)).congr_deriv ?_
    simp
  · exact (hasDerivAt_id t).add_const _

/-- The parameters of the points of a fold surface off the boundary of the slab. -/
def params (c : ℤˣ × ℤˣ) : Set (ℝ × ℝ) := {u | 0 < ((c.1 : ℤ) : ℝ) * (u.1 - u.2) ∧
  0 < ((c.2 : ℤ) : ℝ) * u.1 ∧ u.2 ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)}

theorem isOpen_params (c : ℤˣ × ℤˣ) : IsOpen (params c) :=
  (isOpen_lt continuous_const (continuous_const.mul (continuous_fst.sub continuous_snd))).inter
    ((isOpen_lt continuous_const (continuous_const.mul continuous_fst)).inter
      (isOpen_Ioo.preimage continuous_snd))

theorem point_mem_sheet {c : ℤˣ × ℤˣ} {u : ℝ × ℝ} (hu : u ∈ params c) :
    point u.1 u.2 ∈ sheet c :=
  ⟨point_mem_face_iff.2 ⟨hu.1, hu.2.1⟩,
    mem_slab_iff.2 (by rw [time_point]; exact Ioo_subset_Icc_self hu.2.2)⟩

/-- The derivative of a function that vanishes on a fold surface is zero in its directions. -/
theorem fderiv_tangent {h : (Fin 3 → ℝ) → ℝ} {c : ℤˣ × ℤˣ} {r t : ℝ} (hu : (r, t) ∈ params c)
    (hh : DifferentiableAt ℝ h (point r t))
    (h0 : ∀ᶠ z in 𝓝 (point r t), z ∈ sheet c → h z = 0) :
    fderiv ℝ h (point r t) (tangent r t) = 0 ∧
      fderiv ℝ h (point r t) ![0, 3 * r ^ 2, 1] = 0 := by
  have hev : ∀ᶠ u in 𝓝 (r, t), h (point u.1 u.2) = 0 := by
    filter_upwards [(continuous_point.tendsto (r, t)).eventually h0, (isOpen_params c).mem_nhds hu]
      with u h1 h2 using h1 (point_mem_sheet h2)
  have hr : r ≠ 0 := right_ne_zero_of_mul hu.2.1.ne'
  constructor
  · have h1 := hh.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_point r t)
    have h2 : (fun s => h (point s t)) =ᶠ[𝓝 r] fun _ => 0 :=
      ((continuous_id.prodMk continuous_const).tendsto r).eventually hev
    have h3 := h1.unique ((hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq h2)
    rw [map_smul, smul_eq_mul] at h3
    exact (mul_eq_zero.1 h3).resolve_left (mul_ne_zero two_ne_zero hr)
  · have h1 := hh.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_point_time r t)
    have h2 : (fun s => h (point r s)) =ᶠ[𝓝 t] fun _ => 0 :=
      ((continuous_const.prodMk continuous_id).tendsto t).eventually hev
    exact h1.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq h2)

theorem hasDerivAt_tangent (r t : ℝ) : HasDerivAt (fun s => tangent s t) ![0, -3, 0] r := by
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i
  · exact hasDerivAt_const r _
  · refine (((hasDerivAt_id r).const_sub t).const_mul 3).congr_deriv ?_
    simp
  · exact hasDerivAt_const r _

/-- The derivative of a function that vanishes on a fold surface is small in the direction of the
last axis of the slice where the surface is near to its cusps. -/
theorem fderiv_cross {h : (Fin 3 → ℝ) → ℝ} {c : ℤˣ × ℤˣ} {r t : ℝ} (hu : (r, t) ∈ params c)
    (hh : ∀ᶠ z in 𝓝 (point r t), ContDiffAt ℝ 2 h z ∧ ∀ᶠ z' in 𝓝 z, z' ∈ sheet c → h z' = 0) :
    fderiv ℝ h (point r t) ![0, -3, 0] =
      -(2 * r * fderiv ℝ (fderiv ℝ h) (point r t) (tangent r t) (tangent r t)) := by
  have hD := ((hh.self_of_nhds.1.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt.comp_hasDerivAt r (hasDerivAt_point r t)
  have h1 := hD.clm_apply (hasDerivAt_tangent r t)
  have hc : Tendsto (fun s => (s, t)) (𝓝 r) (𝓝 (r, t)) :=
    (continuous_id.prodMk continuous_const).tendsto r
  have h2 : (fun s => fderiv ℝ h (point s t) (tangent s t)) =ᶠ[𝓝 r] fun _ => 0 := by
    filter_upwards [hc.eventually ((isOpen_params c).mem_nhds hu),
      hc.eventually ((continuous_point.tendsto (r, t)).eventually hh)] with s hs hs'
    exact (fderiv_tangent hs (hs'.1.differentiableAt (by norm_num)) hs'.2).1
  have h3 := h1.unique ((hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq h2)
  rw [map_smul] at h3
  simp only [Function.comp_apply] at h3
  exact eq_neg_of_add_eq_zero_right h3

theorem tendsto_clm_apply {E F α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter α} {L : α → E →L[ℝ] F} {L₀ : E →L[ℝ] F}
    {v : α → E} {v₀ : E} (hL : Tendsto L l (𝓝 L₀)) (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun x => L x (v x)) l (𝓝 (L₀ v₀)) :=
  (isBoundedBilinearMap_apply.continuous.tendsto (L₀, v₀)).comp (hL.prodMk_nhds hv)

theorem continuous_tangent : Continuous fun u : ℝ × ℝ => tangent u.1 u.2 := by
  refine continuous_pi fun i => ?_
  fin_cases i
  exacts [continuous_const, continuous_const.mul (continuous_snd.sub continuous_fst),
    continuous_const]

/-- A fold surface that comes up to a cusp or to the flip contains a path to it. -/
theorem exists_path {c : ℤˣ × ℤˣ} {t₀ : ℝ} (hc : point 0 t₀ ∈ closure (sheet c)) :
    ∃ γ : ℝ → ℝ × ℝ, Tendsto γ (𝓝[>] 0) (𝓝 (0, t₀)) ∧ ∀ᶠ u in 𝓝[>] (0 : ℝ), γ u ∈ params c := by
  obtain ⟨h1, h2⟩ := closure_minimal (t := {y | 0 ≤ ((c.1 : ℤ) : ℝ) * (cube y - 2 * time y ^ 3) ∧
    time y ∈ Icc (-(1 / 2) : ℝ) (1 / 2)}) (fun y h => ⟨h.1.2.1.le, mem_slab_iff.1 h.2⟩)
      ((isClosed_le continuous_const (continuous_sign c.1 continuous_difference)).inter
        (isClosed_Icc.preimage continuous_time)) hc
  rw [time_point] at h2
  have h1 : ((c.1 : ℤ) : ℝ) * t₀ ≤ 0 := by
    by_contra h
    have h := (mul_cube_pos_iff c.1 t₀).2 (not_le.1 h)
    rw [cube_point, time_point] at h1
    linarith
  refine ⟨fun u => (((c.2 : ℤ) : ℝ) * u / 16, t₀ * (1 - u) - ((c.1 : ℤ) : ℝ) * u / 4), ?_, ?_⟩
  · refine (Continuous.tendsto' (by fun_prop) 0 _ ?_).mono_left nhdsWithin_le_nhds
    simp
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with u ⟨hu0, hu1⟩
    have h3 := mul_nonneg (neg_nonneg.2 h1) (sub_nonneg.2 hu1.le)
    have h4 := mul_nonneg (sub_nonneg.2 h2.1) (sub_nonneg.2 hu1.le)
    have h5 := mul_nonneg (sub_nonneg.2 h2.2) (sub_nonneg.2 hu1.le)
    rcases c with ⟨σ, ρ⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rcases Int.units_eq_one_or σ with rfl | rfl <;>
      rcases Int.units_eq_one_or ρ with rfl | rfl <;> push_cast at h3 ⊢ <;> linarith

/-- No regular level set of a smooth function contains a part of the surface near a cusp or near the
flip. -/
theorem fderiv_eq_zero {h : (Fin 3 → ℝ) → ℝ} {c : ℤˣ × ℤˣ} {t₀ : ℝ}
    (hh : ContDiffAt ℝ 2 h (point 0 t₀)) (hc : point 0 t₀ ∈ closure (sheet c))
    (h0 : ∀ᶠ z in 𝓝 (point 0 t₀), z ∈ sheet c → h z = 0) : fderiv ℝ h (point 0 t₀) = 0 := by
  have hgood : ∀ᶠ y in 𝓝 (point 0 t₀), ∀ᶠ z in 𝓝 y,
      ContDiffAt ℝ 2 h z ∧ ∀ᶠ z' in 𝓝 z, z' ∈ sheet c → h z' = 0 :=
    ((hh.eventually (by simp)).and h0.eventually_nhds).eventually_nhds
  have hh1 := hh.fderiv_right (m := 1) (by norm_num)
  have hD := hh1.continuousAt
  have hD' := (hh1.fderiv_right (m := 0) (by norm_num)).continuousAt
  obtain ⟨γ, hγ, hγc⟩ := exists_path hc
  have hP := (continuous_point.tendsto (0, t₀)).comp hγ
  have hT : Tendsto (fun u => tangent (γ u).1 (γ u).2) (𝓝[>] 0) (𝓝 (tangent 0 t₀)) :=
    (continuous_tangent.tendsto (0, t₀)).comp hγ
  have hW : Tendsto (fun u => (![0, 3 * (γ u).1 ^ 2, 1] : Fin 3 → ℝ)) (𝓝[>] 0)
      (𝓝 ![0, 3 * 0 ^ 2, 1]) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    fin_cases i
    exacts [tendsto_const_nhds, (((continuous_fst.tendsto _).comp hγ).pow 2).const_mul 3,
      tendsto_const_nhds]
  have hev := (hP.eventually hgood).and hγc
  have h1 : fderiv ℝ h (point 0 t₀) (tangent 0 t₀) = 0 := by
    refine tendsto_nhds_unique_of_eventuallyEq (tendsto_clm_apply (hD.tendsto.comp hP) hT)
      tendsto_const_nhds ?_
    filter_upwards [hev] with u hu
    exact (fderiv_tangent hu.2 (hu.1.self_of_nhds.1.differentiableAt (by norm_num))
      hu.1.self_of_nhds.2).1
  have h2 : fderiv ℝ h (point 0 t₀) ![0, 3 * 0 ^ 2, 1] = 0 := by
    refine tendsto_nhds_unique_of_eventuallyEq (tendsto_clm_apply (hD.tendsto.comp hP) hW)
      tendsto_const_nhds ?_
    filter_upwards [hev] with u hu
    exact (fderiv_tangent hu.2 (hu.1.self_of_nhds.1.differentiableAt (by norm_num))
      hu.1.self_of_nhds.2).2
  have h3 : fderiv ℝ h (point 0 t₀) ![0, -3, 0] = 0 := by
    have h4 : Tendsto (fun u => -(2 * (γ u).1 * fderiv ℝ (fderiv ℝ h) (point (γ u).1 (γ u).2)
        (tangent (γ u).1 (γ u).2) (tangent (γ u).1 (γ u).2))) (𝓝[>] 0) (𝓝 0) := by
      have h5 := ((((continuous_fst.tendsto _).comp hγ).const_mul 2).mul
        (tendsto_clm_apply (tendsto_clm_apply (hD'.tendsto.comp hP) hT) hT)).neg
      simpa using h5
    refine tendsto_nhds_unique_of_eventuallyEq
      (tendsto_clm_apply (hD.tendsto.comp hP) tendsto_const_nhds) h4 ?_
    filter_upwards [hev] with u hu using fderiv_cross hu.2 hu.1
  ext v
  have e : v = v 0 • tangent 0 t₀ + ((3 * t₀ * v 0 - v 1) / 3) • ![0, -3, 0] +
      v 2 • ![0, 3 * 0 ^ 2, 1] := by
    funext i
    fin_cases i <;> simp [tangent]
    ring
  rw [e, map_add, map_add, map_smul, map_smul, map_smul, h1, h2, h3]
  simp

/-- A 2D Morse point at a time of the sign `ρ`. -/
def morsePoint (ρ : ℤˣ) : Fin 3 → ℝ := point (((ρ : ℤ) : ℝ) / 4) (((ρ : ℤ) : ℝ) / 4)

theorem morsePoint_mem (ρ : ℤˣ) : morsePoint ρ ∈ slab := by
  refine mem_slab_iff.2 ?_
  rw [morsePoint, time_point]
  rcases Int.units_eq_one_or ρ with rfl | rfl <;> norm_num

/-- Two parts of the surface come up to a 2D Morse point. -/
theorem morsePoint_mem_closure (σ ρ : ℤˣ) : morsePoint ρ ∈ closure (sheet (σ, ρ)) := by
  have h : Tendsto (fun s : ℝ => point (((ρ : ℤ) : ℝ) / 4 + ((σ : ℤ) : ℝ) * s) (((ρ : ℤ) : ℝ) / 4))
      (𝓝[>] 0) (𝓝 (morsePoint ρ)) := by
    refine ((continuous_point.comp (by fun_prop : Continuous fun s : ℝ =>
      (((ρ : ℤ) : ℝ) / 4 + ((σ : ℤ) : ℝ) * s, ((ρ : ℤ) : ℝ) / 4))).tendsto' 0 _ ?_).mono_left
        nhdsWithin_le_nhds
    simp [morsePoint]
  refine mem_closure_of_tendsto h ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with s ⟨hs, hs'⟩
  refine ⟨point_mem_face_iff.2 ?_, mem_slab_iff.2 ?_⟩
  · rcases Int.units_eq_one_or σ with rfl | rfl <;> rcases Int.units_eq_one_or ρ with rfl | rfl <;>
      constructor <;> push_cast <;> linarith
  · rw [time_point]
    rcases Int.units_eq_one_or ρ with rfl | rfl <;> norm_num

theorem contDiff_depth : ContDiff ℝ ∞ depth := by
  have hc (i : Fin 3) : ContDiff ℝ ∞ fun y : Fin 3 → ℝ => y i := contDiff_apply ℝ ℝ i
  exact (contDiff_const.mul ((hc 0).pow 3)).sub
    ((((contDiff_const.mul contDiff_time).mul (hc 0)).sub (hc 1)).pow 2)

/-- The surface is smooth at the 2D Morse points. -/
theorem fderiv_depth_ne_zero (ρ : ℤˣ) : fderiv ℝ depth (morsePoint ρ) ≠ 0 := by
  intro h0
  set p := morsePoint ρ with hp
  have hl : HasDerivAt (fun s : ℝ => p + s • (Pi.single 1 1 : Fin 3 → ℝ)) (Pi.single 1 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single 1 1 : Fin 3 → ℝ)).const_add p
  have hd : HasFDerivAt depth (fderiv ℝ depth p) (p + (0 : ℝ) • (Pi.single 1 1 : Fin 3 → ℝ)) := by
    simpa using (contDiff_depth.differentiable (by simp) p).hasFDerivAt
  have h1 := hd.comp_hasDerivAt (0 : ℝ) hl
  rw [h0] at h1
  have h2 := ((((hasDerivAt_id (0 : ℝ)).const_sub (cube p)).fun_pow 2).const_sub (4 * p 0 ^ 3))
  have e : (depth ∘ fun s : ℝ => p + s • (Pi.single 1 1 : Fin 3 → ℝ)) =
      fun s => 4 * p 0 ^ 3 - (cube p - id s) ^ 2 := by
    funext s
    simp [depth, cube, time]
    ring
  rw [e] at h1
  have h3 := h1.unique h2
  rw [hp, morsePoint, cube_point] at h3
  have h4 := cast_ne_zero ρ
  simp [h4] at h3

end ComplementaryLemmas.CuspFlip
