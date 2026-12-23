/-
Sweeping an arc with linear height over a half-plane inside an open disc.
-/
import Canon.Bridge.Proofs.Export.Skein.ReturningArc.Disc
import Canon.Lemmas.Skein.TangleStack
import Canon.Lemmas.Skein.Wall.Basic
import Canon.Other.Proofs.Lemmas.Manifold.OpensDifferential
import Canon.Other.Proofs.Lemmas.Skein.StatedSpanning.EdgeChartInside
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The sweep of an arc over a plane

An immersed arc with inner points in a plane `D` of the interior, a linear height and vertical
framing moves, as a family of germs of tangles with fixed ends, into the range of a half-plane
through its ends whose inner points lie in `D`.  The heights separate the points of the core, so
the shadow may be any homotopy; the framing leans over where the shadow is interpolated.

## Main statement

* `Export.exists_germFamily_sweep`: the family.
-/

noncomputable section

open Set Function Topology Filter Module
open scoped Manifold ContDiff

namespace Export

/-- The quarter turn of the plane. -/
def planeQuarterTurn : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[-v 1, v 0]
      map_add' := fun v w => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c v => by ext i; fin_cases i <;> simp }

/-- A vector and its quarter turn are independent. -/
theorem eq_zero_of_smul_add_smul_planeQuarterTurn {w : EuclideanSpace ℝ (Fin 2)} (hw : w ≠ 0)
    {a b : ℝ} (h : a • w + b • planeQuarterTurn w = 0) : a = 0 ∧ b = 0 := by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  simp [planeQuarterTurn] at h0 h1
  have hpos : 0 < w 0 ^ 2 + w 1 ^ 2 := by
    by_contra hn
    refine hw (PiLp.ext fun i => ?_)
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
  have ha : a * (w 0 ^ 2 + w 1 ^ 2) = 0 := by linear_combination w 0 * h0 + w 1 * h1
  have hb : b * (w 0 ^ 2 + w 1 ^ 2) = 0 := by linear_combination w 0 * h1 - w 1 * h0
  exact ⟨(mul_eq_zero.1 ha).resolve_right hpos.ne', (mul_eq_zero.1 hb).resolve_right hpos.ne'⟩

/-- One within `δ` of the ends of the unit interval, zero outside the distance `2 δ`. -/
def endsBump (δ t : ℝ) : ℝ :=
  1 - Real.smoothTransition ((t - δ) / δ) * Real.smoothTransition ((1 - t - δ) / δ)

/-- The bump at the ends is smooth. -/
theorem contDiff_endsBump (δ : ℝ) : ContDiff ℝ ∞ (endsBump δ) :=
  contDiff_const.sub ((Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const δ)).mul (Real.smoothTransition.contDiff.comp
      (((contDiff_const.sub contDiff_id).sub contDiff_const).div_const δ)))

/-- The bump at the ends lies between zero and one. -/
theorem endsBump_mem (δ t : ℝ) : endsBump δ t ∈ Icc (0 : ℝ) 1 := by
  have h := Real.smoothTransition.nonneg ((t - δ) / δ)
  have h' := Real.smoothTransition.le_one ((t - δ) / δ)
  have k := Real.smoothTransition.nonneg ((1 - t - δ) / δ)
  have k' := Real.smoothTransition.le_one ((1 - t - δ) / δ)
  constructor <;> simp only [endsBump] <;> nlinarith

/-- The bump is one near the ends. -/
theorem endsBump_eq_one {δ t : ℝ} (hδ : 0 < δ) (h : t ≤ δ ∨ 1 - δ ≤ t) : endsBump δ t = 1 := by
  rcases h with h | h
  · simp [endsBump, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) hδ.le)]
  · simp [endsBump, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (show 1 - t - δ ≤ 0 by linarith) hδ.le)]

/-- The bump vanishes away from the ends. -/
theorem endsBump_eq_zero {δ t : ℝ} (hδ : 0 < δ) (h : 2 * δ ≤ t) (h' : t ≤ 1 - 2 * δ) :
    endsBump δ t = 0 := by
  rw [endsBump, Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 (by linarith)),
    Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 (by linarith))]
  ring

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] {o : Manifold.Orientation (𝓡∂ 2) F}

omit [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] in
/-- The map with vertical transversals over an immersed curve has injective differential. -/
theorem injective_mfderivWithin_curveMap {x : ℝ → F}
    (hx : ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ x (Icc 0 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hxv : mfderivWithin 𝓘(ℝ) (𝓡∂ 2) x (Icc 0 1) t (1 : ℝ) ≠ 0) (h₀ Δ : ℝ) :
    Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ))
      (fun p : ℝ × ℝ => (x p.1, h₀ + p.1 * Δ + p.2)) (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0)) := by
  have hfst : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (Prod.fst : ℝ × ℝ → ℝ)
      (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0) (ContinuousLinearMap.fst ℝ ℝ ℝ) :=
    hasFDerivAt_fst.hasMFDerivAt.hasMFDerivWithinAt
  have hx' : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 2) x (Icc 0 1) t :=
    (hx t ht).mdifferentiableWithinAt (by simp)
  have hD1 := HasMFDerivWithinAt.comp (f := Prod.fst) (g := x) (t, (0 : ℝ))
    hx'.hasMFDerivWithinAt hfst fun p hp => hp.1
  have hD2 : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (fun p : ℝ × ℝ => h₀ + p.1 * Δ + p.2)
      (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0)
      (Δ • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) :=
    ((((hasFDerivAt_fst (𝕜 := ℝ) (p := (t, (0 : ℝ)))).mul_const Δ).const_add
      h₀).add hasFDerivAt_snd).hasMFDerivAt.hasMFDerivWithinAt
  have hD : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ))
      (fun p : ℝ × ℝ => (x p.1, h₀ + p.1 * Δ + p.2)) (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0) _ :=
    hD1.prodMk hD2
  rw [hD.mfderivWithin
    ((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ _
      ⟨ht, trivial⟩).uniqueMDiffWithinAt]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  obtain ⟨a, c⟩ := v
  have h1 : mfderivWithin 𝓘(ℝ) (𝓡∂ 2) x (Icc 0 1) t a = 0 := congrArg Prod.fst hv
  have h2 : Δ • a + c = 0 := congrArg Prod.snd hv
  have ha : a = 0 := by
    have e' : mfderivWithin 𝓘(ℝ) (𝓡∂ 2) x (Icc 0 1) t a =
        (a : ℝ) • mfderivWithin 𝓘(ℝ) (𝓡∂ 2) x (Icc 0 1) t (1 : ℝ) := by
      conv_lhs => rw [show (a : ℝ) = (a : ℝ) • (1 : ℝ) from (mul_one a).symm]
      exact map_smul _ a (1 : ℝ)
    exact (smul_eq_zero.1 (e'.symm.trans h1)).resolve_right hxv
  subst ha
  exact Prod.ext rfl (show c = (0 : ℝ) by simpa using h2)

omit [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] in
/-- A map over plane coordinates, with transversals leaning by `α`, has injective differential
where its two velocities are independent. -/
theorem injective_mfderivWithin_planeMap {Φv : EuclideanSpace ℝ (Fin 2) → F}
    {z ν : ℝ → EuclideanSpace ℝ (Fin 2)} {α β : ℝ → ℝ} {h₀ Δ t : ℝ}
    (hΦs : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) Φv (z t))
    (hΦd : Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) Φv (z t)))
    (hz : DifferentiableAt ℝ z t) (hν : DifferentiableAt ℝ ν t) (hα : DifferentiableAt ℝ α t)
    (hβ : DifferentiableAt ℝ β t) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : ∀ a c : ℝ, a • deriv z t + (c * α t) • ν t = 0 → a * Δ + c * β t = 0 → a = 0 ∧ c = 0) :
    Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ))
      (fun p : ℝ × ℝ => (Φv (z p.1 + (p.2 * α p.1) • ν p.1), h₀ + p.1 * Δ + p.2 * β p.1))
      (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0)) := by
  have hf1 : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) (t, 0) :=
    hasFDerivAt_fst
  have hz' : HasFDerivAt (fun p : ℝ × ℝ => z p.1) _ (t, 0) :=
    HasFDerivAt.comp (t, (0 : ℝ)) (g := z) hz.hasDerivAt.hasFDerivAt hf1
  have hν' : HasFDerivAt (fun p : ℝ × ℝ => ν p.1) _ (t, 0) :=
    HasFDerivAt.comp (t, (0 : ℝ)) (g := ν) hν.hasDerivAt.hasFDerivAt hf1
  have hα' : HasFDerivAt (fun p : ℝ × ℝ => α p.1) _ (t, 0) :=
    HasFDerivAt.comp (t, (0 : ℝ)) (g := α) hα.hasDerivAt.hasFDerivAt hf1
  obtain ⟨Lp, hp, hLp⟩ : ∃ L, HasFDerivAt (fun p : ℝ × ℝ => z p.1 + (p.2 * α p.1) • ν p.1) L
      (t, 0) ∧ ∀ a c : ℝ, L (a, c) = a • deriv z t + (c * α t) • ν t :=
    ⟨_, hz'.add ((hasFDerivAt_snd.mul hα').smul hν'), fun a c => by simp [mul_comm]⟩
  obtain ⟨Lq, hq, hLq⟩ : ∃ L, HasFDerivAt (fun p : ℝ × ℝ => h₀ + p.1 * Δ + p.2 * β p.1) L
      (t, 0) ∧ ∀ a c : ℝ, L (a, c) = Δ * a + β t * c :=
    ⟨_, ((hf1.mul_const Δ).const_add h₀).add (hasFDerivAt_snd.mul
      (HasDerivAt.comp_hasFDerivAt (f := Prod.fst) (t, (0 : ℝ)) hβ.hasDerivAt hf1)),
      fun a c => by simp⟩
  have hD1 := (show MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) Φv
    (z t + ((0 : ℝ) * α t) • ν t) by simpa using hΦs).hasMFDerivAt.comp (t, (0 : ℝ))
      hp.hasMFDerivAt
  have hd := ((hD1.prodMk hq.hasMFDerivAt).hasMFDerivWithinAt
    (s := Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))).mfderivWithin
      ((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ _
        ⟨ht, trivial⟩).uniqueMDiffWithinAt
  refine fun v w hvw => ?_
  have hvw' := (congrFun (congrArg DFunLike.coe hd.symm) v).trans
    (hvw.trans (congrFun (congrArg DFunLike.coe hd) w))
  obtain ⟨a, c⟩ := v
  obtain ⟨a', c'⟩ := w
  have e0 : z t + ((0 : ℝ) * α t) • ν t = z t := by simp
  have h1 := (e0.symm ▸ hΦd : Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) Φv
    (z t + ((0 : ℝ) * α t) • ν t))) (congrArg Prod.fst hvw')
  have h2 : Δ * a + β t * c = Δ * a' + β t * c' := by
    have h2 : Lq (a, c) = Lq (a', c') := congrArg Prod.snd hvw'
    rwa [hLq, hLq] at h2
  have h1' : a • deriv z t + (c * α t) • ν t = a' • deriv z t + (c' * α t) • ν t := by
    have h1' : Lp (a, c) = Lp (a', c') := h1
    rwa [hLp, hLp] at h1'
  obtain ⟨ha, hc⟩ := h (a - a') (c - c') (by
    rw [sub_smul, sub_mul, sub_smul, ← sub_eq_zero.2 h1']
    abel) (by linear_combination h2)
  exact Prod.ext (sub_eq_zero.1 ha) (sub_eq_zero.1 hc)

omit [T2Space F] in
/-- A smooth curve that starts as the given arc near both ends, runs over the inner points of the
half-plane in between and stays in its range. -/
theorem exists_target {f : EuclideanHalfSpace 2 → F}
    (hf : Canon.Skein.IsPositiveHalfPlaneChart o.toOther f) {x : ℝ → F}
    (hx : ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ x (Icc 0 1))
    (hxb : ∀ t ∈ Icc (0 : ℝ) 1, (x t ∈ (𝓡∂ 2).boundary F ↔ t = 0 ∨ t = 1))
    (hx0 : x 0 ∈ range f) (hx1 : x 1 ∈ range f) :
    ∃ (y : ℝ → F) (δ : ℝ), 0 < δ ∧ δ < 1 / 2 ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ) (𝓡∂ 2) ∞ y t ∧
        ∃ p : EuclideanHalfSpace 2, 0 < p.1 0 ∧ f p = y t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, t ≤ 2 * δ ∨ 1 - 2 * δ ≤ t → y t = x t := by
  obtain ⟨δ, hδ, hδ', hzone⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      t < 5 * δ ∨ 1 - 5 * δ < t → x t ∈ range f := by
    have hev : ∀ t₀ : ℝ, t₀ ∈ Icc (0 : ℝ) 1 → x t₀ ∈ range f →
        ∃ r > 0, ∀ t ∈ Icc (0 : ℝ) 1, |t - t₀| < r → x t ∈ range f := fun t₀ ht h => by
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1
        ((hx.continuousOn t₀ ht).preimage_mem_nhdsWithin (hf.1.isOpen_range.mem_nhds h))
      exact ⟨r, hr, fun t ht' hd => hball ⟨by rwa [Metric.mem_ball, Real.dist_eq], ht'⟩⟩
    obtain ⟨r, hr, hr'⟩ := hev 0 (by simp) hx0
    obtain ⟨q, hq, hq'⟩ := hev 1 (by simp) hx1
    refine ⟨min (min r q) 1 / 5, by positivity,
      by have := min_le_right (min r q) (1 : ℝ); linarith, fun t ht h => ?_⟩
    have := min_le_left (min r q) (1 : ℝ)
    have := min_le_left r q
    have := min_le_right r q
    rcases h with h | h
    · exact hr' t ht (by rw [sub_zero, abs_of_nonneg ht.1]; linarith)
    · exact hq' t ht (by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht.2)]; linarith)
  set b : ℝ → ℝ := endsBump (2 * δ) with hbdef
  set m : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  set crd : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => (invFun f (x t)).1 with hcrd
  set C : ℝ → EuclideanSpace ℝ (Fin 2) := fun t =>
    if b t = 0 then m else b t • crd t + (1 - b t) • m with hCdef
  have hb0 : ∀ t ∈ Icc (0 : ℝ) 1, b t ≠ 0 → x t ∈ range f := fun t ht h => hzone t ht (by
    by_contra hn
    rw [not_or, not_lt, not_lt] at hn
    exact h (endsBump_eq_zero (by positivity) (by linarith [hn.1]) (by linarith [hn.2])))
  have hC0 : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < C t 0 := fun t ht => by
    simp only [hCdef]
    split_ifs with h
    · simp [m]
    · obtain ⟨p, hp⟩ := hb0 t (Ioo_subset_Icc_self ht) h
      have hp0 : 0 < crd t 0 := by
        simp only [hcrd, ← hp, leftInverse_invFun hf.1.injective p]
        refine (p.2 : 0 ≤ p.1 0).lt_of_ne fun h0 => ?_
        rcases (hxb t (Ioo_subset_Icc_self ht)).1 (hp ▸ hf.isBoundaryPoint h0.symm) with rfl | rfl
        exacts [lt_irrefl _ ht.1, lt_irrefl _ ht.2]
      have := endsBump_mem (2 * δ) t
      have hb' : 0 < b t := this.1.lt_of_ne (Ne.symm h)
      simp [m]
      nlinarith [mul_pos hb' hp0, this.2]
  refine ⟨fun t => f ((𝓡∂ 2).symm (C t)), δ, hδ, hδ',
    fun t ht => ⟨?_, (𝓡∂ 2).symm (C t), ?_, rfl⟩, fun t ht h => ?_⟩
  · have hCt : ContDiffAt ℝ ∞ C t := by
      by_cases hr : x t ∈ range f
      · obtain ⟨p, hp⟩ := hr
        have hc : ContDiffAt ℝ ∞ crd t := contMDiffAt_iff_contDiffAt.1
          (((𝓡∂ 2).contMDiff.contMDiffAt).comp t ((hp ▸ hf.contMDiffAt_invFun p).comp t
            (hx.contMDiffAt (Icc_mem_nhds ht.1 ht.2))))
        refine (((contDiff_endsBump (2 * δ)).contDiffAt.smul hc).add
          (((contDiff_const (c := (1 : ℝ))).sub (contDiff_endsBump (2 * δ))).contDiffAt.smul
            (contDiffAt_const (c := m)))).congr_of_eventuallyEq ?_
        refine Eventually.of_forall fun u => ?_
        simp only [hCdef]
        split_ifs with h
        · simp only [hbdef] at h
          simp [h, m]
        · rfl
      · refine (contDiffAt_const (c := m)).congr_of_eventuallyEq ?_
        have hn : 5 * δ ≤ t ∧ t ≤ 1 - 5 * δ := by
          by_contra hn
          rw [not_and_or, not_le, not_le] at hn
          exact hr (hzone t (Ioo_subset_Icc_self ht) hn)
        filter_upwards [Ioo_mem_nhds (show 4 * δ < t by linarith)
          (show t < 1 - 4 * δ by linarith)] with u hu
        exact if_pos (endsBump_eq_zero (by positivity) (by linarith [hu.1]) (by linarith [hu.2]))
    have hmem : range (𝓡∂ 2) ∈ 𝓝 (C t) := by
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact mem_of_superset ((isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).mem_nhds
        (hC0 t ht)) fun v (hv : 0 < v 0) => hv.le
    exact hf.2.1.contMDiffAt.comp t
      ((((𝓡∂ 2).contMDiffOn_symm (n := ∞)).contMDiffAt hmem).comp t hCt.contMDiffAt)
  · show 0 < ((𝓡∂ 2) ((𝓡∂ 2).symm (C t))) 0
    rw [(𝓡∂ 2).right_inv (by rw [range_modelWithCornersEuclideanHalfSpace]; exact (hC0 t ht).le)]
    exact hC0 t ht
  · have h1 : b t = 1 := endsBump_eq_one (by positivity) h
    obtain ⟨p, hp⟩ := hb0 t ht (by rw [h1]; exact one_ne_zero)
    have : C t = p.1 := by
      simp only [hCdef, h1, if_neg one_ne_zero, one_smul, sub_self, zero_smul, add_zero, hcrd,
        ← hp, leftInverse_invFun hf.1.injective p]
    show f ((𝓡∂ 2).symm (C t)) = x t
    rw [this, ← hp]
    exact congrArg f ((𝓡∂ 2).left_inv p)

omit [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] in
/-- An open plane has coordinates: a local diffeomorphism onto it with a smooth inverse. -/
theorem exists_planeCoordinates {D : TopologicalSpace.Opens F}
    (Φ : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) (EuclideanSpace ℝ (Fin 2)) D ∞) :
    ∃ (Φv : EuclideanSpace ℝ (Fin 2) → F) (Ψ : F → EuclideanSpace ℝ (Fin 2)),
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ Φv ∧
      (∀ v, Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) Φv v)) ∧
      (∀ v, (𝓡∂ 2).IsInteriorPoint (Φv v)) ∧ (∀ v, Φv v ∈ D) ∧ (∀ z ∈ D, Φv (Ψ z) = z) ∧
      ∀ z ∈ D, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ Ψ z := by
  classical
  set Φv : EuclideanSpace ℝ (Fin 2) → F := fun v => (Φ v : F) with hΦv
  have hΦs : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ Φv :=
    contMDiff_subtype_val.comp Φ.contMDiff
  have hΦd : ∀ v, Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) Φv v) := fun v => by
    have e := mfderiv_comp v ((contMDiff_subtype_val (I := 𝓡∂ 2) (U := D) (n := ∞) (Φ v))
      |>.mdifferentiableAt (by simp)) (Φ.contMDiff.mdifferentiableAt (by simp) (x := v))
    rw [show Φv = Subtype.val ∘ Φ from rfl, e, Canon.mfderiv_subtypeVal_opens]
    exact (Φ.mfderivToContinuousLinearEquiv (by simp) v).injective
  have hΦi : ∀ v, (𝓡∂ 2).IsInteriorPoint (Φv v) := fun v =>
    Canon.isInteriorPoint_of_homeomorph_plane ⟨Φ.toHomeomorph.symm⟩ (Φ v).2
  set Ψ : F → EuclideanSpace ℝ (Fin 2) := fun z =>
    if h : z ∈ D then Φ.symm ⟨z, h⟩ else 0 with hΨ
  have hΨv : ∀ z ∈ D, Φv (Ψ z) = z := fun z hz => by
    simp only [hΦv, hΨ, dif_pos hz, Φ.apply_symm_apply]
  have hΨs : ∀ z ∈ D, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ Ψ z := fun z hz =>
    (contMDiffAt_subtype_iff (U := D) (f := Ψ) (x := ⟨z, hz⟩)).1
      ((show (fun w : D => Ψ w) = Φ.symm from funext fun w => by
        simp only [hΨ, dif_pos w.2]) ▸ Φ.symm.contMDiff.contMDiffAt)
  exact ⟨Φv, Ψ, hΦs, hΦd, hΦi, fun v => (Φ v).2, hΨv, hΨs⟩

omit [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] in
/-- A map over plane coordinates is smooth where its parts are. -/
theorem contMDiffAt_planeMap {Φv : EuclideanSpace ℝ (Fin 2) → F}
    (hΦs : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ Φv)
    {xt yt ν : ℝ → EuclideanSpace ℝ (Fin 2)} {q : ℝ × ℝ × ℝ}
    (hxt : ContDiffAt ℝ ∞ xt q.2.1) (hyt : ContDiffAt ℝ ∞ yt q.2.1)
    (hν : ContDiffAt ℝ ∞ ν q.2.1) {r₁ r₂ e : ℝ → ℝ} (h1 : ContDiff ℝ ∞ r₁)
    (h2 : ContDiff ℝ ∞ r₂) (he : ContDiff ℝ ∞ e) (h₀ Δ : ℝ) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ)) ∞ (fun w : ℝ × ℝ × ℝ =>
      (Φv (((1 - r₂ w.1) • xt w.2.1 + r₂ w.1 • yt w.2.1) +
        (w.2.2 * (r₁ w.1 * (1 - e w.2.1))) • ν w.2.1),
      h₀ + w.2.1 * Δ + w.2.2 * (1 - r₁ w.1 + r₁ w.1 * e w.2.1))) q := by
  have hT : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ × ℝ => w.2.1) q := by fun_prop
  have hX : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ × ℝ => xt w.2.1) q :=
    ContDiffAt.comp (g := xt) q hxt hT
  have hY : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ × ℝ => yt w.2.1) q :=
    ContDiffAt.comp (g := yt) q hyt hT
  have hN : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ × ℝ => ν w.2.1) q := ContDiffAt.comp (g := ν) q hν hT
  have hin : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ × ℝ =>
      ((1 - r₂ w.1) • xt w.2.1 + r₂ w.1 • yt w.2.1) +
        (w.2.2 * (r₁ w.1 * (1 - e w.2.1))) • ν w.2.1) q := by fun_prop
  have hh : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ) ∞
      fun w : ℝ × ℝ × ℝ => h₀ + w.2.1 * Δ + w.2.2 * (1 - r₁ w.1 + r₁ w.1 * e w.2.1) :=
    contMDiff_iff_contDiff.2 (by fun_prop)
  exact (ContMDiffAt.comp (g := Φv) q (hΦs _) hin.contMDiffAt).prodMk (hh q)

omit [T2Space F] in
/-- **The sweep.**  The family has constant ends and its cores end in the range of the
half-plane. -/
theorem exists_germFamily_sweep {D : TopologicalSpace.Opens F}
    (Φ : Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) (EuclideanSpace ℝ (Fin 2)) D ∞)
    {f : EuclideanHalfSpace 2 → F} (hf : Canon.Skein.IsPositiveHalfPlaneChart o.toOther f)
    (hfD : ∀ p : EuclideanHalfSpace 2, 0 < p.1 0 → f p ∈ D) {x : ℝ → F}
    (hx : ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ x (Icc 0 1))
    (hxb : ∀ t ∈ Icc (0 : ℝ) 1, (x t ∈ (𝓡∂ 2).boundary F ↔ t = 0 ∨ t = 1))
    (hxv : ∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ) (𝓡∂ 2) x (Icc 0 1) t (1 : ℝ) ≠ 0)
    (hxD : ∀ t ∈ Ioo (0 : ℝ) 1, x t ∈ D) (hx0 : x 0 ∈ range f) (hx1 : x 1 ∈ range f)
    {h₀ h₁ : ℝ} (hh : h₀ ≠ h₁) :
    ∃ A : ℝ → ℝ × ℝ → F × ℝ,
      Skein.KRel.IsTangleGermFamily (𝓡∂ 2) ((𝓡∂ 2).boundary F)
        (fun _ (i : Fin 0) => i.elim0) (fun u (_ : Fin 1) => A u) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ s, A 0 (t, s) = (x t, h₀ + t * (h₁ - h₀) + s)) ∧
      (∀ u t s, t = 0 ∨ t = 1 → A u (t, s) = (x t, h₀ + t * (h₁ - h₀) + s)) ∧
      (∀ u, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, (A u (t, s)).1 = x t ∨ (A u (t, s)).1 ∈ D) ∧
      (∀ u t, (A u (t, 0)).2 = h₀ + t * (h₁ - h₀)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (A 1 (t, 0)).1 ∈ range f := by
  classical
  obtain ⟨y, δ, hδ, hδ', hy, hyx⟩ := exists_target hf hx hxb hx0 hx1
  have hyD : ∀ t ∈ Ioo (0 : ℝ) 1, y t ∈ D := fun t ht => by
    obtain ⟨p, hp, e⟩ := (hy t ht).2
    exact e ▸ hfD p hp
  set Δ := h₁ - h₀ with hΔdef
  have hΔ : Δ ≠ 0 := sub_ne_zero.2 hh.symm
  obtain ⟨Φv, Ψ, hΦs, hΦd, hΦi, hΦD, hΨv, hΨs⟩ := exists_planeCoordinates Φ
  -- the coordinates of the arc and of the target
  set xt : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => Ψ (x t) with hxt
  set yt : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => Ψ (y t) with hyt
  have hxts : ∀ t ∈ Ioo (0 : ℝ) 1, ContDiffAt ℝ ∞ xt t := fun t ht =>
    contMDiffAt_iff_contDiffAt.1
      ((hΨs _ (hxD t ht)).comp t (hx.contMDiffAt (Icc_mem_nhds ht.1 ht.2)))
  have hyts : ∀ t ∈ Ioo (0 : ℝ) 1, ContDiffAt ℝ ∞ yt t := fun t ht =>
    contMDiffAt_iff_contDiffAt.1 ((hΨs _ (hyD t ht)).comp t (hy t ht).1)
  set ν : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => planeQuarterTurn (deriv xt t) with hν
  have hνs : ∀ t ∈ Ioo (0 : ℝ) 1, ContDiffAt ℝ ∞ ν t := fun t ht => by
    have h0 : ContDiffOn ℝ ∞ xt (Ioo 0 1) := fun u hu => (hxts u hu).contDiffWithinAt
    exact planeQuarterTurn.contDiff.contDiffAt.comp t
      ((h0.deriv_of_isOpen isOpen_Ioo (by simp)).contDiffAt (Ioo_mem_nhds ht.1 ht.2))
  have hxt' : ∀ t ∈ Ioo (0 : ℝ) 1, deriv xt t ≠ 0 := fun t ht h0 => by
    refine hxv t (Ioo_subset_Icc_self ht) ?_
    have hd := ((hxts t ht).differentiableAt (by simp)).hasDerivAt.hasFDerivAt.hasMFDerivAt
    have hc : HasMFDerivAt 𝓘(ℝ) (𝓡∂ 2) x t _ :=
      (((hΦs.mdifferentiableAt (by simp)).hasMFDerivAt.comp t hd).congr_of_eventuallyEq
        (by filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
            exact (hΨv _ (hxD u hu)).symm))
    rw [mfderivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2), hc.mfderiv]
    exact (congrArg (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) Φv (xt t))
      (show (1 : ℝ) • deriv xt t = 0 by rw [one_smul, h0])).trans (map_zero _)
  -- the profiles
  set r₁ : ℝ → ℝ := fun u => Real.smoothTransition (2 * u) with hr₁
  set r₂ : ℝ → ℝ := fun u => Real.smoothTransition (2 * u - 1) with hr₂
  set e : ℝ → ℝ := endsBump δ with hedef
  set α : ℝ → ℝ → ℝ := fun u t => r₁ u * (1 - e t) with hα
  set β : ℝ → ℝ → ℝ := fun u t => 1 - r₁ u + r₁ u * e t with hβ
  set z : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun u t => (1 - r₂ u) • xt t + r₂ u • yt t with hz
  set A : ℝ → ℝ × ℝ → F × ℝ := fun u p =>
    (if p.1 ∈ Ioo (0 : ℝ) 1 then Φv (z u p.1 + (p.2 * α u p.1) • ν p.1) else x p.1,
      h₀ + p.1 * Δ + p.2 * β u p.1) with hA
  have he1 : ∀ t : ℝ, t ≤ δ ∨ 1 - δ ≤ t → e t = 1 := fun t h => endsBump_eq_one hδ h
  have hrest : ∀ u : ℝ, ∀ t ∈ Ioo (0 : ℝ) 1, e t ≠ 0 ∨ r₂ u = 0 → z u t = xt t :=
    fun u t ht h => by
      rcases h with h | h
      · have : y t = x t := hyx t (Ioo_subset_Icc_self ht) (by
          by_contra hn
          rw [not_or, not_le, not_le] at hn
          exact h (endsBump_eq_zero hδ hn.1.le hn.2.le))
        simp only [hz, hyt, this, ← add_smul, sub_add_cancel, one_smul, hxt]
      · simp [hz, h]
  have hends : ∀ u t s, t ∈ Icc (0 : ℝ) 1 → t ≤ δ ∨ 1 - δ ≤ t →
      A u (t, s) = (x t, h₀ + t * Δ + s) := fun u t s ht h => by
    simp only [hA, hα, hβ, he1 t h, sub_self, mul_zero, zero_smul, add_zero, mul_one,
      sub_add_cancel, Prod.mk.injEq, and_true]
    split_ifs with h'
    · rw [hrest u t h' (.inl (by rw [he1 t h]; exact one_ne_zero)), hxt, hΨv _ (hxD t h')]
    · rfl
  have hend : ∀ u t s, t = (0 : ℝ) ∨ t = 1 → A u (t, s) = (x t, h₀ + t * Δ + s) :=
    fun u t s h => hends u t s (by rcases h with rfl | rfl <;> simp)
      (by rcases h with rfl | rfl <;> [left; right] <;> linarith)
  have hinn : ∀ u t s, t ∈ Ioo (0 : ℝ) 1 → A u (t, s) =
      (Φv (z u t + (s * α u t) • ν t), h₀ + t * Δ + s * β u t) := fun u t s ht => by
    simp only [hA, if_pos ht]
  have hsmooth : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ)) ∞
      (fun q : ℝ × ℝ × ℝ => A q.1 q.2) (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) := by
    rintro ⟨u, t, s⟩ ⟨-, ht : t ∈ Icc (0 : ℝ) 1, -⟩
    by_cases hn : t < δ ∨ 1 - δ < t
    · have hT : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ) ∞ fun q : ℝ × ℝ × ℝ => q.2.1 :=
        contMDiff_iff_contDiff.2 (by fun_prop)
      have hH : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ) ∞
          fun q : ℝ × ℝ × ℝ => h₀ + q.2.1 * Δ + q.2.2 :=
        contMDiff_iff_contDiff.2 (by fun_prop)
      refine (((hx t ht).comp (u, t, s) (hT (u, t, s)).contMDiffWithinAt
        fun q hq => hq.2.1).prodMk (hH (u, t, s)).contMDiffWithinAt).congr_of_eventuallyEq ?_
          (hends u t s ht (hn.imp le_of_lt le_of_lt))
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        (((isOpen_Iio.union isOpen_Ioi).preimage (continuous_fst.comp continuous_snd)).mem_nhds
          (show t ∈ Iio δ ∪ Ioi (1 - δ) from hn))] with q hq hq'
      exact hends q.1 q.2.1 q.2.2 hq.2.1 (hq'.imp le_of_lt le_of_lt)
    · rw [not_or, not_lt, not_lt] at hn
      have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      refine ((contMDiffAt_planeMap (q := (u, t, s)) hΦs (hxts t ht') (hyts t ht') (hνs t ht')
        (Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ fun u : ℝ => 2 * u))
        (Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ fun u : ℝ => 2 * u - 1))
        (contDiff_endsBump δ) h₀ Δ).congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [(continuous_fst.comp continuous_snd).continuousAt.preimage_mem_nhds
        (Ioo_mem_nhds ht'.1 ht'.2)] with q hq
      exact hinn q.1 q.2.1 q.2.2 hq
  refine ⟨A, ⟨fun i => i.elim0, fun _ => hsmooth, fun u hu => ?_⟩, fun t ht s => ?_,
    hend, fun u t _ s => ?_, fun u t => by simp [hA], fun t ht => ?_⟩
  · -- the germs
    refine ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩, fun _ => ?_, fun _ t ht => ?_, fun _ _ t ht t' ht' h => ?_,
      fun i => i.elim0, fun _ t ht s => ?_, fun _ t ht s => ?_, fun _ t ht => ?_,
      fun _ _ t ht t' ht' _ h => ?_⟩
    · exact hsmooth.comp (contMDiff_iff_contDiff.2 (by fun_prop :
        ContDiff ℝ ∞ fun p : ℝ × ℝ => (u, p))).contMDiffOn fun q hq => ⟨trivial, hq⟩
    · by_cases hn : t < δ ∨ 1 - δ < t
      · have hev : A u =ᶠ[𝓝[Icc (0 : ℝ) 1 ×ˢ univ] (t, 0)]
            fun p => (x p.1, h₀ + p.1 * Δ + p.2) := by
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
            (((isOpen_Iio.union isOpen_Ioi).preimage continuous_fst).mem_nhds
              (show t ∈ Iio δ ∪ Ioi (1 - δ) from hn))] with p hp hp'
          exact hends u p.1 p.2 hp.1 (hp'.imp le_of_lt le_of_lt)
        rw [hev.mfderivWithin_eq (hends u t 0 ht (hn.imp le_of_lt le_of_lt))]
        exact injective_mfderivWithin_curveMap hx ht (hxv t ht) h₀ Δ
      · rw [not_or, not_lt, not_lt] at hn
        have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        have hev : A u =ᶠ[𝓝[Icc (0 : ℝ) 1 ×ˢ univ] (t, 0)] fun p =>
            (Φv (z u p.1 + (p.2 * α u p.1) • ν p.1), h₀ + p.1 * Δ + p.2 * β u p.1) := by
          filter_upwards [nhdsWithin_le_nhds (continuous_fst.continuousAt.preimage_mem_nhds
            (Ioo_mem_nhds ht'.1 ht'.2))] with p hp
          exact hinn u p.1 p.2 hp
        rw [hev.mfderivWithin_eq (hinn u t 0 ht')]
        refine injective_mfderivWithin_planeMap (hΦs.mdifferentiableAt (by simp)) (hΦd _)
          ((((hxts t ht').differentiableAt (by simp)).const_smul (1 - r₂ u)).add
            (((hyts t ht').differentiableAt (by simp)).const_smul (r₂ u)))
          ((hνs t ht').differentiableAt (by simp))
          (((contDiff_const.sub (contDiff_endsBump δ)).differentiable (by simp) t).const_mul _)
          ((((contDiff_endsBump δ).differentiable (by simp) t).const_mul _).const_add _) ht
          fun a c h1 h2 => ?_
        obtain hcase | ⟨he0, hr⟩ : (e t ≠ 0 ∨ r₂ u = 0) ∨ (e t = 0 ∧ r₁ u = 1) := by
          by_cases he0 : e t = 0
          · by_cases hu2 : 1 / 2 ≤ u
            · exact .inr ⟨he0, Real.smoothTransition.one_of_one_le (by linarith)⟩
            · exact .inl (.inr (Real.smoothTransition.zero_of_nonpos (by linarith)))
          · exact .inl (.inl he0)
        · have hzx : deriv (z u) t = deriv xt t := by
            refine Filter.EventuallyEq.deriv_eq ?_
            rcases hcase with hc | hc
            · filter_upwards [(contDiff_endsBump δ).continuous.continuousAt.eventually_ne hc,
                Ioo_mem_nhds ht'.1 ht'.2] with w hw hw'
              exact hrest u w hw' (.inl hw)
            · filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with w hw'
              exact hrest u w hw' (.inr hc)
          rw [hzx] at h1
          obtain ⟨rfl, hc⟩ := eq_zero_of_smul_add_smul_planeQuarterTurn (hxt' t ht') h1
          refine ⟨rfl, ?_⟩
          have hsum : α u t + β u t = 1 := by simp only [hα, hβ]; ring
          linear_combination hc + h2 - c * hsum
        · have hα1 : α u t = 1 := by simp [hα, he0, hr]
          have hβ0 : β u t = 0 := by simp [hβ, he0, hr]
          rw [hβ0, mul_zero, add_zero] at h2
          obtain rfl : a = 0 := (mul_eq_zero.1 h2).resolve_right hΔ
          refine ⟨rfl, ?_⟩
          rw [hα1, mul_one] at h1
          exact (eq_zero_of_smul_add_smul_planeQuarterTurn (hxt' t ht') (a := 0) (b := c)
            (by simpa [hν] using h1)).2
    · refine ⟨Subsingleton.elim _ _, ?_⟩
      have h' := congrArg Prod.snd h
      simp [hA] at h'
      exact h'.resolve_right hΔ
    · rw [Skein.TangleStack.mem_boundary_prod_real_iff]
      by_cases h : t ∈ Ioo (0 : ℝ) 1
      · simp only [hinn u t s h]
        refine ⟨fun hb => absurd hb ((𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left
          (hΦi _)), ?_⟩
        rintro (rfl | rfl)
        exacts [absurd h.1 (lt_irrefl _), absurd h.2 (lt_irrefl _)]
      · simp only [hA, if_neg h]
        exact hxb t ht
    · have hX : x t ∈ (𝓡∂ 2).boundary F :=
        (hxb t (by rcases ht with rfl | rfl <;> simp)).2 ht
      simp only [hend u t s ht, hend u t 0 ht]
      exact ⟨trivial, hX⟩
    · simp only [hend u t _ ht]
      simp
    · simp only [hend u t 0 ht, hend u t' 0 ht'] at h
      refine ⟨Subsingleton.elim _ _, ?_⟩
      simpa [hΔ] using h
  · by_cases h : t ∈ Ioo (0 : ℝ) 1
    · have h1 : r₁ 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
      have h2 : r₂ 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
      rw [hinn 0 t s h, hrest 0 t h (.inr h2)]
      simp [hα, hβ, h1, hxt, hΨv _ (hxD t h)]
    · exact hend 0 t s (by
        rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ‹t ∈ Icc (0 : ℝ) 1› with rfl | rfl | h'
        exacts [.inl rfl, .inr rfl, absurd h' h])
  · simp only [hA]
    split_ifs
    · exact .inr (hΦD _)
    · exact .inl rfl
  · by_cases h : t ∈ Ioo (0 : ℝ) 1
    · have hr : r₂ 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
      rw [hinn 1 t 0 h]
      obtain ⟨p, -, e'⟩ := (hy t h).2
      exact ⟨p, by simp [hz, hr, hyt, hΨv _ (hyD t h), e']⟩
    · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h'
      exacts [(hend 1 0 0 (.inl rfl)).symm ▸ hx0, (hend 1 1 0 (.inr rfl)).symm ▸ hx1,
        absurd h' h]

end Export

end
