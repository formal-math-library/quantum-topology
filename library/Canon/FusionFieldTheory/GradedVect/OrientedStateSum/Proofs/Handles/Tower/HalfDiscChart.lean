/-
The graph of a level of the tower near the critical point of a half disc.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.Domain
import Canon.Lemmas.Analysis.PlanePartials

/-!
# The chart of a half disc

Near the critical point `(x₀, y₀, 0)` of `x` on the level `c` of a half disc the level is the
graph `x = X (y, z)`, with `dX = 0` and `e X''` positive definite: differentiate
`T (X, y, z) = c` twice, use that `e ∂ₓ T < 0` and that `T (x₀, y, z) = z² / w + T (x₀, y, 0)`.

## Main results

* `FusionFieldTheory.Handles.Tower.exists_halfDisc_chart`: **the chart.**
-/

open Set Filter Surface.StandardModel
open scoped Topology ContDiff

noncomputable section

namespace FusionFieldTheory.Handles.Tower

variable {g : ℕ}

/-- The parameters `((y, z), x)` of a graph over the coordinates `(y, z)` as points of space. -/
def graphPoint : (ℝ × ℝ) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ((EuclideanSpace.equiv (Fin 3) ℝ).symm : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
    (ContinuousLinearMap.pi ![.snd ℝ (ℝ × ℝ) ℝ,
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (.fst ℝ (ℝ × ℝ) ℝ),
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (.fst ℝ (ℝ × ℝ) ℝ)])

/-- The coordinates of a point of a graph. -/
theorem graphPoint_apply (u : (ℝ × ℝ) × ℝ) : graphPoint u = !₂[u.2, u.1.1, u.1.2] := by
  ext j
  fin_cases j <;> simp [graphPoint]

/-- The second derivative in the slice at a critical point of `x` on an upper bridge. -/
theorem hasDerivAt_slice {lam : Fin g → ℝ} (hlam : ∀ i, 0 ≤ lam i) {i : Fin g} {x y : ℝ}
    (hx : |x - centre g i| ≤ halfWidth g) (hy : halfWidth g < y) (v : ℝ × ℝ) :
    HasDerivAt (deriv fun t : ℝ => height g lam !₂[x, y + t * v.1, t * v.2])
      (v.1 ^ 2 * deriv (deriv fun s => height g lam !₂[x, s, 0]) y +
        2 * v.2 ^ 2 / (1 + lam i * bump g i x)) 0 := by
  let h : ℝ → ℝ := fun s => height g lam !₂[x, s, 0]
  have hh : ContDiff ℝ ∞ h :=
    (contDiff_height hlam).comp ((contDiff_piLp 2).2 fun j => by fin_cases j <;> simp <;> fun_prop)
  have hd : Differentiable ℝ h := hh.differentiable (by simp)
  have hd' : Differentiable ℝ (deriv h) :=
    (hh.deriv' (n := ∞)).differentiable (by simp)
  have hl : ∀ t : ℝ, HasDerivAt (fun t => y + t * v.1) v.1 t := fun t => by
    simpa using ((hasDerivAt_id t).mul_const v.1).const_add y
  have hq : ∀ᶠ t in 𝓝 (0 : ℝ), halfWidth g < y + t * v.1 :=
    continuousAt_const.eventually_lt
      (by fun_prop : Continuous fun t : ℝ => y + t * v.1).continuousAt (by simpa using hy)
  have heq : (fun t : ℝ => height g lam !₂[x, y + t * v.1, t * v.2]) =ᶠ[𝓝 0]
      fun t => t ^ 2 * (v.2 ^ 2 / (1 + lam i * bump g i x)) + h (y + t * v.1) := by
    filter_upwards [hq] with t ht
    simp [h, height, weight_eq_of_slab lam hx, cutoff_eq_one i ht.le]
    ring
  have hfirst : deriv (fun t : ℝ => t ^ 2 * (v.2 ^ 2 / (1 + lam i * bump g i x)) +
      h (y + t * v.1)) = fun t => 2 * t * (v.2 ^ 2 / (1 + lam i * bump g i x)) +
        deriv h (y + t * v.1) * v.1 := by
    funext t
    exact (((hasDerivAt_pow 2 t).mul_const _).add ((hd _).hasDerivAt.comp t (hl t))).deriv.trans
      (by simp)
  refine (((((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const
    (v.2 ^ 2 / (1 + lam i * bump g i x))).add
      (((hd' _).hasDerivAt.comp 0 (hl 0)).mul_const v.1)).congr_deriv ?_).congr_of_eventuallyEq
        (heq.deriv.trans (hfirst ▸ EventuallyEq.rfl))
  simp [h]
  ring

/-- **The chart of a half disc.** Near a point of an upper bridge where the level has no derivative
in `y` and `z`, descends along `e x` and is convex in `y`, it is a graph over `(y, z)` of a smooth
function whose second derivative times `e` is positive definite. -/
theorem exists_halfDisc_chart {lam : Fin g → ℝ} (hlam : ∀ i, 0 ≤ lam i) {i : Fin g}
    {x₀ y₀ c e : ℝ} (hx₀ : |x₀ - centre g i| ≤ halfWidth g) (hy₀ : halfWidth g < y₀)
    (hc : height g lam !₂[x₀, y₀, 0] = c)
    (hy : fderiv ℝ (height g lam) !₂[x₀, y₀, 0] (EuclideanSpace.single 1 1) = 0)
    (hz : fderiv ℝ (height g lam) !₂[x₀, y₀, 0] (EuclideanSpace.single 2 1) = 0)
    (hx : e * fderiv ℝ (height g lam) !₂[x₀, y₀, 0] (EuclideanSpace.single 0 1) < 0)
    (hyy : 0 < deriv (deriv fun s => height g lam !₂[x₀, s, 0]) y₀) :
    ∃ (U : Set (ℝ × ℝ)) (X : ℝ × ℝ → ℝ), IsOpen U ∧ (y₀, 0) ∈ U ∧ ContDiffOn ℝ ∞ X U ∧
      X (y₀, 0) = x₀ ∧ fderiv ℝ X (y₀, 0) = 0 ∧
      (∀ v, v ≠ 0 → 0 < e * fderiv ℝ (fderiv ℝ X) (y₀, 0) v v) ∧
      (∀ p ∈ U, height g lam !₂[X p, p.1, p.2] = c) ∧
      ∀ᶠ q : EuclideanSpace ℝ (Fin 3) in 𝓝 !₂[x₀, y₀, 0],
        height g lam q = c → q 0 = X (q 1, q 2) := by
  let f : (ℝ × ℝ) × ℝ → ℝ := fun u => height g lam (graphPoint u) - c
  let u₀ : (ℝ × ℝ) × ℝ := ((y₀, 0), x₀)
  have hP : graphPoint u₀ = !₂[x₀, y₀, 0] := graphPoint_apply u₀
  have hf : ContDiff ℝ ∞ f := ((contDiff_height hlam).comp graphPoint.contDiff).sub contDiff_const
  have hdf : ∀ u w, fderiv ℝ f u w =
      fderiv ℝ (height g lam) (graphPoint u) (graphPoint w) := fun u w => by
    have h : HasFDerivAt f ((fderiv ℝ (height g lam) (graphPoint u)).comp graphPoint) u :=
      (((contDiff_height hlam).differentiable (by simp) (graphPoint u)).hasFDerivAt.comp u
        graphPoint.hasFDerivAt).sub_const c
    rw [h.fderiv]
    rfl
  have hone : graphPoint ((0 : ℝ × ℝ), (1 : ℝ)) = EuclideanSpace.single 0 1 := by
    ext j
    fin_cases j <;> simp [graphPoint_apply]
  have hdx : fderiv ℝ f u₀ (0, 1) ≠ 0 := by
    rw [hdf, hP, hone]
    exact fun h => by simp [h] at hx
  have hf₀ : f u₀ = 0 := by simp [f, hP, hc]
  have if₂ : (fderiv ℝ f u₀ ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hdx), ?_⟩
    ext
    simp
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let X := (hf.contDiffAt (x := u₀)).implicitFunction hn if₂
  have hX₀ : X (y₀, 0) = x₀ := (hf.contDiffAt (x := u₀)).implicitFunction_apply_self hn if₂
  have hXc : ContinuousAt X (y₀, 0) :=
    ((hf.contDiffAt (x := u₀)).contDiffAt_implicitFunction hn if₂).continuousAt
  obtain ⟨V, hV, hVo, huV⟩ := mem_nhds_iff.1
    ((hf.contDiffAt (x := u₀)).eventually_apply_eq_iff_implicitFunction hn if₂)
  have hpair : ContinuousAt (fun p => (p, X p)) (y₀, 0) := continuousAt_id.prodMk hXc
  have hev : ∀ᶠ p in 𝓝 (y₀, (0 : ℝ)), (p, X p) ∈ V ∧ fderiv ℝ f (p, X p) (0, 1) ≠ 0 := by
    refine (hpair.eventually_mem (hVo.mem_nhds (by rwa [hX₀]))).and ?_
    refine ((((hf.continuous_fderiv (by simp)).clm_apply continuous_const).continuousAt.comp
      hpair).eventually_ne ?_)
    simpa [hX₀] using hdx
  obtain ⟨U, hU, hUo, hpU⟩ := mem_nhds_iff.1 hev
  have hroot : ∀ p ∈ U, f (p, X p) = 0 := fun p hp => ((hV (hU hp).1).2 rfl).trans hf₀
  have hXs : ∀ p ∈ U, ContDiffAt ℝ ∞ X p := fun p hp =>
    contDiffAt_of_eventually_root hn hf.contDiffAt (hU hp).2 (hroot p hp)
      (eventually_of_mem (hVo.mem_nhds (hU hp).1) fun w hw hw0 =>
        ((hV hw).1 (hw0.trans hf₀.symm)).symm)
  -- the equation differentiated along the plane
  have hfirst : ∀ p ∈ U, ∀ v, fderiv ℝ f (p, X p) (v, 0) +
      fderiv ℝ X p v * fderiv ℝ f (p, X p) (0, 1) = 0 := fun p hp v => by
    have h1 := ((hf.differentiable (by simp) (p, X p)).hasFDerivAt.comp p
      ((hasFDerivAt_id p).prodMk ((hXs p hp).differentiableAt (by simp)).hasFDerivAt))
    have h2 : HasFDerivAt (fun p => f (p, X p)) (0 : ℝ × ℝ →L[ℝ] ℝ) p :=
      (hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq
        (eventually_of_mem (hUo.mem_nhds hp) hroot)
    have h3 := DFunLike.congr_fun (h1.unique h2) v
    rw [← smul_eq_mul, ← map_smul, ← map_add]
    simpa using h3
  have hu₀ : ((y₀, 0), X (y₀, 0)) = u₀ := by rw [hX₀]
  have hzero : ∀ v : ℝ × ℝ, fderiv ℝ f u₀ (v, 0) = 0 := fun v => by
    have e1 : graphPoint (v, 0) =
        v.1 • EuclideanSpace.single 1 (1 : ℝ) + v.2 • EuclideanSpace.single 2 1 := by
      ext j
      fin_cases j <;> simp [graphPoint_apply]
    rw [hdf, hP, e1, map_add, map_smul, map_smul, hy, hz, smul_zero, smul_zero, add_zero]
  have hX' : fderiv ℝ X (y₀, 0) = 0 := ContinuousLinearMap.ext fun v => by
    have h := hfirst _ hpU v
    rw [hu₀, hzero, zero_add] at h
    exact (mul_eq_zero.1 h).resolve_right hdx
  refine ⟨U, X, hUo, hpU, fun p hp => (hXs p hp).contDiffWithinAt, hX₀, hX', fun v hv => ?_,
    fun p hp => ?_, ?_⟩
  · let p : ℝ → ℝ × ℝ := fun t => (y₀, 0) + t • v
    have hp : HasDerivAt p v 0 :=
      ((((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (y₀, (0 : ℝ))).congr_deriv (one_smul _ v))
    have hp₀ : p 0 = (y₀, 0) := by simp [p]
    have hXd : HasFDerivAt X (fderiv ℝ X (y₀, 0)) (p 0) := by
      rw [hp₀]
      exact ((hXs _ hpU).differentiableAt (by simp)).hasFDerivAt
    have hq : HasDerivAt (fun t => (p t, X (p t))) (v, 0) 0 := by
      refine (hp.prodMk (hXd.comp_hasDerivAt 0 hp)).congr_deriv ?_
      simp [hX']
    have hDf : ∀ u, HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) u) u := fun u =>
      ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) u).hasFDerivAt
    have hDX : HasFDerivAt (fderiv ℝ X) (fderiv ℝ (fderiv ℝ X) (y₀, 0)) (p 0) := by
      rw [hp₀]
      exact (((hXs _ hpU).fderiv_right (m := ∞) (by simp)).differentiableAt
        (by simp)).hasFDerivAt
    have hq₀ : (p 0, X (p 0)) = u₀ := by rw [hp₀, hu₀]
    have ha : ∀ w : (ℝ × ℝ) × ℝ, HasDerivAt (fun t => fderiv ℝ f (p t, X (p t)) w)
        (fderiv ℝ (fderiv ℝ f) u₀ (v, 0) w) 0 := fun w => by
      have h : HasDerivAt (fun t => fderiv ℝ f (p t, X (p t)))
          (fderiv ℝ (fderiv ℝ f) u₀ (v, 0)) 0 := (hDf u₀).comp_hasDerivAt_of_eq 0 hq hq₀.symm
      exact (h.clm_apply (hasDerivAt_const (0 : ℝ) w)).congr_deriv
        ((congrArg₂ (· + ·) rfl (map_zero _)).trans (add_zero _))
    have hb : HasDerivAt (fun t => fderiv ℝ X (p t) v)
        (fderiv ℝ (fderiv ℝ X) (y₀, 0) v v) 0 := by
      simpa using (hDX.comp_hasDerivAt 0 hp).clm_apply (hasDerivAt_const (0 : ℝ) v)
    have hsum : HasDerivAt (fun t => fderiv ℝ f (p t, X (p t)) (v, 0) +
        fderiv ℝ X (p t) v * fderiv ℝ f (p t, X (p t)) (0, 1)) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
        (eventually_of_mem (hp.continuousAt.preimage_mem_nhds (by
          rw [hp₀]; exact hUo.mem_nhds hpU)) fun t ht => hfirst _ ht v)
    have key := ((ha (v, 0)).add (hb.mul (ha (0, 1)))).unique hsum
    rw [hp₀, hX', hu₀] at key
    simp only [zero_apply, zero_mul, add_zero] at key
    -- the same second derivative in the slice
    have hr : ∀ t, HasDerivAt (fun t : ℝ => ((y₀, (0 : ℝ)) + t • v, x₀)) (v, 0) t := fun t => by
      simpa using (((hasDerivAt_id t).smul_const v).const_add (y₀, (0 : ℝ))).prodMk
        (hasDerivAt_const t x₀)
    have hk : deriv (fun t : ℝ => height g lam !₂[x₀, y₀ + t * v.1, t * v.2]) =
        fun t : ℝ => fderiv ℝ f ((y₀, 0) + t • v, x₀) (v, 0) := by
      funext t
      have e1 : (fun t : ℝ => height g lam !₂[x₀, y₀ + t * v.1, t * v.2]) =
          fun t : ℝ => f ((y₀, 0) + t • v, x₀) + c := by
        funext t
        simp [f, graphPoint_apply]
      rw [e1]
      exact (((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hr t)).add_const
        c).deriv
    have hk' : HasDerivAt (fun t : ℝ => fderiv ℝ f ((y₀, 0) + t • v, x₀) (v, 0))
        (fderiv ℝ (fderiv ℝ f) u₀ (v, 0) (v, 0)) 0 := by
      simpa using ((hDf u₀).comp_hasDerivAt_of_eq (0 : ℝ) (hr 0) (by simp [u₀])).clm_apply
        (hasDerivAt_const (0 : ℝ) ((v, 0) : (ℝ × ℝ) × ℝ))
    rw [← hk] at hk'
    have hpos : 0 < fderiv ℝ (fderiv ℝ f) u₀ (v, 0) (v, 0) := by
      rw [hk'.unique (hasDerivAt_slice hlam hx₀ hy₀ v)]
      have hw : 0 < 1 + lam i * bump g i x₀ :=
        add_pos_of_pos_of_nonneg one_pos (mul_nonneg (hlam i) (expNegInvGlue.nonneg _))
      rcases eq_or_ne v.1 0 with h1 | h1
      · have h2 : v.2 ≠ 0 := fun h2 => hv (Prod.ext h1 h2)
        rw [h1]
        positivity
      · exact add_pos_of_pos_of_nonneg (mul_pos (by positivity) hyy) (by positivity)
    have hxf : e * fderiv ℝ f u₀ (0, 1) < 0 := by rwa [hdf, hP, hone]
    by_contra hle
    rcases mul_nonpos_iff.1 (not_lt.1 hle) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases mul_neg_iff.1 hxf with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> nlinarith
  · have h := hroot p hp
    rwa [show f (p, X p) = height g lam (graphPoint (p, X p)) - c from rfl, graphPoint_apply,
      sub_eq_zero] at h
  · have hcont : ContinuousAt (fun q : EuclideanSpace ℝ (Fin 3) => ((q 1, q 2), q 0))
        !₂[x₀, y₀, 0] := by fun_prop
    filter_upwards [hcont.eventually_mem (hVo.mem_nhds (by simpa using huV))] with q hq hqc
    refine ((hV hq).1 ?_).symm
    rw [hf₀]
    have : graphPoint ((q 1, q 2), q 0) = q := by
      ext j
      fin_cases j <;> simp [graphPoint_apply]
    simp [f, this, hqc]

end FusionFieldTheory.Handles.Tower
