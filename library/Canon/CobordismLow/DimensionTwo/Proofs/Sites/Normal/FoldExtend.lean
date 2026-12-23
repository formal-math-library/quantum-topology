import Canon.CobordismLow.DimensionTwo.Proofs.Framed.ChartJets
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Normal.FoldPoint
import Canon.Other.Proofs.Lemmas.HigherCategory.Manifold.SmoothAlongFibres
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The fold at a critical point of one map of the plane

A function of one variable whose `k`-th derivative has a sign at a point agrees near it with a
function on all of the line with that sign everywhere.  A map of the plane `(T₀, T₁)` with a
critical point of `T₁` at which the second derivative does not vanish on the kernel of `dT₀` is
`(X, f X + ε Y ^ 2)` in coordinates near the point.  There `f''` is the determinant of the second
derivative over its value on the kernel, and on its kernel the third derivative is `f''' (dT₀) ^ 3`.

## Main results

* `CobordismLow.DimensionTwo.exists_extension_iteratedDeriv_pos`
* `CobordismLow.DimensionTwo.iteratedDeriv_three_fold`, `exists_fold_plane`
-/

open Set Filter Metric Canon.Bordism
open CobordismLow.DimensionTwo.Framed
open scoped ContDiff Topology

noncomputable section

namespace CobordismLow.DimensionTwo

/-- A function whose derivative of order `k` has a sign at a point agrees near it with a smooth
function on all of the line with that sign everywhere. -/
theorem exists_extension_iteratedDeriv_pos {κ X₀ : ℝ} : ∀ (k : ℕ) {f : ℝ → ℝ},
    (∀ᶠ X in 𝓝 X₀, ContDiffAt ℝ ∞ f X) → 0 < κ * iteratedDeriv k f X₀ →
      ∃ m : ℝ → ℝ, ContDiff ℝ ∞ m ∧ (∀ X, 0 < κ * iteratedDeriv k m X) ∧ m =ᶠ[𝓝 X₀] f
  | 0, f, hf, hpos => by
    simp only [iteratedDeriv_zero] at hpos ⊢
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hf.and
      ((continuousAt_const.mul hf.self_of_nhds.continuousAt).eventually_const_lt hpos))
    let χ : ContDiffBump X₀ := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
    have hsmall : tsupport χ ⊆ ball X₀ δ := by
      rw [χ.tsupport_eq]
      exact closedBall_subset_ball (by simp [χ]; linarith)
    refine ⟨fun X ↦ χ X * f X + (1 - χ X) * f X₀, contDiff_iff_contDiffAt.2 fun X ↦ ?_,
      fun X ↦ ?_, ?_⟩
    · by_cases hX : X ∈ tsupport χ
      · exact (χ.contDiffAt.mul (hball X (hsmall hX)).1).add
          ((contDiffAt_const.sub χ.contDiffAt).mul contDiffAt_const)
      · refine (contDiffAt_const (c := f X₀)).congr_of_eventuallyEq ?_
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hX] with Y hY
        simp [image_eq_zero_of_notMem_tsupport hY]
    · by_cases hX : X ∈ tsupport χ
      · rcases (χ.nonneg (x := X)).eq_or_lt with h | h
        · simp [← h, hpos]
        · rw [mul_add, mul_left_comm, mul_left_comm κ (1 - χ X)]
          exact add_pos_of_pos_of_nonneg (mul_pos h (hball X (hsmall hX)).2)
            (mul_nonneg (sub_nonneg.2 χ.le_one) hpos.le)
      · simp [image_eq_zero_of_notMem_tsupport hX, hpos]
    · filter_upwards [χ.eventuallyEq_one] with X hX
      simp [hX]
  | k + 1, f, hf, hpos => by
    have hf' : ∀ᶠ X in 𝓝 X₀, ContDiffAt ℝ ∞ (deriv f) X := hf.mono fun X hX ↦
      ((hX.fderiv_right (m := ∞) (by simp)).clm_apply
        (contDiffAt_const (c := (1 : ℝ)))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    rw [iteratedDeriv_succ'] at hpos
    obtain ⟨m, hm, hmpos, hmf⟩ := exists_extension_iteratedDeriv_pos k hf' hpos
    let M : ℝ → ℝ := fun X ↦ f X₀ + ∫ t in X₀..X, m t
    have hM : ∀ X, HasDerivAt M (m X) X := fun X ↦
      (hm.continuous.integral_hasStrictDerivAt X₀ X).hasDerivAt.const_add _
    have hMd : deriv M = m := funext fun X ↦ (hM X).deriv
    refine ⟨M, contDiff_infty_iff_deriv.2 ⟨fun X ↦ (hM X).differentiableAt, by rwa [hMd]⟩,
      fun X ↦ by rw [iteratedDeriv_succ', hMd]; exact hmpos X, ?_⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hf.and hmf)
    refine eventuallyEq_of_mem (ball_mem_nhds X₀ hδ) ?_
    exact isOpen_ball.eqOn_of_deriv_eq (convex_ball X₀ δ).isPreconnected
      (fun X _ ↦ (hM X).differentiableAt.differentiableWithinAt)
      (fun X hX ↦ ((hball X hX).1.differentiableAt (by simp)).differentiableWithinAt)
      (fun X hX ↦ by rw [hMd]; exact (hball X hX).2) (mem_ball_self hδ) (by simp [M])

/-- The second derivative of a fold at a point of the fold line. -/
theorem fderiv_fderiv_add_mul_sq {f : ℝ → ℝ} {X₀ σ c : ℝ}
    (hfs : ∀ᶠ X in 𝓝 X₀, ContDiffAt ℝ ∞ f X) (hd₂ : HasDerivAt (deriv f) c X₀) (a b : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ fun e : ℝ × ℝ ↦ f e.1 + σ * e.2 ^ 2) (X₀, 0) a b =
      c * a.1 * b.1 + 2 * σ * a.2 * b.2 := by
  have hF : ∀ᶠ e in 𝓝 (X₀, (0 : ℝ)), fderiv ℝ (fun e : ℝ × ℝ ↦ f e.1 + σ * e.2 ^ 2) e =
      deriv f e.1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * σ * e.2) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    filter_upwards [continuous_fst.continuousAt.eventually hfs] with e he
    refine (((he.differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt e
      hasFDerivAt_fst).add ((hasFDerivAt_snd.pow 2).const_mul σ)).fderiv.trans ?_
    simp [mul_left_comm, mul_assoc, smul_smul]
  have hF' := (((hd₂.comp_hasFDerivAt (f := Prod.fst) (X₀, (0 : ℝ))
    hasFDerivAt_fst).smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).add
    (((hasFDerivAt_snd (𝕜 := ℝ) (p := (X₀, (0 : ℝ)))).const_mul (2 * σ)).smul_const
      (ContinuousLinearMap.snd ℝ ℝ ℝ))).congr_of_eventuallyEq hF
  rw [hF'.fderiv]
  simp [mul_assoc]

/-- In coordinates in which a map of the plane is a fold, its third derivative on the kernel of
the second at the critical point is `f''' (dT₀) ^ 3`. -/
theorem iteratedDeriv_three_fold {g : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (h0 : (0 : ℝ × ℝ) ∈ U) (hg : ContDiffOn ℝ ∞ g U)
    (hcrit : fderiv ℝ (fun ξ ↦ (g ξ).2) 0 = 0) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {V : Set (ℝ × ℝ)}
    (hV : IsOpen V) {ξ : ℝ × ℝ → ℝ × ℝ} {f : ℝ → ℝ} {X₀ : ℝ} (hy₀ : (X₀, 0) ∈ V)
    (hξ : ContDiffOn ℝ ∞ ξ V) (himm : ∀ y ∈ V, Function.Injective (fderiv ℝ ξ y))
    (hξ₀ : ξ (X₀, 0) = 0) (hfs : ∀ᶠ X in 𝓝 X₀, ContDiffAt ℝ ∞ f X)
    (heq : ∀ y ∈ V, g (ξ y) = (y.1, f y.1 + σ * y.2 ^ 2))
    (hd₂ : HasDerivAt (deriv f) (iteratedDeriv 2 f X₀) X₀) (u : ℝ × ℝ)
    (hu : fderiv ℝ (fderiv ℝ fun ξ ↦ (g ξ).2) 0 u = 0) :
    iteratedDeriv 3 f X₀ * fderiv ℝ (fun ξ ↦ (g ξ).1) 0 u ^ 3 =
      fderiv ℝ (fderiv ℝ (fderiv ℝ fun ξ ↦ (g ξ).2)) 0 u u u := by
  set t₀ : ℝ × ℝ → ℝ := fun ξ ↦ (g ξ).1
  set t₁ : ℝ × ℝ → ℝ := fun ξ ↦ (g ξ).2
  set H := fderiv ℝ (fderiv ℝ t₁) 0
  set c := iteratedDeriv 2 f X₀
  have hξd := (hξ.contDiffAt (hV.mem_nhds hy₀)).differentiableAt (by simp)
  have h3 : (3 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have ht₁ : ContDiffAt ℝ 3 t₁ (ξ (X₀, 0)) := by
    rw [hξ₀]; exact (hg.snd.contDiffAt (hU.mem_nhds h0)).of_le h3
  have hcrit' : fderiv ℝ t₁ (ξ (X₀, 0)) = 0 := by rwa [hξ₀]
  have hslope : ∀ v, fderiv ℝ t₀ 0 (fderiv ℝ ξ (X₀, 0) v) = v.1 := fun v ↦ by
    have h := (((hξ₀ ▸ (hg.fst.contDiffAt (hU.mem_nhds h0)).differentiableAt (by simp) :
      DifferentiableAt ℝ t₀ (ξ (X₀, 0)))).hasFDerivAt.comp (X₀, (0 : ℝ)) hξd.hasFDerivAt)
      |>.congr_of_eventuallyEq (f₁ := Prod.fst) (eventually_of_mem (hV.mem_nhds hy₀)
        fun e he ↦ (congrArg Prod.fst (heq e he)).symm) |>.unique hasFDerivAt_fst
    rw [hξ₀] at h
    exact DFunLike.congr_fun h v
  have hhess : ∀ a b, H (fderiv ℝ ξ (X₀, 0) a) (fderiv ℝ ξ (X₀, 0) b) =
      c * a.1 * b.1 + 2 * σ * a.2 * b.2 := fun a b ↦ by
    have h := fderiv_fderiv_comp_of_fderiv_eq_zero ht₁
      ((hξ.contDiffAt (hV.mem_nhds hy₀)).of_le h3) hcrit' a b
    rw [hξ₀] at h
    refine h.symm.trans ?_
    have hev : t₁ ∘ ξ =ᶠ[𝓝 (X₀, (0 : ℝ))] fun e ↦ f e.1 + σ * e.2 ^ 2 :=
      eventually_of_mem (hV.mem_nhds hy₀) fun e he ↦ congrArg Prod.snd (heq e he)
    rw [hev.fderiv.fderiv_eq]
    exact fderiv_fderiv_add_mul_sq hfs hd₂ a b
  have hsurj : Function.Surjective (fderiv ℝ ξ (X₀, 0)) :=
    LinearMap.injective_iff_surjective.1
      (show Function.Injective (fderiv ℝ ξ (X₀, 0)).toLinearMap from himm _ hy₀)
  obtain ⟨a, rfl⟩ := hsurj u
  replace hu : ∀ b : ℝ × ℝ, c * a.1 * b.1 + 2 * σ * a.2 * b.2 = 0 := fun b ↦
    (hhess a b).symm.trans (DFunLike.congr_fun hu _)
  have ha₂ : a.2 = 0 := by simpa [show σ ≠ 0 by rintro rfl; simp at hσ] using hu (0, 1)
  have hca : c * a.1 = 0 := by simpa using hu (1, 0)
  rw [show a = a.1 • ((1 : ℝ), (0 : ℝ)) by ext <;> simp [ha₂]]
  simp only [map_smul, smul_eq_mul, mul_pow]
  rw [hslope]
  simp only [one_pow, mul_one]
  rcases eq_or_ne a.1 0 with e | e
  · simp [e]
  -- along the fold
  have hc0 : c = 0 := (mul_eq_zero.1 hca).resolve_right e
  set u₁ := fderiv ℝ ξ (X₀, 0) ((1 : ℝ), (0 : ℝ))
  have hker : ∀ b, H u₁ b = 0 := fun b ↦ by
    obtain ⟨b, rfl⟩ := hsurj b
    exact (hhess _ b).trans (by simp [hc0])
  let ψ : ℝ → ℝ × ℝ := fun r ↦ ξ (X₀ + r, 0)
  have hline : HasFDerivAt (fun r : ℝ ↦ (X₀ + r, (0 : ℝ))) (ContinuousLinearMap.inl ℝ ℝ ℝ) 0 :=
    ((hasFDerivAt_id (0 : ℝ)).const_add X₀).prodMk (hasFDerivAt_const 0 0)
  have hy₀' : (X₀ + 0, (0 : ℝ)) = (X₀, 0) := by simp
  have hψ : ContDiffAt ℝ 3 ψ 0 :=
    ContDiffAt.comp (g := ξ) (0 : ℝ) (hy₀' ▸ (hξ.contDiffAt (hV.mem_nhds hy₀)).of_le h3)
      (by fun_prop)
  have hψ₀ : ψ 0 = 0 := by simp [ψ, hξ₀]
  have hψd : fderiv ℝ ψ 0 1 = u₁ := by
    have hd := HasFDerivAt.comp (g := ξ) 0 (hy₀' ▸ hξd.hasFDerivAt) hline
    rw [show fderiv ℝ ψ 0 = _ from hd.fderiv]
    simp [u₁]
  have h := iteratedDeriv_three_line (t := t₁) (ψ := ψ) (v := (1 : ℝ))
    (by rw [hψ₀]; exact hξ₀ ▸ ht₁) hψ (by rw [hψ₀]; exact hcrit)
    (fun b ↦ by rw [hψ₀, hψd]; exact hker b)
  have hev : (fun r : ℝ ↦ t₁ (ψ (r • (1 : ℝ)))) =ᶠ[𝓝 0] fun r ↦ f (X₀ + r) := by
    have hmem : ∀ᶠ r in 𝓝 (0 : ℝ), (X₀ + r, (0 : ℝ)) ∈ V :=
      hline.continuousAt.eventually (hV.mem_nhds (by simpa using hy₀))
    filter_upwards [hmem] with r hr
    simpa [ψ] using congrArg Prod.snd (heq _ hr)
  rw [hev.iteratedDeriv_eq 3, iteratedDeriv_comp_const_add] at h
  simp only [add_zero, hψ₀, hψd] at h
  rw [h]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- **The fold of one map of the plane.** At a critical point of the second time, curved on the
kernel of the first, the map is a fold in coordinates near the point; the jets of the fold are
those of the map. -/
theorem exists_fold_plane {g : ℝ × ℝ → ℝ × ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (h0 : (0 : ℝ × ℝ) ∈ U) (hg : ContDiffOn ℝ ∞ g U)
    (hcrit : fderiv ℝ (fun ξ ↦ (g ξ).2) 0 = 0) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {z w : ℝ × ℝ}
    (hz : fderiv ℝ (fun ξ ↦ (g ξ).1) 0 z = 1) (hw : fderiv ℝ (fun ξ ↦ (g ξ).1) 0 w = 0)
    (hww : 0 < ε * fderiv ℝ (fderiv ℝ fun ξ ↦ (g ξ).2) 0 w w) :
    ∃ (V : Set (ℝ × ℝ)) (ξ : ℝ × ℝ → ℝ × ℝ) (f : ℝ → ℝ) (X₀ : ℝ),
      IsOpen V ∧ (X₀, 0) ∈ V ∧ ContDiffOn ℝ ∞ ξ V ∧ InjOn ξ V ∧
      (∀ y ∈ V, Function.Injective (fderiv ℝ ξ y)) ∧ MapsTo ξ V U ∧ ξ (X₀, 0) = 0 ∧
      (∀ᶠ X in 𝓝 X₀, ContDiffAt ℝ ∞ f X) ∧
      (∀ y ∈ V, g (ξ y) = (y.1, f y.1 + ε * y.2 ^ 2)) ∧
      iteratedDeriv 2 f X₀ = (fderiv ℝ (fderiv ℝ fun ξ ↦ (g ξ).2) 0 z z *
          fderiv ℝ (fderiv ℝ fun ξ ↦ (g ξ).2) 0 w w -
        fderiv ℝ (fderiv ℝ fun ξ ↦ (g ξ).2) 0 z w ^ 2) /
          fderiv ℝ (fderiv ℝ fun ξ ↦ (g ξ).2) 0 w w ∧
      ∀ u, fderiv ℝ (fderiv ℝ fun ξ ↦ (g ξ).2) 0 u = 0 →
        iteratedDeriv 3 f X₀ * fderiv ℝ (fun ξ ↦ (g ξ).1) 0 u ^ 3 =
          fderiv ℝ (fderiv ℝ (fderiv ℝ fun ξ ↦ (g ξ).2)) 0 u u u := by
  set t₀ : ℝ × ℝ → ℝ := fun ξ ↦ (g ξ).1
  set t₁ : ℝ × ℝ → ℝ := fun ξ ↦ (g ξ).2
  set H := fderiv ℝ (fderiv ℝ t₁) 0
  have hT : ∀ {T : ℝ × ℝ → ℝ}, ContDiffOn ℝ ∞ T U →
      IsSmoothAlongFibres (fun q : (ℝ × ℝ) × Unit ↦ T q.1) (U ×ˢ univ) := fun hT ↦
    IsSmoothAlongFibres.of_contDiffOn_fst hU hT fun q hq ↦ hq.1
  obtain ⟨Ψ, σ, μ, L, hq₀, hΨU, hΨ, hσ, hσH, hY, -, hd₂⟩ :=
    exists_isFoldCoordinates (q₀ := ((0 : ℝ × ℝ), Unit.unit)) (hU.prod isOpen_univ)
      (hT hg.fst) (hT hg.snd) ⟨h0, trivial⟩ hcrit (z := z) (w := w) hz hw fun e ↦ by
        rw [show fderiv ℝ (fderiv ℝ t₁) 0 w w = 0 from e, mul_zero] at hww
        exact hww.false
  obtain rfl : σ = ε := by
    change 0 < σ * H w w at hσH
    rcases hσ with rfl | rfl <;> rcases hε with rfl | rfl <;> first | rfl | linarith
  set X₀ := t₀ 0
  set f : ℝ → ℝ := fun X ↦ μ (X, ())
  set ξ : ℝ × ℝ → ℝ × ℝ := fun y ↦ (Ψ.symm (y, ())).1
  set V : Set (ℝ × ℝ) := {y | (y, ()) ∈ Ψ.target}
  have hV : IsOpen V := Ψ.open_target.preimage (Continuous.prodMk_left ())
  have hback : ∀ y : ℝ × ℝ, Ψ.symm (y, ()) = (ξ y, ()) := fun y ↦ rfl
  have hξ : ContDiffOn ℝ ∞ ξ V := fun y hy ↦ (hΨ.smooth_symm.1 (y, ()) hy).contDiffWithinAt
  have hleft : ∀ y ∈ V, (Ψ (ξ y, ())).1 = y := fun y hy ↦ by
    rw [← hback, Ψ.right_inv hy]
  have hsrc : ∀ y ∈ V, (ξ y, ()) ∈ Ψ.source := fun y hy ↦ hback y ▸ Ψ.map_target hy
  have himm : ∀ y ∈ V, Function.Injective (fderiv ℝ ξ y) := fun y hy ↦ by
    have h := (HasFDerivAt.comp (g := fun e ↦ (Ψ (e, ())).1) y
      (hΨ.smooth.hasFDerivAt (q := (ξ y, ())) (hsrc y hy))
      ((hξ.contDiffAt (hV.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt)
        |>.congr_of_eventuallyEq
          (eventually_of_mem (hV.mem_nhds hy) fun e he ↦ (hleft e he).symm)
        |>.unique (hasFDerivAt_id y)
    exact fun a b hab ↦ (DFunLike.congr_fun h a).symm.trans
      ((congrArg _ hab).trans (DFunLike.congr_fun h b))
  have hΨ₀ : Ψ (0, ()) = ((X₀, 0), ()) :=
    Prod.ext (Prod.ext (hΨ.fst_apply _ hq₀) hY) rfl
  have hy₀ : (X₀, (0 : ℝ)) ∈ V := by
    show ((X₀, (0 : ℝ)), ()) ∈ Ψ.target
    exact hΨ₀ ▸ Ψ.map_source hq₀
  have hξ₀ : ξ (X₀, 0) = 0 := by
    show (Ψ.symm ((X₀, 0), ())).1 = 0
    rw [← hΨ₀, Ψ.left_inv hq₀]
  have hfs : ∀ᶠ X in 𝓝 X₀, ContDiffAt ℝ ∞ f X :=
    eventually_of_mem ((hΨ.isOpen.preimage (Continuous.prodMk_left ())).mem_nhds
      (hΨ.mapsTo _ hq₀)) fun X hX ↦ hΨ.smooth_value.1 (X, ()) hX
  have heq : ∀ y ∈ V, g (ξ y) = (y.1, f y.1 + σ * y.2 ^ 2) := fun y hy ↦ by
    have h₁ : t₀ (ξ y) = y.1 :=
      (hΨ.fst_apply _ (hsrc y hy)).symm.trans (congrArg Prod.fst (hleft y hy))
    have h₂ := hΨ.eq _ (hsrc y hy)
    rw [hleft y hy] at h₂
    exact Prod.ext h₁ (h₂.trans (congrArg (fun X ↦ f X + σ * y.2 ^ 2) h₁))
  have hc : iteratedDeriv 2 f X₀ = (H z z * H w w - H z w ^ 2) / H w w := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact hd₂.deriv
  refine ⟨V, ξ, f, X₀, hV, hy₀, hξ, fun y hy y' hy' e ↦ ?_, himm,
    fun y hy ↦ (hΨU (hsrc y hy)).1, hξ₀, hfs, heq, hc, ?_⟩
  · rw [← hleft y hy, e, hleft y' hy']
  refine iteratedDeriv_three_fold hU h0 hg hcrit hε hV hy₀ hξ himm hξ₀ hfs heq ?_
  rw [hc]
  exact hd₂

end CobordismLow.DimensionTwo
