/-
A transverse curve becomes vertical in a chart of the thickened surface.
-/
import Canon.Lemmas.Checks.Clasper.FlatCharts.Germ
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Transverse curves in vertical position

A set which crosses a piece of surface transversally in finitely many points is made vertical near
these points by a change of the coordinates of the thickened surface that fixes the surface.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M} {γ : Set M}

/-- The change of coordinates which carries the vertical line over `ζ₀` to the curve `e`, near
`ζ₀`. -/
def straightenAt (β : ℂ → ℝ) (e : ℝ → ℝ × ℂ) (ζ₀ : ℂ) (q : ℝ × ℂ) : ℝ × ℂ :=
  (q.1 + β q.2 * ((e q.1).1 - q.1), q.2 + β q.2 • ((e q.1).2 - ζ₀))

/-- The change of coordinates is smooth and positive at height zero if the curve goes up. -/
theorem smoothPosAt_straightenAt {β : ℂ → ℝ} (hβ : ContDiff ℝ ∞ β) (h0 : ∀ ζ, 0 ≤ β ζ)
    (h1 : ∀ ζ, β ζ ≤ 1) {e : ℝ → ℝ × ℂ} {ζ₀ : ℂ} (he : ContDiffAt ℝ ∞ e 0) (he0 : e 0 = (0, ζ₀))
    {e' : ℝ × ℂ} (hd : HasDerivAt e e' 0) (hpos : 0 < e'.1) (ζ : ℂ) :
    SmoothPosAt (straightenAt β e ζ₀) (0, ζ) := by
  have hs : ContDiffAt ℝ ∞ (straightenAt β e ζ₀) (0, ζ) := by
    have a1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => e q.1) (0, ζ) := he.comp (0, ζ) contDiffAt_fst
    have a2 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => β q.2) (0, ζ) :=
      hβ.contDiffAt.comp (0, ζ) contDiffAt_snd
    exact (contDiffAt_fst.add (a2.mul ((contDiffAt_fst.comp _ a1).sub contDiffAt_fst))).prodMk
      (contDiffAt_snd.add (a2.smul ((contDiffAt_snd.comp _ a1).sub contDiffAt_const)))
  refine ⟨hs, ?_⟩
  have e1 : HasFDerivAt (fun q : ℝ × ℂ => (e q.1).1)
      (e'.1 • ContinuousLinearMap.fst ℝ ℝ ℂ) (0, ζ) := by
    have h2 : HasFDerivAt (fun t => (e t).1) _ ((0 : ℝ), ζ).1 :=
      (hasFDerivAt_fst (𝕜 := ℝ) (p := e 0)).comp (0 : ℝ) hd.hasFDerivAt
    exact (h2.comp ((0 : ℝ), ζ) hasFDerivAt_fst).congr_fderiv (by ext <;> simp)
  have e2 : HasFDerivAt (fun q : ℝ × ℂ => (e q.1).2)
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight e'.2) (0, ζ) := by
    have h2 : HasFDerivAt (fun t => (e t).2) _ ((0 : ℝ), ζ).1 :=
      (hasFDerivAt_snd (𝕜 := ℝ) (p := e 0)).comp (0 : ℝ) hd.hasFDerivAt
    exact (h2.comp ((0 : ℝ), ζ) hasFDerivAt_fst).congr_fderiv (by ext <;> simp)
  have b1 : HasFDerivAt (fun q : ℝ × ℂ => β q.2)
      ((fderiv ℝ β ζ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) (0, ζ) :=
    ((hβ.differentiable (by simp)) ζ).hasFDerivAt.comp (0, ζ) hasFDerivAt_snd
  have t1 := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℂ) (p := ((0 : ℝ), ζ))).add
    (b1.mul (e1.sub hasFDerivAt_fst))
  have t2 := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℂ) (p := ((0 : ℝ), ζ))).add
    (b1.smul (e2.sub (hasFDerivAt_const ζ₀ _)))
  have h : HasFDerivAt (straightenAt β e ζ₀) _ (0, ζ) := t1.prodMk t2
  rw [h.fderiv, ContinuousLinearMap.det, Manifold3.det_eq_det_matrix, Matrix.det_fin_three]
  simp [Manifold3.realComplexBasis_repr_zero, Manifold3.realComplexBasis_repr_one,
    Manifold3.realComplexBasis_repr_two, Manifold3.realComplexBasis_zero,
    Manifold3.realComplexBasis_one, Manifold3.realComplexBasis_two, he0]
  rcases (h1 ζ).lt_or_eq with h | h
  · nlinarith [mul_nonneg (h0 ζ) hpos.le]
  · rw [h]
    linarith

/-- The change of coordinates is smooth wherever the curve is. -/
theorem contDiffAt_straightenAt {β : ℂ → ℝ} (hβ : ContDiff ℝ ∞ β) {e : ℝ → ℝ × ℂ} {ζ₀ : ℂ}
    {q : ℝ × ℂ} (he : ContDiffAt ℝ ∞ e q.1) : ContDiffAt ℝ ∞ (straightenAt β e ζ₀) q := by
  have a1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => e q.1) q := he.comp q contDiffAt_fst
  have a2 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => β q.2) q := hβ.contDiffAt.comp q contDiffAt_snd
  exact (contDiffAt_fst.add (a2.mul ((contDiffAt_fst.comp _ a1).sub contDiffAt_fst))).prodMk
    (contDiffAt_snd.add (a2.smul ((contDiffAt_snd.comp _ a1).sub contDiffAt_const)))

/-- **A transverse curve becomes vertical.**  A change of coordinates near a transverse crossing,
fixing the points of height zero, makes the crossing set vertical. -/
theorem exists_straighten {ψ : ℝ × ℂ → M} {ζ₀ : ℂ}
    (hs : ∀ᶠ q in 𝓝 ((0 : ℝ), ζ₀), ContMDiffAt 𝓘(ℝ, ℝ × ℂ) I ∞ ψ q)
    (hp : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt o ψ (0, ζ₀))
    (hc : CrossesAt I γ (fun ζ => ψ (0, ζ)) ζ₀) {r : ℝ} (hr : 0 < r) :
    ∃ T : ℝ × ℂ → ℝ × ℂ, (∀ ζ, T (0, ζ) = (0, ζ)) ∧
      (∀ p : ℝ × ℂ, r ≤ ‖p.2 - ζ₀‖ → T =ᶠ[𝓝 p] id) ∧
      (∀ ζ, (∀ᶠ q in 𝓝 ((0 : ℝ), ζ), ContDiffAt ℝ ∞ T q) ∧ SmoothPosAt T (0, ζ)) ∧
      ∀ᶠ q in 𝓝 ((0 : ℝ), ζ₀), ψ (T q) ∈ γ ↔ q.2 = ζ₀ := by
  obtain ⟨c, hcs, hc0, hcγ, hcd⟩ := hc
  replace hc0 : c 0 = ψ (0, ζ₀) := hc0
  have hl := hp.isLocalDiffeomorphAt (BoundarylessManifold.isInteriorPoint' _) hs
  obtain ⟨Φ, hΦ0, hΦ⟩ := hl
  have hψs : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) I ∞ ψ (0, ζ₀) := hs.self_of_nhds
  have hc0' : c 0 ∈ Φ.target := by
    rw [hc0, hΦ hΦ0]
    exact Φ.map_source hΦ0
  have hcc : ContinuousAt c 0 := hcs.self_of_nhds.continuousAt
  have hct : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ Φ.target :=
    hcc.eventually (Φ.open_target.mem_nhds hc0')
  let e₀ : ℝ → ℝ × ℂ := fun t => Φ.invFun (c t)
  have he₀0 : e₀ 0 = (0, ζ₀) := by
    show Φ.invFun (c 0) = _
    rw [hc0, hΦ hΦ0]
    exact Φ.left_inv hΦ0
  have hψe : ∀ᶠ t in 𝓝 (0 : ℝ), ψ (e₀ t) = c t := hct.mono fun t ht =>
    (hΦ (Φ.map_target ht)).trans (Φ.right_inv ht)
  have he₀s : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ e₀ t := by
    filter_upwards [hct, hcs] with t h1 h2
    exact ((Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds h1)).comp t h2).contDiffAt
  have hd₀ : HasDerivAt e₀ (deriv e₀ 0) 0 :=
    (he₀s.self_of_nhds.differentiableAt (by simp)).hasDerivAt
  -- the curve is not tangent to the surface
  have hne : (deriv e₀ 0).1 ≠ 0 := by
    intro h0
    have hψd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) I ψ (0, ζ₀) := hψs.mdifferentiableAt (by simp)
    have h1 : mfderiv 𝓘(ℝ, ℝ) I c 0 (1 : ℝ) =
        mfderiv 𝓘(ℝ, ℝ × ℂ) I ψ (0, ζ₀) (deriv e₀ 0) := by
      have h2 := mfderiv_comp_of_eq (f := e₀) (x := (0 : ℝ)) (I := 𝓘(ℝ, ℝ)) hψd
        hd₀.differentiableAt.mdifferentiableAt he₀0
      have h3 : c =ᶠ[𝓝 0] ψ ∘ e₀ := hψe.mono fun t ht => ht.symm
      rw [mfderiv_eq_fderiv] at h2
      have h4 := congrArg (fun L : ℝ →L[ℝ] E => L 1) (h3.mfderiv_eq.trans h2)
      have h5 : ∀ y, e₀ 0 = y → (mfderiv 𝓘(ℝ, ℝ × ℂ) I ψ (e₀ 0) : ℝ × ℂ →L[ℝ] E) =
          (mfderiv 𝓘(ℝ, ℝ × ℂ) I ψ y : ℝ × ℂ →L[ℝ] E) := by
        rintro _ rfl
        rfl
      exact h4.trans (congrArg (fun L : ℝ × ℂ →L[ℝ] E => L (deriv e₀ 0)) (h5 _ he₀0))
    have h2 : mfderiv 𝓘(ℝ, ℂ) I (fun ζ => ψ (0, ζ)) ζ₀ (deriv e₀ 0).2 =
        mfderiv 𝓘(ℝ, ℝ × ℂ) I ψ (0, ζ₀) ((0 : ℝ), (deriv e₀ 0).2) := by
      have h3 := mfderiv_comp (f := fun ζ : ℂ => ((0 : ℝ), ζ)) ζ₀ hψd
        (hasFDerivAt_prodMk_right (0 : ℝ) ζ₀).differentiableAt.mdifferentiableAt
      rw [mfderiv_eq_fderiv, (hasFDerivAt_prodMk_right (0 : ℝ) ζ₀).fderiv] at h3
      exact congrArg (fun L : ℂ →L[ℝ] E => L (deriv e₀ 0).2) h3
    refine hcd ⟨(deriv e₀ 0).2, h2.trans (Eq.trans ?_ h1.symm)⟩
    exact congrArg (mfderiv 𝓘(ℝ, ℝ × ℂ) I ψ (0, ζ₀)) (Prod.ext h0.symm rfl)
  -- run the curve upwards
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, 0 < σ * (deriv e₀ 0).1 :=
    ⟨(deriv e₀ 0).1, mul_self_pos.2 hne⟩
  have hσ0 : σ ≠ 0 := fun h => by simp [h] at hσ
  have hσc : Tendsto (fun t : ℝ => σ * t) (𝓝 0) (𝓝 0) := by
    have h : ContinuousAt (fun t : ℝ => σ * t) 0 := by fun_prop
    simpa [ContinuousAt] using h
  have hσm : map (fun t => c (σ * t)) (𝓝 0) = 𝓝[γ] (ψ (0, ζ₀)) := by
    have h := (Homeomorph.mulLeft₀ σ hσ0).map_nhds_eq 0
    rw [← hcγ]
    show map (c ∘ fun t => σ * t) (𝓝 0) = _
    rw [← map_map]
    congr 1
    simpa using h
  let e : ℝ → ℝ × ℂ := fun t => e₀ (σ * t)
  have he0 : e 0 = (0, ζ₀) := by simp [e, he₀0]
  have hes : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ e t := (hσc.eventually he₀s).mono fun t ht =>
    ht.comp t (contDiffAt_const.mul contDiffAt_id)
  have hed : HasDerivAt e (σ • deriv e₀ 0) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => σ * t) σ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul σ
    have h2 : HasDerivAt e₀ (deriv e₀ 0) (σ * 0) := by simpa using hd₀
    exact h2.scomp 0 h1
  let β : ContDiffBump ζ₀ := ⟨r / 4, r / 2, by linarith, by linarith⟩
  have hsp := smoothPosAt_straightenAt (β := β) β.contDiff (fun _ => β.nonneg) (fun _ => β.le_one)
    hes.self_of_nhds he0 hed hσ
  refine ⟨straightenAt β e ζ₀, fun ζ => by simp [straightenAt, he0], fun p hpr => ?_,
    fun ζ => ⟨?_, hsp ζ⟩, ?_⟩
  · have h1 : ∀ᶠ q : ℝ × ℂ in 𝓝 p, r / 2 < dist q.2 ζ₀ :=
      (isOpen_lt continuous_const (continuous_snd.dist continuous_const)).mem_nhds
        (show r / 2 < dist p.2 ζ₀ by rw [dist_eq_norm]; linarith)
    filter_upwards [h1] with q hq
    have h2 : β q.2 = 0 := β.zero_of_le_dist hq.le
    simp [straightenAt, h2]
  · exact (continuousAt_fst.eventually hes).mono fun q hq => contDiffAt_straightenAt β.contDiff hq
  · set T := straightenAt β e ζ₀ with hT
    have hT0 : T (0, ζ₀) = (0, ζ₀) := by simp [hT, straightenAt, he0]
    have hTe : ∀ t, T (t, ζ₀) = e t := fun t => by
      have h1 : β ζ₀ = 1 :=
        β.one_of_mem_closedBall (Metric.mem_closedBall_self β.rIn_pos.le)
      simp [hT, straightenAt, h1]
    have hTc : ContinuousAt T (0, ζ₀) := (hsp ζ₀).continuousAt
    have hTs : ∀ᶠ q in 𝓝 ((0 : ℝ), ζ₀), ContMDiffAt 𝓘(ℝ, ℝ × ℂ) I ∞ (ψ ∘ T) q := by
      have h1 : ∀ᶠ q in 𝓝 ((0 : ℝ), ζ₀), ContDiffAt ℝ ∞ T q :=
        (continuousAt_fst.eventually hes).mono fun q hq => contDiffAt_straightenAt β.contDiff hq
      have h2 : ∀ᶠ q in 𝓝 ((0 : ℝ), ζ₀), ContMDiffAt 𝓘(ℝ, ℝ × ℂ) I ∞ ψ (T q) :=
        hTc.eventually (by rwa [hT0])
      filter_upwards [h1, h2] with q a1 a2
      exact a2.comp q a1.contMDiffAt
    have hTp : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex).PreservesAt o (ψ ∘ T) (0, ζ₀) :=
      Manifold.Orientation.PreservesAt.comp (by rwa [hT0]) (hsp ζ₀).preservesAt
        (by rw [hT0]; exact hψs.mdifferentiableAt (by simp))
        ((hsp ζ₀).contMDiffAt.mdifferentiableAt (by simp))
    obtain ⟨U, hU, hUi⟩ := (hTp.isLocalDiffeomorphAt (BoundarylessManifold.isInteriorPoint' _)
      hTs).exists_injOn
    have hline : ContinuousAt (fun t : ℝ => (t, ζ₀)) 0 := by fun_prop
    have hcurve : ∀ᶠ t in 𝓝 (0 : ℝ), (t, ζ₀) ∈ U ∧ (ψ ∘ T) (t, ζ₀) = c (σ * t) :=
      (hline.eventually hU).and ((hσc.eventually hψe).mono fun t ht => by
        rw [Function.comp_apply, hTe]
        exact ht)
    have himg : ∀ᶠ m in 𝓝 (ψ (0, ζ₀)), m ∈ γ →
        ∃ t, ((t, ζ₀) ∈ U ∧ (ψ ∘ T) (t, ζ₀) = c (σ * t)) ∧ c (σ * t) = m := by
      rw [← eventually_nhdsWithin_iff, ← hσm, eventually_map]
      exact hcurve.mono fun t ht => ⟨t, ht, rfl⟩
    have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), c (σ * t) ∈ γ := by
      have h1 : ∀ᶠ m in 𝓝[γ] (ψ (0, ζ₀)), m ∈ γ := self_mem_nhdsWithin
      rwa [← hσm, eventually_map] at h1
    have hc2 : ContinuousAt (ψ ∘ T) (0, ζ₀) := hTs.self_of_nhds.continuousAt
    have hc3 : (ψ ∘ T) (0, ζ₀) = ψ (0, ζ₀) := congrArg ψ hT0
    filter_upwards [hU, hc2.eventually (by rwa [hc3]),
      continuousAt_fst.eventually (hcurve.and hmem)] with q a1 a2 a3
    constructor
    · intro h
      obtain ⟨t, ⟨b1, b2⟩, b3⟩ := a2 h
      exact (congrArg Prod.snd (hUi b1 a1 (b2.trans b3))).symm
    · intro h
      have e1 : q = (q.1, ζ₀) := Prod.ext rfl h
      have e2 : ψ (T (q.1, ζ₀)) = c (σ * q.1) := a3.1.2
      rw [e1, e2]
      exact a3.2

/-- **Transverse curves become vertical.**  If the set `γ` crosses the surface transversally in the
points of `F`, then it is vertical over them after a change of the thickened chart which fixes the
surface and the chart outside the disc of radius `1 / 2`. -/
theorem exists_vertical {ψ : ℝ × ℂ → M} {F : Finset ℂ}
    (hψ : ∀ ζ, ‖ζ‖ ≤ 1 / 2 → (∀ᶠ q in 𝓝 ((0 : ℝ), ζ), ContMDiffAt 𝓘(ℝ, ℝ × ℂ) I ∞ ψ q) ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex).PreservesAt o ψ (0, ζ))
    (hF : ∀ ζ ∈ F, ‖ζ‖ < 1 / 2 ∧ CrossesAt I γ (fun ζ => ψ (0, ζ)) ζ) :
    ∃ ψ' : ℝ × ℂ → M, (∀ ζ, ψ' (0, ζ) = ψ (0, ζ)) ∧
      (∀ p : ℝ × ℂ, 1 / 2 ≤ ‖p.2‖ → ψ' =ᶠ[𝓝 p] ψ) ∧
      (∀ ζ, ‖ζ‖ ≤ 1 / 2 → (∀ᶠ q in 𝓝 ((0 : ℝ), ζ), ContMDiffAt 𝓘(ℝ, ℝ × ℂ) I ∞ ψ' q) ∧
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
          Manifold3.stdOrientationRealComplex).PreservesAt o ψ' (0, ζ)) ∧
      ∀ ζ ∈ F, ∀ᶠ q in 𝓝 ((0 : ℝ), ζ), ψ' q ∈ γ ↔ q.2 = ζ := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨ψ, fun _ => rfl, fun _ _ => EventuallyEq.rfl, hψ, by simp⟩
  | insert a F haF ih =>
    obtain ⟨ψ₁, h0, hout, hin, hv⟩ := ih fun ζ hζ => hF ζ (Finset.mem_insert_of_mem hζ)
    obtain ⟨ha, hca⟩ := hF a (Finset.mem_insert_self a F)
    -- a disc around the new point inside the disc of radius `1 / 2`, away from the other points
    obtain ⟨r, hr, hrF, hr2⟩ : ∃ r : ℝ, 0 < r ∧ (∀ ζ ∈ F, r < ‖ζ - a‖) ∧ r + ‖a‖ < 1 / 2 := by
      have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ ζ ∈ F, r < ‖ζ - a‖ :=
        (Finset.eventually_all F).2 fun ζ hζ => (eventually_lt_nhds (norm_pos_iff.2
          (sub_ne_zero.2 (ne_of_mem_of_not_mem hζ haF)))).filter_mono nhdsWithin_le_nhds
      have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < 1 / 2 - ‖a‖ :=
        (eventually_lt_nhds (by linarith)).filter_mono nhdsWithin_le_nhds
      obtain ⟨r, ⟨hr1, hr2⟩, hr0⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
      exact ⟨r, hr0, hr1, by linarith⟩
    obtain ⟨T, hT0, hTid, hTs, hTv⟩ := exists_straighten (hin a ha.le).1 (hin a ha.le).2
      (by simpa only [h0] using hca) hr
    refine ⟨ψ₁ ∘ T, fun ζ => by rw [Function.comp_apply, hT0, h0], fun p hp => ?_,
      fun ζ hζ => ⟨?_, ?_⟩, fun ζ hζ => ?_⟩
    · have h1 : r ≤ ‖p.2 - a‖ := by linarith [norm_sub_norm_le p.2 a]
      filter_upwards [hTid p h1, hout p hp] with q a1 a2
      rw [Function.comp_apply, a1]
      exact a2
    · have h1 := (hTs ζ).2.continuousAt.eventually (p := fun q => ContMDiffAt 𝓘(ℝ, ℝ × ℂ) I ∞ ψ₁ q)
        (by rw [hT0]; exact (hin ζ hζ).1)
      filter_upwards [h1, (hTs ζ).1] with q a1 a2
      exact a1.comp q a2.contMDiffAt
    · exact Manifold.Orientation.PreservesAt.comp (by rw [hT0]; exact (hin ζ hζ).2)
        (hTs ζ).2.preservesAt
        (by rw [hT0]; exact (hin ζ hζ).1.self_of_nhds.mdifferentiableAt (by simp))
        ((hTs ζ).2.contMDiffAt.mdifferentiableAt (by simp))
    · rcases Finset.mem_insert.1 hζ with rfl | hζF
      · exact hTv
      · filter_upwards [hTid (0, ζ) (hrF ζ hζF).le, hv ζ hζF] with q a1 a2
        rw [Function.comp_apply, a1]
        exact a2

end Clasper
