/-
A leg of a plaque as a graph over the height in coordinates round the plaque.
-/
import Canon.Lemmas.RibbonGraph.Pushdown.LegCoordinates
import Canon.Lemmas.RibbonGraph.Tail.Cross
import Canon.Lemmas.Skein.Wall.LineClamp
import Canon.RibbonDiagram.Figure

/-!
# Legs as graphs over the height

An immersed square extends to a map of space, positive at the square, that reads the standard
square as it.  In these coordinates a curve attached to the top base is near its end a graph over
the height that leaves the square vertically, with a framing in horizontal directions whose front
component is positive.

## Main results

* `SkeinStructure.GraphBasis.exists_plaqueTube`: the coordinates round an immersed square.
* `SkeinStructure.GraphBasis.exists_legGraph`: a leg as a graph over the height.
-/

open RibbonGraphB Set Filter Function
open scoped ContDiff Topology

noncomputable section

namespace SkeinStructure.GraphBasis

/-- A function of the line smooth round a point agrees near it with a smooth function. -/
theorem exists_contDiff_eq_near {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F}
    {x ρ : ℝ} (hρ : 0 < ρ) (hf : ContDiffOn ℝ ∞ f (Metric.ball x ρ)) :
    ∃ g : ℝ → F, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨c, hc, -, -, hid, hb, -, -⟩ := Skein.KRel.exists_contDiff_monotone_clamp (half_pos hρ)
  refine ⟨fun t => f (x + c (t - x)), contDiff_iff_contDiffAt.2 fun t => ?_,
    eventually_of_mem (Metric.ball_mem_nhds x (show 0 < ρ / 4 by positivity)) fun t ht => ?_⟩
  · have hmem : x + c (t - x) ∈ Metric.ball x ρ := by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left]
      linarith [hb (t - x)]
    exact (hf.contDiffAt (Metric.isOpen_ball.mem_nhds hmem)).comp t
      (contDiffAt_const.add (hc.contDiffAt.comp t (contDiffAt_id.sub contDiffAt_const)))
  · rw [Metric.mem_ball, Real.dist_eq] at ht
    show f (x + c (t - x)) = f t
    rw [hid _ (by linarith), add_sub_cancel]

/-- **Coordinates round an immersed square.** -/
theorem exists_plaqueTube {P : ℝ × ℝ → ℝ × ℝ × ℝ} (hP : ContDiff ℝ ∞ P)
    (himm : ∀ q ∈ unitSquare, Injective (fderiv ℝ P q)) :
    ∃ Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ Φ ∧
      (∀ q, Φ (RibbonDiagramB.square q) = P q) ∧
      ∀ q ∈ unitSquare, 0 < det3 (fderiv ℝ Φ (RibbonDiagramB.square q) (1, 0, 0))
        (fderiv ℝ Φ (RibbonDiagramB.square q) (0, 1, 0))
        (fderiv ℝ Φ (RibbonDiagramB.square q) (0, 0, 1)) := by
  set π : ℝ × ℝ × ℝ → ℝ × ℝ := fun v => (2 * (v.2.1 - 1 / 4), 3 * (v.2.2 - 1 / 3)) with hπ
  have hdP : ∀ w, ContDiff ℝ ∞ fun q => fderiv ℝ P q w := fun w =>
    (hP.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hN : ContDiff ℝ ∞ (chartNormal P) := by
    have a := hdP (1, 0)
    have b := hdP (0, 1)
    exact ((a.snd.fst.mul b.snd.snd).sub (a.snd.snd.mul b.snd.fst)).prodMk
      (((a.snd.snd.mul b.fst).sub (a.fst.mul b.snd.snd)).prodMk
        ((a.fst.mul b.snd.fst).sub (a.snd.fst.mul b.fst)))
  have hπc : ContDiff ℝ ∞ π := by rw [hπ]; fun_prop
  set Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
    fun v => P (π v) + (v.1 - 1 / 2) • chartNormal P (π v) with hΦdef
  have hΦ : ContDiff ℝ ∞ Φ :=
    (hP.comp hπc).add ((contDiff_fst.sub contDiff_const).smul (hN.comp hπc))
  have hplane : ∀ q, π (RibbonDiagramB.square q) = q := fun q => by
    refine Prod.ext ?_ ?_ <;> simp only [hπ, RibbonDiagramB.square] <;> ring
  refine ⟨Φ, hΦ, fun q => ?_, fun q hq => ?_⟩
  · show P (π _) + _ = _
    rw [hplane, show (RibbonDiagramB.square q).1 = 1 / 2 from rfl, sub_self, zero_smul, add_zero]
  · set v := RibbonDiagramB.square q with hv
    let D : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
      (2 • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
        (3 • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
    have hπd : HasFDerivAt π D v :=
      (((hasFDerivAt_fst.comp v hasFDerivAt_snd).sub_const (1 / 4 : ℝ)).const_mul 2).prodMk
        (((hasFDerivAt_snd.comp v hasFDerivAt_snd).sub_const (1 / 3 : ℝ)).const_mul 3)
          |>.congr_fderiv (by ext <;> simp [D])
    have hd : HasFDerivAt Φ ((fderiv ℝ P (π v)).comp D +
        ((v.1 - 1 / 2) • (fderiv ℝ (chartNormal P) (π v)).comp D +
          (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight (chartNormal P (π v)))) v :=
      (((hP.differentiable (by simp)) _).hasFDerivAt.comp v hπd).add
        ((hasFDerivAt_fst.sub_const (1 / 2 : ℝ)).smul
          (((hN.differentiable (by simp)) _).hasFDerivAt.comp v hπd))
    have hv1 : v.1 - 1 / 2 = 0 := sub_self _
    have hind := linearIndependent_partials (himm q hq)
    have e2 : ((2 : ℝ), (0 : ℝ)) = (2 : ℝ) • ((1 : ℝ), (0 : ℝ)) := by simp
    have e3 : ((0 : ℝ), (3 : ℝ)) = (3 : ℝ) • ((0 : ℝ), (1 : ℝ)) := by simp
    have key := det3_cross3_pos hind
    rw [hd.fderiv, hplane, hv1]
    simp only [D, zero_smul, zero_add, add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', one_smul, add_zero, nsmul_eq_mul, Nat.cast_ofNat, mul_zero,
      mul_one, smul_apply]
    rw [show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, map_zero, zero_add, e2, e3, map_smul, map_smul]
    simp only [chartNormal] at *
    simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at key ⊢
    linarith

/-- **A leg as a graph over the height.**  In coordinates in which the standard square is a plaque
a leg on the top base is near its end the graph over the height of two functions, its framing is
horizontal up to a multiple of the velocity, and `σ` is the slope of the framing. -/
theorem exists_legGraph {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {P : ℝ × ℝ → ℝ × ℝ × ℝ}
    {γ ν : ℝ → ℝ × ℝ × ℝ} {x : ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hsq : ∀ q, Φ (RibbonDiagramB.square q) = P q)
    (hdet : 0 < det3 (fderiv ℝ Φ (RibbonDiagramB.square (x, 1)) (1, 0, 0))
      (fderiv ℝ Φ (RibbonDiagramB.square (x, 1)) (0, 1, 0))
      (fderiv ℝ Φ (RibbonDiagramB.square (x, 1)) (0, 0, 1)))
    (hγ : ContDiff ℝ ∞ γ) (hν : ContDiff ℝ ∞ ν) (hleg : IsLegAt γ ν P false true x) :
    ∃ (T X Y σ : ℝ → ℝ) (ρ : ℝ), 0 < ρ ∧ ContDiff ℝ ∞ T ∧ ContDiff ℝ ∞ X ∧ ContDiff ℝ ∞ Y ∧
      ContDiff ℝ ∞ σ ∧ T (2 / 3) = 0 ∧ X (2 / 3) = 1 / 2 ∧ deriv X (2 / 3) = 0 ∧
      Y (2 / 3) = 1 / 4 + x / 2 ∧
      ∀ ζ, |ζ - 2 / 3| ≤ ρ → 0 < deriv T ζ ∧ Φ (X ζ, Y ζ, ζ) = γ (T ζ) ∧
        ∃ μ > (0 : ℝ), ∃ k : ℝ, fderiv ℝ Φ (X ζ, Y ζ, ζ) (1, σ ζ, 0) =
          μ • ν (T ζ) + k • deriv γ (T ζ) := by
  -- the coordinates of the library
  let A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun u => (1 / 2 + u.1, 1 / 4 + u.2.1 / 2, 1 / 3 + u.2.2 / 3)
  let L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    (((2⁻¹ : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      ((3⁻¹ : ℝ) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
  have hLv : ∀ v : ℝ × ℝ × ℝ, L v = (v.1, v.2.1 / 2, v.2.2 / 3) := fun v => by
    simp [L, div_eq_inv_mul]
  have hAd : ∀ u, HasFDerivAt A L u := fun u => by
    have e : A = fun u => ((1 / 2, 1 / 4, 1 / 3) : ℝ × ℝ × ℝ) + L u := funext fun v => by
      simp [A, hLv]
    rw [e]
    exact L.hasFDerivAt.const_add _
  have hA : ContDiff ℝ ∞ A := by fun_prop
  set Φ₁ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun u => Φ (A u) with hΦ₁def
  have hΦd : ∀ u v, fderiv ℝ Φ₁ u v = fderiv ℝ Φ (A u) (L v) := fun u v => by
    rw [show fderiv ℝ Φ₁ u = _ from ((hΦ.differentiable (by simp) _).hasFDerivAt.comp u
      (hAd u)).fderiv]
    rfl
  have hA0 : ∀ q : ℝ × ℝ, A (0, q) = RibbonDiagramB.square q := fun q => by
    simp [A, RibbonDiagramB.square]
  have hlev : level true = 1 := rfl
  obtain ⟨g, μ, ρ₀, a, b, ⟨hρ₀, hg, hμ, hgγ, hμν⟩, hb, hg0, hgd, hμ0⟩ :=
    Pushdown.exists_legCoordinates (Φ := Φ₁) (hΦ.comp hA)
      (by
        simp only [hΦd, hA0, hlev, hLv]
        rw [show ((0 : ℝ), (1 : ℝ) / 2, (0 : ℝ) / 3) = (1 / 2 : ℝ) • ((0 : ℝ), (1 : ℝ), (0 : ℝ))
          by simp, show ((0 : ℝ), (0 : ℝ) / 2, (1 : ℝ) / 3) =
            (1 / 3 : ℝ) • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) by simp,
          show ((1 : ℝ), (0 : ℝ) / 2, (0 : ℝ) / 3) = (1, 0, 0) by simp, map_smul, map_smul]
        simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hdet ⊢
        linarith)
      hγ hν hleg (by rw [hlev]; exact (congrArg Φ (hA0 _)).trans (hsq _))
      (fun w => by
        have e : (fun q : ℝ × ℝ => Φ₁ (0, q)) = P := funext fun q =>
          (congrArg Φ (hA0 q)).trans (hsq q)
        have h := (((hΦ.comp hA).differentiable (by simp)) (0, x, level true)).hasFDerivAt.comp
          (x, level true) (hasFDerivAt_prodMk_right (0 : ℝ) (x, level true))
        rw [← e, show fderiv ℝ (fun q : ℝ × ℝ => Φ₁ (0, q)) (x, level true) = _ from h.fderiv]
        rfl)
  rw [show level false = 0 from rfl] at hg hμ hgγ hμν hg0 hgd hμ0
  rw [show -outward false * (b * outward true) = b by simp [outward]] at hgd
  have hball : IsOpen (Metric.ball (0 : ℝ) ρ₀) := Metric.isOpen_ball
  have h00 : (0 : ℝ) ∈ Metric.ball (0 : ℝ) ρ₀ := Metric.mem_ball_self hρ₀
  have hgdiff : ∀ t ∈ Metric.ball (0 : ℝ) ρ₀, DifferentiableAt ℝ g t := fun t ht =>
    (hg.contDiffAt (hball.mem_nhds ht)).differentiableAt (by simp)
  have hgc : ContDiffOn ℝ ∞ (deriv g) (Metric.ball 0 ρ₀) := hg.deriv_of_isOpen hball (by simp)
  -- the parameter as a function of the height
  set f : ℝ → ℝ := fun t => 1 / 3 + (g t).2.2 / 3 with hf
  have hfd : ∀ t ∈ Metric.ball (0 : ℝ) ρ₀, HasDerivAt f ((deriv g t).2.2 / 3) t := fun t ht =>
    (HasDerivAt.div_const (hgdiff t ht).hasDerivAt.snd.snd 3).const_add _
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Metric.ball (0 : ℝ) ρ₀ ∧ 0 < (deriv g t).2.2 := by
    refine (hball.eventually_mem h00).and (continuousAt_const.eventually_lt
      ((hgc.continuousOn.continuousAt (hball.mem_nhds h00)).snd.snd) ?_)
    show (0 : ℝ) < (deriv g 0).2.2
    rw [hgd]
    exact hb
  obtain ⟨δ, hδ, hδn⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hnear
  have hδm : ∀ t, |t - 0| ≤ δ → t ∈ Metric.ball (0 : ℝ) ρ₀ ∧ 0 < (deriv g t).2.2 := fun t ht =>
    hδn (by rwa [Metric.mem_closedBall, Real.dist_eq])
  obtain ⟨c, T, -, hcid, -, -, hT, hTleft, hTright⟩ :=
    Skein.KRel.exists_clamp_contDiff_inverse (g := f) (s₀ := 0) hδ
      (fun t ht => contDiffAt_const.add
        ((((hg.contDiffAt (hball.mem_nhds (hδm t ht).1)).snd).snd).div_const 3))
      fun t ht => by
        rw [(hfd t (hδm t ht).1).deriv]
        have := (hδm t ht).2
        positivity
  have hf0 : f 0 = 2 / 3 := by
    simp only [hf, hg0, hlev]
    norm_num
  have hT0 : T (2 / 3) = 0 := by
    have := hTleft 0
    rwa [hcid 0 (by simp; linarith), zero_add, sub_self, mul_zero, add_zero, hf0] at this
  -- the framing and the curve continued
  set Q : ℝ → ℝ := fun t =>
    ((μ t).2.1 / 2 - (μ t).2.2 / (deriv g t).2.2 * ((deriv g t).2.1 / 2)) /
      ((μ t).1 - (μ t).2.2 / (deriv g t).2.2 * (deriv g t).1) with hQ
  have hQev : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Metric.ball (0 : ℝ) ρ₀ ∧ 0 < (deriv g t).2.2 ∧
      0 < (μ t).1 - (μ t).2.2 / (deriv g t).2.2 * (deriv g t).1 := by
    have hd : ContinuousAt (deriv g) 0 := hgc.continuousOn.continuousAt (hball.mem_nhds h00)
    have hm : ContinuousAt μ 0 := hμ.continuousOn.continuousAt (hball.mem_nhds h00)
    refine (hnear.and ?_).mono fun t ht => ⟨ht.1.1, ht.1.2, ht.2⟩
    refine continuousAt_const.eventually_lt (hm.fst.sub
      ((hm.snd.snd.div₀ hd.snd.snd (by rw [hgd]; exact hb.ne')).mul hd.fst)) ?_
    simpa [hgd] using hμ0
  obtain ⟨ρ₂, hρ₂, hρ₂m⟩ := Metric.eventually_nhds_iff_ball.1 hQev
  have hQc : ContDiffOn ℝ ∞ Q (Metric.ball 0 ρ₂) := by
    have hs : Metric.ball (0 : ℝ) ρ₂ ⊆ Metric.ball 0 ρ₀ := fun t ht => (hρ₂m t ht).1
    have m := hμ.mono hs
    have d := hgc.mono hs
    have q := m.snd.snd.div d.snd.snd fun t ht => (hρ₂m t ht).2.1.ne'
    exact ((m.snd.fst.div_const 2).sub (q.mul (d.snd.fst.div_const 2))).div
      (m.fst.sub (q.mul d.fst)) fun t ht => (hρ₂m t ht).2.2.ne'
  obtain ⟨gg, hgg, hgge⟩ := exists_contDiff_eq_near hρ₀ hg
  obtain ⟨QQ, hQQ, hQQe⟩ := exists_contDiff_eq_near hρ₂ hQc
  have hTlim : Tendsto T (𝓝 (2 / 3)) (𝓝 0) := hT0 ▸ hT.continuous.continuousAt
  have hev : ∀ᶠ ζ in 𝓝 (2 / 3 : ℝ), gg (T ζ) = g (T ζ) ∧ QQ (T ζ) = Q (T ζ) ∧
      T ζ ∈ Metric.ball (0 : ℝ) ρ₂ ∧ |T ζ| < δ / 2 := by
    refine (hTlim.eventually (hgge.and (hQQe.and ((Metric.isOpen_ball.eventually_mem
      (Metric.mem_ball_self hρ₂)).and (Metric.isOpen_ball.eventually_mem
      (Metric.mem_ball_self (half_pos hδ))))))).mono fun ζ h => ⟨h.1, h.2.1, h.2.2.1, ?_⟩
    simpa [Real.dist_eq] using h.2.2.2
  have hfT : ∀ ζ, |T ζ| < δ / 2 → f (T ζ) = ζ := fun ζ h => by
    have := hTright ζ
    rwa [hcid _ h.le, zero_add, sub_self, mul_zero, add_zero] at this
  obtain ⟨ρ, hρ, hρm⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hev.eventually_nhds
  have hX0 : gg (T (2 / 3)) = (0, x, 1) := by
    rw [hT0, hgge.self_of_nhds, hg0, hlev]
  refine ⟨T, fun ζ => 1 / 2 + (gg (T ζ)).1, fun ζ => 1 / 4 + (gg (T ζ)).2.1 / 2,
    fun ζ => QQ (T ζ), ρ, hρ, hT, contDiff_const.add (hgg.comp hT).fst,
    contDiff_const.add ((hgg.comp hT).snd.fst.div_const 2), hQQ.comp hT, hT0,
    by simp [hX0], ?_, by simp [hX0], fun ζ hζ => ?_⟩
  · have hd : HasDerivAt (fun ζ => 1 / 2 + (gg (T ζ)).1)
        (deriv T (2 / 3) • deriv gg (T (2 / 3))).1 (2 / 3) :=
      (((hgg.differentiable (by simp) _).hasDerivAt.scomp (2 / 3)
        (hT.differentiable (by simp) _).hasDerivAt).fst).const_add _
    rw [hd.deriv, hT0, hgge.deriv_eq, hgd]
    simp
  have hev' : ∀ᶠ z in 𝓝 ζ, _ := hρm (show ζ ∈ Metric.closedBall (2 / 3 : ℝ) ρ by
    rwa [Metric.mem_closedBall, Real.dist_eq])
  obtain ⟨hgt, hQt, hm₂, hTt⟩ := hev'.self_of_nhds
  set t := T ζ
  obtain ⟨htb, hg3, hden⟩ := hρ₂m t hm₂
  have hpt : ((1 / 2 + (gg t).1, 1 / 4 + (gg t).2.1 / 2, ζ) : ℝ × ℝ × ℝ) = A (g t) := by
    rw [hgt]
    exact Prod.ext rfl (Prod.ext rfl (hfT ζ hTt).symm)
  refine ⟨?_, by rw [hpt]; exact hgγ t htb, ?_⟩
  · have h := ((hfd t htb).comp ζ (hT.differentiable (by simp) ζ).hasDerivAt).congr_of_eventuallyEq
      (f₁ := id) (hev'.mono fun z hz => (hfT z hz.2.2.2).symm)
    have h1 := h.unique (hasDerivAt_id ζ)
    by_contra hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos
      (show (0 : ℝ) ≤ (deriv g t).2.2 / 3 by positivity) (not_lt.1 hn)]
  · have hvel : fderiv ℝ Φ (A (g t)) (L (deriv g t)) = deriv γ t := by
      rw [← hΦd, ← deriv_comp_space (Θ := Φ₁) ((hΦ.comp hA).differentiable (by simp) _)
        (hgdiff t htb)]
      exact EventuallyEq.deriv_eq (eventually_of_mem (hball.mem_nhds htb) hgγ)
    set den := (μ t).1 - (μ t).2.2 / (deriv g t).2.2 * (deriv g t).1 with hd
    refine ⟨den⁻¹, inv_pos.2 hden, -(den⁻¹ * ((μ t).2.2 / (deriv g t).2.2)), ?_⟩
    show fderiv ℝ Φ (1 / 2 + (gg t).1, 1 / 4 + (gg t).2.1 / 2, ζ) (1, QQ t, 0) = _
    rw [hpt, hQt, ← hμν t htb, hΦd, ← hvel]
    simp only [← map_smul, ← map_add, hLv]
    congr 1
    have hg3' := hg3.ne'
    simp only [hQ, ← hd, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only
    · rw [show den⁻¹ * (μ t).1 + -(den⁻¹ * ((μ t).2.2 / (deriv g t).2.2)) * (deriv g t).1 =
        den⁻¹ * den by rw [hd]; ring, inv_mul_cancel₀ hden.ne']
    · field_simp
      ring
    · field_simp
      ring

end SkeinStructure.GraphBasis

end
