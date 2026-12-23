/-
The root covers of the exterior of a slice disc and of the ball are manifolds with boundary.
-/
import Canon.Lemmas.CassonGordon.SliceExterior.ExteriorRegular
import Canon.Lemmas.CassonGordon.SliceExterior.RootDomain
import Canon.Lemmas.Manifold.SublevelOfLevelSet

/-!
# The root covers as manifolds with boundary

For a cut function `G` of a conical tube the pairs `(x, w)` with `wⁿ = G x` form a submersive
level set of `ℝ⁴ × ℂ`, as `G` is the fibre coordinate near its zeros.  The parts over the exterior
and over the closed ball are cut out by one regular inequality, so they are compact oriented
manifolds with boundary: at a branch point of the sphere the radius is tangent to the level set,
`G` being constant along it.

## Main results

* `Knot.ConicalTube.CutFunction.exists_boundedManifold_rootExterior`: the cover of the exterior.
* `Knot.ConicalTube.CutFunction.exists_boundedManifold_rootBall`: the branched cover of the ball.
-/

open Set Metric Filter Module Function AlgebraicTopology
open scoped Manifold ContDiff Topology InnerProductSpace

noncomputable section

namespace Knot.ConicalTube.CutFunction

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {E : ConicalTube K}
  (G : CutFunction E) (n : ℕ)

/-- The differential of a cut function is surjective at its zeros. -/
theorem surjective_fderiv_of_eq_zero {x : EuclideanSpace ℝ (Fin 4)} (hx : G.toFun x = 0) :
    Surjective (fderiv ℝ G.toFun x) := by
  obtain ⟨z, w, hw, rfl⟩ := G.mem_tube x (by rw [hx, norm_zero]; norm_num)
  rw [G.apply_tube z w (by linarith)] at hx
  subst hx
  have hev : G.toFun ∘ E.toFun =ᶠ[𝓝 (z, (0 : ℂ))] Prod.snd := by
    filter_upwards [(isOpen_univ.prod isOpen_ball).mem_nhds
      (show (z, (0 : ℂ)) ∈ (univ : Set ℂ) ×ˢ ball (0 : ℂ) (1 / 2) from
        ⟨mem_univ _, mem_ball_self (by norm_num)⟩)] with q hq
    exact G.apply_tube q.1 q.2 (mem_ball_zero_iff.1 hq.2)
  have hE : DifferentiableAt ℝ E.toFun (z, (0 : ℂ)) :=
    (E.contDiffOn.contDiffAt ((isOpen_univ.prod isOpen_ball).mem_nhds
      ⟨mem_univ _, mem_ball_self one_pos⟩)).differentiableAt (by simp)
  have h := hev.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ ((G.contDiff.differentiable (by simp)) _) hE, fderiv_snd] at h
  intro b
  exact ⟨fderiv ℝ E.toFun (z, 0) (0, b),
    congrArg (fun A : ℂ × ℂ →L[ℝ] ℂ => A (0, b)) h⟩

/-- On the sphere a cut function does not vary along the radius. -/
theorem fderiv_apply_self {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ = 1) :
    fderiv ℝ G.toFun x x = 0 := by
  have hd : HasDerivAt (fun s : ℝ => G.toFun (s • x)) (fderiv ℝ G.toFun x x) 1 := by
    have h := ((G.contDiff.differentiable (by simp)) ((1 : ℝ) • x)).hasFDerivAt.comp_hasDerivAt
      (1 : ℝ) ((hasDerivAt_id (1 : ℝ)).smul_const x)
    simpa [Function.comp_def] using h
  have hev : (fun s : ℝ => G.toFun (s • x)) =ᶠ[𝓝 1] fun _ => G.toFun x := by
    filter_upwards [eventually_gt_nhds (show 1 - E.δ / 2 < (1 : ℝ) by linarith [E.δ_pos]),
      eventually_gt_nhds (one_pos (α := ℝ))] with s hs hs0
    have hn : ‖s • x‖ = s := by rw [norm_smul, Real.norm_of_nonneg hs0.le, hx, mul_one]
    rw [← G.radial (s • x) (by rw [hn]; exact hs.le), hn, inv_smul_smul₀ hs0.ne']
  exact hd.unique ((hasDerivAt_const (1 : ℝ) (G.toFun x)).congr_of_eventuallyEq hev)

/-- The differential of the root equation. -/
theorem hasFDerivAt_rootEquation (q : EuclideanSpace ℝ (Fin 4) × ℂ) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 4) × ℂ => q.2 ^ n - G.toFun q.1)
      ((((n : ℂ) * q.2 ^ (n - 1)) • ContinuousLinearMap.snd ℝ _ ℂ) -
        (fderiv ℝ G.toFun q.1).comp (ContinuousLinearMap.fst ℝ _ ℂ)) q :=
  ((((hasDerivAt_pow n q.2).hasFDerivAt.restrictScalars ℝ).comp q
    (hasFDerivAt_snd (p := q))).congr_fderiv (by ext v <;> simp [mul_comm])).sub
      (((G.contDiff.differentiable (by simp)) q.1).hasFDerivAt.comp q (hasFDerivAt_fst (p := q)))

theorem contDiff_rootEquation :
    ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 4) × ℂ => q.2 ^ n - G.toFun q.1 :=
  (contDiff_snd.pow n).sub (G.contDiff.comp contDiff_fst)

variable [NeZero n]

/-- The root equation is a submersion along its zeros. -/
theorem surjective_fderiv_rootEquation (q : EuclideanSpace ℝ (Fin 4) × ℂ)
    (hq : q.2 ^ n - G.toFun q.1 = 0) :
    Surjective (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 4) × ℂ => q.2 ^ n - G.toFun q.1) q) := by
  rw [(G.hasFDerivAt_rootEquation n q).fderiv]
  intro b
  by_cases hw : q.2 = 0
  · obtain ⟨v, hv⟩ := G.surjective_fderiv_of_eq_zero (x := q.1)
      (by rw [← sub_eq_zero.1 hq, hw, zero_pow (NeZero.ne n)]) (-b)
    exact ⟨(v, 0), by simp [hv]⟩
  · exact ⟨(0, b / ((n : ℂ) * q.2 ^ (n - 1))), by
      simp [mul_div_cancel₀ b (mul_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne n))
        (pow_ne_zero (n - 1) hw))]⟩

/-- The root equation and a function of the base are transversal where the function is regular
and, at a branch point, varies in a direction along which `G` does not. -/
theorem surjective_fderiv_rootEquation_prod {L : EuclideanSpace ℝ (Fin 4) → ℝ}
    (hL : ContDiff ℝ ∞ L) (q : EuclideanSpace ℝ (Fin 4) × ℂ) (hq : q.2 ^ n - G.toFun q.1 = 0)
    {v : EuclideanSpace ℝ (Fin 4)} (hv : fderiv ℝ L q.1 v ≠ 0)
    (hv0 : q.2 = 0 → fderiv ℝ G.toFun q.1 v = 0) :
    Surjective (fderiv ℝ
      (fun q : EuclideanSpace ℝ (Fin 4) × ℂ => (q.2 ^ n - G.toFun q.1, L q.1)) q) := by
  set A := (((n : ℂ) * q.2 ^ (n - 1)) • ContinuousLinearMap.snd ℝ _ ℂ) -
    (fderiv ℝ G.toFun q.1).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 4)) ℂ) with hA
  set B := (fderiv ℝ L q.1).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 4)) ℂ)
  rw [show fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 4) × ℂ => (q.2 ^ n - G.toFun q.1, L q.1)) q =
    A.prod B from ((G.hasFDerivAt_rootEquation n q).prodMk
      (((hL.differentiable (by simp)) q.1).hasFDerivAt.comp q (hasFDerivAt_fst (p := q)))).fderiv]
  -- a vector killed by the root equation along which the function varies
  obtain ⟨u, hu⟩ : ∃ u : ℂ, A (v, u) = 0 := by
    by_cases hw : q.2 = 0
    · exact ⟨0, by simp [hA, hv0 hw]⟩
    · exact ⟨fderiv ℝ G.toFun q.1 v / ((n : ℂ) * q.2 ^ (n - 1)), by
        simp [hA, mul_div_cancel₀ _ (mul_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne n))
          (pow_ne_zero (n - 1) hw))]⟩
  have hk : B (v, u) ≠ 0 := hv
  rintro ⟨a, b⟩
  have hsurj := G.surjective_fderiv_rootEquation n q hq
  rw [(G.hasFDerivAt_rootEquation n q).fderiv] at hsurj
  obtain ⟨p, hp⟩ := hsurj a
  refine ⟨p + ((b - B p) / B (v, u)) • (v, u), Prod.ext ?_ ?_⟩
  · show A (p + ((b - B p) / B (v, u)) • (v, u)) = a
    rw [map_add, map_smul, hu, smul_zero, add_zero]
    exact hp
  · show B (p + ((b - B p) / B (v, u)) • (v, u)) = b
    rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hk, add_sub_cancel]

omit [NeZero n] in
theorem finrank_ambient : finrank ℝ (EuclideanSpace ℝ (Fin 4) × ℂ) = 3 + 1 + finrank ℝ ℂ := by
  simp [Complex.finrank_real_complex]

/-- **The cover of the exterior is a compact oriented manifold with boundary** the cover of the
boundary, which carries the boundary of its fundamental cycles. -/
theorem exists_boundedManifold_rootExterior :
    CompactSpace (G.rootExterior n) ∧
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (G.rootExteriorBoundary n))
      (_ : IsManifold (𝓡 3) ∞ (G.rootExteriorBoundary n))
      (_ : ChartedSpace (EuclideanHalfSpace 4) (G.rootExterior n))
      (_ : IsManifold (𝓡∂ 4) ∞ (G.rootExterior n))
      (oN : Manifold.Orientation (𝓡 3) (G.rootExteriorBoundary n))
      (oW : Manifold.Orientation (𝓡∂ 4) (G.rootExterior n))
      (j : C(G.rootExteriorBoundary n, G.rootExterior n)),
      (∀ s, (j s : EuclideanSpace ℝ (Fin 4) × ℂ) = s) ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4) × ℂ) ∞
        (Subtype.val : G.rootExteriorBoundary n → EuclideanSpace ℝ (Fin 4) × ℂ) ∧
      ContMDiff (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4) × ℂ) ∞
        (Subtype.val : G.rootExterior n → EuclideanSpace ℝ (Fin 4) × ℂ) ∧
      ContMDiff (𝓡 3) (𝓡∂ 4) ∞ j ∧ (∀ s, Injective (mfderiv (𝓡 3) (𝓡∂ 4) j s)) ∧
      range j = (𝓡∂ 4).boundary (G.rootExterior n) ∧
      ∀ y : singularChain (G.rootExteriorBoundary n) 3, Manifold.IsFundamentalCycle oN y →
        ∃ w : singularChain (G.rootExterior n) 4, Manifold.IsFundamentalCycle oW w ∧
          singularChainBoundary (G.rootExterior n) 4 w = singularChainPush 3 j y := by
  have : CompactSpace (G.rootExterior n) := isCompact_iff_compactSpace.1
    (CassonGordon.isCompact_rootDomain G.contDiff.continuous G.isCompact_exterior)
  refine ⟨this, ?_⟩
  have hH : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 4) × ℂ => G.level q.1 - 1 / 2 :=
    (G.contDiff_level.comp contDiff_fst).sub contDiff_const
  have hK : ∀ q, q ∈ G.rootExterior n ↔ q.2 ^ n - G.toFun q.1 = 0 ∧ 0 ≤ G.level q.1 - 1 / 2 :=
    fun q => by
      rw [sub_eq_zero, sub_nonneg]
      exact and_comm
  have hS : ∀ q, q ∈ G.rootExteriorBoundary n ↔
      q.2 ^ n - G.toFun q.1 = 0 ∧ G.level q.1 - 1 / 2 = 0 := fun q => by
    rw [sub_eq_zero, sub_eq_zero]
    exact and_comm
  have hs₀ : ∀ q : EuclideanSpace ℝ (Fin 4) × ℂ, q.2 ^ n - G.toFun q.1 = 0 →
      G.level q.1 - 1 / 2 = 0 → Surjective (fderiv ℝ
        (fun q : EuclideanSpace ℝ (Fin 4) × ℂ =>
          (q.2 ^ n - G.toFun q.1, G.level q.1 - 1 / 2)) q) := by
    intro q hq h0
    obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ (fun x => G.level x - 1 / 2) q.1 v ≠ 0 := by
      by_contra! hv
      refine G.fderiv_level_ne_zero (sub_eq_zero.1 h0) (ContinuousLinearMap.ext fun v => ?_)
      rw [← fderiv_sub_const (1 / 2 : ℝ)]
      exact hv v
    refine G.surjective_fderiv_rootEquation_prod n (G.contDiff_level.sub contDiff_const) q hq hv
      fun hw => absurd ?_ (G.apply_ne_zero_of_mem_exterior (sub_eq_zero.1 h0).ge)
    rw [← sub_eq_zero.1 hq, hw, zero_pow (NeZero.ne n)]
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 4) × ℂ) = 3 + finrank ℝ (ℂ × ℝ) := by
    simp [Complex.finrank_real_complex]
  obtain ⟨cs, hm, j, hj, hv, hjs, hjd, hjb, oW, oN, ho⟩ := Manifold.exists_manifold_sublevel
    (G.contDiff_rootEquation n) (G.surjective_fderiv_rootEquation n) hH hK hs₀
    finrank_ambient hS hE
  have hSb := Manifold.isSubmersiveLevelSet_boundary (S := G.rootExteriorBoundary n)
    (G.contDiff_rootEquation n) hH hs₀ hS
  exact ⟨hSb.chartedSpace hE, hSb.isManifold hE, cs, hm, oN, oW, j, hj,
    hSb.contMDiff_val hE, hv, hjs, hjd, hjb, ho⟩

/-- **The branched cover of the ball is a compact oriented manifold with boundary** the part over
the sphere, which carries the boundary of its fundamental cycles. -/
theorem exists_boundedManifold_rootBall :
    CompactSpace (G.rootBall n) ∧
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3))
        {q : EuclideanSpace ℝ (Fin 4) × ℂ | ‖q.1‖ = 1 ∧ q.2 ^ n = G.toFun q.1})
      (_ : IsManifold (𝓡 3) ∞
        {q : EuclideanSpace ℝ (Fin 4) × ℂ | ‖q.1‖ = 1 ∧ q.2 ^ n = G.toFun q.1})
      (_ : ChartedSpace (EuclideanHalfSpace 4) (G.rootBall n))
      (_ : IsManifold (𝓡∂ 4) ∞ (G.rootBall n))
      (oR : Manifold.Orientation (𝓡 3)
        {q : EuclideanSpace ℝ (Fin 4) × ℂ | ‖q.1‖ = 1 ∧ q.2 ^ n = G.toFun q.1})
      (oW : Manifold.Orientation (𝓡∂ 4) (G.rootBall n))
      (j : C({q : EuclideanSpace ℝ (Fin 4) × ℂ | ‖q.1‖ = 1 ∧ q.2 ^ n = G.toFun q.1},
        G.rootBall n)),
      (∀ s, (j s : EuclideanSpace ℝ (Fin 4) × ℂ) = s) ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4) × ℂ) ∞ (Subtype.val :
        {q : EuclideanSpace ℝ (Fin 4) × ℂ | ‖q.1‖ = 1 ∧ q.2 ^ n = G.toFun q.1} →
          EuclideanSpace ℝ (Fin 4) × ℂ) ∧
      ContMDiff (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4) × ℂ) ∞
        (Subtype.val : G.rootBall n → EuclideanSpace ℝ (Fin 4) × ℂ) ∧
      ContMDiff (𝓡 3) (𝓡∂ 4) ∞ j ∧ (∀ s, Injective (mfderiv (𝓡 3) (𝓡∂ 4) j s)) ∧
      range j = (𝓡∂ 4).boundary (G.rootBall n) ∧
      ∀ y : singularChain
          {q : EuclideanSpace ℝ (Fin 4) × ℂ | ‖q.1‖ = 1 ∧ q.2 ^ n = G.toFun q.1} 3,
        Manifold.IsFundamentalCycle oR y →
        ∃ w : singularChain (G.rootBall n) 4, Manifold.IsFundamentalCycle oW w ∧
          singularChainBoundary (G.rootBall n) 4 w = singularChainPush 3 j y := by
  have hcl : G.rootBall n = CassonGordon.rootDomain (closedBall 0 1) G.toFun n :=
    Set.ext fun q => and_congr_left' mem_closedBall_zero_iff.symm
  have : CompactSpace (G.rootBall n) := isCompact_iff_compactSpace.1 (by
    rw [hcl]
    exact CassonGordon.isCompact_rootDomain G.contDiff.continuous (isCompact_closedBall _ _))
  refine ⟨this, ?_⟩
  have hL : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) => 1 - ‖x‖ ^ 2 :=
    contDiff_const.sub (contDiff_norm_sq ℝ)
  have hH : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 4) × ℂ => 1 - ‖q.1‖ ^ 2 :=
    hL.comp contDiff_fst
  have hK : ∀ q, q ∈ G.rootBall n ↔ q.2 ^ n - G.toFun q.1 = 0 ∧ 0 ≤ 1 - ‖q.1‖ ^ 2 :=
    fun q => by
      rw [sub_eq_zero, sub_nonneg, sq_le_one_iff_abs_le_one, abs_norm]
      exact and_comm
  have hS : ∀ q : EuclideanSpace ℝ (Fin 4) × ℂ,
      q ∈ {q : EuclideanSpace ℝ (Fin 4) × ℂ | ‖q.1‖ = 1 ∧ q.2 ^ n = G.toFun q.1} ↔
        q.2 ^ n - G.toFun q.1 = 0 ∧ 1 - ‖q.1‖ ^ 2 = 0 := fun q => by
    rw [sub_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℝ)),
      pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
    exact and_comm
  have hs₀ : ∀ q : EuclideanSpace ℝ (Fin 4) × ℂ, q.2 ^ n - G.toFun q.1 = 0 →
      1 - ‖q.1‖ ^ 2 = 0 → Surjective (fderiv ℝ
        (fun q : EuclideanSpace ℝ (Fin 4) × ℂ =>
          (q.2 ^ n - G.toFun q.1, 1 - ‖q.1‖ ^ 2)) q) := by
    intro q hq h0
    have h1 : ‖q.1‖ = 1 :=
      (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (sub_eq_zero.1 h0).symm
    refine G.surjective_fderiv_rootEquation_prod n hL q hq (v := q.1) ?_
      fun _ => G.fderiv_apply_self h1
    rw [((hasStrictFDerivAt_norm_sq q.1).hasFDerivAt.const_sub 1).fderiv]
    simp [h1]
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 4) × ℂ) = 3 + finrank ℝ (ℂ × ℝ) := by
    simp [Complex.finrank_real_complex]
  obtain ⟨cs, hm, j, hj, hv, hjs, hjd, hjb, oW, oR, ho⟩ := Manifold.exists_manifold_sublevel
    (G.contDiff_rootEquation n) (G.surjective_fderiv_rootEquation n) hH hK hs₀
    finrank_ambient hS hE
  have hSb := Manifold.isSubmersiveLevelSet_boundary
    (G.contDiff_rootEquation n) hH hs₀ hS
  exact ⟨hSb.chartedSpace hE, hSb.isManifold hE, cs, hm, oR, oW, j, hj,
    hSb.contMDiff_val hE, hv, hjs, hjd, hjb, ho⟩

end Knot.ConicalTube.CutFunction

end
