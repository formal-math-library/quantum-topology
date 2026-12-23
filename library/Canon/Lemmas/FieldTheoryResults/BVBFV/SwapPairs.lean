/-
Forms on pairs of points under the exchange of the points.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.GaugeChange.TwoPointRegion
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.SmoothPairForm
import Canon.Lemmas.Manifold.BoundaryKernel.SphereSwap

/-!
# The exchange of the two points

The pull-back of a form on pairs of points by the exchange of the points is again smooth on the
blown-up pairs, takes the boundary conditions at one point to the other, and multiplies the
integrals over small spheres by the degree of the antipodal map.

## Main definitions

* `FieldTheoryResults.BVBFV.transposeForm η`: the pull-back by the exchange.

## Main results

* `FieldTheoryResults.BVBFV.transposeForm_apply`: its values.
* `FieldTheoryResults.BVBFV.isSmoothOnTwoPoints_transposeForm`: smoothness on the blown-up pairs.
* `FieldTheoryResults.BVBFV.tendsto_integral_spherePair_transposeForm`: the integrals over small spheres.
-/

open Set Filter
open scoped Manifold ContDiff Topology
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {q : ℕ}

/-- The pull-back of a form on pairs by the exchange of the two points. -/
def transposeForm (η : P.PairForm q) : P.PairForm q :=
  Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
    Prod.swap η

/-- The exchange is smooth. -/
theorem contMDiff_swap : ContMDiff ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
    ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ∞ (Prod.swap : P.M × P.M → P.M × P.M) :=
  contMDiff_snd.prodMk contMDiff_fst

/-- **The values of the transpose.** -/
theorem transposeForm_apply (η : P.PairForm q) (x : P.M × P.M)
    (w : Fin q → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) x) :
    transposeForm η x w = η x.swap fun i => ((w i).2, (w i).1) := by
  rw [transposeForm, Manifold.pullback_apply]
  refine congrArg (η x.swap) (funext fun i => ?_)
  rw [show (Prod.swap : P.M × P.M → P.M × P.M) = fun z => (z.2, z.1) from rfl,
    mfderiv_prodMk mdifferentiableAt_snd mdifferentiableAt_fst, mfderiv_snd, mfderiv_fst]
  rfl

/-- Transposing twice does nothing. -/
theorem transposeForm_transposeForm (η : P.PairForm q) : transposeForm (transposeForm η) = η := by
  funext x
  refine ContinuousAlternatingMap.ext fun w => ?_
  refine (transposeForm_apply (transposeForm η) x w).trans ?_
  exact transposeForm_apply η x.swap fun i => ((w i).2, (w i).1)

/-- The transpose of a difference. -/
theorem transposeForm_sub (η η' : P.PairForm q) :
    transposeForm (η - η') = transposeForm η - transposeForm η' :=
  Manifold.pullback_sub _ η η'

/-- The transpose commutes with the exterior derivative at the smooth points. -/
theorem extDeriv_transposeForm {η : P.PairForm q} {x : P.M × P.M}
    (hη : ContDiffWithinAt ℝ ∞
      (Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) x.swap η)
      (range ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))))
      (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) x.swap x.swap)) :
    Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (transposeForm η) x =
      transposeForm (Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η) x :=
  Manifold.extDeriv_pullback_apply (Eventually.of_forall fun z => contMDiff_swap z)
    (hη.differentiableWithinAt (by simp))

/-- The coordinates of nearby pairs of the exchanged pair. -/
def nearbySwap (c : NearbyPair n) : NearbyPair n :=
  (c.1, c.2.1, c.2.2.1 + c.2.2.2.1 • c.2.2.2.2, c.2.2.2.1, -c.2.2.2.2)

/-- The exchanged coordinates describe the exchanged pair. -/
theorem nearbyPairMap_nearbySwap (c : NearbyPair n) :
    nearbyPairMap (nearbySwap c) = (nearbyPairMap c).swap := by
  simp only [nearbyPairMap, nearbySwap, Prod.swap_prod_mk, smul_neg, add_neg_cancel_right]

/-- The domain of the coordinates is preserved. -/
theorem mapsTo_nearbySwap (x₀ : P.M) :
    MapsTo nearbySwap (nearbyPairDomain P x₀) (nearbyPairDomain P x₀) := by
  rintro c ⟨ht, hr, hw, hp, hq, hor, h1, h2⟩
  have e := nearbyPairMap_nearbySwap c
  refine ⟨ht, hr, neg_ne_zero.2 hw, hq, ?_, ?_, ?_, ?_⟩
  · show 0 ≤ (c.2.2.1 + c.2.2.2.1 • c.2.2.2.2 + c.2.2.2.1 • -c.2.2.2.2) 0
    rwa [smul_neg, add_neg_cancel_right]
  · show 0 < (c.2.2.1 + c.2.2.2.1 • c.2.2.2.2) 0 ∨ 0 < c.2.2.2.1
    rcases hr.lt_or_eq with h | h
    · exact Or.inr h
    · rw [← h, zero_smul, add_zero]
      exact Or.inl (hor.resolve_right fun h' => h'.ne h)
  · rw [e]
    exact h2
  · rw [e]
    exact h1

/-- **The transpose is smooth on the blown-up pairs.** -/
theorem isSmoothOnTwoPoints_transposeForm {η : P.PairForm q} (h : IsSmoothOnTwoPoints P η) :
    IsSmoothOnTwoPoints P (transposeForm η) := by
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  refine isSmoothOnTwoPointsIn_univ_iff.1 ⟨fun z hz => ?_, fun x₀ => ?_⟩
  · exact Manifold.contDiffWithinAt_formInChart_pullback
      (Eventually.of_forall fun z' => contMDiff_swap z')
      (h.contDiffWithinAt z.swap fun e => hz.2 e.symm)
  obtain ⟨F, hF, hFe⟩ := h.2 x₀
  set σ : NearbyPair n → NearbyPair n := nearbySwap
  have hσs : ContDiff ℝ ∞ σ :=
    contDiff_fst.prodMk (contDiff_snd.fst.prodMk
      ((contDiff_snd.snd.fst.add (contDiff_snd.snd.snd.fst.smul contDiff_snd.snd.snd.snd)).prodMk
        (contDiff_snd.snd.snd.fst.prodMk contDiff_snd.snd.snd.snd.neg)))
  refine ⟨fun c => (F (σ c)).compContinuousLinearMap (fderiv ℝ σ c), ?_, fun c hc ht hr => ?_⟩
  · exact (Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
      ((hF.comp hσs.contDiffOn fun c hc => mapsTo_nearbySwap x₀ hc.1).prodMk
        (hσs.fderiv_right (by simp)).contDiffOn)).congr fun c _ => rfl
  set ab := nearbyPairMap c with hab
  set Sw : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) :=
    (ContinuousLinearMap.snd ℝ _ _).prod (ContinuousLinearMap.fst ℝ _ _)
  have hab' : ab ∈ (extChartAt II (x₀, x₀)).target := nearbyPairMap_mem_target hc.1
  have habr : ab ∈ range II := extChartAt_target_subset_range _ hab'
  have hJev : (extChartAt II (x₀, x₀) ∘ Prod.swap ∘ (extChartAt II (x₀, x₀)).symm)
      =ᶠ[𝓝[range II] ab] Sw := by
    filter_upwards [extChartAt_target_mem_nhdsWithin_of_mem hab'] with p hp
    simp only [II, extChartAt_prod] at hp ⊢
    exact Prod.ext ((extChartAt (𝓡∂ (n + 1)) x₀).right_inv hp.2)
      ((extChartAt (𝓡∂ (n + 1)) x₀).right_inv hp.1)
  have hfz : Prod.swap ((extChartAt II (x₀, x₀)).symm ab) ∈ (extChartAt II (x₀, x₀)).source := by
    simp only [II, extChartAt_prod]
    exact ⟨(extChartAt (𝓡∂ (n + 1)) x₀).map_target hc.1.2.2.2.2.2.2.2,
      (extChartAt (𝓡∂ (n + 1)) x₀).map_target hc.1.2.2.2.2.2.2.1⟩
  have hread := formInChartB_pullback_apply_eq (I := II) (I' := II) (y₀ := (x₀, x₀)) hab' hfz
    ((contMDiff_swap _).mdifferentiableAt (by simp)) η
  rw [hJev.fderivWithin_eq_of_mem habr,
    (Sw.differentiableAt).fderivWithin (II.uniqueDiffOn ab habr), ContinuousLinearMap.fderiv,
    show (extChartAt II (x₀, x₀) ∘ Prod.swap ∘ (extChartAt II (x₀, x₀)).symm) ab = Sw ab from
      hJev.self_of_nhdsWithin habr] at hread
  have hn := contDiff_nearbyPairMap (n := n)
  have hder : (fderiv ℝ nearbyPairMap (σ c)).comp (fderiv ℝ σ c) =
      Sw.comp (fderiv ℝ nearbyPairMap c) := by
    rw [← fderiv_comp _ (hn.differentiable (by simp) _) (hσs.differentiable (by simp) c),
      show nearbyPairMap ∘ σ = Sw ∘ nearbyPairMap from funext nearbyPairMap_nearbySwap,
      fderiv_comp _ Sw.differentiableAt (hn.differentiable (by simp) c),
      ContinuousLinearMap.fderiv]
  refine ContinuousAlternatingMap.ext fun v => ?_
  show F (σ c) (fderiv ℝ σ c ∘ v) = _
  rw [hFe (σ c) (mapsTo_nearbySwap x₀ hc.1) ht hr]
  show _ = Manifold.formInChartB II (x₀, x₀) (transposeForm η) ab (fderiv ℝ nearbyPairMap c ∘ v)
  rw [transposeForm, hread]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rw [show Sw ab = nearbyPairMap (σ c) from (nearbyPairMap_nearbySwap c).symm]
  exact congrArg _ (funext fun i => DFunLike.congr_fun hder (v i))

/-- A boundary condition at the first point becomes one at the second. -/
theorem pullback_transposeForm_snd_eq_zero {η : P.PairForm q} {x : P.M} {z : P.N}
    (h : Manifold.pullback ((𝓡 n).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (Prod.map P.incl id) η (z, x) = 0) :
    Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (Prod.map id P.incl) (transposeForm η) (x, z) = 0 := by
  have hd := P.smooth_incl.mdifferentiableAt (x := z) (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  ext v
  rw [Manifold.pullback_apply, transposeForm_apply, mfderiv_prodMap mdifferentiableAt_id hd]
  have h1 := (Manifold.pullback_apply (Prod.map P.incl id) η (z, x)
    fun i => ((v i).2, (v i).1)).symm.trans
      (DFunLike.congr_fun h fun i => ((v i).2, (v i).1))
  rw [mfderiv_prodMap hd mdifferentiableAt_id] at h1
  exact h1

/-- A boundary condition at the second point becomes one at the first. -/
theorem pullback_transposeForm_fst_eq_zero {η : P.PairForm q} {x : P.M} {z : P.N}
    (h : Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (Prod.map id P.incl) η (x, z) = 0) :
    Manifold.pullback ((𝓡 n).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      (Prod.map P.incl id) (transposeForm η) (z, x) = 0 := by
  have hd := P.smooth_incl.mdifferentiableAt (x := z) (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  ext v
  rw [Manifold.pullback_apply, transposeForm_apply, mfderiv_prodMap hd mdifferentiableAt_id]
  have h1 := (Manifold.pullback_apply (Prod.map id P.incl) η (x, z)
    fun i => ((v i).2, (v i).1)).symm.trans
      (DFunLike.congr_fun h fun i => ((v i).2, (v i).1))
  rw [mfderiv_prodMap mdifferentiableAt_id hd] at h1
  exact h1

/-- **The integrals over small spheres of the transpose.** -/
theorem tendsto_integral_spherePair_transposeForm {η : P.PairForm n}
    (h : IsSmoothOnTwoPoints P η) {y : P.M} (hy : (𝓡∂ (n + 1)).IsInteriorPoint y) {L : ℝ}
    (hL : Tendsto (fun r => chartSign P y * Manifold.integral (𝓡 n) (Manifold.sphereOrientation n)
      (Manifold.pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (spherePair P y r) η))
      (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun r => chartSign P y * Manifold.integral (𝓡 n) (Manifold.sphereOrientation n)
      (Manifold.pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (spherePair P y r)
        (transposeForm η)))
      (𝓝[>] 0) (𝓝 ((-1) ^ (n + 1) * L)) := by
  obtain ⟨δ, hδ, hball, F, hF, hFη⟩ := h.exists_continuousOn_extension hy
  have hs : chartSign P y * chartSign P y = 1 := by
    unfold chartSign Manifold.frameSign
    split_ifs <;> norm_num
  have hL' := hL.const_mul (chartSign P y)
  simp only [← mul_assoc, hs, one_mul] at hL'
  have h2 := (Manifold.BoundaryKernel.tendsto_integral_sphere_swap hδ hball h.contDiffWithinAt
    hF hFη hL').const_mul (chartSign P y)
  rw [show chartSign P y * ((-1) ^ (n + 1) * (chartSign P y * L)) =
    (chartSign P y * chartSign P y) * ((-1) ^ (n + 1) * L) by ring, hs, one_mul] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_contMDiff_spherePair hy] with r hr
  refine congrArg (chartSign P y * Manifold.integral (𝓡 n) (Manifold.sphereOrientation n) ·) ?_
  rw [transposeForm]
  funext u
  exact Manifold.BoundaryKernel.pullback_comp_apply
    ((contMDiff_swap _).mdifferentiableAt (by simp)) (hr.1.mdifferentiableAt (by simp)) η

end FieldTheoryResults.BVBFV
