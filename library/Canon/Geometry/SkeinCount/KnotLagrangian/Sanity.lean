/-
Tests for the Lagrangians of a knot in the resolved conifold.
-/
import Canon.Geometry.SkeinCount.KnotLagrangian
import Canon.Geometry.Conifold.SolidTorus.Sanity
import Canon.Homfly.FramedAnnulus.SkeinCount.KnotLagrangian
import Canon.Lemmas.Geometry.Conifold.KnotTorus
import Canon.Lemmas.Geometry.Conifold.StandardForm
import Canon.Lemmas.Knot.SphereTubeMap
import Canon.Lemmas.FurtherProofs.SkeinCount.ConormalEnd
import Canon.Lemmas.FurtherProofs.SkeinCount.ConormalMaslov
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Tests for knot Lagrangians
-/

namespace ConifoldTransition.KnotLagrangianTest

noncomputable section

open Real ResolvedConifoldTest Set
open scoped ContDiff Manifold RealInnerProductSpace

variable {η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
    ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ}
  {γ : ℝ → EuclideanSpace ℝ (Fin 4)} {i : ℝ × ℂ → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)}

/-- **Every knot has a Lagrangian** in the resolved conifold, for every Kähler form that is
asymptotic to the form of the cone. -/
theorem exists_isKnotLagrangian (hη : IsKahlerForm η) (hinf : IsAsymptoticToConeForm η)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ i, IsKnotLagrangian η (fun t => (K 0 t : EuclideanSpace ℝ (Fin 4))) i := by
  obtain ⟨i, iM, T, F, h1, h2, h3, h4, h5, h⟩ := exists_knotTorus hη hinf K
  exact ⟨i, h1, h2, h3, h4, h5, iM, T, F, h⟩

/-- A Lagrangian of the great circle, for the standard form whose zero section has the area `4π`. -/
theorem greatCircle_exists_isKnotLagrangian : ∃ i, IsKnotLagrangian (standardForm 1)
    (fun t => (Knot.SphereTube.greatCircle 0 t : EuclideanSpace ℝ (Fin 4))) i :=
  exists_isKnotLagrangian (standardForm_isKahlerForm 1 one_pos) (standardForm_isAsymptotic 1) _

/-- The torus is a Lagrangian for the form of the resolved conifold.  For the form zero there is
none, as the torus is not all of the conifold. -/
theorem not_isKnotLagrangian_zeroForm (γ : ℝ → EuclideanSpace ℝ (Fin 4))
    (i : ℝ × ℂ → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) : ¬ IsKnotLagrangian 0 γ i := by
  rintro ⟨-, hm, hL, -⟩
  obtain ⟨⟨hn, hP⟩, h0⟩ := hm 0
  obtain ⟨k, hk⟩ : ∃ k, (fun a => (i 0).2 a k) ≠ 0 := by
    by_contra! h
    exact h0 ⟨⟨hn, hP⟩, funext fun a => funext fun k => congrFun (h k) a⟩
  let Φ : (Fin 2 → ℂ) →ₗ[ℝ] (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) :=
    { toFun := fun c => (0, fun a b => (i 0).2 a k * c b)
      map_add' := fun c d => Prod.ext (add_zero 0).symm (by funext a b; exact mul_add _ _ _)
      map_smul' := fun r c => Prod.ext (smul_zero r).symm (by
        funext a b
        exact mul_smul_comm r ((i 0).2 a k) (c b)) }
  have hΦ : Function.Injective Φ := fun c d h => by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hk
    exact funext fun b => mul_left_cancel₀ ha (congrFun (congrFun (congrArg Prod.snd h) a) b)
  have hr : LinearMap.range Φ ≤ LinearMap.range (fderiv ℝ i 0 : ℝ × ℂ →ₗ[ℝ] _) := by
    rintro _ ⟨c, rfl⟩
    refine ((hL.2 0).2 _).1 ⟨⟨⟨hn, hP⟩, dotProduct_zero _, ?_⟩, fun u => rfl⟩
    show lineProjectionDeriv 0 * _ + _ = _
    rw [lineProjectionDeriv_zero, zero_mul, zero_add]
    ext a b
    have h := congrFun (congrFun hP a) k
    rw [Matrix.mul_apply] at h
    show (lineProjection (i 0).1 * Matrix.of fun a b => (i 0).2 a k * c b) a b = (i 0).2 a k * c b
    rw [Matrix.mul_apply, ← show _ = (i 0).2 a k from h, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ => (mul_assoc _ _ _).symm
  have h1 := Submodule.finrank_mono hr
  rw [LinearMap.finrank_range_of_inj hΦ] at h1
  have h2 := h1.trans (LinearMap.finrank_range_le _)
  rw [Module.finrank_pi_fintype] at h2
  simp [Complex.finrank_real_complex] at h2

/-- **The Lagrangians of a framed knot**, which the counts of curves use, are Lagrangians of the
knot in this sense: the isotopy is the transfer of the deformation of the shifted conormal. -/
theorem isKnotLagrangian_torusPoint {w : ℝ → EuclideanSpace ℝ (Fin 4)}
    {i : SkeinCount.thickening Homfly.Annulus.region → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)}
    (h : SkeinCount.IsKnotLagrangian η γ w i) :
    IsKnotLagrangian η γ fun x => i (SkeinCount.torusPoint x) := by
  obtain ⟨hη, -, δ, C, F, hd, -, hi⟩ := id h
  have ht := Supplements.IsTorusDeformation.of_isConormalDeformation hd
  obtain ⟨T, N, M, c, hc, hF, -, h0⟩ := ht.exists_isKnotFrame
  have hu (u : ℝ) : smoothTransition u ∈ Icc (0 : ℝ) 1 :=
    ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩
  have hm (u : ℝ) := ht.mem_cotangentSphere _ (hu u)
  refine ⟨h.isProperSolidTorus, fun x => h.mem _, h.isLagrangianImmersion,
    (funext hi : _ = fun x => i (SkeinCount.torusPoint x)) ▸ ht.hasZeroMaslovClass hη,
    h.isAsymptoticToConeInConifold, displacedTorus γ T N M 1 ∘ planeScale c⁻¹, log c,
    fun u x => conifoldMap (F (smoothTransition u) x),
    (hF.displacedTorus_isProperSolidTorus 1).comp_scale (inv_ne_zero hc.ne'), ?_, ?_, fun x => ?_,
    fun x => ?_, fun u _ =>
      ⟨SkeinCount.isProperSolidTorus_conifoldMap (hd.isProperSolidTorus _ (hu u)) (hm u),
      ⟨_, ht.isAsymptoticToCone (hu u), 0, fun _ _ => rfl⟩,
      fun x => conifoldMap_mem (hm u x).1 (hm u x).2⟩⟩
  · rw [(planeScale_surjective (inv_ne_zero hc.ne')).range_comp, hF.displacedTorus_spec.2.2.2.2.1]
  · exact contDiff_iff_contDiffAt.2 fun p =>
      (contDiffAt_conifoldMap (hm p.1 p.2).1 (hm p.1 p.2).2).comp
        (f := fun p => F (smoothTransition p.1) p.2) p (hd.contDiff.comp
          ((smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)).contDiffAt
  · beta_reduce
    rw [smoothTransition.zero, h0]
    refine congrArg conifoldMap (Prod.ext rfl ?_)
    simp [liouvilleFlow, displacedTorus, planeScale_apply, exp_log hc, smul_smul, hc.ne']
  · beta_reduce
    rw [smoothTransition.one]
    exact hi x

/-- The base points of the end of a torus come near the knot. -/
theorem exists_forall_mem_cthickening
    {G : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (h : IsAsymptoticToCone (unitConormal γ) G) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, ∀ x : ℝ × ℂ, r < ‖x.2‖ → (G x).1 ∈ Metric.cthickening ε (range γ) := by
  obtain ⟨j, hends, R, -, -, -, -, δ, Z, hδ, -, -, -, -, -, -, hZ, hb⟩ := h
  obtain ⟨C, hC⟩ := hb 0
  have hdec : Filter.Tendsto (fun s : ℝ => C * exp (-δ * s)) Filter.atTop (nhds 0) := by
    simpa using ((tendsto_exp_atBot.comp
      (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul C)
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.1
    ((hdec.eventually_le_const hε).and (tendsto_exp_atTop.eventually_gt_atTop R))
  obtain ⟨r', hij, -⟩ := hends (exp S)
  refine ⟨r', fun x hx => ?_⟩
  obtain ⟨y, hy, hye⟩ := hij ⟨x, hx, rfl⟩
  have hy0 : 0 < ‖y.2‖ := (exp_pos S).trans hy
  have hyeq : Complex.exp (log ‖y.2‖ + Complex.arg y.2 * Complex.I) = y.2 :=
    Complex.exp_log (norm_pos_iff.1 hy0)
  obtain ⟨hsmall, hbig⟩ := hS _ ((le_log_iff_exp_le hy0).2 (le_of_lt hy))
  have h1 := (norm_iteratedFDeriv_zero (𝕜 := ℝ)).symm.le.trans
    (hC y.1 (Complex.arg y.2) (log ‖y.2‖) hbig)
  simp only [hyeq, hye] at h1
  obtain ⟨-, t, ht, -⟩ := (hZ ▸ mem_range_self (y.1, Complex.arg y.2) :
    Z (y.1, Complex.arg y.2) ∈ unitConormal γ).1
  refine Metric.mem_cthickening_of_dist_le _ _ _ _ (mem_range_self t) ?_
  rw [dist_eq_norm, ← ht]
  exact (norm_fst_le (liouvilleFlow (-log ‖y.2‖) (G x) - Z (y.1, Complex.arg y.2))).trans
    (h1.trans hsmall)

/-- A torus asymptotic to the cone over the unit conormal of `γ` is asymptotic to other cones only
over the points of `γ`. -/
theorem subset_preimage_closure {Λ : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))}
    {G : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (h : IsAsymptoticToCone (unitConormal γ) G) (h' : IsAsymptoticToCone Λ G) :
    Λ ⊆ Prod.fst ⁻¹' closure (range γ) := by
  intro x hx
  rw [mem_preimage, Metric.closure_eq_iInter_cthickening]
  refine mem_iInter₂.2 fun ε hε => ?_
  obtain ⟨r, hr⟩ := exists_forall_mem_cthickening h hε
  exact SolidTorusTest.subset_of_moved_mem h' (Metric.isClosed_cthickening.preimage continuous_fst)
    r (fun x hx s _ => hr x hx) hx

/-- A torus asymptotic to the cones over the unit conormals of two knots has its ends over both. -/
theorem range_subset_of_isAsymptoticToCone {γ' T N M : ℝ → EuclideanSpace ℝ (Fin 4)}
    {G : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hc : Continuous γ) (hp : Function.Periodic γ (2 * π)) (hF : IsKnotFrame γ' T N M)
    (h : IsAsymptoticToCone (unitConormal γ) G) (h' : IsAsymptoticToCone (unitConormal γ') G) :
    range γ' ⊆ range γ := by
  rintro _ ⟨t, rfl⟩
  have hN : (γ' t, N t) ∈ unitConormal γ' := by
    have h0 : ‖γ' t‖ = 1 := (hF.orthonormal t).1 0
    have h1 : ‖N t‖ = 1 := (hF.orthonormal t).1 2
    have h2 : ⟪γ' t, N t⟫ = 0 := (hF.orthonormal t).2 (i := 0) (j := 2) (by decide)
    have h3 : ⟪N t, T t⟫ = 0 := (hF.orthonormal t).2 (i := 2) (j := 1) (by decide)
    refine ⟨⟨⟨h0, h2⟩, t, rfl, ?_⟩, h1⟩
    rw [hF.deriv_eq, inner_smul_right, h3, mul_zero]
  have hcl := subset_preimage_closure h h' hN
  rwa [(hp.compact_of_continuous two_pi_pos.ne' hc).isClosed.closure_eq] at hcl

/-- **The knot is determined by its Lagrangian**, which is asymptotic to the cone over its unit
conormal. -/
theorem range_eq_of_isKnotLagrangian {η' : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
      ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ}
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsKnotLagrangian η (fun t => (K 0 t : EuclideanSpace ℝ (Fin 4))) i)
    (h' : IsKnotLagrangian η' (fun t => (K' 0 t : EuclideanSpace ℝ (Fin 4))) i) :
    range (K 0) = range (K' 0) := by
  obtain ⟨-, -, -, -, h, -⟩ := h
  obtain ⟨-, -, -, -, h', -⟩ := h'
  replace h := ((SolidTorusTest.isAsymptoticToConeInConifold_iff _ _).1 h).1
  replace h' := ((SolidTorusTest.isAsymptoticToConeInConifold_iff _ _).1 h').1
  obtain ⟨T, N, M, hF⟩ := exists_isKnotFrame K
  obtain ⟨T', N', M', hF'⟩ := exists_isKnotFrame K'
  have key := (range_subset_of_isAsymptoticToCone hF'.contDiff_curve.continuous hF'.periodic_curve
    hF h' h).antisymm (range_subset_of_isAsymptoticToCone hF.contDiff_curve.continuous
      hF.periodic_curve hF' h h')
  refine Subtype.val_injective.image_injective ?_
  rw [← range_comp, ← range_comp]
  exact key

end

end ConifoldTransition.KnotLagrangianTest
