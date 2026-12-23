/-
Points on the divisors met by a strip of which one component is holomorphic.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.NeckPoints

/-!
# Divisors and a single holomorphic component

Where the points of a strip in an open set of a chart are the values of one holomorphic function,
the section of the divisor of a point of that set is a power of a holomorphic function times a
function without zeros.  So positivity, and with it the hypothesis on the counts of
`FloerAnalysis.exists_near_divisor_time_of_component`, needs the complex structure only on that
component: this is the case of the split tuples of a neck.

## Main results

* `FloerAnalysis.IsSingleComponent.exists_analytic_factor`: the factor.
* `FloerAnalysis.finite_and_ncard_preimage_le_of_component`: the number of the points.
-/

open Set Filter Metric SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {φ : OpenPartialHomeomorph S ℂ} {U : Set S}

/-- **The factor.**  Near a time of the disc at which a single component takes the value `w`, the
section of the divisor of `w` is a holomorphic function times a function without zeros. -/
theorem IsSingleComponent.exists_analytic_factor
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {z₀ : ℂ}
    (hc : IsSingleComponent φ U (diskExtension u) z₀)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hU : IsOpen U) (hUc : U ⊆ φ.source) {w : S}
    (hwU : w ∈ U) (hw : w ∈ points (diskExtension u z₀)) {G : ℂ → Fin (d + 1) → ℂ}
    (hG : ContinuousOn G (closedBall 0 1))
    (hGl : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ p, SymmetricProductSpace.mk p = diskExtension u z →
      ∃ a : ℂ, a ≠ 0 ∧ G z = a • DivisorLift.coordVec w p)
    (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (h0 : G z₀ 0 = 0) :
    ∃ h c : ℂ → ℂ, AnalyticAt ℂ h z₀ ∧ h z₀ = 0 ∧ ContinuousAt c z₀ ∧ c z₀ ≠ 0 ∧
      ∀ᶠ z in 𝓝 z₀, G z 0 = h z * c z := by
  classical
  obtain ⟨f, hfc, hf⟩ := hc
  obtain ⟨ψ, hψm, hsrc⟩ := exists_mem_maximalAtlas_forall_mem_source (diskExtension u z₀)
  obtain ⟨p₀, hp₀⟩ := mk_surjective (diskExtension u z₀)
  have hwψ : w ∈ ψ.source := hsrc w hw
  have hp₀ψ : ∀ k, p₀ k ∈ ψ.source := fun k => hsrc _ (hp₀ ▸ mem_points_mk.2 ⟨k, rfl⟩)
  obtain rfl : w = f z₀ := hf.self_of_nhds.2.1 w hw hwU
  set A := Finset.univ.filter fun k => p₀ k = f z₀ with hA
  set R : (Fin d → S) → ℂ := fun p => ∏ k ∈ Aᶜ, (ψ (f z₀) - ψ (p k)) with hR
  set h : ℂ → ℂ := fun z => (ψ (f z₀) - ψ (f z)) ^ A.card with hh
  have hψf : AnalyticAt ℂ (fun z => ψ (f z)) z₀ := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [(hfc.eventually (hU.mem_nhds hwU)).eventually_nhds,
      (hfc.eventually (ψ.open_source.mem_nhds hwψ)).eventually_nhds, hf] with z hzU hzψ hz
    refine DifferentiableAt.congr_of_eventuallyEq
      (((differentiableAt_and_deriv_ne_zero_of_mem_maximalAtlas hφ hψm (hUc hzU.self_of_nhds)
        hzψ.self_of_nhds).1).comp z hz.2.2) ?_
    filter_upwards [hzU] with y hy
    simp only [Function.comp_apply, φ.left_inv (hUc hy)]
  have hprod : ∀ᶠ a in 𝓝 (p₀, z₀), SymmetricProductSpace.mk a.1 = diskExtension u a.2 →
      ∏ k, (ψ (f z₀) - ψ (a.1 k)) = h a.2 * R a.1 := by
    have hU' : ∀ᶠ a : (Fin d → S) × ℂ in 𝓝 (p₀, z₀), ∀ k ∈ A, a.1 k ∈ U :=
      (eventually_all_finset A).2 fun k hk =>
        ((continuous_apply k).comp continuous_fst).continuousAt.eventually
          (hU.mem_nhds (show p₀ k ∈ U from (Finset.mem_filter.1 hk).2 ▸ hwU))
    filter_upwards [hU', continuous_snd.continuousAt.eventually hf] with a ha hfa hmk
    rw [← Finset.prod_mul_prod_compl A, hh, hR]
    congr 1
    refine (Finset.prod_congr rfl fun k hk => ?_).trans (Finset.prod_const _)
    rw [hfa.2.1 _ (hmk ▸ mem_points_mk.2 ⟨k, rfl⟩) (ha k hk)]
  have hRc : ContinuousAt R p₀ := tendsto_finsetProd _ fun k _ =>
    continuousAt_const.sub (ContinuousAt.comp (g := ψ) (f := fun p : Fin d → S => p k)
      (ψ.continuousAt (hp₀ψ k)) (continuous_apply k).continuousAt)
  have hR0 : R p₀ ≠ 0 := Finset.prod_ne_zero_iff.2 fun k hk h' =>
    Finset.mem_compl.1 hk (Finset.mem_filter.2
      ⟨Finset.mem_univ k, ψ.injOn (hp₀ψ k) hwψ (sub_eq_zero.1 h').symm⟩)
  obtain ⟨hh0, c, hcc, hc0, heq⟩ := HeegaardFloer.Positivity.exists_factor_of_prod_eq hG hGl hz₀
    h0 hψm hp₀ hp₀ψ hwψ hRc hR0 hprod
  exact ⟨h, c, (analyticAt_const.sub hψf).pow _, hh0, hcc, hc0, heq⟩

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- **The dichotomy.**  Near a time at which a single component takes the value `p` of `U` the
times with the point `p` fill a neighbourhood or are isolated. -/
theorem IsSingleComponent.eventually_mem_points_or_notMem
    {u : ℂ → SymmetricProductSpace S d} {z : ℂ} (hc : IsSingleComponent φ U u z) (hU : IsOpen U)
    (hUc : U ⊆ φ.source) {p : S} (hpU : p ∈ U) (hp : p ∈ points (u z)) :
    (∀ᶠ w in 𝓝 z, p ∈ points (u w)) ∨ ∀ᶠ w in 𝓝[≠] z, p ∉ points (u w) := by
  obtain ⟨f, hfc, hf⟩ := hc
  obtain rfl : p = f z := hf.self_of_nhds.2.1 p hp hpU
  have han : AnalyticAt ℂ (fun w => φ (f w)) z :=
    Complex.analyticAt_iff_eventually_differentiableAt.2 (hf.mono fun w hw => hw.2.2)
  rcases han.eventually_eq_or_eventually_ne analyticAt_const (g := fun _ => φ (f z)) with h | h
  · left
    filter_upwards [h, hf, hfc.eventually (hU.mem_nhds hpU)] with w hw hwf hwU
    rw [← φ.injOn (hUc hwU) (hUc hpU) hw]
    exact hwf.1
  · right
    filter_upwards [h, eventually_nhdsWithin_of_eventually_nhds hf] with w hw hwf hwp
    exact hw (congrArg φ (hwf.2.1 _ hwp hpU).symm)

variable {a b : Fin d → Set S} {x y : SymmetricProductSpace S d}
  {V : Set (SymmetricProductSpace S d)}

/-- **The number of points on a divisor, with a single component.**  A disc that at each time with
the point `p` of `U` off the curves either has its value in the open set `V` where it is
holomorphic or has in `U` a single component meets the divisor of `p` at finitely many points of
the open strip, no more than the multiplicity of its class at `p`. -/
theorem finite_and_ncard_preimage_le_of_component (hV : IsOpen V)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hU : IsOpen U) (hUc : U ⊆ φ.source) {p : S}
    (hpU : p ∈ U) (hpa : ∀ k, p ∉ a k) (hpb : ∀ k, p ∉ b k)
    {C : WhitneyClass (torus a) (torus b) x y} {n : ℤ}
    (hn : HasClassMultiplicity SymmetricProductSpace.mk a b p C n)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hwd : IsWhitneyDisk (torus a) (torus b) x y u) (hcls : Quot.mk _ ⟨u, hwd⟩ = C)
    (hhol : Bubble.IsHolomorphicIn V u)
    (hcomp : ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), p ∈ points (stripForm u z) →
      stripForm u z ∈ V ∨ IsSingleComponent φ U (stripForm u ∘ Complex.equivRealProdCLM)
        (Complex.equivRealProdCLM.symm z)) :
    {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | p ∈ points (stripForm u z)}.Finite ∧
      ({z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | p ∈ points (stripForm u z)}.ncard : ℤ) ≤ n := by
  refine Bubble.finite_and_ncard_preimage_le_of_local_factor hpa hpb hn hwd hcls
    fun G hG hGl z hz h0 hp => ?_
  set e := Complex.equivRealProdCLM with he
  have hform : ∀ w ∈ ball (0 : ℂ) 1, stripForm u (e (stripInv w)) = diskExtension u w :=
    fun w hw => by
      rw [StripDisc.stripForm_eq, e.symm_apply_apply, StripDisc.stripMap_stripInv
        (fun h => by simp [h] at hw) (fun h => by simp [h] at hw)]
  have hstrip : e (stripInv z) ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) :=
    ⟨by simpa [he] using ⟨re_stripInv_pos (mem_ball_zero_iff.1 hz),
      re_stripInv_lt_one (mem_ball_zero_iff.1 hz)⟩, mem_univ _⟩
  rcases hcomp _ hstrip (hform z hz ▸ hp) with hzV | hc
  · exact Polygon.exists_analytic_factor
      (J := fun _ _ => Complex.I • ContinuousLinearMap.id ℝ (Fin d → ℂ)) hV (fun _ _ _ _ _ => rfl)
      hhol.contMDiffOn hhol.equation hG hGl hz h0 (hform z hz ▸ hzV)
  · rw [e.symm_apply_apply] at hc
    obtain ⟨f, hfc, hf⟩ := hc
    have hd : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ stripInv w :=
      eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw =>
        differentiableOn_stripInv.differentiableAt (isOpen_ball.mem_nhds hw)
    have hc' : IsSingleComponent φ U (diskExtension u) z := by
      refine ⟨f ∘ stripInv, hfc.comp hd.self_of_nhds.continuousAt, ?_⟩
      filter_upwards [hd.self_of_nhds.continuousAt.eventually hf, hd,
        isOpen_ball.eventually_mem hz] with w hw hdw hwb
      rw [← hform w hwb]
      exact ⟨hw.1, hw.2.1, DifferentiableAt.comp (g := fun y => φ (f y)) w hw.2.2 hdw⟩
    exact hc'.exists_analytic_factor hφ hU hUc hpU hp hG hGl hz h0

end FloerAnalysis

end
