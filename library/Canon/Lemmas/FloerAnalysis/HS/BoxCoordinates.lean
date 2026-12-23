/-
Coordinates on the symmetric product near tuples with one point in each of disjoint pieces.
-/
import Canon.Lemmas.FloerAnalysis.HS.ProductSplit
import Canon.Lemmas.FloerAnalysis.HS.ProductTriangleIndex
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Coordinates over disjoint pieces

Let `U 1, …, U d` be disjoint open sets of a surface, each in the domain of a chart.  The charts
of the points in the pieces are holomorphic coordinates of the symmetric product on the tuples with
one point in each piece.  In a chart, a differentiable path on the circles of a family has its velocity
on the line of the circle's.

## Main results

* `FloerAnalysis.exists_boxCoordinates`: the coordinates.
* `FloerAnalysis.exists_smul_chartVelocity`: the velocity of a path on the circles.
-/

noncomputable section

open Set Filter Topology Complex HeegaardFloer SymmetricProductSpace
open scoped Manifold ContDiff

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

section Box

variable [RiemannSurface S] [Nonempty S] {d : ℕ} {U : Fin d → Set S}
  {φ : Fin d → OpenPartialHomeomorph S ℂ}

/-- The quotient map in the charts of the factors is analytic in the chart at the tuple. -/
theorem contDiffAt_top_boxChartMap {p : Fin d → S}
    (hφ : ∀ k, φ k ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hp : ∀ k, p k ∈ (φ k).source) :
    ContDiffAt ℂ ω (boxChartMap φ (SymmetricProductSpace.mk p)) fun k => φ k (p k) := by
  obtain ⟨hψ, hsrc⟩ := Classical.choose_spec
    (exists_mem_maximalAtlas_forall_mem_source (SymmetricProductSpace.mk p))
  set ψ := Classical.choose
    (exists_mem_maximalAtlas_forall_mem_source (SymmetricProductSpace.mk p)) with hψdef
  refine contDiffAt_pi.2 fun i => ?_
  have hco : ∀ w : Fin d → ℂ, boxChartMap φ (SymmetricProductSpace.mk p) w i =
      (∏ k, (Polynomial.X - Polynomial.C (ψ ((φ k).symm (w k))))).coeff (i : ℕ) := fun w =>
    coefficients_mk ψ (fun k => (φ k).symm (w k)) i
  simp only [hco]
  refine Polynomial.contDiffAt_coeff_prod _ _ (fun k _ m => ?_) _
  simp only [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
  refine contDiffAt_const.sub ?_
  by_cases hm : m = 0
  · simp only [hm, if_true]
    have hcomp := (contDiffGroupoid ω 𝓘(ℂ)).compatible_of_mem_maximalAtlas (hφ k) hψ
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at hcomp
    have h1 : ContDiffOn ℂ ω (ψ ∘ (φ k).symm) ((φ k).symm ≫ₕ ψ).source := by
      simpa [contDiffPregroupoid, Function.comp_def] using hcomp.1
    have hmem : φ k (p k) ∈ ((φ k).symm ≫ₕ ψ).source := by
      refine ⟨(φ k).map_source (hp k), ?_⟩
      show (φ k).symm (φ k (p k)) ∈ ψ.source
      rw [(φ k).left_inv (hp k)]
      exact hsrc (p k) (mem_points_mk.2 ⟨k, rfl⟩)
    exact ContDiffAt.comp (g := ψ ∘ (φ k).symm) (f := fun z : Fin d → ℂ => z k) _
      (h1.contDiffAt (((φ k).symm ≫ₕ ψ).open_source.mem_nhds hmem))
      (contDiffAt_apply (𝕜 := ℂ) (E := ℂ) k _)
  · simp only [hm, if_false]
    exact contDiffAt_const

/-- **Coordinates over disjoint pieces.** -/
theorem exists_boxCoordinates (hU : ∀ k, IsOpen (U k))
    (hdisj : Pairwise (Function.onFun Disjoint U))
    (hφ : ∀ k, φ k ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hs : ∀ k, U k ⊆ (φ k).source) :
    ∃ e : SymmetricProductSpace S d → Fin d → ℂ, ∀ p : Fin d → S, (∀ k, p k ∈ U k) →
      e (mk p) = (fun k => φ k (p k)) ∧
        MDifferentiableAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) e (mk p) ∧
        ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ e (mk p) := by
  classical
  set box : Set (Fin d → S) := {p | ∀ k, p k ∈ U k} with hbox
  have hboxo : IsOpen box := by
    simpa [hbox, Set.pi] using isOpen_set_pi (s := fun k => U k) finite_univ fun k _ => hU k
  set e : SymmetricProductSpace S d → Fin d → ℂ := fun x =>
    if h : ∃ p ∈ box, mk p = x then fun k => φ k (h.choose k) else 0 with he
  have hval : ∀ p ∈ box, e (mk p) = fun k => φ k (p k) := fun p hp => by
    have h : ∃ q ∈ box, (mk q : SymmetricProductSpace S d) = mk p := ⟨p, hp, rfl⟩
    rw [he]
    simp only [dif_pos h]
    rw [injOn_mk_box hdisj h.choose_spec.1 hp h.choose_spec.2]
  refine ⟨e, fun p hp => ⟨hval p hp, ?_⟩⟩
  have : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d) :=
    IsManifold.real_of_complex _
  set x₀ : SymmetricProductSpace S d := mk p with hx₀
  set w₀ : Fin d → ℂ := fun k => φ k (p k) with hw₀
  have hpinj : Function.Injective p := fun i j hij => by
    by_contra hne
    exact disjoint_left.1 (hdisj hne) (hp i) (hij ▸ hp j)
  have hsrc : ∀ k, p k ∈ (φ k).source := fun k => hs k (hp k)
  have hbij := bijective_fderiv_boxChartMap hφ hsrc hpinj
  have hC1 := contDiffAt_boxChartMap hφ hsrc (x₀ := x₀) (mem_chart_source _ _)
  set D : (Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ) := (LinearEquiv.ofBijective
    (fderiv ℂ (boxChartMap φ x₀) w₀).toLinearMap hbij).toContinuousLinearEquiv
  have hstrict : HasStrictFDerivAt (boxChartMap φ x₀)
      (D : (Fin d → ℂ) →L[ℂ] Fin d → ℂ) w₀ := by
    have h := hC1.hasStrictFDerivAt one_ne_zero
    rwa [show (D : (Fin d → ℂ) →L[ℂ] Fin d → ℂ) = fderiv ℂ (boxChartMap φ x₀) w₀ from
      ContinuousLinearMap.ext fun v => rfl]
  set L := hstrict.localInverse (boxChartMap φ x₀) D w₀
  -- near the tuple the coordinates are those of nearby tuples
  have hnear : ∀ W ∈ 𝓝 p, ∀ᶠ x in 𝓝 x₀, ∃ q ∈ W ∩ box, mk q = x := fun W hW => by
    obtain ⟨W', hW', hW'o, hpW'⟩ := mem_nhds_iff.1 hW
    filter_upwards [(isOpenMap_mk _ (hW'o.inter hboxo)).mem_nhds ⟨p, ⟨hpW', hp⟩, rfl⟩]
      with x ⟨q, hq, hqx⟩
    exact ⟨q, ⟨hW' hq.1, hq.2⟩, hqx⟩
  have hcont : Tendsto e (𝓝 x₀) (𝓝 w₀) := fun W hW => by
    have hφc : ContinuousAt (fun q : Fin d → S => fun k => φ k (q k)) p :=
      continuousAt_pi.2 fun k => ((φ k).continuousAt (hsrc k)).comp
        (f := fun q : Fin d → S => q k) (x := p) (continuous_apply k).continuousAt
    rw [Filter.mem_map]
    filter_upwards [hnear _ (hφc hW)] with x ⟨q, hq, hqx⟩
    show e x ∈ W
    rw [← hqx, hval q hq.2]
    exact hq.1
  have heq : e =ᶠ[𝓝 x₀] fun x => L (chartAt (Fin d → ℂ) x₀ x) := by
    filter_upwards [hnear univ univ_mem, hcont.eventually hstrict.eventually_left_inverse]
      with x ⟨q, hq, hqx⟩ hL
    rw [← hL]
    refine congrArg L ?_
    rw [← hqx, hval q hq.2, boxChartMap]
    exact congrArg (fun r => chartAt (Fin d → ℂ) x₀ (mk r))
      (funext fun k => (φ k).left_inv (hs k (hq.2 k)))
  have hLd : ContDiffAt ℂ ω L (chartAt (Fin d → ℂ) x₀ x₀) := by
    have : boxChartMap φ x₀ w₀ = chartAt (Fin d → ℂ) x₀ x₀ := by
      rw [boxChartMap]
      exact congrArg (chartAt (Fin d → ℂ) x₀)
        (congrArg SymmetricProductSpace.mk (funext fun k => (φ k).left_inv (hsrc k)))
    rw [← this]
    exact ContDiffAt.to_localInverse (n := ω) (contDiffAt_top_boxChartMap hφ hsrc)
      hstrict.hasFDerivAt (by simp)
  refine ⟨((mdifferentiableAt_iff_differentiableAt.2 (hLd.differentiableAt (by simp))).comp x₀
    (mdifferentiableAt_atlas (chart_mem_atlas _ _) (mem_chart_source _ x₀))).congr_of_eventuallyEq
      heq, ?_⟩
  refine ((contMDiffAt_iff_contDiffAt.2 ((hLd.restrict_scalars ℝ).of_le le_top)).comp x₀
    contMDiffAt_extChartAt).congr_of_eventuallyEq heq

end Box

/-- In a chart a differentiable path on the circles of a family has its velocity, at a point of
one of them, on the line of that circle's. -/
theorem exists_smul_chartVelocity [RiemannSurface S] {d : ℕ} {c : Fin d → Circle → S}
    (hc : CurveFamily.IsCurveFamily c) {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {k : Fin d} {s : Circle}
    (hs : c k s ∈ φ.source) {g : ℝ → S} {g' : ℂ} (hgc : ContinuousAt g 0)
    (hg : HasDerivAt (fun t => φ (g t)) g' 0) (hg0 : g 0 = c k s)
    (hmem : ∀ᶠ t in 𝓝 0, g t ∈ ⋃ j, range (c j)) :
    ∃ r : ℝ, g' = r * chartVelocity φ (c k) s := by
  classical
  obtain ⟨hT, -⟩ := differentiableAt_and_deriv_ne_zero_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (c k s)) hφ
    (mem_chart_source ℂ (c k s)) hs
  obtain ⟨hT', -⟩ := differentiableAt_and_deriv_ne_zero_of_mem_maximalAtlas hφ
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (c k s)) hs
    (mem_chart_source ℂ (c k s))
  set τ : ℂ := deriv (chartAt ℂ (c k s) ∘ φ.symm) (φ (c k s)) * g'
  have hsrc : ∀ᶠ t in 𝓝 0, g t ∈ φ.source ∧ g t ∈ (chartAt ℂ (c k s)).source :=
    (hgc.eventually_mem (φ.open_source.mem_nhds (hg0 ▸ hs))).and (hgc.eventually_mem
      ((chartAt ℂ (c k s)).open_source.mem_nhds (hg0 ▸ mem_chart_source ℂ (c k s))))
  have h1 : HasDerivAt (fun t => chartAt ℂ (c k s) (g t)) τ 0 :=
    (hT'.hasDerivAt.comp_of_eq (0 : ℝ) hg (by simp [hg0])).congr_of_eventuallyEq
      (hsrc.mono fun t ht => by simp [φ.left_inv ht.1])
  have htan : IsTangentVector (⋃ j, range (c j)) (c k s) τ := by
    refine ⟨fun t => if g t ∈ ⋃ j, range (c j) then g t else c k s, by simp [hg0], fun t => ?_,
      hgc.congr ?_, h1.congr_of_eventuallyEq ?_⟩
    · dsimp only
      split_ifs with h
      exacts [h, mem_iUnion.2 ⟨k, s, rfl⟩]
    all_goals filter_upwards [hmem] with t ht; simp [ht]
  obtain ⟨r, hr⟩ := (CurveFamily.isTangentVector_iUnion_iff hc).1 htan
  refine ⟨r, ?_⟩
  have h2 : HasDerivAt (fun t => φ (g t))
      (deriv (φ ∘ (chartAt ℂ (c k s)).symm) (chartAt ℂ (c k s) (c k s)) * τ) 0 :=
    (hT.hasDerivAt.comp_of_eq (0 : ℝ) h1 (by simp [hg0])).congr_of_eventuallyEq
      (hsrc.mono fun t ht => by simp [(chartAt ℂ (c k s)).left_inv ht.2])
  rw [hg.unique h2, (chartVelocity_eq hφ (hc.contMDiff k) hs).2, hr]
  ring

end FloerAnalysis
