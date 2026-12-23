/-
The coordinates of a family of complex structures at the parameter of the complex structure of
the surface itself.
-/
import Canon.Lemmas.FloerAnalysis.CONT.SymFamily.Family
import Canon.Lemmas.SymmetricProduct.Holomorphic
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Coordinates at the base parameter

Let a family of complex structures on a Riemann surface be holomorphic at the parameter `t₀` for
the structure of the surface itself.  Then an adapted chart at `t₀` gives holomorphic coordinates
on the symmetric product, and so smooth ones in both directions.

## Main results

* `FloerAnalysis.SymFamily.IsComplexFamily.IsAdapted.mdifferentiableOn_base`: an adapted chart is
  holomorphic at the base parameter.
* `FloerAnalysis.SymFamily.IsComplexFamily.IsAdapted.contMDiffAt_coord_base`,
  `FloerAnalysis.SymFamily.IsComplexFamily.IsAdapted.contMDiffAt_point_base`: its coordinates on
  the symmetric product are smooth in both directions.
-/

open Set Function Filter SymmetricProductSpace
open scoped Manifold ContDiff Topology

namespace FloerAnalysis.SymFamily.IsComplexFamily

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {κ : Type*} {T : Set ℝ} {U : κ → Set S} {φ : κ → ℝ → S → ℂ} {d : ℕ}

/-- At the parameter `t₀` the members of the family are holomorphic for the complex structure of
the surface. -/
def IsBasedAt (_hA : IsComplexFamily T U φ) (t₀ : ℝ) : Prop :=
  ∀ i, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (φ i t₀) (U i)

variable {hA : IsComplexFamily T U φ} {t₀ : ℝ} {I : Set ℝ} {V : Set S} {ψ : ℝ → S → ℂ}

/-- An adapted chart is holomorphic at the base parameter. -/
theorem IsAdapted.mdifferentiableOn_base (a : hA.IsAdapted I V ψ) (hb : hA.IsBasedAt t₀)
    (ht : t₀ ∈ I) : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (ψ t₀) V := by
  intro p hp
  obtain ⟨i, hi⟩ := hA.cover p
  have hT : t₀ ∈ T := a.times_subset ht
  have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (φ i t₀) p :=
    (hb i).mdifferentiableAt ((hA.chart i).isOpen_domain.mem_nhds hi)
  have hmem : (t₀, φ i t₀ p) ∈ (hA.chart i).transitionDomain I V := by
    refine ⟨(hA.chart i).mem_toFibred_target hT hi, ?_⟩
    rw [mem_preimage, (hA.chart i).symm_toFibred ((hA.chart i).mem_toFibred_target hT hi)]
    exact ⟨ht, by rw [(hA.chart i).inv_apply hT hi]; exact hp⟩
  have h2 : DifferentiableAt ℂ (fun w => ψ t₀ ((hA.chart i).inv t₀ w)) (φ i t₀ p) :=
    (a.of_member i t₀).differentiableAt (IsOpen.mem_nhds
      (((hA.chart i).isOpen_transitionDomain a.chart).preimage
        (Continuous.prodMk_right t₀)) hmem)
  refine ((h2.mdifferentiableAt.comp p h1).congr_of_eventuallyEq ?_).mdifferentiableWithinAt
  filter_upwards [(hA.chart i).isOpen_domain.mem_nhds hi] with q hq
  rw [comp_apply, (hA.chart i).inv_apply hT hq]

/-- Near a point of its domain an adapted chart at the base parameter, read in a chart of the
maximal atlas, is holomorphic with a derivative that is not zero. -/
theorem IsAdapted.differentiableAt_comp_symm (a : hA.IsAdapted I V ψ) (hb : hA.IsBasedAt t₀)
    (ht : t₀ ∈ I) {θ : OpenPartialHomeomorph S ℂ}
    (hθ : θ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {p : S} (hpθ : p ∈ θ.source) (hp : p ∈ V) :
    DifferentiableAt ℂ (ψ t₀ ∘ θ.symm) (θ p) ∧ deriv (ψ t₀ ∘ θ.symm) (θ p) ≠ 0 := by
  have hψ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (ψ t₀) p :=
    (a.mdifferentiableOn_base hb ht).mdifferentiableAt (a.chart.isOpen_domain.mem_nhds hp)
  have hsymm : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) θ.symm (θ p) :=
    ((contMDiffOn_symm_of_mem_maximalAtlas hθ).contMDiffAt
      (θ.open_target.mem_nhds (θ.map_source hpθ))).mdifferentiableAt (by simp)
  have hd : DifferentiableAt ℂ (ψ t₀ ∘ θ.symm) (θ p) := by
    rw [← mdifferentiableAt_iff_differentiableAt]
    exact MDifferentiableAt.comp (θ p) (by rw [θ.left_inv hpθ]; exact hψ) hsymm
  refine ⟨hd, fun h0 => ?_⟩
  have hθd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) θ p := by
    have h := (contMDiffOn_of_mem_maximalAtlas hθ).contMDiffAt (θ.open_source.mem_nhds hpθ)
    rw [contMDiffAt_iff] at h
    refine mdifferentiableAt_iff _ _ |>.2 ⟨h.1, ?_⟩
    have h2 := (h.2.differentiableWithinAt (by simp)).restrictScalars ℝ
    exact h2
  have hF : HasFDerivAt (ψ t₀ ∘ θ.symm) (0 : ℂ →L[ℝ] ℂ) (θ p) := by
    have h1 := hd.hasDerivAt.hasFDerivAt.restrictScalars ℝ
    rw [h0] at h1
    exact h1.congr_fderiv (by ext; simp)
  have hcomp : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ψ t₀) p
      ((0 : ℂ →L[ℝ] ℂ).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) θ p)) := by
    refine (hF.hasMFDerivAt.comp p hθd.hasMFDerivAt).congr_of_eventuallyEq ?_
    filter_upwards [θ.open_source.mem_nhds hpθ] with q hq
    rw [comp_apply, comp_apply, θ.left_inv hq]
  have hinj := a.chart.injective_mfderiv t₀ ht p hp
  rw [hcomp.mfderiv] at hinj
  have h1 : (1 : ℂ) = 0 := hinj rfl
  exact one_ne_zero h1

/-- The coordinates of an adapted chart at the base parameter are holomorphic on the symmetric
product. -/
theorem IsAdapted.contMDiffAt_coord_base_complex (a : hA.IsAdapted I V ψ) (hb : hA.IsBasedAt t₀)
    (ht : t₀ ∈ I) {x : SymmetricProductSpace S d} (hx : ∀ p ∈ points x, p ∈ V) :
    ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω
      (fun x : SymmetricProductSpace S d => a.chart.coord t₀ x) x := by
  obtain ⟨hθ, hsrc⟩ := Classical.choose_spec (exists_mem_maximalAtlas_forall_mem_source x)
  set θ := Classical.choose (exists_mem_maximalAtlas_forall_mem_source x) with hθdef
  have hc : chartAt (Fin d → ℂ) x = SymmetricProductSpace.chart θ := rfl
  set Ω : Set ℂ := θ.target ∩ θ.symm ⁻¹' V with hΩdef
  have hΩ : IsOpen Ω := θ.isOpen_inter_preimage_symm a.chart.isOpen_domain
  have hg : DifferentiableOn ℂ (ψ t₀ ∘ θ.symm) Ω := fun z hz => by
    have h := (a.differentiableAt_comp_symm hb ht hθ (θ.map_target hz.1) hz.2).1
    rw [θ.right_inv hz.1] at h
    exact h.differentiableWithinAt
  have hA' : AnalyticAt ℂ (fun e : Fin d → ℂ =>
      coefficients (ψ t₀ ∘ θ.symm) (ofCoefficients (fun z => z) e)) (coefficients θ x) :=
    analyticAt_coefficients_ofCoefficients_of_sum fun j =>
      analyticAt_sum_roots hΩ (hg.pow j) fun z hz => by
        rw [roots_monicPolynomial_coefficients, Multiset.mem_map] at hz
        obtain ⟨q, hq, rfl⟩ := hz
        exact ⟨θ.map_source (hsrc q hq), by rw [mem_preimage, θ.left_inv (hsrc q hq)]
                                            exact hx q hq⟩
  have h1 : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω
      (fun e : Fin d → ℂ => coefficients (ψ t₀ ∘ θ.symm) (ofCoefficients (fun z => z) e))
      (coefficients θ x) :=
    hA'.contDiffAt.contMDiffAt
  have h2 : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω
      (chartAt (Fin d → ℂ) x) x :=
    contMDiffAt_extChartAt (I := 𝓘(ℂ, Fin d → ℂ)) (x := x)
  rw [hc] at h2
  refine (h1.comp x h2).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_setOf_forall_mem (d := d) θ.open_source).mem_nhds hsrc] with y hy
  show coefficients (ψ t₀) y =
    coefficients (ψ t₀ ∘ θ.symm) (ofCoefficients (fun z => z) (coefficients θ y))
  funext i
  conv_rhs => rw [coefficients, points_ofCoefficients, roots_monicPolynomial_coefficients,
    Multiset.map_id', Multiset.map_map]
  rw [coefficients]
  refine congrArg (fun m : Multiset (Polynomial ℂ) => m.prod.coeff i)
    (Multiset.map_congr rfl fun q hq => ?_)
  rw [comp_apply, comp_apply, θ.left_inv (hy q hq)]

/-- The coordinates of an adapted chart at the base parameter are smooth on the symmetric
product. -/
theorem IsAdapted.contMDiffAt_coord_base (a : hA.IsAdapted I V ψ) (hb : hA.IsBasedAt t₀)
    (ht : t₀ ∈ I) {x : SymmetricProductSpace S d} (hx : ∀ p ∈ points x, p ∈ V) :
    ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun x : SymmetricProductSpace S d => a.chart.coord t₀ x) x := by
  have h := a.contMDiffAt_coord_base_complex hb ht hx
  rw [contMDiffAt_iff] at h ⊢
  exact ⟨h.1, (h.2.restrict_scalars ℝ).of_le le_top⟩

/-- The tuples with given coordinates of an adapted chart at the base parameter depend smoothly
on the coordinates. -/
theorem IsAdapted.contMDiffAt_point_base (a : hA.IsAdapted I V ψ) (hb : hA.IsBasedAt t₀)
    (ht : t₀ ∈ I) {e : Fin d → ℂ} (he : (t₀, e) ∈ a.chart.symTarget d) :
    ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (fun e => a.chart.point t₀ e) e := by
  set x := a.chart.point t₀ e with hx
  obtain ⟨hθ, hsrc⟩ := Classical.choose_spec (exists_mem_maximalAtlas_forall_mem_source x)
  set θ := Classical.choose (exists_mem_maximalAtlas_forall_mem_source x) with hθdef
  have hc : chartAt (Fin d → ℂ) x = SymmetricProductSpace.chart θ := rfl
  set Ω : Set ℂ := {z | (t₀, z) ∈ a.chart.toFibred.target ∩
    (fun y : ℝ × ℂ => a.chart.inv y.1 y.2) ⁻¹' θ.source} with hΩdef
  have hΩ : IsOpen Ω :=
    (a.chart.contMDiffOn_inv.continuousOn.isOpen_inter_preimage a.chart.toFibred.open_target
      θ.open_source).preimage (Continuous.prodMk_right t₀)
  have hg : DifferentiableOn ℂ (fun z => θ (a.chart.inv t₀ z)) Ω := fun z hz => by
    have hp : a.chart.inv t₀ z ∈ V := a.chart.inv_mem hz.1
    obtain ⟨hd, hne⟩ := a.differentiableAt_comp_symm hb ht hθ hz.2 hp
    have hcont : ContinuousAt (fun z => θ (a.chart.inv t₀ z)) z :=
      (θ.continuousAt hz.2).comp (ContinuousAt.comp
        (g := fun y : ℝ × ℂ => a.chart.inv y.1 y.2) (f := fun w : ℂ => (t₀, w))
        (a.chart.contMDiffOn_inv.continuousOn.continuousAt
          (a.chart.toFibred.open_target.mem_nhds hz.1))
        (Continuous.prodMk_right t₀).continuousAt)
    refine (HasDerivAt.of_local_left_inverse hcont hd.hasDerivAt hne ?_
      ).differentiableAt.differentiableWithinAt
    filter_upwards [hΩ.mem_nhds hz] with w hw
    rw [comp_apply, θ.left_inv hw.2]
    exact a.chart.apply_inv (y := (t₀, w)) hw.1
  have hA' : AnalyticAt ℂ (fun e' : Fin d → ℂ =>
      coefficients (fun z => θ (a.chart.inv t₀ z)) (ofCoefficients (fun z => z) e')) e :=
    analyticAt_coefficients_ofCoefficients_of_sum fun j =>
      analyticAt_sum_roots hΩ (hg.pow j) fun z hz => ⟨he.2 z hz, by
        refine hsrc _ ?_
        rw [hx, IsFamilyChart.point, points_ofCoefficients]
        exact Multiset.mem_map_of_mem _ hz⟩
  have hval : coefficients (fun z => θ (a.chart.inv t₀ z)) (ofCoefficients (fun z => z) e) =
      coefficients θ x := by
    rw [hx, IsFamilyChart.point, ofCoefficients_eq_map (a.chart.inv t₀), coefficients_map]
    rfl
  have h1 : ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun e' : Fin d → ℂ =>
        coefficients (fun z => θ (a.chart.inv t₀ z)) (ofCoefficients (fun z => z) e')) e :=
    ((hA'.contDiffAt.restrict_scalars ℝ).of_le le_top).contMDiffAt
  have h2 : ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (chartAt (Fin d → ℂ) x).symm
      (coefficients θ x) := by
    have h := (contMDiffOn_chart_symm (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞) (x := x)).contMDiffAt
      ((chartAt (Fin d → ℂ) x).open_target.mem_nhds
        ((chartAt (Fin d → ℂ) x).map_source (mem_chart_source _ x)))
    rw [hc] at h ⊢
    exact h
  rw [hc] at h2
  rw [← hval] at h2
  refine (h2.comp e h1).congr_of_eventuallyEq ?_
  have hopen : IsOpen {y : Fin d → ℂ | (t₀, y) ∈ a.chart.symTarget d ∩
      (fun y : ℝ × (Fin d → ℂ) => a.chart.point y.1 y.2) ⁻¹' {s | ∀ q ∈ points s, q ∈ θ.source}} :=
    (a.chart.continuousOn_point.isOpen_inter_preimage (a.chart.isOpen_symTarget d)
      (isOpen_setOf_forall_mem θ.open_source)).preimage (Continuous.prodMk_right t₀)
  filter_upwards [hopen.mem_nhds ⟨he, hsrc⟩] with w hw
  show a.chart.point t₀ w = ofCoefficients θ.symm
    (coefficients (fun z => θ (a.chart.inv t₀ z)) (ofCoefficients (fun z => z) w))
  rw [show coefficients (fun z => θ (a.chart.inv t₀ z)) (ofCoefficients (fun z => z) w) =
      coefficients θ (a.chart.point t₀ w) by
    rw [IsFamilyChart.point, ofCoefficients_eq_map (a.chart.inv t₀), coefficients_map]
    rfl, ofCoefficients_coefficients]
  conv_lhs => rw [← map_id' (a.chart.point t₀ w)]
  exact (map_congr fun q hq => θ.left_inv (hw.2 q hq)).symm

end FloerAnalysis.SymFamily.IsComplexFamily
