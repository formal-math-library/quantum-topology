/-
The only point of a tuple in a disc, and its motions, in two charts of the surface.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.PointMotion

/-!
# One point in two charts

A point of a tuple can be the only one in the discs of two charts of the surface. Then both charts
give the same points for all tuples near this one, and the same motions.

## Main results

* `FloerAnalysis.GenericCurves.eventually_symm_coordinate_eq`: the points in two charts.
* `FloerAnalysis.GenericCurves.pointMotion_eq`: their motions.
-/

open Filter FloerAnalysis.TR HeegaardFloer Metric Set SymmetricProductSpace Topology
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace FloerAnalysis.GenericCurves

variable {S : Type*} [TopologicalSpace S] {d : ℕ}
  [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {Tα Tβ : Set (SymmetricProductSpace S d)} {x y : SymmetricProductSpace S d}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace S d)} {ρ R : ℝ}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {ξ : StripSections d p}
  {φ φ' : OpenPartialHomeomorph S ℂ} {c c' : ℂ} {r r' : ℝ}

/-- The only point of a tuple in a disc is the only one in a disc of another chart also for the
tuples near this one. -/
theorem eventually_symm_coordinate_eq (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hc : closedBall c r ⊆ φ.target) (hc' : closedBall c' r' ⊆ φ'.target)
    {s₀ : SymmetricProductSpace S d} (h : s₀ ∈ onePoint φ c r d) (h' : s₀ ∈ onePoint φ' c' r' d)
    (hs : φ.symm (c + coordinate φ c r s₀) = φ'.symm (c' + coordinate φ' c' r' s₀)) :
    ∀ᶠ s in 𝓝 s₀, φ.symm (c + coordinate φ c r s) = φ'.symm (c' + coordinate φ' c' r' s) := by
  obtain ⟨t, h1, h2, h3, h4⟩ := exists_points_eq_cons_coordinate h rfl
  obtain ⟨t', -, h2', h3', -⟩ := exists_points_eq_cons_coordinate h' rfl
  have h5 : ContinuousAt (fun s : SymmetricProductSpace S d => φ.symm (c + coordinate φ c r s))
      s₀ := by
    refine ContinuousAt.comp (φ.continuousAt_symm ?_) (continuousAt_const.add
      ((contMDiffOn_coordinate hφ hc).continuousOn.continuousAt ((isOpen_onePoint hc).mem_nhds h)))
    rw [coordinate_eq h1 h2 h3 h4, add_sub_cancel]
    exact φ.map_source h2
  have h6 : IsOpen {p | p ∈ φ'.source ∧ ‖φ' p - c'‖ < r'} :=
    (φ'.continuousOn.sub continuousOn_const).norm.isOpen_inter_preimage φ'.open_source isOpen_Iio
  filter_upwards [(isOpen_onePoint hc).mem_nhds h, (isOpen_onePoint hc').mem_nhds h',
    h5.eventually (h6.mem_nhds (by
      beta_reduce
      rw [hs]
      exact ⟨h2', h3'⟩))] with s k1 k2 k3
  obtain ⟨t, k4, -⟩ := exists_points_eq_cons_coordinate k1 rfl
  rw [coordinate_eq_of_mem k2 (k4 ▸ Multiset.mem_cons_self _ _) k3.1 k3.2, add_sub_cancel,
    φ'.left_inv k3.1]

/-- The motions of one point are differentiable. -/
private theorem differentiableAt_moveIn (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hξ : IsSectionOf Φ ρ ξ u) (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hc : closedBall c r ⊆ φ.target) {q : ℝ × ℝ} (hq : q ∈ strip)
    (hqs : stripForm u q ∈ onePoint φ c r d) :
    DifferentiableAt ℝ (fun z => Ψ (q, moveIn φ c r z (stripForm u q))) 0 := by
  have hW : (q, moveIn φ c r 0 (stripForm u q)) ∈ W := by
    rw [moveIn_zero]
    exact (hξ.eq_inverse h hq).1
  exact (ContMDiffAt.comp (g := Ψ) (0 : ℂ) (h.contMDiffOn_inverse.contMDiffAt
    (h.isOpen_target.mem_nhds hW)) (contMDiffAt_const.prodMk (ContMDiffAt.comp
      (g := fun a : SymmetricProductSpace S d × ℂ => moveIn φ c r a.2 a.1) (0 : ℂ)
        (contMDiffAt_moveIn (d := d) hφ hc hqs)
          (contMDiffAt_const.prodMk contMDiffAt_id)))).contDiffAt.differentiableAt (by simp)

/-- **The motions of one point** are the same in two charts, up to the derivative of the change of
coordinates. -/
theorem pointMotion_eq (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hξ : IsSectionOf Φ ρ ξ u)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hφ' : φ' ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hc' : closedBall c' r' ⊆ φ'.target) {q : ℝ × ℝ} (hq : q ∈ strip)
    (hqs : stripForm u q ∈ onePoint φ c r d) (hqs' : stripForm u q ∈ onePoint φ' c' r' d)
    (hs : φ.symm (c + coordinate φ c r (stripForm u q)) =
      φ'.symm (c' + coordinate φ' c' r' (stripForm u q))) (b : ℂ) :
    pointMotion Ψ u φ c r q b = pointMotion Ψ u φ' c' r' q
      (deriv (φ' ∘ φ.symm) (c + coordinate φ c r (stripForm u q)) * b) := by
  obtain ⟨t, h1, h2, h3, h4⟩ := exists_points_eq_cons_coordinate hqs rfl
  obtain ⟨t', h1', h2', h3', h4'⟩ := exists_points_eq_cons_coordinate hqs' hs
  obtain rfl : t = t' := (Multiset.cons_inj_right _).1 (h1.symm.trans h1')
  set s := φ.symm (c + coordinate φ c r (stripForm u q)) with hs'
  have h5 : c + coordinate φ c r (stripForm u q) = φ s := by
    rw [coordinate_eq h1 h2 h3 h4, add_sub_cancel]
  have h6 : DifferentiableAt ℂ (φ' ∘ φ.symm) (φ s) := by
    refine (ContMDiffAt.comp (I' := 𝓘(ℂ)) (φ s) ((contMDiffOn_of_mem_maximalAtlas hφ').contMDiffAt
      (φ'.open_source.mem_nhds ?_)) ((contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt
        (φ.open_target.mem_nhds (φ.map_source h2)))).contDiffAt.differentiableAt (by simp)
    rwa [φ.left_inv h2]
  let θ (z : ℂ) : ℂ := φ' (φ.symm (φ s + z)) - φ' s
  have h7 : HasFDerivAt θ ((deriv (φ' ∘ φ.symm) (φ s) • (1 : ℂ →L[ℝ] ℂ))) 0 := by
    have h8 : HasDerivAt (φ' ∘ φ.symm) (deriv (φ' ∘ φ.symm) (φ s)) (φ s + 0) := by
      rw [add_zero]
      exact h6.hasDerivAt
    exact ((h8.comp_const_add (φ s) 0).sub_const (φ' s)).complexToReal_fderiv
  have h8 : θ 0 = 0 := by simp [θ, φ.left_inv h2]
  have h9 : (fun z => Ψ (q, moveIn φ c r z (stripForm u q))) =ᶠ[𝓝 0]
      (fun z => Ψ (q, moveIn φ' c' r' z (stripForm u q))) ∘ θ := by
    have h10 : ContinuousAt (fun z => φ.symm (φ s + z)) 0 :=
      ContinuousAt.comp_of_eq (φ.continuousAt_symm (φ.map_source h2)) (by fun_prop) (add_zero _)
    filter_upwards [h10.eventually (φ'.open_source.mem_nhds (by
      simpa only [add_zero, φ.left_inv h2] using h2'))] with z hz
    have h11 : moveIn φ c r z (stripForm u q) = moveIn φ' c' r' (θ z) (stripForm u q) :=
      SymmetricProductSpace.ext (by
        rw [points_moveIn h1 h2 h3 h4, points_moveIn h1' h2' h3' h4', add_sub_cancel,
          φ'.left_inv hz])
    rw [Function.comp_apply, h11]
  have h10 := differentiableAt_moveIn h hξ hφ' hc' hq hqs'
  rw [← h8] at h10
  rw [h5]
  refine (DFunLike.congr_fun ((h10.hasFDerivAt.comp 0 h7).congr_of_eventuallyEq h9).fderiv b).trans
    ?_
  rw [h8]
  simp [pointMotion, strandField]

end FloerAnalysis.GenericCurves
