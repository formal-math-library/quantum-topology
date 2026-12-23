import Canon.Lemmas.Cluster.Scattering.Mutation.PositiveChamber
import Canon.Lemmas.Cluster.Scattering.Mutation.Walls

/-!
# The positive chamber is a chamber of the scattering diagram

The support of a cluster scattering diagram contains the hyperplanes of the exchangeable basis
vectors.  For every diagram with this property the positive chamber is the closure of a connected
component of the complement of the support, and so is the opposite cone.

## Main statements

* `Checks.PositiveChamber.closure_component`;
* `Checks.PositiveChamber.neg_closure_component`;
* `Checks.PositiveChamber.closure_component_of_isClusterDiagram`.
-/

namespace Checks.PositiveChamber

open Cluster

variable {ι : Type*} [Fintype ι] {ex : Finset ι} {B : Matrix ι ex ℤ} {k : Type*} [CommRing k]

/-- The chamber of a sign `σ`: the component of a point whose exchangeable coordinates have this
sign is the open cone of these points. -/
theorem component_eq (𝔇 : ScatteringDiagram B k) (h : ∀ j ∈ ex, {x : ι → ℝ | x j = 0} ⊆ 𝔇.support)
    {σ : ℝ} {x : ι → ℝ} (hx : ∀ j ∈ ex, 0 < σ * x j) :
    connectedComponentIn 𝔇.supportᶜ x = {y | ∀ j ∈ ex, 0 < σ * y j} := by
  have hsub : {y : ι → ℝ | ∀ j ∈ ex, 0 < σ * y j} ⊆ 𝔇.supportᶜ := by
    intro y hy hys
    simp only [ScatteringDiagram.support, Set.mem_iUnion] at hys
    obtain ⟨W, -, hW⟩ := hys
    have h1 := intPairing_wallNormal_pos (Q := σ • y) hy W.normal_ne_zero'
    rw [intPairing_smul_right, W.intPairing_eq_zero hW, mul_zero] at h1
    exact lt_irrefl _ h1
  have hconv : Convex ℝ {y : ι → ℝ | ∀ j ∈ ex, 0 < σ * y j} := by
    intro y hy z hz a b ha hb hab j hj
    have h1 : σ * (a • y + b • z) j = a * (σ * y j) + b * (σ * z j) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h1]
    rcases ha.eq_or_lt with rfl | ha'
    · rw [zero_add] at hab
      rw [hab, zero_mul, zero_add, one_mul]
      exact hz j hj
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hy j hj)) (mul_nonneg hb (hz j hj).le)
  refine subset_antisymm (fun y hy j hj => ?_)
    (hconv.isPreconnected.subset_connectedComponentIn hx hsub)
  by_contra hle
  obtain ⟨z, hz, hz0⟩ := isPreconnected_connectedComponentIn.intermediate_value hy
    (mem_connectedComponentIn (hsub hx)) (f := fun y => σ * y j) (by fun_prop)
    ⟨not_lt.1 hle, (hx j hj).le⟩
  have hσ : σ ≠ 0 := fun h0 => by simpa [h0] using hx j hj
  exact connectedComponentIn_subset _ _ hz (h j hj ((mul_eq_zero.1 hz0).resolve_left hσ))

omit [Fintype ι] in
/-- The closure of the open cone of a sign. -/
theorem closure_cone {σ : ℝ} {x : ι → ℝ} (hx : ∀ j ∈ ex, 0 < σ * x j) :
    closure {y : ι → ℝ | ∀ j ∈ ex, 0 < σ * y j} = {y | ∀ j ∈ ex, 0 ≤ σ * y j} := by
  refine subset_antisymm (closure_minimal (fun y hy j hj => (hy j hj).le) ?_) fun y hy => ?_
  · simp only [Set.ofPred_forall]
    exact isClosed_biInter fun j _ => isClosed_le continuous_const (by fun_prop)
  · have hcont : Continuous fun ε : ℝ => y + ε • x := by fun_prop
    have hlim : Filter.Tendsto (fun ε : ℝ => y + ε • x) (nhdsWithin 0 (Set.Ioi 0)) (nhds y) := by
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε j hj
    have h1 : σ * (y + ε • x) j = σ * y j + ε * (σ * x j) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h1]
    exact add_pos_of_nonneg_of_pos (hy j hj) (mul_pos hε (hx j hj))

/-- **The positive chamber.**  It is the closure of the component of the complement of the support
that contains a given point with positive exchangeable coordinates. -/
theorem closure_component (𝔇 : ScatteringDiagram B k)
    (h : ∀ j ∈ ex, {x : ι → ℝ | x j = 0} ⊆ 𝔇.support) {x : ι → ℝ} (hx : ∀ j ∈ ex, 0 < x j) :
    closure (connectedComponentIn 𝔇.supportᶜ x) = positiveChamber ex := by
  have hx' : ∀ j ∈ ex, 0 < (1 : ℝ) * x j := by simpa using hx
  rw [component_eq 𝔇 h hx', closure_cone hx']
  simp [positiveChamber]

/-- **The negative chamber.**  The cone opposite to the positive chamber is the closure of the
component of a point with negative exchangeable coordinates. -/
theorem neg_closure_component (𝔇 : ScatteringDiagram B k)
    (h : ∀ j ∈ ex, {x : ι → ℝ | x j = 0} ⊆ 𝔇.support) {x : ι → ℝ} (hx : ∀ j ∈ ex, x j < 0) :
    closure (connectedComponentIn 𝔇.supportᶜ x) = {y | -y ∈ positiveChamber ex} := by
  have hx' : ∀ j ∈ ex, 0 < (-1 : ℝ) * x j := by simpa using hx
  rw [component_eq 𝔇 h hx', closure_cone hx']
  simp [positiveChamber]

/-- The positive chamber of a seed is a chamber of every cluster scattering diagram of the seed. -/
theorem closure_component_of_isClusterDiagram [DecidableEq ι] {𝔇 : ScatteringDiagram B k}
    {d : ι → ℕ+} (h : 𝔇.IsClusterDiagram d) {x : ι → ℝ} (hx : ∀ j ∈ ex, 0 < x j) :
    closure (connectedComponentIn 𝔇.supportᶜ x) = positiveChamber ex := by
  refine closure_component 𝔇 (fun j hj y hy => ?_) hx
  obtain ⟨W, hW, -, hs, -⟩ := h.2.2.1 ⟨j, hj⟩
  refine Set.mem_biUnion hW ?_
  rw [hs]
  exact (intPairing_wallNormal_single ⟨j, hj⟩ y).trans hy

end Checks.PositiveChamber
