import Canon.Lemmas.Brouwer.FixedPoint
import Canon.TopManifold.Submanifold
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

/-!
# Slices of a product and submanifolds with boundary

A closed disc in `ℝⁿ` is not a slice `{v} × H` of a product `V × H` near a point of its boundary,
whatever the factors are.  For the disc can be pushed into itself off such a point, and in a product
the whole neighbourhood could be pushed along with it.  But no point of `ℝⁿ` can be uncovered by a
small motion of its neighbourhood.

## Main results

* `Published2.FlatPair.notMem_source_of_push`: a chart of a Euclidean space with values in `V × H`
  that carries a subset `Q` onto a slice avoids the points off which `Q` can be pushed.
* `Published2.FlatPair.notMem_source_of_hasInteriorBoundaryChartAt`: it avoids the boundary points
  of a submanifold in the interior of the manifold.
-/

open Set Topology Metric

namespace Published2.FlatPair

variable {V H : Type*} [TopologicalSpace V] [TopologicalSpace H] {v : V}

/-- If the translations by `s • u`, `s ≥ 0`, push the subset `Q` of a Euclidean space into itself
and off its point `p`, no chart that carries `Q` onto a slice `{v} × H` is defined at `p`.
Otherwise a small sphere about `p` would bound a disc that avoids `p`: push the points of the ball
in the direction of `Q`, the further the deeper they lie. -/
theorem notMem_source_of_push {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Q : Set E} {p u : E} (hp : p ∈ Q)
    (hu : ∀ y ∈ Q, ∀ s : ℝ, 0 ≤ s → y + s • u ∈ Q ∧ (y + s • u = p → s = 0))
    {f : OpenPartialHomeomorph E (V × H)} (hf : f.IsImage Q ({v} ×ˢ univ)) : p ∉ f.source := by
  intro hpf
  have hmem : ∀ y ∈ f.source, (f y).1 = v ↔ y ∈ Q := fun y hy => by
    rw [← hf hy]; simp
  have h0 : f p = (v, (f p).2) := Prod.ext ((hmem p hpf).2 hp) rfl
  -- `b` is the point of `Q` below a given point, `c` pushes it along `u`, `g` lifts it again
  let b : E × ℝ → E := fun q => f.symm (v, (f q.1).2)
  let c : E × ℝ → E := fun q => b q + q.2 • u
  let g : E × ℝ → E := fun q => f.symm ((f q.1).1, (f (c q)).2)
  have hf1 : ∀ q : E × ℝ, q.1 ∈ f.source → ContinuousAt (fun q : E × ℝ => f q.1) q := fun q h =>
    (f.continuousAt h).comp continuousAt_fst
  have hb : ∀ q : E × ℝ, q.1 ∈ f.source → (v, (f q.1).2) ∈ f.target → ContinuousAt c q :=
    fun q h1 h2 => (ContinuousAt.comp (f := fun q : E × ℝ => (v, (f q.1).2))
      (f.continuousAt_symm h2) (continuousAt_const.prodMk (continuousAt_snd.comp (hf1 q h1)))).add
        (by fun_prop)
  have hc : ∀ q : E × ℝ, q.1 ∈ f.source → ContinuousAt c q → c q ∈ f.source →
      ContinuousAt (fun q => ((f q.1).1, (f (c q)).2)) q := fun q h1 h2 h3 =>
    (continuousAt_fst.comp (hf1 q h1)).prodMk (continuousAt_snd.comp ((f.continuousAt h3).comp h2))
  have hcp : c (p, 0) = p := by simp [c, b, ← h0, f.left_inv hpf]
  have hcp0 : ContinuousAt c (p, 0) := hb _ hpf (h0 ▸ f.map_source hpf)
  -- near `p` everything is defined
  have hev : ∀ᶠ q : E × ℝ in 𝓝 (p, 0), q.1 ∈ f.source ∧ (v, (f q.1).2) ∈ f.target ∧
      c q ∈ f.source ∧ ((f q.1).1, (f (c q)).2) ∈ f.target := by
    refine (continuousAt_fst.eventually_mem (f.open_source.mem_nhds hpf)).and
      ((ContinuousAt.eventually_mem (f := fun q : E × ℝ => (v, (f q.1).2))
        (continuousAt_const.prodMk (continuousAt_snd.comp (hf1 _ hpf)))
        (f.open_target.mem_nhds (h0 ▸ f.map_source hpf))).and
      ((hcp0.eventually_mem (f.open_source.mem_nhds (hcp.symm ▸ hpf))).and
      ((hc (p, 0) hpf hcp0 (hcp.symm ▸ hpf)).eventually_mem (f.open_target.mem_nhds ?_))))
    rw [hcp]
    exact f.map_source hpf
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  -- the points of the closed ball of radius `δ / 2`, with their distance from the sphere
  let a : E → E × ℝ := fun z => (p + (δ / 2) • z, δ / 2 * (1 - ‖z‖))
  have ha : ∀ z, ‖z‖ ≤ 1 → dist (a z) (p, 0) < δ := fun z hz => by
    have h1 : ‖(δ / 2) • z‖ < δ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      nlinarith [norm_nonneg z]
    have h2 : ‖δ / 2 * (1 - ‖z‖)‖ < δ := by
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (by linarith))]
      nlinarith [norm_nonneg z]
    rw [Prod.dist_eq, dist_eq_norm, dist_zero_right, add_sub_cancel_left]
    exact max_lt h1 h2
  have hgne : ∀ z, ‖z‖ ≤ 1 → g (a z) - p ≠ 0 := by
    intro z hz h
    obtain ⟨h1, h2, h3, h4⟩ := hball (ha z hz)
    have h5 : ((f (a z).1).1, (f (c (a z))).2) = f p := by
      rw [← f.right_inv h4]
      exact congrArg f (sub_eq_zero.1 h)
    have h6 : (f (a z).1).1 = v := (congrArg Prod.fst h5).trans (congrArg Prod.fst h0)
    have h7 : (v, (f (a z).1).2) = f (a z).1 := Prod.ext h6.symm rfl
    replace h7 : b (a z) = (a z).1 := (congrArg f.symm h7).trans (f.left_inv h1)
    obtain ⟨h8, h9⟩ := hu _ ((hmem _ h1).1 h6) (a z).2 (mul_nonneg (by positivity) (by linarith))
    have h10 : c (a z) = (a z).1 + (a z).2 • u := congrArg (· + (a z).2 • u) h7
    have h11 : c (a z) = p := f.injOn h3 hpf (Prod.ext
      (((hmem _ h3).2 (h10 ▸ h8)).trans (congrArg Prod.fst h0).symm) (Prod.ext_iff.1 h5).2)
    have h12 : δ / 2 * (1 - ‖z‖) = 0 := h9 (h10 ▸ h11)
    have h13 : ‖z‖ = 1 := by
      rcases mul_eq_zero.1 h12 with h | h <;> linarith
    have h14 : p + (δ / 2) • z + (0 : ℝ) • u = p := by
      rw [← h12]
      exact h10 ▸ h11
    have h15 : z = 0 := by
      simpa [hδ.ne'] using h14
    simp [h15] at h13
  have hgs : ∀ z, ‖z‖ = 1 → g (a z) - p = (δ / 2) • z := by
    intro z hz
    obtain ⟨h1, h2, h3, h4⟩ := hball (ha z hz.le)
    have h5 : c (a z) = b (a z) := by simp [c, a, hz]
    have h6 : ((f (a z).1).1, (f (c (a z))).2) = f (a z).1 := by
      rw [h5]
      exact Prod.ext rfl (Prod.ext_iff.1 (f.right_inv h2)).2
    exact sub_eq_of_eq_add' ((congrArg f.symm h6).trans (f.left_inv h1))
  -- the radial projection from `p` to the sphere is a retraction of the ball
  refine Brouwer.not_exists_retraction (r := fun z => ‖g (a z) - p‖⁻¹ • (g (a z) - p)) ?_ ?_ ?_
  · intro z hz
    rw [mem_closedBall_zero_iff] at hz
    obtain ⟨h1, h2, h3, h4⟩ := hball (ha z hz)
    have h5 : ContinuousAt (fun z => g (a z) - p) z :=
      (ContinuousAt.comp (f := a) (ContinuousAt.comp (g := f.symm) (f.continuousAt_symm h4)
        (hc _ h1 (hb _ h1 h2) h3)) (by fun_prop)).sub continuousAt_const
    exact ((h5.norm.inv₀ (norm_ne_zero_iff.2 (hgne z hz))).smul h5).continuousWithinAt
  · intro z hz
    exact norm_smul_inv_norm (𝕜 := ℝ) (hgne z hz)
  · intro z hz
    have h : ‖(δ / 2) • z‖ = δ / 2 := by
      rw [norm_smul, hz, mul_one, Real.norm_of_nonneg (by positivity)]
    rw [hgs z hz, h, inv_smul_smul₀ (by positivity)]

/-- A chart with values in `V × H` that carries the subset `D` of the space `X` onto a slice
`{v} × H` is defined at no point where `D` has a submanifold chart of type (γ), that is, at no
boundary point of `D` in the interior of `X`. -/
theorem notMem_source_of_hasInteriorBoundaryChartAt {X : Type*} [TopologicalSpace X] {D : Set X}
    {x : X} (hx : x ∈ D) {n k : ℕ} [NeZero n] (h : TopManifold.HasInteriorBoundaryChartAt n k D x)
    {e : OpenPartialHomeomorph X (V × H)} (he : e.IsImage D ({v} ×ˢ univ)) : x ∉ e.source := by
  obtain ⟨hk, Φ, hxΦ, hx0, hΦ⟩ := h
  have hD := OpenPartialHomeomorph.IsImage.of_image_eq hΦ
  intro hxe
  have hs : Φ x ∈ (Φ.symm.trans e).source := by simp [hxΦ, hxe]
  refine notMem_source_of_push (v := v) (u := EuclideanSpace.single 0 1) ((hD hxΦ).2 hx)
    (fun y hy s hs => ⟨⟨fun i hi => ?_, ?_⟩, fun h => ?_⟩) (fun y hy => ?_) hs
  · have hi0 : i ≠ 0 := by
      rintro rfl
      simp at hi
      omega
    simp [hi0, hy.1 i hi]
  · simpa using add_nonneg hy.2 hs
  · have h0 := congrArg (· 0) h
    simp [hx0] at h0
    linarith [hy.2]
  · refine (he hy.2).trans ?_
    exact (hD.symm_apply_mem_iff hy.1)

end Published2.FlatPair
