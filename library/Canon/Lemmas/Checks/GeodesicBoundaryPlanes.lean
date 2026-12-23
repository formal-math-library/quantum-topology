/-
The boundary planes of a hyperbolic structure with totally geodesic boundary are disjoint.
-/
import Canon.Hyperbolic.GeodesicBoundary
import Canon.Lemmas.Hyperbolic.ConvexRegionVolume
import Canon.Lemmas.Hyperbolic.GeodesicUnique

/-!
# Boundary planes of structures with totally geodesic boundary

The region of hyperbolic 3-space that covers a manifold with totally geodesic boundary is bounded
by disjoint planes (Purcell, *Hyperbolic knot theory*, proof of Theorem 13.16).  The definition
asks for a closed convex region with interior points whose frontier is made of planes; here the
planes are shown to be disjoint, with the region on one side of each of them.

* `Checks.GeodesicBoundaryPlanes.one_side`: the region lies on one side of each boundary plane.
* `Checks.GeodesicBoundaryPlanes.pairwiseDisjoint_planes`: two boundary planes are equal or
  disjoint.
* `Checks.GeodesicBoundaryPlanes.frontier_eq_sUnion`: the frontier is their union.
-/

open Set Filter Topology
open scoped ComplexConjugate

namespace Checks.GeodesicBoundaryPlanes

open Hyperbolic Hyperbolic.UpperHalfSpace

/-! ### Lines and planes -/

/-- A geodesic line with two points on the plane `Re z = 0` lies in this plane. -/
theorem re_eq_zero_of_two {γ : ℝ → UpperHalfSpace} (hγ : Isometry γ) {s s' : ℝ} (hs : s ≠ s')
    (h : (γ s).z.re = 0) (h' : (γ s').z.re = 0) (t : ℝ) : (γ t).z.re = 0 := by
  have key : ∀ q : UpperHalfSpace, q.z.re = 0 →
      dist (mk ⟨-(γ t).z.re, (γ t).z.im⟩ (γ t).t (γ t).t_pos) q = dist (γ t) q := by
    intro q hq
    refine Real.cosh_strictMonoOn.injOn dist_nonneg dist_nonneg ?_
    rw [cosh_dist_eq_div, cosh_dist_eq_div, mk_z, mk_t, Complex.normSq_apply, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im, Complex.sub_re, Complex.sub_im, hq]
    ring_nf
  have e := eq_of_dist_eq_of_isometry hγ (t := t) hs (key _ h) (key _ h')
  have e' : -(γ t).z.re = (γ t).z.re := congrArg (fun p : UpperHalfSpace => p.z.re) e
  linarith

/-- A geodesic line that touches the plane `Re z = 0` and stays on one side of it lies in this
plane. -/
theorem re_eq_zero_of_side {γ : ℝ → UpperHalfSpace} (hγ : Isometry γ) {s : ℝ}
    (hs : (γ s).z.re = 0) (h : ∀ u v, 0 ≤ (γ u).z.re * (γ v).z.re) (t : ℝ) :
    (γ t).z.re = 0 := by
  obtain ⟨g, hg⟩ := Geodesic.exists_range_eq_image_axis_of_isometry hγ
  set A := (g 0 1 * conj (g 1 1)).re
  set B := (g 0 0 * conj (g 1 0)).re
  have hre : ∀ p : UpperHalfSpace, p.z = 0 → (g • p).z.re =
      (A + B * p.t ^ 2) / (Complex.normSq (g 1 1) + Complex.normSq (g 1 0) * p.t ^ 2) := by
    intro p hp
    rw [Geodesic.smul_z_of_z_eq_zero g hp, Complex.div_ofReal_re, Complex.add_re,
      ← Complex.ofReal_pow, Complex.re_mul_ofReal]
  have hmem : ∀ u, ∃ p : UpperHalfSpace, p.z = 0 ∧ g • p = γ u := fun u =>
    hg.subset (mem_range_self u)
  have hmem' : ∀ T : ℝ, 0 < T → ∃ u, (γ u).z.re =
      (A + B * T ^ 2) / (Complex.normSq (g 1 1) + Complex.normSq (g 1 0) * T ^ 2) := by
    intro T hT
    obtain ⟨u, hu⟩ := hg.superset ⟨mk 0 T hT, rfl, rfl⟩
    exact ⟨u, by rw [hu, hre _ rfl]; rfl⟩
  obtain ⟨p₀, hp₀, hγ₀⟩ := hmem s
  have hpos := p₀.t_pos
  have hA : A = -(B * p₀.t ^ 2) := by
    rw [← hγ₀, hre p₀ hp₀, div_eq_zero_iff] at hs
    linarith [hs.resolve_right (Geodesic.denom_pos g hpos).ne']
  have hB : B = 0 := by
    obtain ⟨u, hu⟩ := hmem' (2 * p₀.t) (by positivity)
    obtain ⟨v, hv⟩ := hmem' (p₀.t / 2) (by positivity)
    have hden := mul_pos (Geodesic.denom_pos g (show 0 < 2 * p₀.t by positivity))
      (Geodesic.denom_pos g (show 0 < p₀.t / 2 by positivity))
    have huv := h u v
    rw [hu, hv, div_mul_div_comm, hA, div_nonneg_iff] at huv
    have h1 := (huv.resolve_right fun h => hden.not_ge h.2).1
    have h2 : (-(B * p₀.t ^ 2) + B * (2 * p₀.t) ^ 2) * (-(B * p₀.t ^ 2) + B * (p₀.t / 2) ^ 2) =
        -(9 / 4) * (B * p₀.t ^ 2) ^ 2 := by ring
    have h3 : (B * p₀.t ^ 2) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact (mul_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3)).resolve_right (by positivity)
  obtain ⟨p, hp, hγp⟩ := hmem t
  rw [← hγp, hre p hp, hA, hB]
  simp

/-! ### Convex regions -/

/-- A closed convex region whose frontier contains the plane `Re z = 0` lies on one side of it. -/
theorem mul_re_nonneg_of_convex {D : Set UpperHalfSpace} (hcl : IsClosed D)
    (hconv : ∀ p ∈ D, ∀ q ∈ D, ∀ x, dist p x + dist x q = dist p q → x ∈ D)
    (hplane : verticalPlane ⊆ frontier D) {p q : UpperHalfSpace} (hp : p ∈ D) (hq : q ∈ D) :
    0 ≤ p.z.re * q.z.re := by
  have hVD : verticalPlane ⊆ D := hplane.trans hcl.frontier_subset
  -- a point close to `(0, 1)` on the side of a point of the region lies in the region
  have key : ∀ q ∈ D, q.z.re ≠ 0 → ∀ᶠ x in 𝓝 (mk 0 1 one_pos), 0 ≤ x.z.re * q.z.re → x ∈ D := by
    intro q hq hq0
    set α : UpperHalfSpace → ℝ := fun x => x.z.re * q.t / (q.z.re * x.t) with hα
    have hc : Tendsto α (𝓝 (mk 0 1 one_pos)) (𝓝 0) := by
      have : ContinuousAt α (mk 0 1 one_pos) :=
        (((Complex.continuous_re.comp continuous_fst_coord).mul continuous_const).continuousAt).div
          (continuous_const.mul continuous_snd_coord).continuousAt
          (mul_ne_zero hq0 (mk 0 1 one_pos).t_pos.ne')
      simpa [ContinuousAt, hα] using this
    have h1 : ∀ᶠ x in 𝓝 (mk 0 1 one_pos), α x * x.t < q.t := by
      have := hc.mul (continuous_snd_coord.tendsto (mk 0 1 one_pos))
      rw [zero_mul] at this
      exact this.eventually_lt_const q.t_pos
    have h2 : ∀ᶠ x in 𝓝 (mk 0 1 one_pos), 2 * α x * Real.cosh (dist x q) < 1 := by
      have hd : Continuous fun x : UpperHalfSpace => Real.cosh (dist x q) := by fun_prop
      have := (hc.const_mul 2).mul (hd.tendsto (mk 0 1 one_pos))
      rw [mul_zero, zero_mul] at this
      exact this.eventually_lt_const one_pos
    filter_upwards [h1, h2] with x hx1 hx2 hx
    refine mem_of_convex_of_ratio hconv hVD hq (α := α x) ?_ ?_ hx1 hx2
    · have : α x = x.z.re * q.z.re * q.t / (q.z.re ^ 2 * x.t) := by
        simp only [hα]
        field_simp
      rw [this]
      exact div_nonneg (mul_nonneg hx q.t_pos.le) (mul_nonneg (sq_nonneg _) x.t_pos.le)
    · have := x.t_pos.ne'
      simp only [hα]
      field_simp
  by_contra hneg
  push Not at hneg
  have hp0 : p.z.re ≠ 0 := by rintro h; simp [h] at hneg
  have hq0 : q.z.re ≠ 0 := by rintro h; simp [h] at hneg
  have hint : D ∈ 𝓝 (mk 0 1 one_pos) := by
    filter_upwards [key p hp hp0, key q hq hq0] with x h1 h2
    by_cases hx : 0 ≤ x.z.re * p.z.re
    · exact h1 hx
    · push Not at hx
      have h3 := mul_pos_of_neg_of_neg hx hneg
      have h4 : x.z.re * p.z.re * (p.z.re * q.z.re) = p.z.re ^ 2 * (x.z.re * q.z.re) := by ring
      rw [h4] at h3
      exact h2 (pos_of_mul_pos_right h3 (sq_nonneg _)).le
  exact (hplane (show mk 0 1 one_pos ∈ verticalPlane from rfl)).2 (mem_interior_iff_mem_nhds.2 hint)

variable {M : Type*} [TopologicalSpace M] (S : GeodesicBoundaryStructure M)

/-- Two points of the region of a structure are not on opposite sides of a boundary plane. -/
theorem mul_re_symm_nonneg {g : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hg : g '' verticalPlane ⊆ frontier S.domain) {p q : UpperHalfSpace} (hp : p ∈ S.domain)
    (hq : q ∈ S.domain) : 0 ≤ (g.symm p).z.re * (g.symm q).z.re := by
  refine mul_re_nonneg_of_convex (D := g ⁻¹' S.domain) (S.isClosed.preimage g.continuous)
    ?_ ?_ ?_ ?_
  · intro a ha b hb x hx
    refine S.convex _ ha _ hb _ ?_
    rwa [g.dist_eq, g.dist_eq, g.dist_eq]
  · rw [← g.coe_toHomeomorph, ← g.toHomeomorph.preimage_frontier, ← image_subset_iff]
    exact hg
  · simpa using hp
  · simpa using hq

/-- The region of a structure lies on one side of each of its boundary planes. -/
theorem one_side {g : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hg : g '' verticalPlane ⊆ frontier S.domain) :
    S.domain ⊆ g '' {p | p.z.re ≤ 0} ∨ S.domain ⊆ g '' {p | 0 ≤ p.z.re} := by
  by_contra! h
  obtain ⟨⟨p, hp, hp'⟩, q, hq, hq'⟩ := And.imp not_subset.1 not_subset.1 h
  have h1 : 0 < (g.symm p).z.re := by
    by_contra! h
    exact hp' ⟨g.symm p, h, g.apply_symm_apply p⟩
  have h2 : (g.symm q).z.re < 0 := by
    by_contra! h
    exact hq' ⟨g.symm q, h, g.apply_symm_apply q⟩
  exact (mul_neg_of_pos_of_neg h1 h2).not_ge (mul_re_symm_nonneg S hg hp hq)

/-- A boundary plane that meets another one lies in it. -/
theorem image_subset_image {g h : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hg : g '' verticalPlane ⊆ frontier S.domain) (hh : h '' verticalPlane ⊆ frontier S.domain)
    {x : UpperHalfSpace} (hxg : x ∈ g '' verticalPlane) (hxh : x ∈ h '' verticalPlane) :
    h '' verticalPlane ⊆ g '' verticalPlane := by
  obtain ⟨a, ha, rfl⟩ := hxh
  rintro _ ⟨b, hb, rfl⟩
  rcases eq_or_ne a b with rfl | hab
  · exact hxg
  obtain ⟨γ, hγ, h0, hd⟩ := exists_isometry_geodesic a b
  have hplane := re_eq_zero_of_two hγ (dist_pos.2 hab).ne (by rw [h0]; exact ha)
    (by rw [hd]; exact hb)
  have hD : ∀ u, h (γ u) ∈ S.domain := fun u =>
    S.isClosed.frontier_subset (hh (mem_image_of_mem h (hplane u)))
  have hx : (g.symm (h (γ 0))).z.re = 0 := by
    obtain ⟨c, hc, hca⟩ := hxg
    rw [h0, ← hca, g.symm_apply_apply]
    exact hc
  have := re_eq_zero_of_side (γ := fun u => g.symm (h (γ u)))
    (g.symm.isometry.comp (h.isometry.comp hγ)) hx
    (fun u v => mul_re_symm_nonneg S hg (hD u) (hD v)) (dist a b)
  refine ⟨g.symm (h b), ?_, g.apply_symm_apply _⟩
  rwa [hd] at this

/-- The boundary planes of a structure: the planes in the frontier of its region. -/
def planes : Set (Set UpperHalfSpace) :=
  {P | P ⊆ frontier S.domain ∧ ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, P = g '' verticalPlane}

/-- The boundary planes are disjoint. -/
theorem pairwiseDisjoint_planes : (planes S).PairwiseDisjoint id := by
  rintro _ ⟨hP, g, rfl⟩ _ ⟨hQ, h, rfl⟩ hne
  refine disjoint_left.2 fun x hx hx' => hne ?_
  exact (image_subset_image S hQ hP hx' hx).antisymm (image_subset_image S hP hQ hx hx')

/-- The frontier of the region is the union of the boundary planes. -/
theorem frontier_eq_sUnion : frontier S.domain = ⋃₀ planes S := by
  refine Subset.antisymm (fun p hp => ?_) (sUnion_subset fun P hP => hP.1)
  obtain ⟨g, hg, hsub⟩ := S.exists_plane p hp
  exact ⟨_, ⟨hsub, g, rfl⟩, hg⟩

end Checks.GeodesicBoundaryPlanes
