/-
Tests for hyperbolic manifolds of every dimension.
-/
import Canon.Hyperbolic.HyperbolicManifold
import Canon.Hyperbolic.DevelopingPair
import Canon.Geometry.GX.DevelopingMap
import Canon.Lemmas.Geometry.GX.Atlas
import Canon.Lemmas.Geometry.GX.Continuation
import Canon.Lemmas.Hyperbolic.ClosedSurface
import Canon.Lemmas.Hyperbolic.HalfSpaceMobility
import Canon.Lemmas.Hyperbolic.HalfSpaceModelLength
import Canon.Lemmas.Hyperbolic.HalfSpaceModelLow
import Canon.Lemmas.Hyperbolic.HalfSpaceModelProper
import Canon.Lemmas.Hyperbolic.HyperbolicSpace
import Canon.Lemmas.Hyperbolic.ManifoldStructure
import Canon.Lemmas.Hyperbolic.PlaneMarking
import Canon.Lemmas.Hyperbolic.Whitehead.Group
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Tests for hyperbolic manifolds

Throughout, `Hᵈ` is hyperbolic space of dimension `d`: a point for `d = 0`, and for `d = n + 1`
the upper half-space `Uⁿ⁺¹` with the hyperbolic distance; `eₙ` is the unit vector of the last
coordinate of `ℝⁿ⁺¹`.

* The upper half-space: the distance defines the topology of the upper half-space as an open
  subset of `ℝⁿ⁺¹`; two points on a vertical line are at distance `|log (yₙ / xₙ)|`; the distance
  has the metric `(dx₀² + ⋯ + dxₙ²) / xₙ²` as its infinitesimal form and is the least length of a
  path; in dimension 2 it is the distance of Mathlib's upper half-plane and in dimension 3 the
  distance of hyperbolic 3-space `Hyperbolic.UpperHalfSpace`.
* Geodesics and horospheres: half-circles orthogonal to the boundary are geodesics, and the
  horospheres at infinity are the horizontal hyperplanes.
* Isometries: the translations parallel to the boundary and the dilations `x ↦ c x` are
  isometries, and the group of isometries acts transitively; it is the group of the Lorentz
  transformations that preserve the future, and isometries between finite sets of points extend.
* Hyperbolic space of every dimension: a point in dimension 0, the upper half-space with its
  distance in dimension `n + 1`, simply connected.
* Changes of charts: near a point of the overlap of two charts of a hyperbolic manifold the
  charts differ by exactly one isometry, and they define the same distances there; a chart
  followed by an isometry is a chart.
* The developing map: a chart of a hyperbolic manifold has exactly one developing map on the
  universal cover; the identity is a developing map of hyperbolic space.
* Manifolds: a hyperbolic manifold of dimension `n + 1` is a topological manifold of dimension
  `n + 1`, a Hausdorff space with a countable basis and charts in `ℝⁿ⁺¹`, and it is metrizable;
  on a Hausdorff space with a countable basis, an atlas of charts in hyperbolic space whose
  changes of charts are isometries lies in exactly one hyperbolic structure.
* Dimension 0: the hyperbolic manifolds of dimension 0 are the countable discrete spaces.
* Examples: hyperbolic space itself, with all isometries as charts, so that `x ↦ x` and
  `x ↦ c x` are charts of one structure; the upper half-plane, with the Möbius transformations
  of `SL(2, ℝ)` as charts; a closed hyperbolic surface, the compact quotient of the hyperbolic
  plane by a group of Möbius transformations; every space with a complete hyperbolic structure,
  such as the orbit space of hyperbolic 3-space by the group of the Whitehead link.
* Dimension 3: the hyperbolic structures with charts in `ℂ × ℝ` of
  `Hyperbolic.HyperbolicStructure` correspond to the hyperbolic structures of dimension 3.
* Not hyperbolic: no hyperbolic structure on the upper half-space has both `x ↦ x` and the
  homeomorphism `x ↦ xₙ x` as charts; a compact simply connected space is not a hyperbolic
  manifold of positive dimension.
-/

noncomputable section

namespace Hyperbolic

open Filter Topology Set

namespace HalfSpaceModel

variable {n : ℕ}

/-! ### Hyperbolic space -/

/-- The hyperbolic distance defines the topology of the upper half-space as an open subset of
`ℝⁿ⁺¹`. -/
theorem isOpenEmbedding_subtypeVal :
    IsOpenEmbedding (Subtype.val : HalfSpaceModel n → EuclideanSpace ℝ (Fin (n + 1))) :=
  isOpenEmbedding_val

/-- Hyperbolic space is simply connected. -/
theorem simplyConnectedSpace : SimplyConnectedSpace (HalfSpaceModel n) :=
  inferInstance

/-- Two points `x` and `y` on a vertical line, `y - x = (yₙ - xₙ) eₙ`, are at hyperbolic distance
`|log (yₙ / xₙ)|`: the vertical lines are geodesics on which the logarithm of the height is an
arc length parameter. -/
theorem dist_of_sub_eq_smul (x y : HalfSpaceModel n)
    (h : y.1 - x.1 = (y.height - x.height) • EuclideanSpace.single (Fin.last n) (1 : ℝ)) :
    dist x y = |Real.log (y.height / x.height)| := by
  have hx : 0 < x.height := x.2
  have hy : 0 < y.height := y.2
  have h1 : ‖x.1 - y.1‖ ^ 2 = (y.height - x.height) ^ 2 := by
    rw [norm_sub_rev, h, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    simp
  have h2 : Real.cosh (dist x y) = Real.cosh (Real.log (y.height / x.height)) := by
    rw [cosh_dist, h1, Real.cosh_log (div_pos hy hx)]
    field_simp
    ring
  have h3 : |dist x y| = |Real.log (y.height / x.height)| :=
    le_antisymm (Real.cosh_le_cosh.1 h2.le) (Real.cosh_le_cosh.1 h2.ge)
  rwa [abs_of_nonneg dist_nonneg] at h3

/-- The hyperbolic distance has the metric `(dx₀² + ⋯ + dxₙ²) / xₙ²` of the upper half-space
model as its infinitesimal form: the square of the distance from `x` to `y` is asymptotic, as
`y` tends to `x`, to the value of the metric at `x` on the vector `y - x`. -/
theorem tendsto_dist_sq_div_metric_sub (x : HalfSpaceModel n) :
    Tendsto (fun y : HalfSpaceModel n => dist x y ^ 2 / metric x (y.1 - x.1) (y.1 - x.1))
      (𝓝[≠] x) (𝓝 1) := by
  have hx : 0 < inner ℝ x.1 (EuclideanSpace.single (Fin.last n) (1 : ℝ)) := by
    rw [inner_single_last]
    exact x.2
  have h := (HalfSpaceModelAux.tendsto_rawDist_sq_div _ hx).comp
    (HalfSpaceModelAux.tendsto_punctured_of_injective continuous_subtype_val
      Subtype.val_injective x)
  refine h.congr fun y => ?_
  have hm : metric x (y.1 - x.1) (y.1 - x.1) = ‖y.1 - x.1‖ ^ 2 / x.height ^ 2 := by
    change (x.height ^ 2)⁻¹ * inner ℝ (y.1 - x.1) (y.1 - x.1) = _
    rw [real_inner_self_eq_norm_sq, div_eq_inv_mul]
  rw [hm]
  simp only [HalfSpaceModelAux.rawDist, inner_single_last]
  rfl

/-- **The distance is the geodesic distance** of the metric `(dx₀² + ⋯ + dxₙ²) / xₙ²`: the least
length of a path from `x` to `y`. -/
theorem dist_isLeast_length (x y : HalfSpaceModel n) :
    IsLeast {L : ℝ | ∃ γ : ℝ → HalfSpaceModel n, γ 0 = x ∧ γ 1 = y ∧
        ContDiffOn ℝ 1 (fun t => (γ t).1) (Icc 0 1) ∧
        L = ∫ t in (0 : ℝ)..1, √(metric (γ t) (deriv (fun t => (γ t).1) t)
          (deriv (fun t => (γ t).1) t))} (dist x y) :=
  isLeast_length x y

/-- The half-circles orthogonal to the boundary are geodesics: the unit half-circle through `u` and
`eₙ` has the arc length parameter `t ↦ tanh t u + (1 / cosh t) eₙ`. -/
theorem exists_isometry_halfCircle {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : ‖u‖ = 1)
    (h0 : u (Fin.last n) = 0) :
    ∃ γ : ℝ → HalfSpaceModel n, Isometry γ ∧ ∀ t, (γ t).1 =
      Real.tanh t • u + (Real.cosh t)⁻¹ • EuclideanSpace.single (Fin.last n) (1 : ℝ) := by
  have hh : ∀ t : ℝ, ∃ p : HalfSpaceModel n, p.1 = Real.tanh t • u +
      (Real.cosh t)⁻¹ • EuclideanSpace.single (Fin.last n) (1 : ℝ) := fun t =>
    ⟨⟨_, by simpa [h0] using Real.cosh_pos t⟩, rfl⟩
  choose γ hγ using hh
  have hht : ∀ t, (γ t).height = (Real.cosh t)⁻¹ := fun t => by simp [height, hγ, h0]
  refine ⟨γ, Isometry.of_dist_eq fun s t => ?_, hγ⟩
  have hs := (Real.cosh_pos s).ne'
  have ht := (Real.cosh_pos t).ne'
  have hn : ‖(γ s).1 - (γ t).1‖ ^ 2 =
      (Real.tanh s - Real.tanh t) ^ 2 + ((Real.cosh s)⁻¹ - (Real.cosh t)⁻¹) ^ 2 := by
    rw [hγ, hγ, add_sub_add_comm, ← sub_smul, ← sub_smul, norm_add_sq_real, norm_smul, norm_smul,
      hu, inner_smul_left, inner_smul_right, inner_single_last, h0]
    simp
  have hc : Real.cosh (dist (γ s) (γ t)) = Real.cosh (s - t) := by
    rw [cosh_dist, hn, hht, hht, Real.cosh_sub, Real.tanh_eq_sinh_div_cosh,
      Real.tanh_eq_sinh_div_cosh]
    field_simp
    linear_combination -Real.cosh t ^ 2 * Real.cosh_sq s - Real.cosh s ^ 2 * Real.cosh_sq t
  have h3 := le_antisymm (Real.cosh_le_cosh.1 hc.le) (Real.cosh_le_cosh.1 hc.ge)
  rwa [abs_of_nonneg dist_nonneg] at h3

/-- The horospheres at infinity are the horizontal hyperplanes: the distance from `x` to a point
that moves up a vertical line at unit speed, less the time, tends to `- log xₙ`. -/
theorem tendsto_dist_sub (x : HalfSpaceModel n) {γ : ℝ → HalfSpaceModel n}
    (hγ : ∀ t, (γ t).1 = Real.exp t • EuclideanSpace.single (Fin.last n) (1 : ℝ)) :
    Tendsto (fun t => dist x (γ t) - t) atTop (𝓝 (-Real.log x.height)) := by
  have hx : 0 < x.height := x.2
  have hh : ∀ t, (γ t).height = Real.exp t := fun t => by simp [height, hγ]
  have hcosh : ∀ t, 2 * Real.cosh (dist x (γ t)) * Real.exp (-t) =
      x.height⁻¹ + ‖x.1‖ ^ 2 / x.height * (Real.exp (-t) * Real.exp (-t)) := fun t => by
    have hn : ‖x.1 - (γ t).1‖ ^ 2 = ‖x.1‖ ^ 2 - 2 * (Real.exp t * x.height) + Real.exp t ^ 2 := by
      rw [hγ, norm_sub_sq_real, inner_smul_right, inner_single_last, norm_smul]
      simp [height]
    rw [cosh_dist, hn, hh, Real.exp_neg]
    field_simp
    ring
  have hexp : ∀ t, Real.exp (dist x (γ t) - t) =
      2 * Real.cosh (dist x (γ t)) * Real.exp (-t) - Real.exp (-dist x (γ t)) * Real.exp (-t) :=
    fun t => by
      rw [Real.cosh_eq, sub_eq_add_neg, Real.exp_add]
      ring
  have h0 : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
  have h1 : Tendsto (fun t => Real.exp (-dist x (γ t)) * Real.exp (-t)) atTop (𝓝 0) :=
    squeeze_zero (fun t => by positivity) (fun t => mul_le_of_le_one_left (Real.exp_pos _).le
      (Real.exp_le_one_iff.2 (neg_nonpos.2 dist_nonneg))) h0
  have h2 : Tendsto (fun t => Real.exp (dist x (γ t) - t)) atTop (𝓝 x.height⁻¹) := by
    have h := ((h0.mul h0).const_mul (‖x.1‖ ^ 2 / x.height)).const_add x.height⁻¹ |>.sub h1
    simp only [mul_zero, add_zero, sub_zero] at h
    exact h.congr fun t => by rw [hexp, hcosh]
  have h3 := h2.log (inv_pos.2 hx).ne'
  simpa only [Real.log_exp, Real.log_inv] using h3

/-- In dimension 2 hyperbolic space is the upper half-plane of Mathlib with its hyperbolic
distance: the map `z ↦ (re z, im z)` is an isometry onto `U²`. -/
theorem exists_isometryEquiv_upperHalfPlane :
    ∃ e : UpperHalfPlane ≃ᵢ HalfSpaceModel 1, ∀ z, (e z).1 = !₂[z.re, z.im] :=
  ⟨upperHalfPlaneIsometryEquiv, fun _ => rfl⟩

/-- In dimension 3 hyperbolic space is the hyperbolic 3-space `Hyperbolic.UpperHalfSpace`, a set
of pairs in `ℂ × ℝ`: the map `(x + i y, t) ↦ (x, y, t)` is an isometry onto `U³`. -/
theorem exists_isometryEquiv_upperHalfSpace :
    ∃ e : UpperHalfSpace ≃ᵢ HalfSpaceModel 2, ∀ p, (e p).1 = !₂[p.z.re, p.z.im, p.t] :=
  ⟨upperHalfSpaceIsometryEquiv, fun _ => rfl⟩

/-! ### Isometries -/

/-- The translation by a vector parallel to the boundary hyperplane is an isometry of
hyperbolic space. -/
theorem exists_isometryEquiv_add (a : EuclideanSpace ℝ (Fin (n + 1)))
    (ha : a (Fin.last n) = 0) :
    ∃ g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n, ∀ x, (g x).1 = x.1 + a :=
  ⟨translation a ha, fun _ => rfl⟩

/-- The dilation `x ↦ c x` by a factor `c > 0` is an isometry of hyperbolic space. -/
theorem exists_isometryEquiv_smul (c : ℝ) (hc : 0 < c) :
    ∃ g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n, ∀ x, (g x).1 = c • x.1 :=
  ⟨dilation c hc, fun _ => rfl⟩

/-- The group of isometries of hyperbolic space acts transitively: a dilation followed by a
translation moves a given point to any other. -/
theorem exists_isometryEquiv_apply_eq (x y : HalfSpaceModel n) :
    ∃ g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n, g x = y := by
  have hx : 0 < x.height := x.2
  have hy : 0 < y.height := y.2
  have hc : 0 < y.height / x.height := div_pos hy hx
  have ha : (y.1 - (y.height / x.height) • x.1) (Fin.last n) = 0 := by
    rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    change y.height - y.height / x.height * x.height = 0
    rw [div_mul_cancel₀ _ hx.ne', sub_self]
  refine ⟨(dilation (y.height / x.height) hc).trans (translation _ ha), Subtype.ext ?_⟩
  change (y.height / x.height) • x.1 + (y.1 - (y.height / x.height) • x.1) = y.1
  rw [add_sub_cancel]

/-- **Free mobility.** An isometry between two finite sets of points of hyperbolic space extends to
an isometry of the whole space. -/
theorem exists_isometryEquiv_finite {k : ℕ} (x y : Fin k → HalfSpaceModel n)
    (h : ∀ i j, dist (x i) (x j) = dist (y i) (y j)) :
    ∃ g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n, ∀ i, g (x i) = y i :=
  exists_isometryEquiv_of_dist_eq x y h

/-- The isometries of hyperbolic space are the Lorentz transformations of `ℝ × ℝⁿ⁺¹` that preserve
the future. -/
theorem exists_monoidHom_lorentz :
    ∃ ρ : (HalfSpaceModel n ≃ᵢ HalfSpaceModel n) →*
        ((ℝ × EuclideanSpace ℝ (Fin (n + 1))) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin (n + 1))),
      Function.Injective ρ ∧ ∀ T, T ∈ range ρ ↔
        (∀ z w, (T z).1 * (T w).1 - inner ℝ (T z).2 (T w).2 = z.1 * w.1 - inner ℝ z.2 w.2) ∧
          0 < (T (1, 0)).1 := by
  refine ⟨linearRep, linearRep_injective, fun T => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨g, rfl⟩
    refine ⟨LowDimensionalTopology.lorentzProd_linearRep g, ?_⟩
    rw [← hyperboloid_base, linearRep_hyperboloid]
    exact HyperboloidCoord.time_pos _
  · exact LowDimensionalTopology.exists_isometry_of_lorentz T h.1 h.2

end HalfSpaceModel

/-! ### Hyperbolic space of every dimension -/

section Space

variable {n : ℕ}

/-- Hyperbolic space of dimension 0 is a single point. -/
theorem Space.subsingleton_zero : Subsingleton (Space 0) :=
  inferInstance

/-- Hyperbolic space of dimension `n + 1` is the upper half-space `Uⁿ⁺¹`. -/
theorem Space.succ_eq (n : ℕ) : Space (n + 1) = HalfSpaceModel n :=
  rfl

/-- The distance of hyperbolic space of dimension `n + 1` is the hyperbolic distance of the
upper half-space `Uⁿ⁺¹`. -/
theorem Space.dist_succ (x y : HalfSpaceModel n) :
    dist (α := Space (n + 1)) x y =
      2 * Real.arsinh (‖x.1 - y.1‖ / (2 * √(x.height * y.height))) :=
  rfl

/-- Hyperbolic space of every dimension is simply connected. -/
theorem Space.simplyConnectedSpace (d : ℕ) : SimplyConnectedSpace (Space d) :=
  inferInstance

end Space

namespace ManifoldStructure

variable {d : ℕ} {M : Type*} [TopologicalSpace M]

/-! ### Changes of charts -/

/-- Near a point of the overlap of their domains, two charts of a hyperbolic manifold differ by
exactly one isometry of hyperbolic space. -/
theorem existsUnique_isometry (S : ManifoldStructure d M)
    {φ ψ : OpenPartialHomeomorph M (Space d)} (hφ : φ ∈ S.atlas) (hψ : ψ ∈ S.atlas)
    {x : M} (hx : x ∈ φ.source ∩ ψ.source) :
    ∃! g : Space d ≃ᵢ Space d, ∀ᶠ y in 𝓝 x, ψ y = g (φ y) := by
  obtain ⟨g, hg⟩ := S.compatible φ hφ ψ hψ x hx
  refine ⟨g, hg, fun g' hg' => ?_⟩
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 (hg.and hg')
  have hV : IsOpen (φ '' (U ∩ φ.source)) :=
    φ.isOpen_image_of_subset_source (hUo.inter φ.open_source) inter_subset_right
  refine Space.eq_of_eqOn_of_isOpen g' g hV ⟨φ x, x, ⟨hxU, hx.1⟩, rfl⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨h1, h2⟩ := hU y hy.1
  exact h2.symm.trans h1

/-- Two charts of a hyperbolic manifold define the same distances near each point of the overlap
of their domains. -/
theorem exists_dist_eq (S : ManifoldStructure d M)
    {φ ψ : OpenPartialHomeomorph M (Space d)} (hφ : φ ∈ S.atlas) (hψ : ψ ∈ S.atlas)
    {x : M} (hx : x ∈ φ.source ∩ ψ.source) :
    ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U, dist (ψ y) (ψ z) = dist (φ y) (φ z) := by
  obtain ⟨g, hg⟩ := S.compatible φ hφ ψ hψ x hx
  refine ⟨_, hg, fun y hy z hz => ?_⟩
  have hy' : ψ y = g (φ y) := hy
  have hz' : ψ z = g (φ z) := hz
  rw [hy', hz', g.dist_eq]

/-- A chart of a hyperbolic manifold followed by an isometry of hyperbolic space is a chart. -/
theorem trans_isometry_mem_atlas (S : ManifoldStructure d M)
    (g : Space d ≃ᵢ Space d)
    {φ : OpenPartialHomeomorph M (Space d)} (hφ : φ ∈ S.atlas) :
    φ.trans g.toHomeomorph.toOpenPartialHomeomorph ∈ S.atlas := by
  refine S.maximal _ fun ψ hψ x hx => ?_
  have hxφ : x ∈ φ.source := by
    have := hx.1
    rw [OpenPartialHomeomorph.trans_source] at this
    exact this.1
  obtain ⟨h, hh⟩ := S.compatible ψ hψ φ hφ x ⟨hx.2, hxφ⟩
  refine ⟨g * h, hh.mono fun y hy => ?_⟩
  change g (φ y) = g (h (ψ y))
  rw [hy]
  rfl

/-! ### The developing map -/

/-- A hyperbolic manifold has a developing map: over a simply connected, locally path connected
covering space of the manifold, such as its universal cover, there is exactly one developing map
into hyperbolic space that continues a given chart from a given base point. -/
theorem existsUnique_isDevelopingMap {E : Type*} [TopologicalSpace E] [SimplyConnectedSpace E]
    [LocallyPathConnectedSpace E] (S : ManifoldStructure d M) {p : E → M} (hp : IsCoveringMap p)
    (hp' : Function.Surjective p) {φ₁ : OpenPartialHomeomorph M (Space d)}
    (hφ₁ : φ₁ ∈ S.atlas) {e₀ : E} (he₀ : p e₀ ∈ φ₁.source) :
    ∃! D : E → Space d, S.toStructure.IsDevelopingMap p φ₁ e₀ D := by
  have hG : ∀ g h : Space d ≃ᵢ Space d, ∀ U : Set (Space d),
      IsOpen U → U.Nonempty → (∀ x ∈ U, g • x = h • x) → g = h :=
    fun g h U hU hne hgh => Space.eq_of_eqOn_of_isOpen g h hU hne hgh
  obtain ⟨D, ⟨hD1, hD2⟩, hD3⟩ :=
    GX.Structure.existsUnique_continuation S.toStructure hG hp hφ₁ he₀
  exact ⟨D, ⟨hG, hp, hp', hφ₁, he₀, hD2, hD1⟩, fun D' hD' =>
    hD3 D' ⟨hD'.exists_eventually_eq_smul, hD'.eventually_eq⟩⟩

/-! ### Hyperbolic manifolds are manifolds -/

/-- A hyperbolic manifold is locally compact. -/
theorem locallyCompactSpace (S : ManifoldStructure d M) : LocallyCompactSpace M := by
  choose φ hφ using S.exists_mem_atlas
  let _ : ChartedSpace (Space d) M :=
    { atlas := S.atlas
      chartAt := φ
      mem_chart_source := fun x => (hφ x).2
      chart_mem_atlas := fun x => (hφ x).1 }
  have : LocallyCompactSpace (Space d) := by
    cases d with
    | zero => exact inferInstanceAs (LocallyCompactSpace Unit)
    | succ n => exact inferInstanceAs (LocallyCompactSpace (HalfSpaceModel n))
  exact ChartedSpace.locallyCompactSpace (Space d) M

/-- A hyperbolic manifold is metrizable: it is a locally compact Hausdorff space with a
countable basis. -/
theorem metrizableSpace (S : ManifoldStructure d M) : TopologicalSpace.MetrizableSpace M := by
  have := S.t2Space
  have := S.secondCountableTopology
  have := S.locallyCompactSpace
  exact TopologicalSpace.metrizableSpace_of_t3_secondCountable M

/-- A hyperbolic manifold of dimension `n + 1` is a topological manifold of dimension `n + 1`:
a Hausdorff space with a countable basis which has an atlas of charts in `ℝⁿ⁺¹`, where the chart
at each point is a chart of the hyperbolic structure followed by the inclusion of the upper
half-space in `ℝⁿ⁺¹`. -/
theorem exists_chartedSpace {n : ℕ} (S : ManifoldStructure (n + 1) M) :
    T2Space M ∧ SecondCountableTopology M ∧
      ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M, ∀ x : M, ∃ φ ∈ S.atlas,
        (chartAt (EuclideanSpace ℝ (Fin (n + 1))) x).source = φ.source ∧
          ∀ y, chartAt (EuclideanSpace ℝ (Fin (n + 1))) x y = (φ y).1 := by
  refine ⟨S.t2Space, S.secondCountableTopology, ?_⟩
  have hex : ∀ x : M, ∃ φ : OpenPartialHomeomorph M (HalfSpaceModel n),
      φ ∈ S.atlas ∧ x ∈ φ.source := S.exists_mem_atlas
  choose φ hφ using hex
  let ι : HalfSpaceModel n → EuclideanSpace ℝ (Fin (n + 1)) := fun x => x.1
  have hι : IsOpenEmbedding ι := HalfSpaceModel.isOpenEmbedding_subtypeVal
  let e : OpenPartialHomeomorph (HalfSpaceModel n) (EuclideanSpace ℝ (Fin (n + 1))) :=
    hι.toOpenPartialHomeomorph ι
  have hsrc : ∀ ψ : OpenPartialHomeomorph M (HalfSpaceModel n),
      (ψ.trans e).source = ψ.source := fun ψ => by
    rw [OpenPartialHomeomorph.trans_source]
    exact inter_eq_left.2 fun _ _ => mem_univ _
  refine ⟨{ atlas := (fun ψ : OpenPartialHomeomorph M (HalfSpaceModel n) => ψ.trans e) '' S.atlas
            chartAt := fun x => (φ x).trans e
            mem_chart_source := fun x => by rw [hsrc]; exact (hφ x).2
            chart_mem_atlas := fun x => ⟨φ x, (hφ x).1, rfl⟩ }, fun x => ?_⟩
  exact ⟨φ x, (hφ x).1, hsrc (φ x), fun y => rfl⟩

/-- On a Hausdorff space with a countable basis, an atlas of charts in hyperbolic space whose
changes of charts are isometries lies in exactly one hyperbolic structure: if the domains of the
charts of `A` cover `M` and two charts of `A` differ by an isometry of hyperbolic space near each
point of the overlap of their domains, then the charts of `A` are charts of exactly one
hyperbolic structure on `M`. -/
theorem existsUnique_subset_atlas [T2Space M] [SecondCountableTopology M]
    {A : Set (OpenPartialHomeomorph M (Space d))} (hA : ∀ x : M, ∃ φ ∈ A, x ∈ φ.source)
    (hA' : ∀ φ ∈ A, ∀ ψ ∈ A, ∀ x ∈ φ.source ∩ ψ.source,
      ∃ g : Space d ≃ᵢ Space d, ∀ᶠ y in 𝓝 x, ψ y = g (φ y)) :
    ∃! S : ManifoldStructure d M, A ⊆ S.atlas :=
  existsUnique_subset_atlas_of_isAtlas ⟨hA, hA'⟩

end ManifoldStructure

/-! ### Dimension 0 -/

section DimensionZero

variable {M : Type*} [TopologicalSpace M]

/-- The hyperbolic manifolds of dimension 0 are the countable discrete spaces: a space has a
hyperbolic structure of dimension 0 exactly when each of its points is an open set and it has
countably many points. -/
theorem nonempty_manifoldStructure_zero_iff :
    Nonempty (ManifoldStructure 0 M) ↔ DiscreteTopology M ∧ Countable M := by
  constructor
  · rintro ⟨S⟩
    have hM : DiscreteTopology M := by
      refine discreteTopology_iff_isOpen_singleton.2 fun x => ?_
      obtain ⟨φ, -, hx⟩ := S.exists_mem_atlas x
      have hs : φ.source = {x} := by
        refine Subset.antisymm (fun y hy => ?_) (singleton_subset_iff.2 hx)
        exact φ.injOn hy hx (Subsingleton.elim _ _)
      rw [← hs]
      exact φ.open_source
    have := S.secondCountableTopology
    exact ⟨hM, TopologicalSpace.separableSpace_iff_countable.1 inferInstance⟩
  · rintro ⟨hM, hc⟩
    have hf : IsLocalHomeomorph (fun _ : M => (() : Space 0)) := fun x =>
      ⟨{ toFun := fun _ => (), invFun := fun _ => x, source := {x}, target := univ,
          map_source' := fun _ _ => mem_univ _, map_target' := fun _ _ => rfl,
          left_inv' := fun y hy => hy.symm, right_inv' := fun y _ => Subsingleton.elim _ _,
          open_source := isOpen_discrete _, open_target := isOpen_univ,
          continuousOn_toFun := continuousOn_const,
          continuousOn_invFun := continuousOn_const }, rfl, rfl⟩
    exact ⟨.ofStructure (GX.Structure.ofLocalHomeomorph _ hf)⟩

/-- A point is a hyperbolic manifold of dimension 0. -/
theorem nonempty_manifoldStructure_zero_unit : Nonempty (ManifoldStructure 0 Unit) :=
  nonempty_manifoldStructure_zero_iff.2 ⟨inferInstance, inferInstance⟩

/-- A discrete space with uncountably many points, which has no countable basis, is not a
hyperbolic manifold of dimension 0, although each of its points has a neighbourhood that is a
point. -/
theorem isEmpty_manifoldStructure_zero_of_uncountable [DiscreteTopology M] [Uncountable M] :
    IsEmpty (ManifoldStructure 0 M) :=
  ⟨fun S => not_countable (nonempty_manifoldStructure_zero_iff.1 ⟨S⟩).2⟩

end DimensionZero

/-! ### Examples -/

section Examples

variable {n : ℕ}

/-- Hyperbolic space of every dimension is a hyperbolic manifold, with a structure for which
every isometry is a chart. -/
theorem exists_manifoldStructure_self (d : ℕ) :
    ∃ S : ManifoldStructure d (Space d),
      ∀ g : Space d ≃ᵢ Space d, g.toHomeomorph.toOpenPartialHomeomorph ∈ S.atlas := by
  refine ⟨.ofStructure
    (GX.Structure.ofLocalHomeomorph _ (Homeomorph.refl (Space d)).isLocalHomeomorph),
    fun g => ?_⟩
  refine (GX.Structure.mem_atlas_ofLocalHomeomorph_iff
    (Homeomorph.refl (Space d)).isLocalHomeomorph).2 ?_
  exact fun y _ => ⟨g, Eventually.of_forall fun _ => rfl⟩

/-- Hyperbolic space, which is simply connected, is its own universal cover, and the identity is
a developing map of its hyperbolic structure, from any base point. -/
theorem exists_isDevelopingMap_id (d : ℕ) :
    ∃ S : ManifoldStructure d (Space d), ∀ x₀ : Space d,
      S.toStructure.IsDevelopingMap id (OpenPartialHomeomorph.refl (Space d)) x₀ id := by
  have hf := (Homeomorph.refl (Space d)).isLocalHomeomorph
  refine ⟨.ofStructure (GX.Structure.ofLocalHomeomorph _ hf), fun x₀ => ?_⟩
  exact ⟨fun g h U hU hne hgh => Space.eq_of_eqOn_of_isOpen g h hU hne hgh,
    GX.isQuotientCoveringMap_id_bot.isCoveringMap, Function.surjective_id,
    GX.Structure.mem_atlas_ofLocalHomeomorph hf fun _ _ => rfl, mem_univ _,
    Eventually.of_forall fun _ => rfl,
    fun e φ hφ he => GX.Structure.eventually_eq_smul_of_mem_atlas_ofLocalHomeomorph hf hφ he⟩

/-- For every `c > 0` the identity and the dilation `x ↦ c x` are charts of one hyperbolic
structure on hyperbolic space: there are charts `φ` and `ψ` of one structure, both defined on
the whole space, with `ψ = c φ`. -/
theorem exists_charts_smul (c : ℝ) (hc : 0 < c) :
    ∃ (S : ManifoldStructure (n + 1) (HalfSpaceModel n))
      (φ ψ : OpenPartialHomeomorph (HalfSpaceModel n) (HalfSpaceModel n)),
      φ ∈ S.atlas ∧ ψ ∈ S.atlas ∧ φ.source = univ ∧ ψ.source = univ ∧
        ∀ x, (ψ x).1 = c • (φ x).1 := by
  obtain ⟨S, hS⟩ := exists_manifoldStructure_self (n + 1)
  exact ⟨S, (IsometryEquiv.refl (HalfSpaceModel n)).toHomeomorph.toOpenPartialHomeomorph,
    (HalfSpaceModel.dilation c hc).toHomeomorph.toOpenPartialHomeomorph, hS _, hS _, rfl, rfl,
    fun _ => rfl⟩

/-- The upper half-plane is a hyperbolic manifold of dimension 2, with a structure for which the
Möbius transformations of `SL(2, ℝ)`, followed by the map `z ↦ (re z, im z)`, are charts. -/
theorem exists_manifoldStructure_upperHalfPlane :
    ∃ S : ManifoldStructure 2 UpperHalfPlane, ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      ((IsometryEquiv.constSMul g).trans
        upperHalfPlaneIsometryEquiv).toHomeomorph.toOpenPartialHomeomorph ∈ S.atlas := by
  have hf : @IsLocalHomeomorph UpperHalfPlane (Space 2) _ _ upperHalfPlaneIsometryEquiv :=
    upperHalfPlaneIsometryEquiv.toHomeomorph.isLocalHomeomorph
  refine ⟨.ofStructure (GX.Structure.ofLocalHomeomorph _ hf), fun g => ?_⟩
  refine (GX.Structure.mem_atlas_ofLocalHomeomorph_iff hf).2 ?_
  refine fun y _ => ⟨upperHalfPlaneIsometryEquiv.symm.trans
    ((IsometryEquiv.constSMul g).trans upperHalfPlaneIsometryEquiv),
    Eventually.of_forall fun z => ?_⟩
  change upperHalfPlaneIsometryEquiv (g • z) = upperHalfPlaneIsometryEquiv
    (g • upperHalfPlaneIsometryEquiv.symm (upperHalfPlaneIsometryEquiv z))
  rw [IsometryEquiv.symm_apply_apply]

/-- A closed hyperbolic surface: some compact connected space is a hyperbolic manifold of
dimension 2. The space is the quotient of the hyperbolic plane by a group of Möbius
transformations that acts freely and with a compact quotient, the group of the units of norm 1
congruent to 1 modulo 3 of an order of a quaternion division algebra over `ℚ`, and the charts
are the local inverses of the projection. -/
theorem exists_compactSpace_connectedSpace_manifoldStructure_two :
    ∃ (M : Type) (_ : TopologicalSpace M), CompactSpace M ∧ ConnectedSpace M ∧
      Nonempty (ManifoldStructure 2 M) :=
  ⟨QuotientManifold ClosedSurface.group, inferInstance, inferInstance, inferInstance,
    ⟨ClosedSurface.manifoldStructure⟩⟩

/-- A space `X` with a complete hyperbolic structure, an orbit space of hyperbolic 3-space, is a
hyperbolic manifold of dimension 3: near each point `p` of hyperbolic 3-space some chart, after
the projection to `X`, is the map `(x + i y, t) ↦ (x, y, t)`. -/
theorem CompleteStructure.exists_manifoldStructure {X : Type*} [TopologicalSpace X]
    (S : CompleteStructure X) :
    ∃ T : ManifoldStructure 3 X, ∀ p : UpperHalfSpace, ∃ φ ∈ T.atlas, S.proj p ∈ φ.source ∧
      ∀ᶠ q in 𝓝 p, (φ (S.proj q)).1 = !₂[q.z.re, q.z.im, q.t] := by
  refine ⟨S.manifoldStructure, fun p => ?_⟩
  obtain ⟨φ, hφ, hp, h⟩ := S.exists_mem_atlas_manifoldStructure p
  exact ⟨φ, hφ, hp, h.mono fun q hq => by rw [← hq]; rfl⟩

/-- The orbit space of hyperbolic 3-space by the group of the Whitehead link is a hyperbolic
manifold of dimension 3. -/
theorem nonempty_manifoldStructure_whitehead :
    Nonempty (ManifoldStructure 3 (MulAction.orbitRel.Quotient Whitehead.group UpperHalfSpace)) :=
  ⟨Whitehead.model.manifoldStructure⟩

end Examples

/-! ### Hyperbolic structures with charts in `ℂ × ℝ` -/

section Dimension3

variable {X : Type*} [TopologicalSpace X]

/-- A hyperbolic structure with charts in hyperbolic 3-space `ℂ × ℝ`, in the sense of
`Hyperbolic.HyperbolicStructure`, lies in exactly one hyperbolic structure of dimension 3: its
charts, followed by the map `(x + i y, t) ↦ (x, y, t)`, are charts of exactly one structure. -/
theorem HyperbolicStructure.existsUnique_manifoldStructure (P : HyperbolicStructure X) :
    ∃! S : ManifoldStructure 3 X, ∀ φ ∈ P.atlas,
      φ.trans upperHalfSpaceIsometryEquiv.toHomeomorph.toOpenPartialHomeomorph ∈ S.atlas := by
  have := P.t2Space
  have := P.secondCountableTopology
  set A : Set (OpenPartialHomeomorph X (HalfSpaceModel 2)) :=
    (fun φ => φ.trans upperHalfSpaceIsometryEquiv.toHomeomorph.toOpenPartialHomeomorph) ''
      P.atlas with hA
  have hsrc : ∀ φ : OpenPartialHomeomorph X UpperHalfSpace,
      (φ.trans upperHalfSpaceIsometryEquiv.toHomeomorph.toOpenPartialHomeomorph).source =
        φ.source := fun φ => by
    rw [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
      preimage_univ, inter_univ]
  have hAt : GX.IsAtlas (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2) A := by
    refine ⟨fun x => ?_, ?_⟩
    · obtain ⟨φ, hφ, hx⟩ := P.exists_mem_atlas x
      exact ⟨_, ⟨φ, hφ, rfl⟩, by rw [hsrc]; exact hx⟩
    · rintro _ ⟨φ, hφ, rfl⟩ _ ⟨ψ, hψ, rfl⟩ x hx
      rw [hsrc, hsrc] at hx
      obtain ⟨g, hg⟩ := P.compatible φ hφ ψ hψ x hx
      refine ⟨conjUpperHalfSpace g, hg.mono fun y hy => ?_⟩
      change upperHalfSpaceIsometryEquiv (ψ y) =
        conjUpperHalfSpace g (upperHalfSpaceIsometryEquiv (φ y))
      rw [conjUpperHalfSpace_apply, hy]
  have h := ManifoldStructure.existsUnique_subset_atlas_of_isAtlas (d := 3) hAt
  have hiff : ∀ S : ManifoldStructure 3 X, A ⊆ S.atlas ↔ ∀ φ ∈ P.atlas,
      φ.trans upperHalfSpaceIsometryEquiv.toHomeomorph.toOpenPartialHomeomorph ∈ S.atlas :=
    fun S => ⟨fun hS φ hφ => hS ⟨φ, hφ, rfl⟩, fun hS => by rintro _ ⟨φ, hφ, rfl⟩; exact hS φ hφ⟩
  obtain ⟨S, hS, hSu⟩ := h
  exact ⟨S, (hiff S).1 hS, fun T hT => hSu T ((hiff T).2 hT)⟩

/-- A hyperbolic structure of dimension 3 on `X` is a hyperbolic structure with charts in
hyperbolic 3-space `ℂ × ℝ`, in the sense of `Hyperbolic.HyperbolicStructure`: the charts `φ`
into `ℂ × ℝ` for which `φ` followed by the map `(x + i y, t) ↦ (x, y, t)` is a chart of the
given structure form such a structure. -/
theorem ManifoldStructure.exists_hyperbolicStructure (S : ManifoldStructure 3 X) :
    ∃ P : HyperbolicStructure X, ∀ φ : OpenPartialHomeomorph X UpperHalfSpace, φ ∈ P.atlas ↔
      φ.trans upperHalfSpaceIsometryEquiv.toHomeomorph.toOpenPartialHomeomorph ∈ S.atlas := by
  have hsrc : ∀ φ : OpenPartialHomeomorph X UpperHalfSpace,
      (φ.trans upperHalfSpaceIsometryEquiv.toHomeomorph.toOpenPartialHomeomorph).source =
        φ.source := fun φ => by
    rw [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
      preimage_univ, inter_univ]
  refine ⟨⟨S.t2Space, S.secondCountableTopology, {φ | φ.trans
    upperHalfSpaceIsometryEquiv.toHomeomorph.toOpenPartialHomeomorph ∈ S.atlas}, fun x => ?_, ?_⟩,
    fun φ => Iff.rfl⟩
  · obtain ⟨ψ, hψ, hx⟩ : ∃ ψ : OpenPartialHomeomorph X (HalfSpaceModel 2),
        ψ ∈ S.atlas ∧ x ∈ ψ.source := by
      obtain ⟨ψ, hψ, hx⟩ := S.exists_mem_atlas x
      exact ⟨ψ, hψ, hx⟩
    refine ⟨ψ.trans upperHalfSpaceIsometryEquiv.symm.toHomeomorph.toOpenPartialHomeomorph, ?_, ?_⟩
    · change (ψ.trans upperHalfSpaceIsometryEquiv.symm.toHomeomorph.toOpenPartialHomeomorph).trans
        upperHalfSpaceIsometryEquiv.toHomeomorph.toOpenPartialHomeomorph ∈ S.atlas
      have he :
          (ψ.trans upperHalfSpaceIsometryEquiv.symm.toHomeomorph.toOpenPartialHomeomorph).trans
            upperHalfSpaceIsometryEquiv.toHomeomorph.toOpenPartialHomeomorph = ψ := by
        refine OpenPartialHomeomorph.ext _ _ (fun y => ?_) (fun y => ?_) ?_
        · exact upperHalfSpaceIsometryEquiv.apply_symm_apply (ψ y)
        · change ψ.symm (upperHalfSpaceIsometryEquiv
            (upperHalfSpaceIsometryEquiv.symm y)) = ψ.symm y
          rw [IsometryEquiv.apply_symm_apply]
        · rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source,
            Homeomorph.toOpenPartialHomeomorph_source, Homeomorph.toOpenPartialHomeomorph_source,
            preimage_univ, preimage_univ, inter_univ, inter_univ]
      rw [he]
      exact hψ
    · rw [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
        preimage_univ, inter_univ]
      exact hx
  · intro φ hφ ψ hψ x hx
    obtain ⟨g, hg⟩ := S.compatible _ hφ _ hψ x (by rw [hsrc, hsrc]; exact hx)
    refine ⟨upperHalfSpaceIsometryEquiv.trans (g.trans upperHalfSpaceIsometryEquiv.symm),
      hg.mono fun y hy => ?_⟩
    have hy' : upperHalfSpaceIsometryEquiv (ψ y) = g (upperHalfSpaceIsometryEquiv (φ y)) := hy
    change ψ y = upperHalfSpaceIsometryEquiv.symm (g (upperHalfSpaceIsometryEquiv (φ y)))
    rw [← hy', IsometryEquiv.symm_apply_apply]

end Dimension3

/-! ### Not hyperbolic -/

section NotHyperbolic

variable {n : ℕ}

/-- No hyperbolic structure on hyperbolic space has both the identity and the homeomorphism
`x ↦ xₙ x`, which multiplies each point by its height, as charts: this homeomorphism changes
distances near every point, so the two charts form an atlas of a manifold that is not a
hyperbolic atlas. -/
theorem not_mem_atlas_heightScale (S : ManifoldStructure (n + 1) (HalfSpaceModel n))
    (h : OpenPartialHomeomorph.refl (HalfSpaceModel n) ∈ S.atlas) :
    HalfSpaceModel.heightScale.toOpenPartialHomeomorph ∉ S.atlas := by
  intro h'
  have x : HalfSpaceModel n := ⟨EuclideanSpace.single (Fin.last n) (1 : ℝ), by simp⟩
  obtain ⟨g, hg⟩ := S.compatible _ h _ h' x ⟨mem_univ _, mem_univ _⟩
  exact HalfSpaceModel.not_eventually_heightScale_eq g x hg

/-- A compact simply connected space is not a hyperbolic manifold of positive dimension: a
developing map would be a local homeomorphism from the space onto a compact open subset of
hyperbolic space. -/
theorem isEmpty_manifoldStructure_of_compactSpace_of_simplyConnectedSpace {M : Type*}
    [TopologicalSpace M] [CompactSpace M] [SimplyConnectedSpace M] :
    IsEmpty (ManifoldStructure (n + 1) M) :=
  ⟨fun S => S.not_compactSpace_of_simplyConnectedSpace inferInstance⟩

end NotHyperbolic

end Hyperbolic

end
