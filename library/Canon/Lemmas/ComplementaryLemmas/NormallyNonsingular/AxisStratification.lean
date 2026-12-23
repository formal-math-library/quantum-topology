import Canon.Lemmas.ComplementaryLemmas.NormallyNonsingular.ShrinkingCircles
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The axis as a stratum of the surface of circles

The surface of circles `x² + y² = t² x` has a stratification with two smooth strata, the axis
`x = y = 0` and the rest. The plane `t = 0` is transverse to both and meets the surface in the
origin alone. So the smoothness of the strata and the transversality of the slice do not suffice for
a normally nonsingular inclusion: this stratification violates Whitney's condition, by
`ComplementaryLemmas.NormallyNonsingular.not_slice_circles`.

## Main results

* `ComplementaryLemmas.NormallyNonsingular.axisStratification`: the stratification.
* `ComplementaryLemmas.NormallyNonsingular.isSubmanifold_axisStratification`: its strata are smooth.
* `ComplementaryLemmas.NormallyNonsingular.isTransverseTo_axisStratification`: the slice is transverse.
-/

open Set Filter Topology
open scoped Manifold ContDiff

universe u

namespace ComplementaryLemmas.NormallyNonsingular

/-- A local homeomorphism of a vector space that is smooth in both directions is a chart of the
maximal atlas. -/
theorem mem_maximalAtlas_of_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {e : OpenPartialHomeomorph E E} (h : ContDiffOn ℝ ∞ e e.source)
    (h' : ContDiffOn ℝ ∞ e.symm e.target) : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ E := by
  refine StructureGroupoid.mem_maximalAtlas_of_mem_groupoid _ ?_
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  simpa [contDiffPregroupoid] using ⟨h, h'⟩

section General

variable {E V : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup V] [Module ℝ V]

/-- Being a submanifold near a point is a local property. -/
theorem isSubmanifoldAt_congr {S T U : Set E} {y : E} {d : ℕ}
    (h : IsSubmanifoldAt ℝ E ∞ d S y) (hU : IsOpen U) (hy : y ∈ U) (hST : U ∩ S = U ∩ T) :
    IsSubmanifoldAt ℝ E ∞ d T y := by
  obtain ⟨e, he, hye, F, hd, hF⟩ := h
  refine ⟨e.restr U, restr_mem_maximalAtlas _ he hU, ?_, F, hd, ?_⟩
  · simp [hU.interior_eq, hye, hy]
  · have h1 : (e.restr U).source ∩ T = (e.restr U).source ∩ (e.source ∩ S) := by
      rw [e.restr_source' U hU]
      ext z
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨h1, h2⟩, h1, (hST ▸ (show z ∈ U ∩ T from ⟨h2, h3⟩) : z ∈ U ∩ S).2⟩
      · rintro ⟨⟨h1, h2⟩, -, h3⟩
        exact ⟨⟨h1, h2⟩, (hST ▸ (show z ∈ U ∩ S from ⟨h2, h3⟩) : z ∈ U ∩ T).2⟩
    rw [h1]
    ext z
    constructor
    · rintro ⟨x, ⟨hx, hxS⟩, rfl⟩
      exact ⟨(e.restr U).map_source hx, (hF ▸ mem_image_of_mem e hxS : e x ∈ e.target ∩ F).2⟩
    · rintro ⟨hz, hzF⟩
      have hz' : z ∈ e.target := by
        rw [OpenPartialHomeomorph.restr_target] at hz
        exact hz.1
      obtain ⟨x, hx, rfl⟩ : z ∈ e '' (e.source ∩ S) := hF ▸ ⟨hz', hzF⟩
      refine ⟨x, ⟨?_, hx⟩, rfl⟩
      have h2 := (e.restr U).map_target hz
      rwa [OpenPartialHomeomorph.restr_symm_apply, e.left_inv hx.1] at h2

/-- The kernel of a linear map onto a space of dimension `d` is a submanifold of codimension `d`. -/
theorem isSubmanifoldAt_ker {φ : E →ₗ[ℝ] V} (hφ : Function.Surjective φ) {d : ℕ}
    (hd : Module.rank ℝ V = d) (y : E) : IsSubmanifoldAt ℝ E ∞ d {x | φ x = 0} y := by
  refine ⟨chartAt E y, IsManifold.chart_mem_maximalAtlas y, mem_chart_source E y,
    LinearMap.ker φ, ?_, ?_⟩
  · rw [(φ.quotKerEquivOfSurjective hφ).rank_eq, hd]
  · ext z
    simp [chartAt_self_eq]

end General

/-- The two coordinates of `ℝ³` that vanish on the axis. -/
def horizontal : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ :=
  (LinearMap.fst ℝ ℝ (ℝ × ℝ)).prod ((LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ)))

/-- The height in `ℝ³`. -/
def height : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ := (LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))

/-- The axis is a submanifold of codimension `2`. -/
theorem isSubmanifoldAt_axis (y : ℝ × ℝ × ℝ) :
    IsSubmanifoldAt ℝ (ℝ × ℝ × ℝ) ∞ 2 {p | p.1 = 0 ∧ p.2.1 = 0} y := by
  have h := isSubmanifoldAt_ker (φ := horizontal) (fun q => ⟨(q.1, q.2, 0), rfl⟩) (d := 2)
    (by simp [one_add_one_eq_two]) y
  have h1 : {p : ℝ × ℝ × ℝ | p.1 = 0 ∧ p.2.1 = 0} = {p | horizontal p = 0} := by
    ext p
    simp [horizontal]
  rwa [h1]

/-- The plane of height `0` is a submanifold of codimension `1`. -/
theorem isSubmanifoldAt_plane (y : ℝ × ℝ × ℝ) :
    IsSubmanifoldAt ℝ (ℝ × ℝ × ℝ) ∞ 1 {p | p.2.2 = 0} y :=
  isSubmanifoldAt_ker (φ := height) (fun q => ⟨(0, 0, q), rfl⟩) (d := 1) (by simp) y

/-- Coordinates of `ℝ³` on the half space `x > 0`, above or below height `0`, in which the surface
of circles is a plane. -/
noncomputable def circleChart (σ : ℝ) (hσ : σ * σ = 1) :
    OpenPartialHomeomorph (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) where
  toFun p := (p.1, p.2.1, p.2.2 ^ 2 * p.1 - p.1 ^ 2 - p.2.1 ^ 2)
  invFun q := (q.1, q.2.1, σ * √((q.2.2 + q.1 ^ 2 + q.2.1 ^ 2) / q.1))
  source := {p | 0 < p.1 ∧ 0 < σ * p.2.2}
  target := {q | 0 < q.1 ∧ 0 < q.2.2 + q.1 ^ 2 + q.2.1 ^ 2}
  map_source' := by
    rintro p ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have h3 : p.2.2 ≠ 0 := fun h => by simp [h] at h2
    have h4 : 0 < p.2.2 ^ 2 * p.1 := by positivity
    show 0 < p.2.2 ^ 2 * p.1 - p.1 ^ 2 - p.2.1 ^ 2 + p.1 ^ 2 + p.2.1 ^ 2
    linarith
  map_target' := by
    rintro q ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have h3 : 0 < √((q.2.2 + q.1 ^ 2 + q.2.1 ^ 2) / q.1) := Real.sqrt_pos.2 (div_pos h2 h1)
    rwa [← mul_assoc, hσ, one_mul]
  left_inv' := by
    rintro p ⟨h1, h2⟩
    have h3 : (p.2.2 ^ 2 * p.1 - p.1 ^ 2 - p.2.1 ^ 2 + p.1 ^ 2 + p.2.1 ^ 2) / p.1 =
        (σ * p.2.2) ^ 2 := by
      rw [mul_pow, sq σ, hσ]
      field_simp
      ring
    show (p.1, p.2.1,
      σ * √((p.2.2 ^ 2 * p.1 - p.1 ^ 2 - p.2.1 ^ 2 + p.1 ^ 2 + p.2.1 ^ 2) / p.1)) = p
    rw [h3, Real.sqrt_sq h2.le, ← mul_assoc, hσ, one_mul]
  right_inv' := by
    rintro q ⟨h1, h2⟩
    refine Prod.ext rfl (Prod.ext rfl ?_)
    show (σ * √((q.2.2 + q.1 ^ 2 + q.2.1 ^ 2) / q.1)) ^ 2 * q.1 - q.1 ^ 2 - q.2.1 ^ 2 = q.2.2
    rw [mul_pow, sq σ, hσ, one_mul, Real.sq_sqrt (div_pos h2 h1).le, div_mul_cancel₀ _ h1.ne']
    ring
  open_source := (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_const
      (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => σ * p.2.2))
  open_target := (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_const
      (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ => q.2.2 + q.1 ^ 2 + q.2.1 ^ 2))
  continuousOn_toFun := by fun_prop
  continuousOn_invFun := by
    refine continuousOn_fst.prodMk ((by fun_prop : ContinuousOn _ _).prodMk ?_)
    refine continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn ?_)
    exact ContinuousOn.div (by fun_prop) continuousOn_fst fun q hq => hq.1.ne'

/-- The coordinates that flatten the surface of circles belong to the maximal atlas. -/
theorem circleChart_mem_maximalAtlas (σ : ℝ) (hσ : σ * σ = 1) :
    circleChart σ hσ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (ℝ × ℝ × ℝ) := by
  refine mem_maximalAtlas_of_contDiffOn ?_ ?_
  · show ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ =>
      (p.1, p.2.1, p.2.2 ^ 2 * p.1 - p.1 ^ 2 - p.2.1 ^ 2)) _
    fun_prop
  · show ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ =>
      (q.1, q.2.1, σ * √((q.2.2 + q.1 ^ 2 + q.2.1 ^ 2) / q.1)))
        {q | 0 < q.1 ∧ 0 < q.2.2 + q.1 ^ 2 + q.2.1 ^ 2}
    have h1 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => (q.2.2 + q.1 ^ 2 + q.2.1 ^ 2) / q.1)
        {q | 0 < q.1 ∧ 0 < q.2.2 + q.1 ^ 2 + q.2.1 ^ 2} :=
      ContDiffOn.div (by fun_prop) contDiff_fst.contDiffOn fun q hq => hq.1.ne'
    exact contDiff_fst.contDiffOn.prodMk ((by fun_prop : ContDiffOn ℝ ∞
      (fun q : ℝ × ℝ × ℝ => q.2.1) _).prodMk (contDiffOn_const.mul
        (ContDiffOn.sqrt h1 fun q hq => (div_pos hq.2 hq.1).ne')))

/-- Off the axis the surface of circles is a smooth surface. -/
theorem isSubmanifoldAt_circles {y : ℝ × ℝ × ℝ} (hy : y ∈ circles) (hy1 : y.1 ≠ 0) :
    IsSubmanifoldAt ℝ (ℝ × ℝ × ℝ) ∞ 1 (circles ∩ {p | p.1 ≠ 0}) y := by
  have h : y.1 ^ 2 + y.2.1 ^ 2 = y.2.2 ^ 2 * y.1 := hy
  have ht : y.2.2 ≠ 0 := fun h0 => hy1 (by rw [h0] at h; nlinarith [sq_nonneg y.1, sq_nonneg y.2.1])
  have hx : 0 < y.1 := by
    have h1 : 0 < y.2.2 ^ 2 * y.1 := h ▸ by positivity
    exact pos_of_mul_pos_right h1 (sq_nonneg _)
  obtain ⟨σ, hσ, hσt⟩ : ∃ σ : ℝ, σ * σ = 1 ∧ 0 < σ * y.2.2 := by
    rcases ht.lt_or_gt with h1 | h1
    · exact ⟨-1, by norm_num, by linarith⟩
    · exact ⟨1, by norm_num, by linarith⟩
  refine ⟨circleChart σ hσ, circleChart_mem_maximalAtlas σ hσ, ⟨hx, hσt⟩, LinearMap.ker height, ?_,
    ?_⟩
  · rw [(height.quotKerEquivOfSurjective fun q => ⟨(0, 0, q), rfl⟩).rank_eq]
    simp
  · ext z
    constructor
    · rintro ⟨p, ⟨hp, hpc, -⟩, rfl⟩
      refine ⟨(circleChart σ hσ).map_source hp, ?_⟩
      have h2 : p.1 ^ 2 + p.2.1 ^ 2 = p.2.2 ^ 2 * p.1 := hpc
      show p.2.2 ^ 2 * p.1 - p.1 ^ 2 - p.2.1 ^ 2 = 0
      linarith
    · rintro ⟨hz, hz0⟩
      refine ⟨(circleChart σ hσ).symm z, ⟨(circleChart σ hσ).map_target hz, ?_, ?_⟩,
        (circleChart σ hσ).right_inv hz⟩
      · have h3 := (circleChart σ hσ).right_inv hz
        set p := (circleChart σ hσ).symm z
        have h4 : p.2.2 ^ 2 * p.1 - p.1 ^ 2 - p.2.1 ^ 2 = z.2.2 :=
          congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) h3
        have h5 : z.2.2 = 0 := hz0
        show p.1 ^ 2 + p.2.1 ^ 2 = p.2.2 ^ 2 * p.1
        linarith
      · exact ((circleChart σ hσ).map_target hz).1.ne'

/-- The points of the surface of circles off the axis are dense in it. -/
theorem dense_off_axis : Dense {p : circles | p.1.1 ≠ 0} := by
  intro p
  by_cases hp : p.1.1 = 0
  swap
  · exact subset_closure hp
  have hp2 : p.1.2.1 = 0 := by
    have h : p.1.1 ^ 2 + p.1.2.1 ^ 2 = p.1.2.2 ^ 2 * p.1.1 := p.2
    rw [hp] at h
    simpa using h
  set t := p.1.2.2
  -- the points of slope `1 / m` at height `t + m`
  let f (m : ℝ) : circles := ⟨((t + m) ^ 2 * m ^ 2 / (1 + m ^ 2), (t + m) ^ 2 * m / (1 + m ^ 2),
    t + m), by
      have : (1 + m ^ 2 : ℝ) ≠ 0 := by positivity
      show ((t + m) ^ 2 * m ^ 2 / (1 + m ^ 2)) ^ 2 + ((t + m) ^ 2 * m / (1 + m ^ 2)) ^ 2 =
        (t + m) ^ 2 * ((t + m) ^ 2 * m ^ 2 / (1 + m ^ 2))
      field_simp
      ring⟩
  have hf : Tendsto f (𝓝[≠] 0) (𝓝 p) := by
    have h0 : f 0 = p := Subtype.ext (Prod.ext (by simp [f, hp]) (Prod.ext (by simp [f, hp2])
      (by simp [f, t])))
    have hc : Continuous f := by
      refine Continuous.subtype_mk ?_ _
      have h1 : ∀ m : ℝ, (1 + m ^ 2 : ℝ) ≠ 0 := fun m => by positivity
      exact (Continuous.div (by fun_prop) (by fun_prop) h1).prodMk
        ((Continuous.div (by fun_prop) (by fun_prop) h1).prodMk (by fun_prop))
    exact h0 ▸ (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_frequently_of_tendsto (Eventually.frequently ?_) hf
  have h1 : ∀ᶠ m in 𝓝[≠] (0 : ℝ), t + m ≠ 0 := by
    by_cases ht : t = 0
    · filter_upwards [self_mem_nhdsWithin] with m hm
      rwa [ht, zero_add]
    · have : Tendsto (fun m : ℝ => t + m) (𝓝[≠] 0) (𝓝 t) := by
        have h2 : Tendsto (fun m : ℝ => t + m) (𝓝 0) (𝓝 (t + 0)) :=
          (continuous_const.add continuous_id).tendsto 0
        rw [add_zero] at h2
        exact h2.mono_left nhdsWithin_le_nhds
      exact this.eventually_ne ht
  filter_upwards [h1, self_mem_nhdsWithin] with m hm hm0
  have : (1 + m ^ 2 : ℝ) ≠ 0 := by positivity
  exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 hm) (pow_ne_zero 2 hm0)) this

/-- The points of the axis form a closed subset of the surface of circles. -/
theorem isClosed_axis : IsClosed {p : circles | p.1.1 = 0} :=
  isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const

/-- The surface of circles with the axis and the rest as strata. -/
noncomputable def axisStratification : Stratification circles Bool where
  strat p := decide (p.1.1 = 0)
  surjective_strat := by
    rintro (_ | _)
    · exact ⟨⟨(1, 0, 1), by simp [circles]⟩, by simp⟩
    · exact ⟨⟨0, zero_mem_circles⟩, by simp⟩
  locallyFinite := locallyFinite_of_finite _
  isLocallyClosed := by
    rintro (_ | _)
    · have h : (fun p : circles => decide (p.1.1 = 0)) ⁻¹' {false} = {p | p.1.1 = 0}ᶜ := by
        ext p; simp
      exact h ▸ isClosed_axis.isOpen_compl.isLocallyClosed
    · have h : (fun p : circles => decide (p.1.1 = 0)) ⁻¹' {true} = {p | p.1.1 = 0} := by
        ext p; simp
      exact h ▸ isClosed_axis.isLocallyClosed
  frontier_axiom := by
    rintro (_ | _)
    · have h : (fun p : circles => decide (p.1.1 = 0)) ⁻¹' {false} = {p | p.1.1 ≠ 0} := by
        ext p; simp
      exact ⟨univ, by rw [h, dense_off_axis.closure_eq, preimage_univ]⟩
    · have h : (fun p : circles => decide (p.1.1 = 0)) ⁻¹' {true} = {p | p.1.1 = 0} := by
        ext p; simp
      exact ⟨{true}, by rw [h, isClosed_axis.closure_eq]⟩

/-- The first stratum of the surface of circles is the axis. -/
theorem image_axisStratification_true :
    (Subtype.val '' (axisStratification.strat ⁻¹' {true}) : Set (ℝ × ℝ × ℝ)) =
      {p | p.1 = 0 ∧ p.2.1 = 0} := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    have h1 : q.1.1 = 0 := by simpa [axisStratification] using hq
    have h : q.1.1 ^ 2 + q.1.2.1 ^ 2 = q.1.2.2 ^ 2 * q.1.1 := q.2
    rw [h1] at h
    exact ⟨h1, by simpa using h⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨p, by simp [circles, h1, h2]⟩, by simp [axisStratification, h1], rfl⟩

/-- The second stratum of the surface of circles is the part off the axis. -/
theorem image_axisStratification_false :
    (Subtype.val '' (axisStratification.strat ⁻¹' {false}) : Set (ℝ × ℝ × ℝ)) =
      circles ∩ {p | p.1 ≠ 0} := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q.2, by simpa [axisStratification] using hq⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨p, h1⟩, by simpa [axisStratification] using h2, rfl⟩

/-- Both strata of the surface of circles are smooth submanifolds. -/
theorem isSubmanifold_axisStratification (α : Bool) : IsSubmanifold ℝ (ℝ × ℝ × ℝ) ∞
    (Subtype.val '' (axisStratification.strat ⁻¹' {α}) : Set (ℝ × ℝ × ℝ)) := by
  rcases α with _ | _
  · rw [image_axisStratification_false]
    exact fun y hy => ⟨1, isSubmanifoldAt_circles hy.1 hy.2⟩
  · rw [image_axisStratification_true]
    exact fun y _ => ⟨2, isSubmanifoldAt_axis y⟩

/-- The plane of height `0` meets the surface of circles in the origin alone. -/
theorem circles_inter_plane : circles ∩ {p | p.2.2 = 0} = {0} := by
  ext p
  constructor
  · rintro ⟨hp, h0⟩
    by_contra hne
    exact height_ne_zero hp hne h0
  · rintro rfl
    exact ⟨zero_mem_circles, rfl⟩

/-- The plane of height `0` is transverse to both strata of the surface of circles. -/
theorem isTransverseTo_axisStratification (α : Bool) : IsTransverseTo ℝ (ℝ × ℝ × ℝ)
    {p | p.2.2 = 0} (Subtype.val '' (axisStratification.strat ⁻¹' {α}) : Set (ℝ × ℝ × ℝ)) := by
  rcases α with _ | _
  · rw [image_axisStratification_false]
    rintro y ⟨hy, hyc, hy1⟩
    have h : y ∈ ({0} : Set (ℝ × ℝ × ℝ)) := circles_inter_plane ▸ ⟨hyc, hy⟩
    exact absurd (by rw [mem_singleton_iff.1 h]; rfl) hy1
  · rw [image_axisStratification_true]
    rintro y ⟨hy, hy1⟩
    rw [tangentPlaneIn_eq_span, tangentPlaneIn_eq_span, eq_top_iff]
    intro v _
    have h1 : (v.1, v.2.1, (0 : ℝ)) ∈ tangentConeAt ℝ {p : ℝ × ℝ × ℝ | p.2.2 = 0} y :=
      subset_tangentConeAt_submodule (F := LinearMap.ker height) hy rfl
    have h2 : ((0 : ℝ), (0 : ℝ), v.2.2) ∈
        tangentConeAt ℝ {p : ℝ × ℝ × ℝ | p.1 = 0 ∧ p.2.1 = 0} y := by
      have h3 : {p : ℝ × ℝ × ℝ | p.1 = 0 ∧ p.2.1 = 0} = LinearMap.ker horizontal := by
        ext p
        simp [horizontal]
      rw [h3] at hy1 ⊢
      exact subset_tangentConeAt_submodule hy1 rfl
    have h4 : v = (v.1, v.2.1, (0 : ℝ)) + ((0 : ℝ), (0 : ℝ), v.2.2) := by simp
    rw [h4]
    exact Submodule.add_mem_sup (Submodule.subset_span h1) (Submodule.subset_span h2)

end ComplementaryLemmas.NormallyNonsingular
