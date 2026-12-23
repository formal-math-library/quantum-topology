/-
The tripod drawn in the disc, with connected neighbourhoods of its three ends.
-/
import Canon.Lemmas.FareySet.AngleOrder
import Canon.Lemmas.FareySet.Tripod
import Mathlib.Order.Circular.ZMod

/-!
# The tripod in the disc

The tripod, three rays from a point of the plane, is not a surface, but it has the two
properties of the universal cover of a surface with cusps that concern the boundary circle:
every neighbourhood of one of its ends contains a connected one, and it is drawn in the open
unit disc, its three ends at the points `1`, `i`, `-1` of the unit circle, in the cyclic order
of `Fin 3`.  The chart shrinks the plane radially, `z ↦ z / (1 + ‖z‖)`.

## Main statements

* `FareySet.Tripod.exists_isPreconnected_mem_cusp`: connected neighbourhoods of the ends.
* `FareySet.Tripod.exists_disc`: the chart in the disc.
-/

open Filter Topology Set

namespace FareySet

namespace Tripod

/-- The points of the tripod above a height `R ≥ 0` on the ray `k` form a connected set: they
make up a half-line of the plane. -/
theorem isPreconnected_height_gt (k : Fin 3) {R : ℝ} (hR : 0 ≤ R) :
    IsPreconnected {q : Tripod | R < height k q} := by
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
  refine Convex.isPreconnected ?_
  rintro _ ⟨⟨⟨x, y⟩, hq⟩, hx, rfl⟩ _ ⟨⟨⟨x', y'⟩, hq'⟩, hx', rfl⟩ a b ha hb hab
  have hq1 : y = 0 ∨ (x = 0 ∧ 0 ≤ y) := hq
  have hq2 : y' = 0 ∨ (x' = 0 ∧ 0 ≤ y') := hq'
  have hlt : ∀ s t : ℝ, R < s → R < t → R < a * s + b * t := by
    intro s t hs ht
    have h1 : 0 ≤ a * (s - R) := mul_nonneg ha (by linarith)
    have h2 : 0 ≤ b * (t - R) := mul_nonneg hb (by linarith)
    rcases ha.lt_or_eq with ha' | ha'
    · have h3 : 0 < a * (s - R) := mul_pos ha' (by linarith)
      nlinarith
    · have hb' : b = 1 := by linarith
      subst hb'
      rw [← ha']
      linarith
  fin_cases k
  · have hx0 : R < x := hx
    have hx0' : R < x' := hx'
    have hy : y = 0 := by
      rcases hq1 with h | ⟨h, _⟩
      · exact h
      · linarith
    have hy' : y' = 0 := by
      rcases hq2 with h | ⟨h, _⟩
      · exact h
      · linarith
    subst hy hy'
    refine ⟨⟨(a * x + b * x', 0), Or.inl rfl⟩, hlt x x' hx0 hx0', ?_⟩
    simp
  · have hx0 : R < y := hx
    have hx0' : R < y' := hx'
    have hy : x = 0 := by
      rcases hq1 with h | ⟨h, _⟩
      · linarith
      · exact h
    have hy' : x' = 0 := by
      rcases hq2 with h | ⟨h, _⟩
      · linarith
      · exact h
    subst hy hy'
    have hpos := hlt y y' hx0 hx0'
    refine ⟨⟨(0, a * y + b * y'), Or.inr ⟨rfl, by linarith⟩⟩, hpos, ?_⟩
    simp
  · have hx0 : R < -x := hx
    have hx0' : R < -x' := hx'
    have hy : y = 0 := by
      rcases hq1 with h | ⟨h, _⟩
      · exact h
      · linarith
    have hy' : y' = 0 := by
      rcases hq2 with h | ⟨h, _⟩
      · exact h
      · linarith
    subst hy hy'
    refine ⟨⟨(a * x + b * x', 0), Or.inl rfl⟩, ?_, ?_⟩
    · have := hlt (-x) (-x') hx0 hx0'
      show R < -(a * x + b * x')
      linarith
    · simp

/-- **An end of the tripod is one end.**  Every neighbourhood of the end of a ray contains a
connected one. -/
theorem exists_isPreconnected_mem_cusp (k : Fin 3) :
    ∀ A ∈ cusp k, ∃ B ∈ cusp k, B ⊆ A ∧ IsPreconnected B := by
  intro A hA
  obtain ⟨t, ht, htA⟩ := hA
  obtain ⟨a, ha⟩ := mem_atTop_sets.mp ht
  refine ⟨{q | max a 0 < height k q}, mem_cusp k _, fun q hq => htA (ha _ ?_),
    isPreconnected_height_gt k (le_max_right a 0)⟩
  exact (le_max_left a 0).trans (le_of_lt hq)

/-- The point of the complex plane under a point of the tripod. -/
noncomputable def toComplex (q : Tripod) : ℂ :=
  (q.1.1 : ℂ) + (q.1.2 : ℂ) * Complex.I

/-- The chart of the tripod in the disc: the radial contraction `z ↦ z / (1 + ‖z‖)` of the
plane. -/
noncomputable def disc (q : Tripod) : ℂ :=
  (1 + ‖toComplex q‖)⁻¹ • toComplex q

/-- The angle of the end of the ray `k`, in quarter turns: `0`, `π / 2`, `π`. -/
noncomputable def angle (k : Fin 3) : ℝ :=
  (k : ℕ) * (Real.pi / 2)

/-- The point of the plane under a point of the tripod depends continuously on it. -/
theorem continuous_toComplex : Continuous toComplex := by
  unfold toComplex
  fun_prop

/-- The chart of the tripod is continuous. -/
theorem continuous_disc : Continuous disc := by
  unfold disc
  have h1 : Continuous fun q : Tripod => 1 + ‖toComplex q‖ :=
    continuous_const.add continuous_toComplex.norm
  refine Continuous.smul (h1.inv₀ fun q => ?_) continuous_toComplex
  positivity

/-- The distance to the origin of the image of a point under the chart. -/
theorem norm_disc (q : Tripod) : ‖disc q‖ = ‖toComplex q‖ / (1 + ‖toComplex q‖) := by
  have h : 0 < 1 + ‖toComplex q‖ := by positivity
  rw [disc, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h), div_eq_inv_mul]

/-- The chart of the tripod takes its values in the open unit disc. -/
theorem norm_disc_lt_one (q : Tripod) : ‖disc q‖ < 1 := by
  have h : 0 < 1 + ‖toComplex q‖ := by positivity
  rw [norm_disc, div_lt_one h]
  linarith

/-- Two points of the tripod over the same point of the plane are equal. -/
theorem injective_toComplex : Function.Injective toComplex := by
  intro q q' h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [toComplex, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
    Complex.mul_im, zero_add] at h1 h2
  exact Subtype.ext (Prod.ext h1 h2)

/-- The chart of the tripod is injective. -/
theorem injective_disc : Function.Injective disc := by
  intro q q' h
  have hq : 0 < 1 + ‖toComplex q‖ := by positivity
  have hq' : 0 < 1 + ‖toComplex q'‖ := by positivity
  have hn : ‖toComplex q‖ = ‖toComplex q'‖ := by
    have := congrArg norm h
    rw [norm_disc, norm_disc, div_eq_div_iff hq.ne' hq'.ne'] at this
    linarith
  rw [disc, disc, hn] at h
  exact injective_toComplex (smul_right_injective ℂ (inv_pos.mpr hq').ne' h)

/-- On the ray `k` away from the origin, the point of the plane under a point of the tripod is
its height times the direction of the ray. -/
theorem toComplex_eq_of_height_pos (k : Fin 3) {q : Tripod} (hq : 0 < height k q) :
    toComplex q = (height k q : ℂ) * Complex.exp ((angle k : ℂ) * Complex.I) := by
  obtain ⟨⟨x, y⟩, hxy⟩ := q
  have hxy' : y = 0 ∨ (x = 0 ∧ 0 ≤ y) := hxy
  fin_cases k
  · have hx : 0 < x := hq
    have hy : y = 0 := by
      rcases hxy' with h | ⟨h, _⟩
      · exact h
      · linarith
    simp [toComplex, height, angle, hy]
  · have hx : 0 < y := hq
    have hy : x = 0 := by
      rcases hxy' with h | ⟨h, _⟩
      · linarith
      · exact h
    have hexp : Complex.exp ((Real.pi / 2 : ℂ) * Complex.I) = Complex.I := by
      rw [Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
      ring
    simp [toComplex, height, angle, hy, hexp]
  · have hx : 0 < -x := hq
    have hy : y = 0 := by
      rcases hxy' with h | ⟨h, _⟩
      · exact h
      · linarith
    have hexp : Complex.exp ((2 : ℂ) * (Real.pi / 2 : ℂ) * Complex.I) = -1 := by
      rw [show (2 : ℂ) * (Real.pi / 2 : ℂ) * Complex.I = Real.pi * Complex.I by ring]
      exact Complex.exp_pi_mul_I
    simp [toComplex, height, angle, hy, hexp]

/-- The chart of the tripod runs into the point `e ^ (i angle k)` of the unit circle along the
neighbourhoods of the end of the ray `k`. -/
theorem tendsto_disc_cusp (k : Fin 3) :
    Tendsto disc (cusp k) (𝓝 (Complex.exp ((angle k : ℂ) * Complex.I))) := by
  set u : ℂ := Complex.exp ((angle k : ℂ) * Complex.I) with hu
  have hun : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hlim : Tendsto (fun r : ℝ => (1 - (1 + r)⁻¹) • u) atTop (𝓝 u) := by
    have h1 : Tendsto (fun r : ℝ => (1 + r)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)
    have h2 : Tendsto (fun r : ℝ => 1 - (1 + r)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub h1
    have h3 := h2.smul_const u
    rwa [sub_zero, one_smul] at h3
  refine (hlim.comp tendsto_comap).congr' ?_
  filter_upwards [mem_cusp k 0] with q hq
  have hq' : 0 < height k q := hq
  have hz := toComplex_eq_of_height_pos k hq'
  have hnorm : ‖toComplex q‖ = height k q := by
    rw [hz, norm_mul, ← hu, hun, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq']
  have h1 : (0 : ℝ) < 1 + height k q := by linarith
  simp only [Function.comp_apply, disc, hnorm]
  rw [hz, ← hu, ← Complex.real_smul, smul_smul]
  congr 1
  field_simp
  ring

/-- The angles of the ends of the three rays increase with the index of the ray. -/
theorem angle_lt_angle_iff {j k : Fin 3} : angle j < angle k ↔ j < k := by
  unfold angle
  rw [mul_lt_mul_iff_of_pos_right (by positivity), Nat.cast_lt, Fin.lt_def]

/-- The angles of the ends of the three rays lie in the first half turn. -/
theorem angle_mem_Ico (k : Fin 3) : angle k ∈ Ico 0 (2 * Real.pi) := by
  have hk : ((k : ℕ) : ℝ) ≤ 2 := by
    exact_mod_cast Nat.lt_succ_iff.mp k.isLt
  have hpi := Real.pi_pos
  unfold angle
  constructor
  · positivity
  · nlinarith

/-- **The tripod in the disc.**  The tripod has a continuous injective map into the open unit
disc that runs into a point of the unit circle along the neighbourhoods of each of its three
ends, the three points following each other on the circle as the ends do in `Fin 3`. -/
theorem exists_disc :
    ∃ (h : Tripod → ℂ) (θ : Fin 3 → Real.Angle), Continuous h ∧ Function.Injective h ∧
      (∀ e, ‖h e‖ < 1) ∧ (∀ c, Tendsto h (cusp c) (𝓝 ((θ c).toCircle : ℂ))) ∧
      ∀ a b c : Fin 3, sbtw a b c ↔ sbtw (θ a) (θ b) (θ c) := by
  refine ⟨disc, fun k => (angle k : Real.Angle), continuous_disc, injective_disc,
    norm_disc_lt_one, fun c => ?_, fun a b c => ?_⟩
  · rw [Real.Angle.toCircle_coe, Circle.coe_exp]
    exact tendsto_disc_cusp c
  · rw [sbtw_coe_angle_iff (angle_mem_Ico a) (angle_mem_Ico b) (angle_mem_Ico c), Fin.sbtw_iff]
    simp only [angle_lt_angle_iff]

end Tripod

end FareySet
