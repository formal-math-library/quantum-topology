/-
The complement of a summand of a knot, seen in a half sphere.
-/
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.SumPositionWindow
import Canon.FurtherTheorems.GraphKnot.Proofs.Model

/-!
# The complement of a summand in a half sphere

A knot in sum position follows its first summand on one side of a great sphere, and there the first
summand is the whole knot up to an unknotted arc.  So the complement of the first summand in the
3-sphere is homeomorphic to the complement of the sum in the half sphere: the sphere without a point
of the arc is pressed into the half sphere along the great circles through the point.

## Main results

* `FurtherTheorems.GraphKnot.exists_homeomorph_hemisphere`: the sphere without a point is an open half
  sphere.
* `FurtherTheorems.GraphKnot.nonempty_homeomorph_of_isRightCapped`,
  `FurtherTheorems.GraphKnot.nonempty_homeomorph_of_isLeftCapped`: the complement of a summand.
-/

noncomputable section

open Set Topology Metric
open scoped Manifold InnerProductSpace

namespace FurtherTheorems.GraphKnot

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The point with given stereographic coordinates `w` from the pole `v`. -/
theorem inner_stereographic_symm (v : sphere (0 : E) 1) (w : (ℝ ∙ (v : E))ᗮ) :
    ⟪(v : E), (stereographic (norm_eq_of_mem_sphere v)).symm w⟫_ℝ =
      (‖w‖ ^ 2 - 4) / (‖w‖ ^ 2 + 4) := by
  have h : ⟪(v : E), (w : E)⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 w.2
  show ⟪(v : E), stereoInvFun (norm_eq_of_mem_sphere v) w⟫_ℝ = _
  rw [stereoInvFun_apply, inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right, h,
    real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
  ring

/-- A multiple of the stereographic coordinates belongs to a point of the same half great circle
from the pole. -/
theorem exists_stereographic_symm_smul (v : sphere (0 : E) 1) {x : sphere (0 : E) 1} (hx : x ≠ v)
    {c : ℝ} (hc : 0 < c) :
    ∃ a b : ℝ, 0 < a ∧ ((stereographic (norm_eq_of_mem_sphere v)).symm
      (c • stereographic (norm_eq_of_mem_sphere v) x) : E) = a • (x : E) + b • (v : E) := by
  have hv := norm_eq_of_mem_sphere v
  have h1 : ⟪(v : E), (x : E)⟫_ℝ < 1 :=
    (inner_lt_one_iff_real_of_norm_eq_one hv (norm_eq_of_mem_sphere x)).2 fun h =>
      hx (Subtype.ext h.symm)
  have h2 : ((stereographic hv x : (ℝ ∙ (v : E))ᗮ) : E) =
      (2 / (1 - ⟪(v : E), x⟫_ℝ)) • ((x : E) - ⟪(v : E), x⟫_ℝ • (v : E)) := by
    rw [stereographic_apply, Submodule.coe_smul]
    congr 1
    rw [eq_sub_iff_add_eq', ← Submodule.starProjection_unit_singleton ℝ hv x]
    exact (ℝ ∙ (v : E)).starProjection_add_starProjection_orthogonal x
  have h3 : 0 < 2 / (1 - ⟪(v : E), x⟫_ℝ) := div_pos two_pos (sub_pos.2 h1)
  refine ⟨(‖c • stereographic hv x‖ ^ 2 + 4)⁻¹ * (4 * (c * (2 / (1 - ⟪(v : E), x⟫_ℝ)))),
    (‖c • stereographic hv x‖ ^ 2 + 4)⁻¹ * (‖c • stereographic hv x‖ ^ 2 - 4 -
      4 * (c * (2 / (1 - ⟪(v : E), x⟫_ℝ)) * ⟪(v : E), x⟫_ℝ)), by positivity,
    (stereoInvFun_apply hv _).trans ?_⟩
  rw [Submodule.coe_smul, h2]
  module

/-- The sphere without the pole `v` is carried onto the open half sphere opposite to `v` along the
great circles through the pole, by a homeomorphism that rests away from the equator. -/
theorem exists_homeomorph_hemisphere (v : sphere (0 : E) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : ↥({v}ᶜ : Set (sphere (0 : E) 1)) ≃ₜ ↥{x : sphere (0 : E) 1 | ⟪(v : E), x⟫_ℝ < 0},
      (∀ x, ⟪(v : E), x.1⟫_ℝ ≤ -ε → (H x : sphere (0 : E) 1) = x) ∧
      ∀ x, ∃ b c : ℝ, 0 < b ∧ (H x : E) = b • (x : E) + c • (v : E) := by
  have hv := norm_eq_of_mem_sphere v
  obtain ⟨a, ha, rfl⟩ : ∃ a, 0 < a ∧ ε = 2 * a := ⟨ε / 2, half_pos hε, by ring⟩
  -- the profiles
  have hm : ∀ r : ℝ, 0 < max 1 r := fun r => lt_max_of_lt_left one_pos
  have h1 : ∀ r : ℝ, max 1 (a / (1 - r / max 1 (r + a))) = max 1 (r + a) := fun r => by
    rcases le_total (r + a) 1 with h | h
    · rw [max_eq_left h, div_one, max_eq_left ((div_le_one (by linarith)).2 (by linarith))]
    · have h' : r + a ≠ 0 := by linarith
      rw [max_eq_right h, one_sub_div h', add_sub_cancel_left, div_div_cancel₀ ha.ne',
        max_eq_right h]
  have h2 : ∀ s : ℝ, s < 1 → max 1 (max 1 (a / (1 - s)) * s + a) = max 1 (a / (1 - s)) :=
    fun s hs => by
      have hs' : 0 < 1 - s := sub_pos.2 hs
      rcases le_total a (1 - s) with h | h
      · rw [max_eq_left ((div_le_one hs').2 h), one_mul, max_eq_left (by linarith)]
      · have h' : a / (1 - s) * s + a = a / (1 - s) := by
          field_simp
          ring
        rw [max_eq_right ((one_le_div hs').2 h), h', max_eq_right ((one_le_div hs').2 h)]
  let σ := stereographic hv
  have hσ : ∀ w, σ (σ.symm w) = w := fun w => σ.right_inv trivial
  have hσ' : ∀ x, x ≠ v → σ.symm (σ x) = x := fun x hx => σ.left_inv hx
  have hneg : ∀ w, ⟪(v : E), σ.symm w⟫_ℝ < 0 ↔ ‖w‖ / 2 < 1 := fun w => by
    rw [inner_stereographic_symm, div_lt_iff₀ (by positivity), zero_mul]
    constructor <;> intro h <;> nlinarith [norm_nonneg w]
  have hB : ∀ x : sphere (0 : E) 1, ⟪(v : E), x⟫_ℝ < 0 → x ≠ v := fun x hx h => by
    rw [h, real_inner_self_eq_norm_sq, hv] at hx
    linarith
  let R : (ℝ ∙ (v : E))ᗮ → (ℝ ∙ (v : E))ᗮ := fun w => (max 1 (‖w‖ / 2 + a))⁻¹ • w
  let Q : (ℝ ∙ (v : E))ᗮ → (ℝ ∙ (v : E))ᗮ := fun w => max 1 (a / (1 - ‖w‖ / 2)) • w
  have hR : ∀ w, ‖R w‖ / 2 = ‖w‖ / 2 / max 1 (‖w‖ / 2 + a) := fun w => by
    simp only [R]
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (hm _).le]
    ring
  have hR1 : ∀ w, ‖R w‖ / 2 < 1 := fun w => by
    rw [hR, div_lt_one (hm _)]
    exact lt_max_of_lt_right (by linarith)
  have hQR : ∀ w, Q (R w) = w := fun w => by
    show max 1 (a / (1 - ‖R w‖ / 2)) • R w = w
    rw [hR, h1]
    exact smul_inv_smul₀ (hm _).ne' w
  have hRQ : ∀ w, ‖w‖ / 2 < 1 → R (Q w) = w := fun w hw => by
    have hQ : ‖Q w‖ / 2 = max 1 (a / (1 - ‖w‖ / 2)) * (‖w‖ / 2) := by
      simp only [Q]
      rw [norm_smul, Real.norm_of_nonneg (hm _).le]
      ring
    show (max 1 (‖Q w‖ / 2 + a))⁻¹ • Q w = w
    rw [hQ, h2 _ hw]
    exact inv_smul_smul₀ (hm _).ne' w
  have hcA : Continuous fun x : ↥({v}ᶜ : Set (sphere (0 : E) 1)) => σ x :=
    continuousOn_iff_continuous_domRestrict.1 σ.continuousOn
  have hcB : Continuous fun x : ↥{x : sphere (0 : E) 1 | ⟪(v : E), x⟫_ℝ < 0} => σ x :=
    continuousOn_iff_continuous_domRestrict.1 (σ.continuousOn.mono hB)
  have hsub : ∀ x : ↥{x : sphere (0 : E) 1 | ⟪(v : E), x⟫_ℝ < 0}, ‖σ x‖ / 2 < 1 := fun x =>
    (hneg _).1 (by rw [hσ' _ (hB _ x.2)]; exact x.2)
  let H : ↥({v}ᶜ : Set (sphere (0 : E) 1)) ≃ₜ ↥{x : sphere (0 : E) 1 | ⟪(v : E), x⟫_ℝ < 0} :=
    { toFun := fun x => ⟨σ.symm (R (σ x)), (hneg _).2 (hR1 _)⟩
      invFun := fun x => ⟨σ.symm (Q (σ x)), σ.map_target trivial⟩
      left_inv := fun x => Subtype.ext (by simp only [hσ, hQR, hσ' _ x.2])
      right_inv := fun x => Subtype.ext (by simp only [hσ, hRQ _ (hsub x), hσ' _ (hB _ x.2)])
      continuous_toFun := ((continuous_stereoInvFun hv).comp
        (((continuous_const.max ((hcA.norm.div_const 2).add continuous_const)).inv₀
          fun x => (hm _).ne').smul hcA)).subtype_mk _
      continuous_invFun := ((continuous_stereoInvFun hv).comp
        ((continuous_const.max (continuous_const.div (continuous_const.sub (hcB.norm.div_const 2))
          fun x => (sub_pos.2 (hsub x)).ne')).smul hcB)).subtype_mk _ }
  refine ⟨H, fun x hx => ?_, fun x =>
    exists_stereographic_symm_smul v x.2 (inv_pos.2 (hm (‖σ x‖ / 2 + a)))⟩
  rw [← hσ' _ x.2, inner_stereographic_symm, div_le_iff₀ (by positivity)] at hx
  have h3 : ‖σ x‖ / 2 + a ≤ 1 := by
    have h4 : ‖σ x‖ ^ 2 ≤ 4 * (1 - 2 * a) := by nlinarith [sq_nonneg ‖σ x‖]
    nlinarith [sq_nonneg ‖σ x‖, norm_nonneg (σ x)]
  show σ.symm ((max 1 (‖σ x‖ / 2 + a))⁻¹ • σ x) = x
  rw [max_eq_left h3, inv_one, one_smul, hσ' _ x.2]

/-- Let the set `K₁` of the sphere contain the pole `v` and consist of great half circles from the
pole in the half sphere about it and a little beyond.  The complement of `K₁` is homeomorphic to its
complement in the opposite half sphere. -/
theorem nonempty_homeomorph_hemisphere_diff {v : sphere (0 : E) 1} {K₁ K G : Set (sphere (0 : E) 1)}
    {ε : ℝ} (hε : 0 < ε) (hv : v ∈ K₁)
    (hG : ∀ (x y : sphere (0 : E) 1) (b c : ℝ), 0 < b → (y : E) = b • (x : E) + c • (v : E) →
      (y ∈ G ↔ x ∈ G))
    (h₁ : ∀ x : sphere (0 : E) 1, -ε < ⟪(v : E), x⟫_ℝ → (x ∈ K₁ ↔ x ∈ G))
    (h : ∀ x : sphere (0 : E) 1, ⟪(v : E), x⟫_ℝ < 0 → (x ∈ K ↔ x ∈ K₁)) :
    Nonempty (↥K₁ᶜ ≃ₜ ↥({x : sphere (0 : E) 1 | ⟪(v : E), x⟫_ℝ < 0} \ K)) := by
  obtain ⟨H, hH, hHv⟩ := exists_homeomorph_hemisphere v hε
  have hK : K₁ᶜ = {v}ᶜ \ K₁ := by
    rw [sdiff_eq, inter_eq_right.2 (compl_subset_compl.2 (singleton_subset_iff.2 hv))]
  rw [hK]
  refine nonempty_homeomorph_diff H fun x => ?_
  rw [h _ (H x).2]
  rcases le_or_gt ⟪(v : E), x.1⟫_ℝ (-ε) with hx | hx
  · rw [hH x hx]
  · obtain ⟨b, c, hb, hbc⟩ := hHv x
    have hx' : -ε < ⟪(v : E), (H x).1⟫_ℝ := by
      by_contra! h'
      have hne : (H x : sphere (0 : E) 1) ≠ v := fun h0 => by
        rw [h0, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere] at h'
        linarith
      have h2 := H.injective (Subtype.ext (hH ⟨_, hne⟩ h') : H ⟨_, hne⟩ = H x)
      rw [← h2] at hx
      exact h'.not_gt hx
    rw [h₁ _ hx, h₁ _ hx', hG _ _ b c hb hbc]

variable {k₁ k : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- For a sign `s`, let the knot `k₁` of `ℝ³` follow the unit circle where `s x > 0`, and a little
beyond it, and let the knot `k` agree with `k₁` where `s x ≤ 0`.  The complement of `k₁` in the
3-sphere is homeomorphic to the complement of `k` in the half sphere `s x < 0`. -/
theorem nonempty_homeomorph_of_capped {s c : ℝ} (hs : s * s = 1) (hc : c < 0)
    {P : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hP : ∀ x, x ∈ P ↔ s * x.1 0 < 0)
    (hcap : ∀ t, c < s * Real.cos t → k₁ 0 t = !₂[Real.cos t, Real.sin t, 0])
    (hrest : ∀ t, s * Real.cos t < 0 → s * (k₁ 0 t) 0 < 0)
    (h : ∀ t, s * Real.cos t ≤ 0 → k 0 t = k₁ 0 t)
    (h' : ∀ t, 0 < s * Real.cos t → 0 < s * (k 0 t) 0) :
    Nonempty (↥(k₁.toSphere.carrier)ᶜ ≃ₜ ↥(P \ k.toSphere.carrier)) := by
  have hmem : ∀ (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) x,
      x ∈ K.toSphere.carrier ↔ ∃ t, Knot.stereoInv (K 0 t) = x := fun K x => by
    rw [Knot.Link.mem_carrier]
    exact ⟨fun ⟨i, t, h⟩ => ⟨t, Subsingleton.elim i 0 ▸ h⟩, fun ⟨t, h⟩ => ⟨0, t, h⟩⟩
  -- the sign of the first coordinate
  have hsgn : ∀ p : EuclideanSpace ℝ (Fin 3), s * (Knot.stereoInv p).1 0 < 0 ↔ s * p 0 < 0 := by
    intro p
    have h0 : (Knot.stereoInv p).1 0 = 2 * p 0 / (‖p‖ ^ 2 + 1) := by
      rw [Knot.stereoInv_apply]
      simp
    rw [h0, ← mul_div_assoc, div_lt_iff₀ (by positivity), zero_mul, mul_left_comm]
    constructor <;> intro h <;> linarith
  have hcirc : ∀ t, (Knot.stereoInv !₂[Real.cos t, Real.sin t, 0]).1 =
      !₂[Real.cos t, Real.sin t, 0, 0] := fun t => by
    have h1 : ‖(!₂[Real.cos t, Real.sin t, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
      rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, Knot.norm_sq_eq_sum_three]
      simp
    rw [Knot.stereoInv_of_norm_eq_one h1]
    simp
  -- the knot stays away from the equator
  have hcont : Continuous fun t => s * (k₁.toSphere 0 t).1 0 :=
    ((EuclideanSpace.proj (0 : Fin 4)).continuous.comp
      (continuous_subtype_val.comp (k₁.toSphere.contMDiff 0).continuous)).const_mul s
  have hper : Function.Periodic (fun t => s * (k₁.toSphere 0 t).1 0) (2 * Real.pi) := fun t => by
    simp only [k₁.toSphere.periodic 0 t]
  obtain ⟨m, hm, hle⟩ := Function.Periodic.exists_pos_forall_le_neg (c := c)
    (g := fun t => s * Real.cos t) Real.two_pi_pos hcont (by fun_prop) hper
    (fun t => by simp only [Real.cos_periodic t])
    (fun t ht => (hsgn _).2 (hrest t (ht.trans_lt hc)))
  have hwin : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, -min (-c) m < s * x.1 0 →
      (x ∈ k₁.toSphere.carrier ↔ x.1 2 = 0 ∧ x.1 3 = 0) := fun x hx => by
    rw [hmem]
    constructor
    · rintro ⟨t, rfl⟩
      have ht : c < s * Real.cos t := by
        by_contra! ht
        have h1 : s * (Knot.stereoInv (k₁ 0 t)).1 0 ≤ -m := hle t ht
        linarith [min_le_right (-c) m]
      rw [hcap t ht, hcirc]
      simp
    · rintro ⟨h2, h3⟩
      have h1 := Knot.norm_sq_eq_sum_four x.1
      rw [norm_eq_of_mem_sphere, h2, h3] at h1
      have h4 : ‖(⟨x.1 0, x.1 1⟩ : ℂ)‖ = 1 := by
        rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, Complex.sq_norm,
          Complex.normSq_mk]
        linarith
      have hcos := Complex.cos_arg (norm_ne_zero_iff.1 (h4.trans_ne one_ne_zero))
      have hsin := Complex.sin_arg ⟨x.1 0, x.1 1⟩
      rw [h4, div_one] at hcos hsin
      refine ⟨Complex.arg ⟨x.1 0, x.1 1⟩, Subtype.ext ?_⟩
      rw [hcap _ (by rw [hcos]; linarith [min_le_left (-c) m]), hcirc, hcos, hsin]
      ext i
      fin_cases i <;> simp [h2, h3]
  let v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ⟨EuclideanSpace.single 0 s, by
    rw [mem_sphere_zero_iff_norm, PiLp.norm_single, Real.norm_eq_abs,
      abs_eq zero_le_one]
    exact mul_self_eq_one_iff.1 hs⟩
  have hv : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ⟪(v : EuclideanSpace ℝ (Fin 4)), x⟫_ℝ = s * x.1 0 := fun x => by
    simp [v, EuclideanSpace.inner_single_left]
  obtain rfl : P = {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      ⟪(v : EuclideanSpace ℝ (Fin 4)), x⟫_ℝ < 0} := by
    ext x
    rw [hP, mem_ofPred_eq, hv]
  refine nonempty_homeomorph_hemisphere_diff (G := {x | x.1 2 = 0 ∧ x.1 3 = 0})
    (lt_min (neg_pos.2 hc) hm) ((hwin v ?_).2 (by simp [v])) (fun x y b c hb hxy => ?_)
    (fun x hx => hwin x (hv x ▸ hx)) (fun x hx => ?_)
  · have h1 : s * v.1 0 = 1 := by simpa [v] using hs
    rw [h1]
    linarith [lt_min (neg_pos.2 hc) hm]
  · simp [hxy, v, hb.ne']
  · rw [hmem, hmem]
    rw [hv] at hx
    refine exists_congr fun t => ?_
    rcases le_or_gt (s * Real.cos t) 0 with ht | ht
    · rw [h t ht]
    · constructor <;> rintro rfl
      · exact absurd ((hsgn _).1 hx) (h' t ht).not_gt
      · rw [hsgn, hcap t (hc.trans ht)] at hx
        exact absurd hx ht.not_gt

/-- **The complement of a summand, on the left.**  Let the knot `k₁` of `ℝ³` be right-capped, and
let the knot `k` follow `k₁` on the left of the plane `x = 0` and be on its right otherwise.  The
complement of `k₁` in the 3-sphere is homeomorphic to the complement of `k` in the left half
sphere. -/
theorem nonempty_homeomorph_of_isRightCapped (h₁ : Knot.IsRightCapped (k₁ 0))
    (h : ∀ t, Real.cos t ≤ 0 → k 0 t = k₁ 0 t) (h' : ∀ t, 0 < Real.cos t → 0 < (k 0 t) 0) :
    Nonempty (↥(k₁.toSphere.carrier)ᶜ ≃ₜ
      ↥({x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 0 < 0} \ k.toSphere.carrier)) := by
  obtain ⟨c, hc, hcap, hrest⟩ := h₁
  exact nonempty_homeomorph_of_capped (s := 1) (one_mul 1) hc (by simp) (by simpa using hcap)
    (by simpa using hrest) (by simpa using h) (by simpa using h')

/-- **The complement of a summand, on the right.**  Let the knot `k₂` of `ℝ³` be left-capped, and
let the knot `k` follow `k₂` on the right of the plane `x = 0` and be on its left otherwise.  The
complement of `k₂` in the 3-sphere is homeomorphic to the complement of `k` in the right half
sphere. -/
theorem nonempty_homeomorph_of_isLeftCapped {k₂ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h₂ : Knot.IsLeftCapped (k₂ 0)) (h : ∀ t, 0 ≤ Real.cos t → k 0 t = k₂ 0 t)
    (h' : ∀ t, Real.cos t < 0 → (k 0 t) 0 < 0) :
    Nonempty (↥(k₂.toSphere.carrier)ᶜ ≃ₜ
      ↥({x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | 0 < x.1 0} \ k.toSphere.carrier)) := by
  obtain ⟨c, hc, hcap, hrest⟩ := h₂
  exact nonempty_homeomorph_of_capped (s := -1) (by norm_num) (neg_neg_iff_pos.2 hc) (by simp)
    (by simpa using hcap) (by simpa using hrest) (by simpa using h) (by simpa using h')

end FurtherTheorems.GraphKnot
