/-
The quotient of hyperbolic space with its points at infinity by the group of an ideal polygon.
-/
import Canon.Lemmas.ComplementaryLemmas.Pinching.Limit

/-!
# The polygon times an interval

The group of an ideal polygon acts on hyperbolic space and on its domain of discontinuity. The
quotient is the product of the polygon with an interval, whose ends are the points at infinity, and
the points over the convex hull of the limit set are those of level zero.

## Main definitions and results

* `Pinching.DisjointMirrors.IsIdealPolygon.mem_kleinianCone_iff`.
* `Pinching.DisjointMirrors.IsIdealPolygon.mem_convexHull_iff`.
* `Pinching.DisjointMirrors.IsIdealPolygon.quotHomeo`: the quotient.
-/

open Set Topology UpperHalfPlane Matrix Hyperboloid
open scoped MatrixGroups

noncomputable section

namespace ComplementaryLemmas.Pinching

/-- The first coordinate of a vector of the tube is not zero. -/
theorem ne_zero_of_mem_tube {v : Fin (3 + 1) → ℝ} (hv : v ∈ tube) : v 0 ≠ 0 := fun h => by
  have h1 : v 1 ^ 2 + v 2 ^ 2 < v 0 ^ 2 := hv
  rw [h] at h1
  nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]

/-- The coordinates are continuous. -/
theorem continuous_coord (i : Fin (3 + 1)) : Continuous fun v : tube => v.1 i :=
  (continuous_apply i).comp continuous_subtype_val

/-- The factor depends continuously on the vector. -/
theorem continuous_scale : Continuous fun v : tube => scale v.1 :=
  ((continuous_coord 0).abs.div (continuous_coord 0) fun v => ne_zero_of_mem_tube v.2).mul
    ((((continuous_coord 0).pow 2).sub ((continuous_coord 1).pow 2)).sub
      ((continuous_coord 2).pow 2)).sqrt

/-- The level depends continuously on the vector. -/
theorem continuous_level : Continuous fun v : tube => level v.1 :=
  (continuous_coord 3).div continuous_scale fun v => scale_ne_zero v.2

/-- The point of the plane depends continuously on the vector. -/
theorem continuous_shadow : Continuous shadow := by
  have h : ∀ v : tube, v.1 0 - v.1 1 ≠ 0 := fun v h => by
    have := scale_div_pos v.2
    rw [h, div_zero] at this
    exact lt_irrefl _ this
  have h1 := (continuous_coord 0).sub (continuous_coord 1)
  exact continuous_planePoint (((continuous_coord 2).const_mul 2).div h1 h)
    ((continuous_scale.const_mul 2).div h1 h) _

/-- The Minkowski form of a vector of the tube. -/
theorem minkowskiForm_self {v : Fin (3 + 1) → ℝ} (hv : v ∈ tube) :
    minkowskiForm v v = scale v ^ 2 * (level v ^ 2 - 1) := by
  have h := scale_smul_spaceVec ⟨v, hv⟩
  have h1 := minkowskiForm_spaceVec (shadow ⟨v, hv⟩) (shadow ⟨v, hv⟩) (level v) (level v)
  rw [dist_self, Real.cosh_zero, minkowskiForm_eq] at h1
  dsimp only at h
  generalize spaceVec (shadow ⟨v, hv⟩) (level v) = x at *
  have e : ∀ i, v i = scale v * x i := fun i => (congrFun h i).symm
  rw [minkowskiForm_eq, e 0, e 1, e 2, e 3]
  linear_combination scale v ^ 2 * h1

/-- The Minkowski form is not positive exactly for the levels between `-1` and `1`. -/
theorem minkowskiForm_self_nonpos_iff {v : Fin (3 + 1) → ℝ} (hv : v ∈ tube) :
    minkowskiForm v v ≤ 0 ↔ level v ∈ Icc (-1) 1 := by
  have h := pow_two_pos_of_ne_zero (scale_ne_zero hv)
  rw [minkowskiForm_self hv, mem_Icc, ← abs_le, ← sq_le_one_iff_abs_le_one,
    ← sub_nonpos (a := level v ^ 2)]
  exact ⟨fun h1 => not_lt.1 fun h2 => (mul_pos h h2).not_ge h1,
    mul_nonpos_of_nonneg_of_nonpos h.le⟩

/-- The vectors of Minkowski square zero are the points of the sphere at infinity. -/
theorem kleinProjection_mem_sphere {v : Fin (3 + 1) → ℝ} (h0 : v 0 ≠ 0)
    (h : minkowskiForm v v = 0) : kleinProjection v ∈ Metric.sphere 0 1 := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  rw [minkowskiForm_eq] at h
  show ‖v 1 / v 0‖ ^ 2 + ‖v 2 / v 0‖ ^ 2 + ‖v 3 / v 0‖ ^ 2 = 1 ^ 2
  simp only [Real.norm_eq_abs, sq_abs]
  field_simp
  linarith

/-- The disc lies in the convex hull of its circle. -/
theorem mem_convexHull_circle {x : EuclideanSpace ℝ (Fin 3)} (h : x 0 ^ 2 + x 1 ^ 2 < 1)
    (h2 : x 2 = 0) :
    x ∈ convexHull ℝ {x : EuclideanSpace ℝ (Fin 3) | x ∈ Metric.sphere 0 1 ∧ x 2 = 0} := by
  have h3 : 0 < 1 - x 0 ^ 2 := by nlinarith [sq_nonneg (x 1)]
  have hs := Real.sqrt_pos.2 h3
  have hs2 := Real.sq_sqrt h3.le
  have hx : |x 1| ≤ √(1 - x 0 ^ 2) := Real.abs_le_sqrt (by linarith)
  generalize √(1 - x 0 ^ 2) = s at *
  obtain ⟨h4, h5⟩ := abs_le.1 hx
  have hmem : ∀ t : ℝ, t ^ 2 = s ^ 2 → !₂[x 0, t, 0] ∈
      {x : EuclideanSpace ℝ (Fin 3) | x ∈ Metric.sphere 0 1 ∧ x 2 = 0} := fun t ht => by
    refine ⟨?_, rfl⟩
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_eq_one]
    simp only [Real.norm_eq_abs, sq_abs, cons_val]
    linarith
  refine segment_subset_convexHull (hmem s rfl) (hmem (-s) (neg_sq s))
    ⟨(s + x 1) / (2 * s), (s - x 1) / (2 * s), div_nonneg (by linarith) (by linarith),
      div_nonneg (by linarith) (by linarith), by field_simp; ring, ?_⟩
  ext i
  fin_cases i
  · show (s + x 1) / (2 * s) * x 0 + (s - x 1) / (2 * s) * x 0 = x 0
    field_simp
    ring
  · show (s + x 1) / (2 * s) * s + (s - x 1) / (2 * s) * -s = x 1
    field_simp
    ring
  · show (s + x 1) / (2 * s) * 0 + (s - x 1) / (2 * s) * 0 = x 2
    rw [h2, mul_zero, mul_zero, add_zero]

namespace DisjointMirrors

variable {ι : Type*} {D : DisjointMirrors PGL(2, ℝ) ℍ ι} {w : ι → Geodesic}

/-- **The cone of the group** consists of the vectors with levels between `-1` and `1`. -/
theorem IsIdealPolygon.mem_kleinianCone_iff [Finite ι] [Nonempty ι] (hD : D.IsIdealPolygon w)
    {v : Fin (3 + 1) → ℝ} : v ∈ kleinianCone (D.spaceGroup.subgroupOf (isometryGroup 3)) ↔
      v ∈ tube ∧ level v ∈ Icc (-1) 1 := by
  have key : v ∈ tube → (v ∈ tube ∧ level v ∈ Icc (-1) 1 ↔ minkowskiForm v v ≤ 0) := fun h => by
    rw [minkowskiForm_self_nonpos_iff h, and_iff_right h]
  have hz : ∀ u : Fin (3 + 1) → ℝ, kleinProjection u 2 = u 3 / u 0 := fun u => rfl
  constructor
  · rintro (h | ⟨h0, h, h1, h2⟩)
    · refine (key ?_).2 h.le
      rw [minkowskiForm_eq] at h
      show v 1 ^ 2 + v 2 ^ 2 < v 0 ^ 2
      nlinarith [sq_nonneg (v 3)]
    · refine (key ?_).2 h.le
      have h3 : v 3 ≠ 0 := fun h3 => h2 (by
        rw [hD.limitSet_eq]
        exact ⟨h1, by rw [hz, h3, zero_div]⟩)
      have := pow_two_pos_of_ne_zero h3
      rw [minkowskiForm_eq] at h
      show v 1 ^ 2 + v 2 ^ 2 < v 0 ^ 2
      nlinarith
  · intro h
    have h0 := ne_zero_of_mem_tube h.1
    rcases ((key h.1).1 h).lt_or_eq with h1 | h1
    · exact Or.inl h1
    · refine Or.inr ⟨fun h2 => h0 (congrFun h2 0), h1, kleinProjection_mem_sphere h0 h1, ?_⟩
      rw [hD.limitSet_eq]
      rintro ⟨-, h2⟩
      rw [hz, div_eq_zero_iff, or_iff_left h0] at h2
      rw [minkowskiForm_eq, h2] at h1
      have h3 : v 1 ^ 2 + v 2 ^ 2 < v 0 ^ 2 := h.1
      linarith

/-- **The points over the convex hull of the limit set** are those of level zero. -/
theorem IsIdealPolygon.mem_convexHull_iff [Finite ι] [Nonempty ι] (hD : D.IsIdealPolygon w)
    {v : Fin (3 + 1) → ℝ} (hv : v ∈ upperSheet 3) :
    kleinProjection v ∈ convexHull ℝ (limitSet (D.spaceGroup.subgroupOf (isometryGroup 3))) ↔
      v 3 = 0 := by
  have h0 := ne_zero_of_mem_tube (upperSheet_subset_tube hv)
  have hz : kleinProjection v 2 = v 3 / v 0 := rfl
  rw [hD.limitSet_eq]
  constructor
  · intro h
    have h1 : kleinProjection v ∈ {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0} := by
      refine convexHull_min (fun x hx => hx.2) ?_ h
      exact (LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).toLinearMap).convex
    have h2 : kleinProjection v 2 = 0 := h1
    rw [hz, div_eq_zero_iff] at h2
    exact h2.resolve_right h0
  · intro h
    refine mem_convexHull_circle ?_ (by rw [hz, h, zero_div])
    have h1 : v 1 ^ 2 + v 2 ^ 2 < v 0 ^ 2 := upperSheet_subset_tube hv
    show (v 1 / v 0) ^ 2 + (v 2 / v 0) ^ 2 < 1
    rwa [div_pow, div_pow, ← add_div, div_lt_one (by positivity)]

/-- Vectors that the group identifies lie over one orbit, at one level. -/
theorem shadow_eq_and_level_eq {v u : Fin (3 + 1) → ℝ} (hv : v ∈ tube) (hu : u ∈ tube) {M : GL4}
    {g : PGL(2, ℝ)} (hM : Acts M g) {c : ℝ} (hc : c ≠ 0) (h : (M : Mat4) *ᵥ v = c • u) :
    shadow ⟨u, hu⟩ = g • shadow ⟨v, hv⟩ ∧ level u = level v := by
  have h1 := scale_smul_spaceVec ⟨v, hv⟩
  dsimp only at h1
  have h2 : u = (c⁻¹ * scale v) • spaceVec (g • shadow ⟨v, hv⟩) (level v) := by
    rw [← hM, mul_smul, ← mulVec_smul, h1, h, inv_smul_smul₀ hc]
  have h3 : c⁻¹ * scale v ≠ 0 := mul_ne_zero (inv_ne_zero hc) (scale_ne_zero hv)
  constructor
  · rw [← shadow_smul h3 (g • shadow ⟨v, hv⟩) (level v)]
    exact congrArg shadow (Subtype.ext h2)
  · rw [h2, level_smul h3]

/-- The vectors depend continuously on the point and the level. -/
theorem continuous_spaceVec {α : Type*} [TopologicalSpace α] {z : α → ℍ} {t : α → ℝ}
    (hz : Continuous z) (ht : Continuous t) : Continuous fun a => spaceVec (z a) (t a) := by
  have h1 := continuous_re.comp hz
  have h2 := continuous_im.comp hz
  have h3 : ∀ a, (z a).im ≠ 0 := fun a => (z a).im_pos.ne'
  have h4 := (h1.pow 2).add (h2.pow 2)
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact (h4.add continuous_const).div (h2.const_mul 4) fun a => mul_ne_zero four_ne_zero (h3 a)
  · exact (h4.sub continuous_const).div (h2.const_mul 4) fun a => mul_ne_zero four_ne_zero (h3 a)
  · exact h1.div h2 h3
  · exact ht

/-- The vectors over the plane with levels between `-1` and `1` lie in the cone. -/
theorem IsIdealPolygon.spaceVec_mem_kleinianCone [Finite ι] [Nonempty ι]
    (hD : D.IsIdealPolygon w) (z : ℍ) (t : Icc (-1 : ℝ) 1) :
    spaceVec z t ∈ kleinianCone (D.spaceGroup.subgroupOf (isometryGroup 3)) := by
  rw [hD.mem_kleinianCone_iff, ← one_smul ℝ (spaceVec z t), level_smul one_ne_zero]
  exact ⟨smul_spaceVec_mem_tube one_ne_zero z t, t.2⟩

variable (D) in
/-- The orbits of the group in space and its domain of discontinuity. -/
abbrev SpaceOrbits : Type :=
  Quot fun v u : kleinianCone (D.spaceGroup.subgroupOf (isometryGroup 3)) =>
    ∃ γ ∈ D.spaceGroup, ∃ c : ℝ, c ≠ 0 ∧ (γ : Mat4) *ᵥ v.1 = c • u.1

/-- **The quotient is the polygon times an interval.** -/
def IsIdealPolygon.quotHomeo [Finite ι] [Nonempty ι] (hD : D.IsIdealPolygon w) :
    D.SpaceOrbits ≃ₜ D.chamber × Icc (-1 : ℝ) 1 where
  toFun := Quot.lift (fun v => (D.fold (shadow ⟨v, ((hD.mem_kleinianCone_iff).1 v.2).1⟩),
      ⟨level v, ((hD.mem_kleinianCone_iff).1 v.2).2⟩)) (by
    rintro v u ⟨M, ⟨g, hg, hM⟩, c, hc, h⟩
    obtain ⟨h1, h2⟩ := shadow_eq_and_level_eq ((hD.mem_kleinianCone_iff).1 v.2).1
      ((hD.mem_kleinianCone_iff).1 u.2).1 hM hc h
    refine Prod.ext ?_ (Subtype.ext h2.symm)
    show D.fold _ = D.fold _
    rw [h1, D.fold_smul hg])
  invFun p := Quot.mk _ ⟨spaceVec p.1 p.2, hD.spaceVec_mem_kleinianCone p.1 p.2⟩
  left_inv := by
    rintro ⟨v⟩
    obtain ⟨g, hg, h⟩ := D.exists_fold_eq (shadow ⟨v, ((hD.mem_kleinianCone_iff).1 v.2).1⟩)
    obtain ⟨M, hM⟩ := hD.exists_acts hg
    refine (Quot.sound ⟨M, ⟨g, hg, hM⟩, scale v.1,
      scale_ne_zero ((hD.mem_kleinianCone_iff).1 v.2).1, ?_⟩).symm
    show (M : Mat4) *ᵥ v.1 = scale v.1 • spaceVec (D.fold _ : ℍ) (level v.1)
    rw [h, ← hM, ← mulVec_smul]
    exact congrArg _ (scale_smul_spaceVec ⟨v.1, _⟩).symm
  right_inv p := by
    refine Prod.ext ?_ (Subtype.ext (level_spaceVec p.1 p.2))
    show D.fold _ = p.1
    rw [shadow_spaceVec, D.fold_eq_self]
  continuous_toFun := by
    have h : Continuous fun v : kleinianCone (D.spaceGroup.subgroupOf (isometryGroup 3)) =>
        (⟨v, ((hD.mem_kleinianCone_iff).1 v.2).1⟩ : tube) :=
      continuous_subtype_val.subtype_mk _
    exact continuous_quot_lift _ ((D.continuous_fold.comp (continuous_shadow.comp h)).prodMk
      ((continuous_level.comp h).subtype_mk _))
  continuous_invFun := continuous_quot_mk.comp (Continuous.subtype_mk
    (continuous_spaceVec (continuous_subtype_val.comp continuous_fst)
      (continuous_subtype_val.comp continuous_snd)) _)

end DisjointMirrors

end ComplementaryLemmas.Pinching
