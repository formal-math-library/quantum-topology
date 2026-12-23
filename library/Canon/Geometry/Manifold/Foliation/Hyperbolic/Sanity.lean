import Canon.Geometry.Manifold.Foliation.Hyperbolic

/-!
# Tests for the local isometries of hyperbolic space

In dimension `0` every homeomorphism between open subsets is a local isometry; a homeomorphism in
the group of isometries is a local isometry; on the hyperbolic line `H¹` the Lorentz boost is an
isometry, hence a local isometry, and the doubling `(cosh t, sinh t) ↦ (cosh 2t, sinh 2t)` is a
homeomorphism that is not a local isometry.
-/

namespace LocalIsometriesSanity

open Set Filter Topology

lemma coe_signType_neg : ((SignType.neg : SignType) : ℝ) = -1 := rfl

/-- The boost `(x₀, x₁) ↦ (5/4 x₀ + 3/4 x₁, 3/4 x₀ + 5/4 x₁)` of `H¹`. -/
noncomputable def boost : Equiv.Perm (SpaceForm.quadricSheet .neg 1) :=
  have mem : ∀ x : Fin 2 → ℝ, x ∈ SpaceForm.quadricSheet .neg 1 ↔
      x 0 ^ 2 - x 1 ^ 2 = 1 ∧ 0 < x 0 := fun x => by
    simp only [SpaceForm.quadricSheet, Set.mem_ofPred_eq, Fin.sum_univ_one, Fin.succ_zero_eq_one,
      coe_signType_neg]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, h2 (by decide)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, fun _ => h2⟩
  have pos : ∀ x : SpaceForm.quadricSheet .neg 1, |x.1 1| < x.1 0 := fun x => by
    obtain ⟨h1, h2⟩ := (mem x.1).1 x.2
    exact abs_lt.2 ⟨by nlinarith, by nlinarith⟩
  { toFun := fun x => ⟨![5 / 4 * x.1 0 + 3 / 4 * x.1 1, 3 / 4 * x.1 0 + 5 / 4 * x.1 1], (mem _).2
      ⟨by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith [(mem x.1).1 x.2],
        by simp only [Matrix.cons_val_zero]; linarith [abs_lt.1 (pos x)]⟩⟩
    invFun := fun x => ⟨![5 / 4 * x.1 0 - 3 / 4 * x.1 1, -(3 / 4) * x.1 0 + 5 / 4 * x.1 1],
      (mem _).2
        ⟨by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith [(mem x.1).1 x.2],
          by simp only [Matrix.cons_val_zero]; linarith [abs_lt.1 (pos x)]⟩⟩
    left_inv := fun x => Subtype.ext (funext fun i => by fin_cases i <;> simp <;> ring)
    right_inv := fun x => Subtype.ext (funext fun i => by fin_cases i <;> simp <;> ring) }

/-- The Lorentz boost with `cosh t = 5/4` is an isometry of `H¹` (it is not a
Euclidean isometry of `ℝ²`). -/
theorem boost_mem_isometryGroup :
    boost ∈ SpaceForm.isometryGroup 1 := by
  intro x y
  simp [SpaceForm.metricForm, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two, boost]
  ring

/-- `H⁰` is a point, so every partial homeomorphism of it is a local isometry. -/
theorem mem_localIsometries_zero (e : OpenPartialHomeomorph (SpaceForm.quadricSheet .neg 0)
    (SpaceForm.quadricSheet .neg 0)) : e ∈ SpaceForm.localIsometries 0 := by
  have one : ∀ x : SpaceForm.quadricSheet .neg 0, x.1 0 = 1 := fun x => by
    have hx := x.2
    simp only [SpaceForm.quadricSheet, Set.mem_ofPred_eq, Finset.univ_eq_empty, Finset.sum_empty,
      mul_zero, add_zero] at hx
    have h2 := hx.2 (by decide)
    nlinarith [hx.1]
  have : Subsingleton (SpaceForm.quadricSheet .neg 0) :=
    ⟨fun x y => Subtype.ext (funext fun i => by fin_cases i; exact (one x).trans (one y).symm)⟩
  exact mem_groupoid_of_pregroupoid.2
    ⟨⟨e.continuousOn, fun _ _ => ⟨univ, univ_mem, fun y _ z _ => by
        rw [Subsingleton.elim (e y) y, Subsingleton.elim (e z) z]⟩⟩,
      ⟨e.continuousOn_symm, fun _ _ => ⟨univ, univ_mem, fun y _ z _ => by
        rw [Subsingleton.elim (e.symm y) y, Subsingleton.elim (e.symm z) z]⟩⟩⟩

/-- Membership in `H¹`: `x₀² - x₁² = 1`, `x₀ > 0`. -/
lemma mem_quadricSheet_one (x : Fin 2 → ℝ) :
    x ∈ SpaceForm.quadricSheet .neg 1 ↔ x 0 ^ 2 - x 1 ^ 2 = 1 ∧ 0 < x 0 := by
  simp only [SpaceForm.quadricSheet, Set.mem_ofPred_eq, Fin.sum_univ_one, Fin.succ_zero_eq_one,
    coe_signType_neg]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, h2 (by decide)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, fun _ => h2⟩

/-- The Lorentz form on `ℝ²`: `Q(v) = -v₀² + v₁²`. -/
lemma metricForm_one (v : Fin 2 → ℝ) : SpaceForm.metricForm .neg 1 v = -v 0 ^ 2 + v 1 ^ 2 := by
  simp [SpaceForm.metricForm, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two]
  ring

/-- The coordinates of `H¹ ⊆ ℝ²` are continuous. -/
lemma continuous_coord (i : Fin 2) :
    Continuous fun a : SpaceForm.quadricSheet .neg 1 => (a : Fin 2 → ℝ) i :=
  (continuous_apply i).comp continuous_subtype_val

/-- A homeomorphism of `Hᵏ` in `isometryGroup k` is a local isometry. -/
theorem mem_localIsometries_of_mem_isometryGroup {k : ℕ}
    (g : SpaceForm.quadricSheet .neg k ≃ₜ SpaceForm.quadricSheet .neg k)
    (hg : g.toEquiv ∈ SpaceForm.isometryGroup k) :
    g.toOpenPartialHomeomorph ∈ SpaceForm.localIsometries k :=
  mem_groupoid_of_pregroupoid.2
    ⟨⟨g.continuous.continuousOn, fun _ _ => ⟨univ, univ_mem, fun y _ z _ => hg y z⟩⟩,
      ⟨g.symm.continuous.continuousOn, fun _ _ => ⟨univ, univ_mem, fun y _ z _ =>
        (SpaceForm.isometryGroup k).inv_mem hg y z⟩⟩⟩

/-- The boost as a homeomorphism of `H¹`. -/
noncomputable def boostHomeomorph : SpaceForm.quadricSheet .neg 1 ≃ₜ SpaceForm.quadricSheet .neg 1 where
  toEquiv := boost
  continuous_toFun := continuous_induced_rng.2 (continuous_pi fun i => by
    have h0 := continuous_coord 0
    have h1 := continuous_coord 1
    fin_cases i
    · exact (continuous_const.mul h0).add (continuous_const.mul h1)
    · exact (continuous_const.mul h0).add (continuous_const.mul h1))
  continuous_invFun := continuous_induced_rng.2 (continuous_pi fun i => by
    have h0 := continuous_coord 0
    have h1 := continuous_coord 1
    fin_cases i
    · exact (continuous_const.mul h0).sub (continuous_const.mul h1)
    · exact (continuous_const.mul h0).add (continuous_const.mul h1))

/-- The boost, an element of `isometryGroup 1`, lies in the structure groupoid
`localIsometries 1` of the local isometries of `H¹`. -/
theorem boost_mem_localIsometries :
    boostHomeomorph.toOpenPartialHomeomorph ∈ SpaceForm.localIsometries 1 :=
  mem_localIsometries_of_mem_isometryGroup boostHomeomorph boost_mem_isometryGroup

/-- The point `(cosh s, sinh s)` of `H¹`. -/
noncomputable def hpt (s : ℝ) : SpaceForm.quadricSheet .neg 1 :=
  ⟨![Real.cosh s, Real.sinh s], (mem_quadricSheet_one _).2
    ⟨by simp [Real.cosh_sq_sub_sinh_sq s], by simp [Real.cosh_pos s]⟩⟩

/-- `s ↦ (cosh s, sinh s)` is continuous. -/
lemma continuous_hpt : Continuous hpt :=
  Continuous.subtype_mk (continuous_pi fun i => by
    fin_cases i
    · simp [Real.continuous_cosh]
    · simp [Real.continuous_sinh]) _

/-- The doubling `(cosh t, sinh t) ↦ (cosh 2t, sinh 2t)` of `H¹`, i.e.
`(x₀, x₁) ↦ (x₀² + x₁², 2 x₀ x₁)`, with inverse `(x₀, x₁) ↦ (c, x₁ / 2c)`, `c = √((x₀ + 1) / 2)`. -/
noncomputable def doubling : SpaceForm.quadricSheet .neg 1 ≃ₜ SpaceForm.quadricSheet .neg 1 where
  toFun x := ⟨![x.1 0 ^ 2 + x.1 1 ^ 2, 2 * x.1 0 * x.1 1], (mem_quadricSheet_one _).2 (by
    obtain ⟨h1, h2⟩ := (mem_quadricSheet_one _).1 x.2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by linear_combination (x.1 0 ^ 2 - x.1 1 ^ 2 + 1) * h1,
      add_pos_of_pos_of_nonneg (pow_pos h2 2) (sq_nonneg _)⟩)⟩
  invFun x := ⟨![√((x.1 0 + 1) / 2), x.1 1 / (2 * √((x.1 0 + 1) / 2))], (mem_quadricSheet_one _).2 (by
    obtain ⟨h1, h2⟩ := (mem_quadricSheet_one _).1 x.2
    have hc2 : √((x.1 0 + 1) / 2) ^ 2 = (x.1 0 + 1) / 2 := Real.sq_sqrt (by linarith)
    have hc : 0 < √((x.1 0 + 1) / 2) := Real.sqrt_pos.2 (by linarith)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨?_, hc⟩
    rw [div_pow, mul_pow, hc2]
    field_simp
    linear_combination h1)⟩
  left_inv x := by
    obtain ⟨h1, h2⟩ := (mem_quadricSheet_one _).1 x.2
    have hs : √((x.1 0 ^ 2 + x.1 1 ^ 2 + 1) / 2) = x.1 0 := by
      rw [show (x.1 0 ^ 2 + x.1 1 ^ 2 + 1) / 2 = x.1 0 ^ 2 by linear_combination (-1 / 2) * h1]
      exact Real.sqrt_sq h2.le
    refine Subtype.ext (funext fun i => ?_)
    fin_cases i
    · simp [hs]
    · simp [hs]
      field_simp
  right_inv x := by
    obtain ⟨h1, h2⟩ := (mem_quadricSheet_one _).1 x.2
    have hc2 : √((x.1 0 + 1) / 2) ^ 2 = (x.1 0 + 1) / 2 := Real.sq_sqrt (by linarith)
    have hc : 0 < √((x.1 0 + 1) / 2) := Real.sqrt_pos.2 (by linarith)
    refine Subtype.ext (funext fun i => ?_)
    fin_cases i
    · show √((x.1 0 + 1) / 2) ^ 2 + (x.1 1 / (2 * √((x.1 0 + 1) / 2))) ^ 2 = x.1 0
      rw [div_pow, mul_pow, hc2]
      field_simp
      linear_combination (-1) * h1
    · show 2 * √((x.1 0 + 1) / 2) * (x.1 1 / (2 * √((x.1 0 + 1) / 2))) = x.1 1
      field_simp
  continuous_toFun := continuous_induced_rng.2 (continuous_pi fun i => by
    have h0 := continuous_coord 0
    have h1 := continuous_coord 1
    fin_cases i
    · show Continuous fun a : SpaceForm.quadricSheet .neg 1 => a.1 0 ^ 2 + a.1 1 ^ 2
      exact (h0.pow 2).add (h1.pow 2)
    · show Continuous fun a : SpaceForm.quadricSheet .neg 1 => 2 * a.1 0 * a.1 1
      exact (continuous_const.mul h0).mul h1)
  continuous_invFun := continuous_induced_rng.2 (continuous_pi fun i => by
    have h0 := continuous_coord 0
    have h1 := continuous_coord 1
    fin_cases i
    · show Continuous fun a : SpaceForm.quadricSheet .neg 1 => √((a.1 0 + 1) / 2)
      exact ((h0.add continuous_const).div_const 2).sqrt
    · show Continuous fun a : SpaceForm.quadricSheet .neg 1 => a.1 1 / (2 * √((a.1 0 + 1) / 2))
      refine h1.div (continuous_const.mul ((h0.add continuous_const).div_const 2).sqrt)
        fun x => ?_
      have := ((mem_quadricSheet_one _).1 x.2).2
      have : 0 < √((x.1 0 + 1) / 2) := Real.sqrt_pos.2 (by linarith)
      positivity)

/-- The doubling `(cosh t, sinh t) ↦ (cosh 2t, sinh 2t)` is a homeomorphism of `H¹`
that is not a local isometry: near `t = 0` it sends `Q(x - y) = 2 (cosh s - 1)` to `4 sinh² s`. -/
theorem doubling_not_mem_localIsometries :
    doubling.toOpenPartialHomeomorph ∉ SpaceForm.localIsometries 1 := by
  intro h
  obtain ⟨V, hV, hfV⟩ := (mem_groupoid_of_pregroupoid.1 h).1.2 (hpt 0) (mem_univ _)
  have hev : ∀ᶠ s in 𝓝[≠] (0 : ℝ), hpt s ∈ V ∧ s ≠ 0 :=
    (((continuous_hpt.tendsto 0).eventually hV).filter_mono nhdsWithin_le_nhds).and
      self_mem_nhdsWithin
  obtain ⟨s, hsV, hs⟩ := hev.exists
  have key := hfV (hpt s) ⟨hsV, mem_univ _⟩ (hpt 0) ⟨mem_of_mem_nhds hV, mem_univ _⟩
  have hcs := Real.cosh_sq_sub_sinh_sq s
  have hc := Real.cosh_pos s
  rw [metricForm_one, metricForm_one] at key
  simp [doubling, hpt] at key
  have h1 : (Real.cosh s - 1) * (2 * Real.cosh s + 1) = 0 := by nlinarith
  have h2 : Real.cosh s = 1 := by
    rcases mul_eq_zero.1 h1 with h | h <;> [linarith; linarith]
  have h3 : Real.sinh s = 0 := by nlinarith
  exact hs (Real.sinh_eq_zero.1 h3)

end LocalIsometriesSanity
