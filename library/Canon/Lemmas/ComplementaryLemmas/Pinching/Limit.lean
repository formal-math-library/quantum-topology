/-
The orbit of a reflection group of an ideal polygon accumulates at every point at infinity.
-/
import Canon.Lemmas.ComplementaryLemmas.Pinching.Space

/-!
# The limit set of an ideal polygon

The reflections in the sides of an ideal polygon generate a group of isometries of the plane whose
orbits accumulate at every point at infinity: a horofunction that is bounded on no infinite part of
the orbit would take a smallest value on it, the point at infinity would then be a vertex of the
polygon up to the group, and the translations around this vertex keep the horofunction.

## Main definitions and results

* `Pinching.horo`: the horofunctions of the half-plane.
* `Pinching.DisjointMirrors.exists_lt_dist_smul_base`: infinitely many points of the orbit lie in a
  horoball.
-/

open Set Topology UpperHalfPlane Matrix Hyperboloid
open scoped MatrixGroups

noncomputable section

namespace ComplementaryLemmas.Pinching

/-- The horofunction at the point at infinity with the homogeneous coordinates `x`, `y`. -/
def horo (x y : ℝ) (z : ℍ) : ℝ := ((y * z.re - x) ^ 2 + (y * z.im) ^ 2) / z.im

/-- The height of a point at infinity over a geodesic. -/
def Geodesic.endHeight (u : Geodesic) (x y : ℝ) : ℝ := u.a * x ^ 2 + 2 * u.b * x * y + u.d * y ^ 2

/-- The horofunction of a reflected point. -/
theorem horo_refl (u : Geodesic) (x y : ℝ) (z : ℍ) :
    horo x y (u.refl • z) = horo x y z + 2 * u.height z * u.endHeight x y := by
  have h0 := (u.one_add_pos z).ne'
  have hz := z.im_pos.ne'
  have e : ∀ w : ℍ, horo x y w =
      (y ^ 2 * (w.re ^ 2 + w.im ^ 2) - 2 * x * y * w.re + x ^ 2) / w.im := fun w => by
    rw [horo]
    ring
  obtain ⟨s, hs⟩ : ∃ s, s = z.im * u.height z := ⟨_, rfl⟩
  have hs' : u.height z = s / z.im := by rw [hs, mul_div_cancel_left₀ _ hz]
  rw [e, e, u.refl_sq, u.refl_re, u.refl_im, ← hs, hs', Geodesic.endHeight]
  rw [← hs] at h0
  generalize hN : 1 + 2 * u.a * s = N at h0 ⊢
  field_simp
  linear_combination -x ^ 2 * hN

/-- The horofunction of a reflected point is a horofunction at the reflected point at infinity. -/
theorem horo_refl' (u : Geodesic) (x y : ℝ) (z : ℍ) :
    horo x y (u.refl • z) = horo (u.b * x + u.d * y) (-(u.a * x + u.b * y)) z := by
  have hz := z.im_pos.ne'
  rw [horo_refl, horo, horo, Geodesic.height, Geodesic.endHeight]
  field_simp
  linear_combination ((y * z.re - x) ^ 2 + (y * z.im) ^ 2) * -u.normal

namespace DisjointMirrors

/-- The mirrors are the sides of a polygon with all its vertices at infinity, which contains the
base point: a point at infinity on the positive sides of all mirrors is an end of two of them. -/
structure IsIdealPolygon {ι : Type*} (D : DisjointMirrors PGL(2, ℝ) ℍ ι) (w : ι → Geodesic) : Prop
    extends D.AreGeodesics w where
  exists_endHeight_eq_zero : ∀ x y : ℝ, (x, y) ≠ 0 → (∀ i, 0 ≤ (w i).endHeight x y) →
    ∃ i j, i ≠ j ∧ (w i).endHeight x y = 0 ∧ (w j).endHeight x y = 0
  base_eq : D.base = basePoint

variable {ι : Type*} {D : DisjointMirrors PGL(2, ℝ) ℍ ι} {w : ι → Geodesic}

/-- The horofunctions are permuted by the group. -/
theorem AreGeodesics.exists_horo_smul (hD : D.AreGeodesics w) {g : PGL(2, ℝ)} (hg : g ∈ D.group)
    {x y : ℝ} (h : (x, y) ≠ 0) :
    ∃ x' y', (x', y') ≠ (0 : ℝ × ℝ) ∧ ∀ z, horo x y (g • z) = horo x' y' z := by
  have refl : ∀ i, ∀ x y : ℝ, (x, y) ≠ 0 →
      ∃ x' y', (x', y') ≠ (0 : ℝ × ℝ) ∧ ∀ z, horo x y (D.refl i • z) = horo x' y' z := by
    intro i x y h
    refine ⟨(w i).b * x + (w i).d * y, -((w i).a * x + (w i).b * y), fun h0 => h ?_, fun z => by
      rw [hD.refl_eq, horo_refl']⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj h0
    have hn := (w i).normal
    refine Prod.ext ?_ ?_
    · show x = 0
      linear_combination (w i).b * h1 + (w i).d * h2 - x * hn
    · show y = 0
      linear_combination -(w i).a * h1 - (w i).b * h2 - y * hn
  induction hg using Subgroup.closure_induction'' generalizing x y with
  | mem g hg =>
    obtain ⟨i, rfl⟩ := hg
    exact refl i x y h
  | inv_mem g hg =>
    obtain ⟨i, rfl⟩ := hg
    rw [inv_eq_of_mul_eq_one_right (D.refl_mul_refl i)]
    exact refl i x y h
  | one => exact ⟨x, y, h, fun z => by rw [one_smul]⟩
  | mul g k _ _ hg hk =>
    obtain ⟨x₁, y₁, h₁, e₁⟩ := hg h
    obtain ⟨x₂, y₂, h₂, e₂⟩ := hk h₁
    exact ⟨x₂, y₂, h₂, fun z => by rw [mul_smul, e₁, e₂]⟩

/-- **Far away points of the orbit** lie in a horoball at each point at infinity. -/
theorem IsIdealPolygon.exists_lt_dist_smul_base [Finite ι] (hD : D.IsIdealPolygon w) {x y : ℝ}
    (h : (x, y) ≠ 0) (R : ℝ) : ∃ g ∈ D.group, R < dist (g • D.base) D.base ∧
      horo x y (g • D.base) ≤ horo x y D.base := by
  by_contra! hR
  set T := {g : PGL(2, ℝ) | g ∈ D.group ∧ horo x y (g • D.base) ≤ horo x y D.base}
  have hT : T.Finite := (D.finite_smul_base_mem D.base R).subset fun g hg =>
    ⟨hg.1, not_lt.1 fun h1 => (hR g hg.1 h1).not_ge hg.2⟩
  obtain ⟨g, hg, hmin⟩ := exists_min_image T (fun g => horo x y (g • D.base)) hT
    ⟨1, one_mem _, by rw [one_smul]⟩
  have hmin' : ∀ k ∈ D.group, horo x y (g • D.base) ≤ horo x y (k • D.base) := fun k hk => by
    rcases le_or_gt (horo x y (k • D.base)) (horo x y D.base) with h1 | h1
    · exact hmin k ⟨hk, h1⟩
    · exact hg.2.trans h1.le
  obtain ⟨x', y', h', e'⟩ := hD.exists_horo_smul hg.1 h
  obtain ⟨i, j, hij, hi, hj⟩ := hD.exists_endHeight_eq_zero x' y' h' fun i => by
    have h1 := hmin' (g * D.refl i) (mul_mem hg.1 (D.refl_mem_group i))
    rw [mul_smul, e', e', hD.refl_eq, horo_refl, ← hD.height_eq] at h1
    exact (mul_nonneg_iff_of_pos_left (mul_pos two_pos (D.height_base_pos i))).1 (by linarith)
  have hfix : ∀ k, (w k).endHeight x' y' = 0 → ∀ z, horo x' y' (D.refl k • z) = horo x' y' z :=
    fun k hk z => by rw [hD.refl_eq, horo_refl, hk, mul_zero, add_zero]
  have hpow : ∀ n : ℕ, ∀ z, horo x' y' ((D.refl j * D.refl i) ^ n • z) = horo x' y' z := by
    intro n
    induction n with
    | zero => exact fun z => by rw [pow_zero, one_smul]
    | succ n ih => exact fun z => by rw [pow_succ, mul_smul, ih, mul_smul, hfix j hj, hfix i hi]
  refine infinite_of_injective_forall_mem (s := T)
    (f := fun n : ℕ => g * (D.refl j * D.refl i) ^ n) (fun m n hmn => ?_) (fun n => ⟨?_, ?_⟩) hT
  · have h1 : ¬ IsOfFinOrder (D.refl j * D.refl i) := fun h1 => by
      obtain ⟨n, hn, h2⟩ := h1.exists_pow_eq_one
      exact D.refl_mul_refl_pow_ne_one hij hn.ne' h2
    exact injective_pow_iff_not_isOfFinOrder.2 h1 (mul_left_cancel hmn)
  · exact mul_mem hg.1 (pow_mem (mul_mem (D.refl_mem_group j) (D.refl_mem_group i)) n)
  · rw [mul_smul, e', hpow, ← e']
    exact hg.2

end DisjointMirrors

/-- The base point of the cone of space. -/
theorem spaceVec_basePoint (t : ℝ) : spaceVec basePoint t = ![1, 0, 0, t] := by
  have h1 : basePoint.re = 0 := by simp [basePoint, UpperHalfPlane.re]
  have h2 : basePoint.im = 2 := by simp [basePoint, UpperHalfPlane.im]
  rw [spaceVec, h1, h2]
  norm_num

/-- The base vector of space. -/
theorem spaceVec_basePoint_zero : spaceVec basePoint 0 = Pi.single 0 1 := by
  rw [spaceVec_basePoint]
  ext i
  fin_cases i <;> rfl

/-- The first coordinate of a point of the plane is the hyperbolic cosine of its distance from the
base point. -/
theorem spaceVec_zero_eq (z : ℍ) : spaceVec z 0 0 = Real.cosh (dist z basePoint) := by
  have h := minkowskiForm_spaceVec z basePoint 0 0
  rw [spaceVec_basePoint, minkowskiForm_eq] at h
  simp only [cons_val] at h
  linarith

/-- The distance in the projective model, by the Minkowski form. -/
theorem dist_kleinProjection_sq_le {p q : Fin (3 + 1) → ℝ} (hp : 0 < p 0) (hq : 0 < q 0)
    (hpp : minkowskiForm p p ≤ 0) (hqq : minkowskiForm q q ≤ 0) :
    dist (kleinProjection p) (kleinProjection q) ^ 2 ≤ -(2 * minkowskiForm p q) / (p 0 * q 0) := by
  rw [minkowskiForm_eq] at hpp hqq ⊢
  have e : dist (kleinProjection p) (kleinProjection q) ^ 2 = (p 1 / p 0 - q 1 / q 0) ^ 2 +
      (p 2 / p 0 - q 2 / q 0) ^ 2 + (p 3 / p 0 - q 3 / q 0) ^ 2 := by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
    simp only [Real.dist_eq, sq_abs]
    rfl
  have h1 : (p 1 / p 0) ^ 2 + (p 2 / p 0) ^ 2 + (p 3 / p 0) ^ 2 ≤ 1 := by
    rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, div_le_one (by positivity)]
    linarith
  have h2 : (q 1 / q 0) ^ 2 + (q 2 / q 0) ^ 2 + (q 3 / q 0) ^ 2 ≤ 1 := by
    rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, div_le_one (by positivity)]
    linarith
  have h3 : -(2 * (-(p 0 * q 0) + (p 1 * q 1 + p 2 * q 2 + p 3 * q 3))) / (p 0 * q 0) =
      2 - 2 * (p 1 / p 0 * (q 1 / q 0) + p 2 / p 0 * (q 2 / q 0) + p 3 / p 0 * (q 3 / q 0)) := by
    field_simp
    ring
  rw [e, h3]
  linarith

/-- The horofunctions by the Minkowski form. -/
theorem horo_eq (x y : ℝ) (z : ℍ) : horo x y z = -minkowskiForm (spaceVec z 0)
    ![(x ^ 2 + 4 * y ^ 2) / 2, (x ^ 2 - 4 * y ^ 2) / 2, 2 * x * y, 0] := by
  have hz := z.im_pos.ne'
  rw [minkowskiForm_eq, horo]
  simp only [spaceVec, cons_val]
  field_simp
  ring

/-- Every point of the circle has homogeneous coordinates. -/
theorem exists_homogeneous {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) : ∃ x y : ℝ,
    (x ^ 2 + 4 * y ^ 2) / 2 = 1 ∧ (x ^ 2 - 4 * y ^ 2) / 2 = a ∧ 2 * x * y = b := by
  have h1 : 0 ≤ 1 + a := by nlinarith [sq_nonneg b]
  have h2 : 0 ≤ 1 - a := by nlinarith [sq_nonneg b]
  have h3 := Real.sq_sqrt h1
  have h4 := Real.sq_sqrt h2
  have h5 : √(1 + a) * √(1 - a) = |b| := by
    rw [← Real.sqrt_mul h1, ← Real.sqrt_sq_eq_abs]
    congr 1
    linarith
  rcases abs_choice b with h6 | h6
  · exact ⟨√(1 + a), √(1 - a) / 2, by linarith, by linarith, by linarith⟩
  · exact ⟨-√(1 + a), √(1 - a) / 2, by linarith, by linarith, by linarith⟩

namespace DisjointMirrors

variable {ι : Type*} {D : DisjointMirrors PGL(2, ℝ) ℍ ι} {w : ι → Geodesic}

/-- The orbit of the base point in the projective model accumulates at every point of the circle at
infinity. -/
theorem IsIdealPolygon.exists_dist_lt [Finite ι] [Nonempty ι] (hD : D.IsIdealPolygon w)
    {u : Fin (3 + 1) → ℝ} (h0 : u 0 = 1) (hu : u 1 ^ 2 + u 2 ^ 2 = 1) (h3 : u 3 = 0) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ M ∈ D.spaceGroup, 0 < (GeneralLinearGroup.det M : ℝ) ∧
      dist (kleinProjection ((M : Mat4) *ᵥ spaceVec basePoint 0)) (kleinProjection u) < δ := by
  obtain ⟨x, y, e0, e1, e2⟩ := exists_homogeneous hu
  have hxy : (x, y) ≠ 0 := fun h => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    norm_num at e0
  have hhoro : ∀ z, horo x y z = -minkowskiForm (spaceVec z 0) u := fun z => by
    rw [horo_eq, e0, e1, e2]
    congr 2
    ext i
    fin_cases i
    exacts [h0.symm, rfl, rfl, h3.symm]
  have hself : ∀ z, minkowskiForm (spaceVec z 0) (spaceVec z 0) ≤ 0 := fun z => by
    rw [minkowskiForm_spaceVec, dist_self, Real.cosh_zero]
    norm_num
  have huu : minkowskiForm u u ≤ 0 := by
    rw [minkowskiForm_eq, h0, h3]
    linarith
  let i : ι := Classical.arbitrary ι
  set K := Real.cosh (dist (D.refl i • basePoint) basePoint)
  set C := horo x y basePoint
  obtain ⟨N, hN0, hN⟩ : ∃ N : ℝ, 0 < N ∧ ∀ p : ℝ, N < p →
      2 * C / p < (δ / 2) ^ 2 ∧ 2 * K / p < (δ / 2) ^ 2 := by
    refine ⟨max 1 (max (2 * C / (δ / 2) ^ 2) (2 * K / (δ / 2) ^ 2)), by positivity, fun p hp => ?_⟩
    obtain ⟨hp1, hp2⟩ := max_lt_iff.1 hp
    obtain ⟨hp2, hp3⟩ := max_lt_iff.1 hp2
    have hp0 : 0 < p := zero_lt_one.trans hp1
    have hδ2 : 0 < (δ / 2) ^ 2 := by positivity
    rw [div_lt_iff₀ hδ2] at hp2 hp3
    exact ⟨(div_lt_iff₀ hp0).2 (by linarith), (div_lt_iff₀ hp0).2 (by linarith)⟩
  obtain ⟨g, hg, hdist, hle⟩ := hD.exists_lt_dist_smul_base hxy (2 * N)
  rw [hD.base_eq] at hdist hle
  have hp : N < spaceVec (g • basePoint) 0 0 := by
    rw [spaceVec_zero_eq, Real.cosh_eq]
    have h1 := Real.add_one_le_exp (dist (g • basePoint) basePoint)
    have h2 := Real.exp_pos (-dist (g • basePoint) basePoint)
    linarith
  obtain ⟨M, hM⟩ := hD.exists_acts hg
  have hMu : dist (kleinProjection ((M : Mat4) *ᵥ spaceVec basePoint 0)) (kleinProjection u) <
      δ / 2 := by
    refine lt_of_pow_lt_pow_left₀ 2 (half_pos hδ).le ?_
    rw [hM]
    refine (dist_kleinProjection_sq_le (spaceVec_zero_pos _ _) (h0 ▸ one_pos) (hself _)
      huu).trans_lt (lt_of_le_of_lt ?_ (hN _ hp).1)
    rw [h0, mul_one, ← mul_neg, ← hhoro]
    exact div_le_div_of_nonneg_right (by linarith) (hN0.trans hp).le
  rcases lt_or_ge 0 (GeneralLinearGroup.det M : ℝ) with hdet | hdet
  · exact ⟨M, ⟨g, hg, hM⟩, hdet, hMu.trans (half_lt_self hδ)⟩
  · have hR : Acts (spaceRefl (w i)) (D.refl i) := hD.refl_eq i ▸ acts_spaceRefl (w i)
    refine ⟨M * spaceRefl (w i), ⟨_, mul_mem hg (D.refl_mem_group i), hM.mul hR⟩, ?_, ?_⟩
    · rw [map_mul, Units.val_mul, det_spaceRefl]
      have := (GeneralLinearGroup.det M).ne_zero
      have := lt_of_le_of_ne hdet this
      linarith
    · have h1 : dist
          (kleinProjection (((M * spaceRefl (w i) : GL4) : Mat4) *ᵥ spaceVec basePoint 0))
          (kleinProjection ((M : Mat4) *ᵥ spaceVec basePoint 0)) < δ / 2 := by
        refine lt_of_pow_lt_pow_left₀ 2 (half_pos hδ).le ?_
        rw [hM.mul hR, hM]
        refine (dist_kleinProjection_sq_le (spaceVec_zero_pos _ _) (spaceVec_zero_pos _ _) (hself _)
          (hself _)).trans_lt (lt_of_le_of_lt ?_ (hN _ hp).2)
        rw [minkowskiForm_spaceVec, mul_smul, D.dist_smul hg, mul_zero, zero_sub, mul_neg, neg_neg]
        refine div_le_div_of_nonneg_left ?_ (hN0.trans hp) ?_
        · exact (mul_pos two_pos (Real.cosh_pos _)).le
        · rw [spaceVec_zero_eq (g • D.refl i • basePoint)]
          exact le_mul_of_one_le_left (hN0.trans hp).le (Real.one_le_cosh _)
      have h2 := dist_triangle (kleinProjection
        (((M * spaceRefl (w i) : GL4) : Mat4) *ᵥ spaceVec basePoint 0))
        (kleinProjection ((M : Mat4) *ᵥ spaceVec basePoint 0)) (kleinProjection u)
      linarith

/-- **The limit set is the circle at infinity of the plane.** -/
theorem IsIdealPolygon.limitSet_eq [Finite ι] [Nonempty ι] (hD : D.IsIdealPolygon w) :
    limitSet (D.spaceGroup.subgroupOf (isometryGroup 3)) =
      {x | x ∈ Metric.sphere 0 1 ∧ x 2 = 0} := by
  refine Set.ext fun x => and_congr_right fun hx => ?_
  constructor
  · intro h
    refine closure_minimal (s := range _) (t := {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0}) ?_
      (isClosed_eq (by fun_prop) continuous_const) h
    rintro _ ⟨γ, rfl⟩
    obtain ⟨g, -, hg⟩ := γ.2
    have h1 := hg basePoint 0
    rw [spaceVec_basePoint_zero] at h1
    exact (congrArg (fun v => kleinProjection v 2) h1).trans (zero_div _)
  · intro h
    refine Metric.mem_closure_range_iff.2 fun δ hδ => ?_
    have hnorm : x 0 ^ 2 + x 1 ^ 2 = 1 := by
      have h1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
      have h2 := EuclideanSpace.norm_sq_eq x
      rw [h1, Fin.sum_univ_three, h] at h2
      simpa using h2.symm
    obtain ⟨M, hM, hdet, hlt⟩ := hD.exists_dist_lt (u := ![1, x 0, x 1, 0]) rfl hnorm rfl hδ
    have hu : kleinProjection (![1, x 0, x 1, 0] : Fin (3 + 1) → ℝ) = x := by
      ext i
      fin_cases i
      · exact div_one _
      · exact div_one _
      · exact (div_one _).trans h.symm
    rw [hu, dist_comm, spaceVec_basePoint_zero] at hlt
    exact ⟨⟨⟨M, mulVec_mem_upperSheet_iff hM, hdet⟩, hM⟩, hlt⟩

end DisjointMirrors

end ComplementaryLemmas.Pinching
