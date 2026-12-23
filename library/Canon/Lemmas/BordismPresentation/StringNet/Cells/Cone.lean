import Canon.Lemmas.BordismPresentation.StringNet.Cells.Rim
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.Twist
import Canon.Lemmas.BordismPresentation.StringNet.Local.StarOrder
import Canon.Lemmas.BordismPresentation.StringNet.Value.Pieces

/-!
# Cone coordinates at a part of the rim

The triangle on the unit interval with its apex at the centre of the square is carried into the
square by the cone, with apex a point `q` inside, over the part `[a, b]` of the times of the rim,
the time linear along the interval.  This is piecewise affine with positive determinants.
-/

namespace BordismPresentation.StringNets

open Set BordismPresentation.StringNet

/-- The triangle on the interval from `0` to `1` with apex the centre of the square, without its
apex and its other two sides. -/
def coneTriangle : Set ℂ :=
  {z | 0 ≤ z.im ∧ z.im < z.re ∧ z.im < 1 - z.re}

/-- The time along the interval of the ray from the apex through a point of the triangle. -/
noncomputable def coneTime (z : ℂ) : ℝ :=
  (z.re - z.im) / (1 - 2 * z.im)

/-- The cone over the times from `a` to `b` of the rim. -/
noncomputable def rimCone (q : ℂ) (a b : ℝ) (z : ℂ) : ℂ :=
  q + (1 - 2 * z.im) • (rim (a + (b - a) * coneTime z) - q)

/-- The rays through points of the triangle end inside the interval. -/
theorem coneTime_mem {z : ℂ} (hz : z ∈ coneTriangle) : coneTime z ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h0, h1, h2⟩ := hz
  have hd : 0 < 1 - 2 * z.im := by linarith
  exact ⟨div_pos (by linarith) hd, (div_lt_one hd).2 (by linarith)⟩

/-- On the interval the cone is the rim. -/
theorem rimCone_real (q : ℂ) (a b x : ℝ) : rimCone q a b x = rim (a + (b - a) * x) := by
  simp [rimCone, coneTime]

/-- The times used by the cone. -/
theorem cone_time_mem {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) {z : ℂ}
    (hz : z ∈ coneTriangle) : a + (b - a) * coneTime z ∈ Ioo a b ∧
      a + (b - a) * coneTime z ∈ Ico (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := coneTime_mem hz
  have : 0 < (b - a) * coneTime z := mul_pos (sub_pos.2 hab) h0
  have : (b - a) * coneTime z < b - a := mul_lt_of_lt_one_right (sub_pos.2 hab) h1
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The points of the rim are frontier points of the square. -/
theorem rim_mem_frontier {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : rim t ∈ frontier unitSquare := by
  obtain ⟨h1, h2⟩ := rim_mem ht
  refine ⟨subset_closure h1, fun h => h2 ?_⟩
  rwa [interior_unitSquare] at h

/-- The cone maps the triangle into the square, and the part above the interval inside it. -/
theorem rimCone_mem {q : ℂ} (hq : q ∈ openUnitSquare) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) {z : ℂ}
    (hz : z ∈ coneTriangle) :
    rimCone q a b z ∈ unitSquare ∧ (0 < z.im → rimCone q a b z ∈ openUnitSquare) := by
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, -⟩ :=
    rim_mem (Ico_subset_Icc_self (cone_time_mem ha hab hb hz).2)
  obtain ⟨z0, z1, z2⟩ := hz
  obtain ⟨⟨q1, q2⟩, q3, q4⟩ := hq
  set p := rim (a + (b - a) * coneTime z)
  have hr : (rimCone q a b z).re = q.re + (1 - 2 * z.im) * (p.re - q.re) := by
    simp [rimCone, p]
  have hi : (rimCone q a b z).im = q.im + (1 - 2 * z.im) * (p.im - q.im) := by
    simp [rimCone, p]
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, fun hz' => ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩ <;>
    simp only [hr, hi] <;> nlinarith

/-- Cones over different rays or with different heights have different values. -/
theorem rimCone_eq_rimCone {q : ℂ} (hq : q ∈ openUnitSquare) {a b a' b' : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ 1) (ha' : 0 ≤ a')
    (hab' : a' < b') (hb' : b' ≤ 1) {z z' : ℂ} (hz : z ∈ coneTriangle) (hz' : z' ∈ coneTriangle)
    (h : rimCone q a b z = rimCone q a' b' z') :
    z.im = z'.im ∧ a + (b - a) * coneTime z = a' + (b' - a') * coneTime z' := by
  have t1 := (cone_time_mem ha hab hb hz).2
  have t2 := (cone_time_mem ha' hab' hb' hz').2
  have h' := add_left_cancel h
  have r1 : 0 < 1 - 2 * z.im := by linarith [hz.2.1, hz.2.2]
  have r2 : 0 < 1 - 2 * z'.im := by linarith [hz'.2.1, hz'.2.2]
  set p := rim (a + (b - a) * coneTime z)
  set p' := rim (a' + (b' - a') * coneTime z')
  have hpp : p = p' := eq_of_sameRay ((convex_Icc (0 : ℝ) 1).linear_preimage Complex.reLm |>.inter
      ((convex_Icc (0 : ℝ) 1).linear_preimage Complex.imLm))
    (show q ∈ interior unitSquare by rwa [interior_unitSquare])
    (rim_mem_frontier (Ico_subset_Icc_self t1))
    (rim_mem_frontier (Ico_subset_Icc_self t2)) (.inr (.inr ⟨_, _, r1, r2, h'⟩))
  rw [← hpp] at h'
  have hne : p - q ≠ 0 :=
    sub_ne_zero.2 fun e => (rim_mem (Ico_subset_Icc_self t1)).2 (show p ∈ _ by rwa [e])
  have hρ := smul_left_injective ℝ hne h'
  exact ⟨by linarith, rim_injOn t1 t2 hpp⟩

/-- The cone over part of the rim is injective. -/
theorem injOn_rimCone {q : ℂ} (hq : q ∈ openUnitSquare) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) :
    InjOn (rimCone q a b) coneTriangle := by
  intro z hz z' hz' h
  obtain ⟨hi, ht⟩ := rimCone_eq_rimCone hq ha hab hb ha hab hb hz hz' h
  have ht' : coneTime z = coneTime z' :=
    mul_left_cancel₀ (sub_pos.2 hab).ne' (add_left_cancel ht)
  refine Complex.ext ?_ hi
  have r1 : 1 - 2 * z.im ≠ 0 := by linarith [hz.2.1, hz.2.2]
  rw [coneTime, coneTime, ← hi, div_left_inj' r1] at ht'
  linarith

/-- The cone over a straight stretch `s ↦ P + s • V` of the rim, as an affine map. -/
noncomputable def coneAffine (q : ℂ) (a b : ℝ) (P V : ℂ) : ℂ →ᵃ[ℝ] ℂ :=
  (((b - a) • (Complex.reLm - Complex.imLm)).smulRight V -
      ((2 : ℝ) • Complex.imLm).smulRight (P - q + a • V)).toAffineMap +
    AffineMap.const ℝ ℂ (P + a • V)

/-- The affine piece of a cone. -/
theorem coneAffine_apply (q : ℂ) (a b : ℝ) (P V z : ℂ) :
    coneAffine q a b P V z =
      ((b - a) * (z.re - z.im)) • V - (2 * z.im) • (P - q + a • V) + (P + a • V) := by
  simp [coneAffine]

/-- The determinant of an affine piece of a cone. -/
theorem det_coneAffine (q : ℂ) (a b : ℝ) (P V : ℂ) :
    LinearMap.det (coneAffine q a b P V).linear = 2 * (b - a) * -cross V (P - q) := by
  have h1 : (coneAffine q a b P V).linear 1 = (b - a) • V := by simp [coneAffine]
  have hI : (coneAffine q a b P V).linear Complex.I =
      -((b - a) • V) - (2 : ℝ) • (P - q + a • V) := by simp [coneAffine]; ring
  rw [det_eq_cross, h1, hI]
  simp only [cross, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
    Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

/-- The cone over part of the rim is a selection among affine maps of positive determinant. -/
theorem exists_rimCone_selection {q : ℂ} (hq : q ∈ openUnitSquare) {a b : ℝ} (hab : a < b) :
    ∃ A : Finset (ℂ →ᵃ[ℝ] ℂ), (∀ T ∈ A, 0 < LinearMap.det T.linear) ∧
      ∀ z ∈ coneTriangle, ∃ T ∈ A, rimCone q a b z = T z := by
  classical
  refine ⟨{coneAffine q a b 0 4, coneAffine q a b (1 - Complex.I) (4 * Complex.I),
    coneAffine q a b (3 + Complex.I) (-4), coneAffine q a b (4 * Complex.I) (-(4 * Complex.I))},
    fun T hT => ?_, fun z hz => ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl | rfl <;> rw [det_coneAffine] <;>
      refine mul_pos (by linarith) ?_ <;> simp [cross] <;>
      linarith [hq.1.1, hq.1.2, hq.2.1, hq.2.2]
  · have hd : 1 - 2 * z.im ≠ 0 := by linarith [hz.2.1, hz.2.2]
    set s := a + (b - a) * coneTime z with hs
    have hsz : (1 - 2 * z.im) * s = (1 - 2 * z.im) * a + (b - a) * (z.re - z.im) := by
      rw [hs, coneTime]; field_simp
    have key : ∀ P V : ℂ, rim s = P + s • V → rimCone q a b z = coneAffine q a b P V z :=
      fun P V h => by
      rw [coneAffine_apply, rimCone, h, smul_sub, smul_add, smul_smul, hsz]
      module
    by_cases h1 : s ≤ 1 / 4
    · exact ⟨_, by simp, key 0 4 (by
        rw [rim, if_pos h1]; apply Complex.ext <;> simp; ring)⟩
    by_cases h2 : s ≤ 1 / 2
    · exact ⟨_, by simp, key (1 - Complex.I) (4 * Complex.I) (by
        rw [rim, if_neg h1, if_pos h2]; apply Complex.ext <;> simp; ring)⟩
    by_cases h3 : s ≤ 3 / 4
    · exact ⟨_, by simp, key (3 + Complex.I) (-4) (by
        rw [rim, if_neg h1, if_neg h2, if_pos h3]; apply Complex.ext <;> simp; ring)⟩
    · exact ⟨_, by simp, key (4 * Complex.I) (-(4 * Complex.I)) (by
        rw [rim, if_neg h1, if_neg h2, if_neg h3]; apply Complex.ext <;> simp; ring)⟩

/-- The cone is continuous on the triangle. -/
theorem continuousOn_rimCone (q : ℂ) (a b : ℝ) : ContinuousOn (rimCone q a b) coneTriangle := by
  have h : ContinuousOn coneTime coneTriangle :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => by linarith [hz.2.1, hz.2.2]
  exact continuousOn_const.add (((continuous_const.sub
    (continuous_const.mul Complex.continuous_im)).continuousOn).smul
      ((continuous_rim.comp_continuousOn
        (continuousOn_const.add (continuousOn_const.mul h))).sub continuousOn_const))

/-- The cone carries the ray at the time `t` straight onto the segment from the rim to the apex. -/
theorem rimCone_ray (q : ℂ) (a b t : ℝ) {s : ℝ} (hs : s < 1) :
    rimCone q a b ((1 - s) • (t : ℂ) + s • (⟨1 / 2, 1 / 2⟩ : ℂ)) =
      (1 - s) • rim (a + (b - a) * t) + s • q := by
  set z := (1 - s) • (t : ℂ) + s • (⟨1 / 2, 1 / 2⟩ : ℂ) with hz
  have hi : z.im = s / 2 := by simp [hz]; ring
  have ht : coneTime z = t := by
    have hr : z.re = (1 - s) * t + s / 2 := by simp [hz]; ring
    rw [coneTime, hr, hi]
    field_simp
    rw [div_eq_iff (by linarith)]
    ring
  rw [rimCone, ht, hi]
  module

end BordismPresentation.StringNets
