/-
Maps of the disc that keep its right and its left side, and their interpolation.
-/
import Canon.Lemmas.FloerAnalysis.TRI.CloseHomotopy
import Canon.Lemmas.FloerAnalysis.TRI.PolygonClass

/-!
# Maps that keep the two sides

A point of the unit circle is given by its side, right or left of the imaginary axis, and its
height.  So two maps of the disc that keep the circle, both sides and the two points `±i` are
joined by maps of the same kind whose heights on the circle interpolate linearly.  The conformal
coordinates of polygons, their translates and their reparametrisations by height are of this kind.

## Main results

* `FloerAnalysis.KeepsSides`: the maps.
* `FloerAnalysis.exists_sideInterpolation`: the interpolation.
* `FloerAnalysis.exists_keepsSides`: a map with given heights.
* `FloerAnalysis.KeepsSides.isCircleDeformation`: they are joined to the identity.
-/

noncomputable section

open Complex Metric Set
open scoped unitInterval

namespace FloerAnalysis

/-- The map `p` keeps the circle, each of its two sides and the points `±i`. -/
def KeepsSides (p : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)) : Prop :=
  ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 →
    ‖(p z : ℂ)‖ = 1 ∧ (0 ≤ (z : ℂ).re → 0 ≤ (p z : ℂ).re) ∧
      ((z : ℂ).re ≤ 0 → (p z : ℂ).re ≤ 0) ∧ ((z : ℂ) = Complex.I → (p z : ℂ) = Complex.I) ∧
      ((z : ℂ) = -Complex.I → (p z : ℂ) = -Complex.I)

/-- The identity keeps the sides. -/
theorem keepsSides_id : KeepsSides (ContinuousMap.id _) :=
  fun _ hz => ⟨hz, id, id, id, id⟩

/-- A composite of maps that keep the sides keeps them. -/
theorem KeepsSides.comp {p p' : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)}
    (hp : KeepsSides p) (hp' : KeepsSides p') : KeepsSides (p.comp p') := fun z hz => by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hp' z hz
  obtain ⟨g1, g2, g3, g4, g5⟩ := hp (p' z) h1
  exact ⟨g1, fun h => g2 (h2 h), fun h => g3 (h3 h), fun h => g4 (h4 h), fun h => g5 (h5 h)⟩

/-- The point of the circle with height `t` on the side of `w`. -/
def sideLift (w : ℂ) (t : ℝ) : ℂ :=
  ⟨if 0 ≤ w.re then Real.sqrt (1 - t ^ 2) else -Real.sqrt (1 - t ^ 2), t⟩

/-- It is on the circle. -/
theorem norm_sideLift (w : ℂ) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : ‖sideLift w t‖ = 1 := by
  have h : (0 : ℝ) ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  rw [norm_def, Real.sqrt_eq_one, normSq_apply, sideLift]
  split_ifs <;> nlinarith [Real.mul_self_sqrt h]

/-- A map that keeps the sides has, on the circle, the values given by its heights. -/
theorem KeepsSides.eq_sideLift {p : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)}
    (hp : KeepsSides p) {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ = 1) :
    (p z : ℂ) = sideLift z (p z : ℂ).im := by
  obtain ⟨h1, h2, h3, -, -⟩ := hp z hz
  have h : (p z : ℂ).re ^ 2 = 1 - (p z : ℂ).im ^ 2 := by
    have h := normSq_apply (p z : ℂ)
    rw [normSq_eq_norm_sq, h1] at h
    linarith
  refine Complex.ext ?_ rfl
  simp only [sideLift]
  split_ifs with hr
  · rw [← h, Real.sqrt_sq (h2 hr)]
  · have := h3 (not_le.1 hr).le
    rw [← h, Real.sqrt_sq_eq_abs, abs_of_nonpos this, neg_neg]

/-- The nearest point of the closed disc on the ray to a point. -/
def toDisc (z : ℂ) : closedBall (0 : ℂ) 1 :=
  ⟨(max 1 ‖z‖)⁻¹ • z, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 (zero_lt_one.trans_le (le_max_left _ _))),
      inv_mul_le_one₀ (zero_lt_one.trans_le (le_max_left _ _))]
    exact le_max_right _ _⟩

/-- It is continuous. -/
theorem continuous_toDisc : Continuous toDisc :=
  Continuous.subtype_mk (((continuous_const.max continuous_norm).inv₀ fun _ =>
    (zero_lt_one.trans_le (le_max_left _ _)).ne').smul continuous_id) _

/-- It fixes the disc. -/
theorem coe_toDisc {z : ℂ} (hz : ‖z‖ ≤ 1) : (toDisc z : ℂ) = z := by
  simp [toDisc, max_eq_left hz]

/-- Over a family of heights on the circle and a family of maps into the plane there is a family
of maps of the disc that keep the sides, with these heights, and equal to the given maps wherever
these keep the circle with the same heights and stay in the disc. -/
theorem exists_sideFamily (T : C(I × sphere (0 : ℂ) 1, ℝ)) (hT : ∀ a, T a ∈ Icc (-1 : ℝ) 1)
    (hI : ∀ s, ∀ w : sphere (0 : ℂ) 1, (w : ℂ) = Complex.I → T (s, w) = 1)
    (hnI : ∀ s, ∀ w : sphere (0 : ℂ) 1, (w : ℂ) = -Complex.I → T (s, w) = -1)
    (L : C(I × closedBall (0 : ℂ) 1, ℂ)) :
    ∃ F : C(I × closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1),
      (∀ s, KeepsSides ⟨fun z => F (s, z), by fun_prop⟩) ∧
      (∀ s (z : closedBall (0 : ℂ) 1) (hz : ‖(z : ℂ)‖ = 1),
        (F (s, z) : ℂ).im = T (s, ⟨z, mem_sphere_zero_iff_norm.2 hz⟩)) ∧
      ∀ s, (∀ w : sphere (0 : ℂ) 1,
          sideLift w (T (s, w)) = L (s, ⟨w, sphere_subset_closedBall w.2⟩)) →
        ∀ z, ‖L (s, z)‖ ≤ 1 → (F (s, z) : ℂ) = L (s, z) := by
  set C : I × sphere (0 : ℂ) 1 → ℂ :=
    fun a => sideLift a.2 (T a) - L (a.1, ⟨a.2, sphere_subset_closedBall a.2.2⟩) with hC
  have hlift : Continuous fun a : I × sphere (0 : ℂ) 1 => sideLift a.2 (T a) := by
    have hre : Continuous fun a : I × sphere (0 : ℂ) 1 =>
        if 0 ≤ (a.2 : ℂ).re then Real.sqrt (1 - T a ^ 2) else -Real.sqrt (1 - T a ^ 2) := by
      refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_const (by fun_prop)
        fun a ha => ?_
      have h0 : Real.sqrt (1 - T a ^ 2) = 0 := by
        obtain ⟨e, -⟩ | ⟨e, -⟩ := eq_neg_I_or_eq_I (mem_sphere_zero_iff_norm.1 a.2.2) ha.symm
        · simp [hnI a.1 a.2 e]
        · simp [hI a.1 a.2 e]
      rw [h0, neg_zero]
    rw [show (fun a : I × sphere (0 : ℂ) 1 => sideLift a.2 (T a)) = fun a =>
      Complex.equivRealProdCLM.symm
        (if 0 ≤ (a.2 : ℂ).re then Real.sqrt (1 - T a ^ 2) else -Real.sqrt (1 - T a ^ 2), T a) from
      funext fun a => Complex.ext (by simp [sideLift]) (by simp [sideLift])]
    exact Complex.equivRealProdCLM.symm.continuous.comp (hre.prodMk T.continuous)
  have hCc : Continuous C := hlift.sub (L.continuous.comp (continuous_fst.prodMk
    (Continuous.subtype_mk (continuous_subtype_val.comp continuous_snd) _)))
  set F : C(I × closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) :=
    ⟨fun a => toDisc (L a + CloseMaps.circleCone C a.1 a.2),
      continuous_toDisc.comp (L.continuous.add (CloseMaps.continuous_circleCone hCc))⟩ with hF
  have hcirc : ∀ (s : I) (z : closedBall (0 : ℂ) 1) (hz : ‖(z : ℂ)‖ = 1),
      (F (s, z) : ℂ) = sideLift z (T (s, ⟨z, mem_sphere_zero_iff_norm.2 hz⟩)) := fun s z hz => by
    change (toDisc (L (s, z) + CloseMaps.circleCone C s z) : ℂ) = _
    rw [CloseMaps.circleCone_of_norm_eq_one C s hz, hC, add_sub_cancel,
      coe_toDisc (norm_sideLift _ (hT _)).le]
  refine ⟨F, fun s z hz => ?_, fun s z hz => by rw [hcirc s z hz]; rfl, fun s hs z hz => ?_⟩
  · change ‖(F (s, z) : ℂ)‖ = 1 ∧ _
    refine ⟨by rw [hcirc s z hz, norm_sideLift _ (hT _)], fun hr => ?_, fun hr => ?_,
      fun he => ?_, fun he => ?_⟩
    all_goals
      rw [ContinuousMap.coe_mk, hcirc s z hz]
    · simp [sideLift, hr]
    · by_cases h0 : 0 ≤ (z : ℂ).re
      · obtain ⟨e, -⟩ | ⟨e, -⟩ := eq_neg_I_or_eq_I hz (le_antisymm hr h0)
        · simp [sideLift, hnI s ⟨z, mem_sphere_zero_iff_norm.2 hz⟩ e]
        · simp [sideLift, hI s ⟨z, mem_sphere_zero_iff_norm.2 hz⟩ e]
      · simp [sideLift, h0]
    · exact Complex.ext (by simp [sideLift, hI s ⟨z, mem_sphere_zero_iff_norm.2 hz⟩ he])
        (by simp [sideLift, hI s ⟨z, mem_sphere_zero_iff_norm.2 hz⟩ he])
    · exact Complex.ext (by simp [sideLift, hnI s ⟨z, mem_sphere_zero_iff_norm.2 hz⟩ he])
        (by simp [sideLift, hnI s ⟨z, mem_sphere_zero_iff_norm.2 hz⟩ he])
  · change (toDisc (L (s, z) + CloseMaps.circleCone C s z) : ℂ) = _
    have h0 : CloseMaps.circleCone C s z = 0 := by
      unfold CloseMaps.circleCone
      split_ifs with h
      · rfl
      · exact smul_eq_zero_of_right _ (sub_eq_zero.2 (hs _))
    rw [h0, add_zero, coe_toDisc hz]

/-- Two maps that keep the sides are joined by such maps with linearly interpolated heights on the
circle. -/
theorem exists_sideInterpolation {p p' : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)}
    (hp : KeepsSides p) (hp' : KeepsSides p') :
    ∃ F : C(I × closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1),
      (∀ z, F (0, z) = p z) ∧ (∀ z, F (1, z) = p' z) ∧
      (∀ s, KeepsSides ⟨fun z => F (s, z), by fun_prop⟩) ∧
      ∀ s (z : closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 →
        (F (s, z) : ℂ).im = (1 - (s : ℝ)) * (p z : ℂ).im + s * (p' z : ℂ).im := by
  set D : sphere (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun w => ⟨w, sphere_subset_closedBall w.2⟩
  have hD : Continuous D := Continuous.subtype_mk continuous_subtype_val _
  have him : ∀ q : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1), KeepsSides q →
      ∀ w : sphere (0 : ℂ) 1, (q (D w) : ℂ).im ∈ Icc (-1 : ℝ) 1 := fun q hq w => by
    have h := abs_im_le_norm (q (D w) : ℂ)
    rw [(hq _ (mem_sphere_zero_iff_norm.1 w.2)).1] at h
    exact abs_le.1 h
  obtain ⟨F, hF, hFim, hFeq⟩ := exists_sideFamily
    ⟨fun a => (1 - (a.1 : ℝ)) * (p (D a.2) : ℂ).im + a.1 * (p' (D a.2) : ℂ).im, by fun_prop⟩
    (fun a => by
      obtain ⟨l, r⟩ := him p hp a.2
      obtain ⟨l', r'⟩ := him p' hp' a.2
      have hs := a.1.2
      simp only [ContinuousMap.coe_mk, mem_Icc] at hs ⊢
      constructor <;> nlinarith [hs.1, hs.2])
    (fun s w hw => by
      obtain ⟨-, -, -, h, -⟩ := hp (D w) (mem_sphere_zero_iff_norm.1 w.2)
      obtain ⟨-, -, -, h', -⟩ := hp' (D w) (mem_sphere_zero_iff_norm.1 w.2)
      simp [h hw, h' hw])
    (fun s w hw => by
      obtain ⟨-, -, -, -, h⟩ := hp (D w) (mem_sphere_zero_iff_norm.1 w.2)
      obtain ⟨-, -, -, -, h'⟩ := hp' (D w) (mem_sphere_zero_iff_norm.1 w.2)
      simp [h hw, h' hw]; ring)
    ⟨fun a => (1 - ((a.1 : ℝ) : ℂ)) * (p a.2 : ℂ) + ((a.1 : ℝ) : ℂ) * (p' a.2 : ℂ), by fun_prop⟩
  refine ⟨F, fun z => Subtype.ext ?_, fun z => Subtype.ext ?_, hF, fun s z hz => hFim s z hz⟩
  · refine (hFeq 0 (fun w => ?_) z ?_).trans (by simp)
    · simpa using (hp.eq_sideLift (z := D w) (mem_sphere_zero_iff_norm.1 w.2)).symm
    · simpa using mem_closedBall_zero_iff.1 (p z).2
  · refine (hFeq 1 (fun w => ?_) z ?_).trans (by simp)
    · simpa using (hp'.eq_sideLift (z := D w) (mem_sphere_zero_iff_norm.1 w.2)).symm
    · simpa using mem_closedBall_zero_iff.1 (p' z).2

/-- A map that keeps the sides and has given heights on the circle. -/
theorem exists_keepsSides {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hmem : ∀ t ∈ Icc (-1 : ℝ) 1, φ t ∈ Icc (-1 : ℝ) 1) (h1 : φ 1 = 1) (hn1 : φ (-1) = -1) :
    ∃ p : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1), KeepsSides p ∧
      ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (p z : ℂ).im = φ (z : ℂ).im := by
  obtain ⟨F, hF, hFim, -⟩ := exists_sideFamily ⟨fun a => φ (a.2 : ℂ).im, by fun_prop⟩
    (fun a => hmem _ (abs_le.1 ((abs_im_le_norm _).trans_eq (mem_sphere_zero_iff_norm.1 a.2.2))))
    (fun _ w hw => by simp [hw, h1]) (fun _ w hw => by simp [hw, hn1])
    ⟨fun _ => 0, continuous_const⟩
  exact ⟨_, hF 0, fun z hz => hFim 0 z hz⟩

/-- A map that keeps the sides is joined to the identity through maps of the circle. -/
theorem KeepsSides.isCircleDeformation {p : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)}
    (hp : KeepsSides p) : IsCircleDeformation p := by
  obtain ⟨F, h0, h1, hF, -⟩ := exists_sideInterpolation keepsSides_id hp
  exact ⟨F, h0, h1, fun s z hz => (hF s z hz).1⟩

end FloerAnalysis
