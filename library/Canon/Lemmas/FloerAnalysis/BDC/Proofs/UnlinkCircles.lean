/-
The trivial link cut out of the 3-sphere by the planes of the chords over the segments.
-/
import Canon.Knot.Sphere
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.UnlinkChords
import Canon.Lemmas.Knot.AffineFamily
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.TrivialLink
import Canon.Lemmas.Knot.UnitUnlink

/-!
# A trivial link in planar sections

For every chord over a segment the sphere meets the plane `x₂ = 0`, `x₃ = -chord(x₀)` in a
circle.  These circles are the images under the inverse stereographic projection of the circles
of the plane `z = 0` on the diameters between the projected ends, so they form a trivial link.

## Main results

* `FloerAnalysis.BDC.UnlinkChord.exists_link`: the link, its carrier and the isotopy.
-/

open Set Metric Real
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BDC.UnlinkChord

/-- The centre of the circle over a segment. -/
def centre (g j : ℕ) : ℝ :=
  endSum g j / 2

/-- The radius of the circle over a segment. -/
def radius (g j : ℕ) : ℝ :=
  (stereo (right g j) - stereo (left g j)) / 2

/-- Segments are in increasing order. -/
theorem right_lt_left {g j k : ℕ} (hg : 0 < g) (hjk : j < k) :
    right g j < left g k := by
  have hg' : (0 : ℝ) < g := Nat.cast_pos.2 hg
  have h : (j : ℝ) + 1 ≤ k := by exact_mod_cast hjk
  refine (min_le_right _ _).trans_lt (lt_of_lt_of_le ?_ (le_max_right _ _))
  gcongr
  linarith

/-- The radius is positive. -/
theorem radius_pos {g j : ℕ} (hg : 0 < g) (hj : j ≤ g) : 0 < radius g j := by
  have := stereo_left_lt hg hj
  rw [radius]
  linarith

/-- The circles are in increasing order. -/
theorem centre_add_radius_lt {g j k : ℕ} (hg : 0 < g) (hk : k ≤ g) (hjk : j < k) :
    centre g j + radius g j < centre g k - radius g k := by
  have h := stereo_lt (right_mem hg) (left_mem hg hk) (right_lt_left hg hjk)
  simp only [centre, radius, endSum]
  linarith

/-- The parametrised circle over the segment. -/
def circleCurve (g j : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[centre g j + radius g j * cos t, radius g j * sin t, 0]

/-- Curves over two segments meet only in the same parameters. -/
private theorem eq_of_scaled {c₁ c₂ r₁ r₂ s t : ℝ} {i j : ℕ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hi : i < j → c₁ + r₁ < c₂ - r₂) (hj : j < i → c₂ + r₂ < c₁ - r₁)
    (h : c₁ + r₁ * cos s = c₂ + r₂ * cos t) : i = j := by
  by_contra hne
  have h1 := mul_le_mul_of_nonneg_left (cos_le_one s) hr₁.le
  have h2 := mul_le_mul_of_nonneg_left (neg_one_le_cos s) hr₁.le
  have h3 := mul_le_mul_of_nonneg_left (cos_le_one t) hr₂.le
  have h4 := mul_le_mul_of_nonneg_left (neg_one_le_cos t) hr₂.le
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · linarith [hi hlt]
  · linarith [hj hlt]

/-- The real coordinates of two scaled circles with the same radius determine the angle. -/
private theorem exists_int_of_scaled {r s t : ℝ} (hr : r ≠ 0) (hc : r * cos s = r * cos t)
    (hs : r * sin s = r * sin t) : ∃ k : ℤ, s - t = k * (2 * π) := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Real.Angle.cos_sin_inj (mul_left_cancel₀ hr hc) (mul_left_cancel₀ hr hs))
  exact ⟨k, by rw [hk]; ring⟩

/-- A point on the unit circle has an angle. -/
private theorem exists_angle {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) : ∃ t, cos t = a ∧ sin t = b := by
  have hn : ‖(⟨a, b⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply, Real.sqrt_eq_one]
    linear_combination h
  refine ⟨Complex.arg ⟨a, b⟩, ?_, ?_⟩
  · rw [Complex.cos_arg (norm_ne_zero_iff.1 (by rw [hn]; exact one_ne_zero)), hn, div_one]
  · rw [Complex.sin_arg, hn, div_one]

/-- **The trivial link of the chords.**  The circles in which the planes of the chords meet the
sphere form a link isotopic to the unlink with one component more than there are holes. -/
theorem exists_link {g : ℕ} (hg : 0 < g) :
    ∃ L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (g + 1),
      L.IsotopicB (Knot.unlink (g + 1)).toSphere ∧
      ∀ X : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, X ∈ L.carrier ↔
        (X : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ ∃ j ≤ g,
          (X : EuclideanSpace ℝ (Fin 4)) 3 = -chord g j ((X : EuclideanSpace ℝ (Fin 4)) 0) := by
  have hle : ∀ i : Fin (g + 1), (i : ℕ) ≤ g := fun i => Nat.lt_succ_iff.1 i.2
  have hcd : ∀ i : Fin (g + 1), ContDiff ℝ ∞ (circleCurve g i) := fun i => by
    refine (contDiff_piLp 2).2 fun k => ?_
    fin_cases k <;> simp [circleCurve] <;> fun_prop
  have hderiv : ∀ (i : Fin (g + 1)) t, deriv (circleCurve g i) t ≠ 0 := fun i t h0 => by
    have hd : ∀ k, HasDerivAt (fun s => circleCurve g i s k) 0 t := fun k => by
      have h1 := (((hcd i).differentiable (by simp)) t).hasDerivAt
      rw [h0] at h1
      exact (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t h1
    have h0' := hd 0
    have h1' := hd 1
    simp only [circleCurve, Matrix.cons_val_zero, Matrix.cons_val_one] at h0' h1'
    have e0 := h0'.unique (((hasDerivAt_cos t).const_mul (radius g i)).const_add (centre g i))
    have e1 := h1'.unique ((hasDerivAt_sin t).const_mul (radius g i))
    have hr := (radius_pos hg (hle i)).ne'
    rw [eq_comm, mul_eq_zero, or_iff_right hr, neg_eq_zero] at e0
    rw [eq_comm, mul_eq_zero, or_iff_right hr] at e1
    have := sin_sq_add_cos_sq t
    rw [e0, e1] at this
    norm_num at this
  let L₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (g + 1) :=
    Knot.Link.ofContDiff (fun i => circleCurve g i) hcd
      (fun i t => by simp [circleCurve, cos_add_two_pi, sin_add_two_pi]) hderiv
      fun i j s t h => by
        have h0 : circleCurve g i s 0 = circleCurve g j t 0 := by rw [h]
        have h1 : circleCurve g i s 1 = circleCurve g j t 1 := by rw [h]
        simp [circleCurve] at h0 h1
        obtain rfl : i = j := Fin.ext (eq_of_scaled (radius_pos hg (hle i)) (radius_pos hg (hle j))
          (centre_add_radius_lt hg (hle j)) (centre_add_radius_lt hg (hle i)) h0)
        exact ⟨rfl, exists_int_of_scaled (radius_pos hg (hle i)).ne' (add_left_cancel h0) h1⟩
  have hL₁ : ∀ i t, L₁ i t =
      !₂[centre g i + radius g i * cos t, radius g i * sin t, 0] := fun _ _ => rfl
  refine ⟨L₁.toSphere, ?_, fun X => ?_⟩
  · refine (Knot.Link.IsotopicB.toSphere ?_).symm
    let sc : Fin (g + 1) → ℝ → ℝ := fun i u => 1 - u + u * radius g i
    let ce : Fin (g + 1) → ℝ → ℝ := fun i u => (1 - u) * (3 * (i : ℕ)) + u * centre g i
    have hsc : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i, 0 < sc i u := fun u hu i => by
      rcases hu.2.lt_or_eq with h | rfl
      · have := mul_nonneg hu.1 (radius_pos hg (hle i)).le
        simp only [sc]; linarith
      · simpa [sc] using radius_pos hg (hle i)
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    have happ : ∀ i u t, sc i u • Knot.unlink (g + 1) i t + (ce i u - sc i u * (3 * (i : ℕ))) • e₀
        = !₂[ce i u + sc i u * cos t, sc i u * sin t, 0] := fun i u t => by
      rw [Knot.unlink_apply_eq, Knot.unlinkCurve]
      ext k
      fin_cases k <;> simp [e₀]
      ring
    refine Knot.Link.isotopic_of_affineFamily (Knot.unlink (g + 1)) _ _
      (fun i u => sc i u • ContinuousLinearMap.id ℝ _)
      (fun i u => (ce i u - sc i u * (3 * (i : ℕ))) • e₀) (fun i => ?_) (fun i => ?_)
      (fun u hu i => ?_) (fun u hu i j s t h => ?_) (fun i t => ?_) fun i t => ?_
    · simp only [FunLike.coe_smul, ContinuousLinearMap.coe_id', Pi.smul_apply, id_eq, sc]
      fun_prop
    · simp only [sc, ce]
      fun_prop
    · intro a b h
      simpa [(hsc u hu i).ne'] using h
    · simp only [FunLike.coe_smul, ContinuousLinearMap.coe_id', Pi.smul_apply, id_eq, happ] at h
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
      simp at h0
      have hord : ∀ i j : Fin (g + 1), (i : ℕ) < j → ce i u + sc i u < ce j u - sc j u := by
        intro i j hij
        have h1 : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hij
        have h2 := centre_add_radius_lt hg (hle j) hij
        simp only [ce, sc]
        rcases hu.1.lt_or_eq with hu0 | rfl
        · have := mul_lt_mul_of_pos_left h2 hu0
          have := mul_nonneg (sub_nonneg.2 hu.2)
            (show (0 : ℝ) ≤ 3 * (j : ℕ) - 3 * (i : ℕ) - 2 by linarith)
          linarith
        · linarith
      exact Fin.ext (eq_of_scaled (hsc u hu i) (hsc u hu j) (hord i j) (hord j i) h0)
    · simp [sc, ce]
    · simp only [FunLike.coe_smul, ContinuousLinearMap.coe_id', Pi.smul_apply, id_eq, happ]
      simp [hL₁, sc, ce]
  · rw [Knot.Link.carrier_toSphere]
    constructor
    · rintro ⟨_, hx, rfl⟩
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      refine ⟨by simp [Knot.stereoInv_apply, hL₁], i, hle i, ?_⟩
      have hn : ‖L₁ i t‖ ^ 2 = endSum g i * (centre g i + radius g i * cos t) - endProd g i := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [hL₁, centre, radius, endSum, endProd, mul_pow, div_pow, sq_abs]
        linear_combination (stereo (right g i) - stereo (left g i)) ^ 2 / 4 *
          sin_sq_add_cos_sq t
      have hd := (sub_pos.2 (endProd_lt_one hg (hle i))).ne'
      have hpos : ‖L₁ i t‖ ^ 2 + 1 ≠ 0 := by positivity
      rw [Knot.stereoInv_apply]
      simp only [Matrix.cons_val, Matrix.cons_val_zero, chord,
        show L₁ i t 0 = centre g i + radius g i * cos t by simp [hL₁]]
      field_simp
      linear_combination (2 : ℝ) * hn
    · rintro ⟨h2, j, hj, h3⟩
      set x0 := (X : EuclideanSpace ℝ (Fin 4)) 0
      set x1 := (X : EuclideanSpace ℝ (Fin 4)) 1
      set x3 := (X : EuclideanSpace ℝ (Fin 4)) 3
      have hX : x0 ^ 2 + x1 ^ 2 + x3 ^ 2 = 1 := by
        have h := mem_sphere_zero_iff_norm.1 X.2
        have h' := EuclideanSpace.norm_sq_eq (X : EuclideanSpace ℝ (Fin 4))
        rw [h, Fin.sum_univ_four] at h'
        simp only [Real.norm_eq_abs, sq_abs, h2] at h'
        linear_combination -h'
      obtain ⟨hp, hq⟩ := stereo_mem (left_mem hg hj), stereo_mem (right_mem (j := j) hg)
      have hd := sub_pos.2 (endProd_lt_one hg hj)
      have hne : 1 - x3 ≠ 0 := fun h0 => by
        have hx30 : x3 = 1 := by linarith
        have hx00 : x0 = 0 := by nlinarith [sq_nonneg x0, sq_nonneg x1]
        have := chord_nonneg hg hj (x := x0) (by rw [hx00]; norm_num)
        linarith
      have hchord : x3 * (1 - endProd g j) = -(1 + endProd g j - endSum g j * x0) := by
        rw [h3, chord]
        field_simp
      have hr := (radius_pos hg hj).ne'
      obtain ⟨t, hc, hs⟩ := exists_angle
        (a := (x0 / (1 - x3) - centre g j) / radius g j) (b := x1 / (1 - x3) / radius g j) (by
          field_simp
          simp only [centre, radius]
          simp only [endSum, endProd] at hchord ⊢
          field_simp
          linear_combination (4 : ℝ) * hX + 4 * (1 - x3) * hchord)
      refine ⟨L₁ ⟨j, Nat.lt_succ_of_le hj⟩ t, mem_iUnion.2 ⟨_, t, rfl⟩, Subtype.ext ?_⟩
      have e0 : L₁ ⟨j, Nat.lt_succ_of_le hj⟩ t = !₂[x0 / (1 - x3), x1 / (1 - x3), 0] := by
        rw [hL₁, hc, hs, mul_div_cancel₀ _ hr, mul_div_cancel₀ _ hr, add_sub_cancel]
      have hn : ‖L₁ ⟨j, Nat.lt_succ_of_le hj⟩ t‖ ^ 2 = (1 + x3) / (1 - x3) := by
        rw [e0, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [sq_abs, div_pow]
        field_simp
        linear_combination hX
      rw [Knot.stereoInv_apply, hn, e0]
      ext k
      fin_cases k <;> simp <;> first | exact h2.symm | (field_simp; ring)

end FloerAnalysis.BDC.UnlinkChord

end
