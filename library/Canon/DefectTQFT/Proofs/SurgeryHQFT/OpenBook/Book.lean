/-
The open book of a closed braid in the 3-sphere.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Page
import Canon.Lemmas.Braid.CylinderMap
import Canon.Lemmas.Braid.ClosureBridge
import Canon.Lemmas.Manifold3.SolidTorusOrientation
import Canon.Lemmas.Knot.StereographicEquivalence
import Canon.Lemmas.Knot.SphereEquivalence

/-!
# The open book of a closed braid

The page sweeps the 3-sphere: at the time `t` it lies in the half-plane at the angle `2π t`,
moved by the map of the plane that follows the braid down to the depth `t` times the length of
the word, so that its holes shrink to the points of the closed braid and its outer circle goes to
the axis and the pole.  The page at the time `1` is the page at the time `0` after the monodromy.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.monodromy w`: the map of the page of the whole word.
* `DefectTQFT.SurgeryHQFT.OpenBook.book w`: the open book.
* `DefectTQFT.SurgeryHQFT.OpenBook.seamBook w`: the same in space, on the turns that meet at
  the time `0`.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.book_ne_link`, `exists_book_eq`,
  `DefectTQFT.SurgeryHQFT.OpenBook.eq_of_book_eq`: off the holes the open book is a bijection
  onto the complement of the closed braid, up to the time on the outer circle.
* `DefectTQFT.SurgeryHQFT.OpenBook.det_seamBook_pos`: its orientation.
-/

open scoped ContDiff Topology Manifold
open Complex (normSq I)
open Filter Set Braid Braid.ClosedBraid

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-- The monodromy of the open book: the map of the whole word. -/
def monodromy (p : ℂ) : ℂ :=
  turn w w.length p

/-- The point of the half-plane of a point of the page. -/
def bookPos (n : ℕ) (p : ℂ) : ℂ :=
  stretch n (squeeze n p)

/-- **The open book of the closed braid of `w`**: the point `p` of the page at the time `t`. -/
def book (x : ℂ × ℝ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  binding n (turn w (w.length * x.2) (squeeze n x.1), 2 * Real.pi * x.2)

/-- The open book in space, with the turns before and after the time `0` given by one formula:
the pair `(u, p)` is the point `p` of the page at the time `-u`. -/
def seamBook (x : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  cyl (pagePos n (seam w (w.length * -x.1) (bookPos n x.2))) (2 * Real.pi * -x.1)

variable {w}

/-! ### The disc and the half-plane -/

theorem norm_turn_add_nine_lt_iff {q : ℂ} (s : ℝ) :
    ‖turn w s q + 9‖ < n + 9 ↔ ‖q + 9‖ < n + 9 := by
  by_cases h : q ∈ box n
  · have h' := (turn_mem_box_iff w s q).2 h
    exact iff_of_true (norm_add_nine_lt_of_safe h'.2.1.le h'.1.le h'.2.2.le)
      (norm_add_nine_lt_of_safe h.2.1.le h.1.le h.2.2.le)
  · rw [turn_of_notMem_box w s h]

theorem re_turn_lt_iff {q : ℂ} (s : ℝ) : (turn w s q).re < n ↔ q.re < n := by
  by_cases h : q ∈ box n
  · have h' := (turn_mem_box_iff w s q).2 h
    exact iff_of_true (by linarith [h'.2.1]) (by linarith [h.2.1])
  · rw [turn_of_notMem_box w s h]

theorem stretch_notMem_box {q : ℂ} (hq : ‖q + 9‖ < n + 9) (h : q ∉ box n) :
    stretch n q ∉ box n := fun h' =>
  h (by
    rw [stretch_injOn hq (norm_add_nine_lt_of_safe h'.2.1.le h'.1.le h'.2.2.le)
      (stretch_of_mem_box h').symm]
    exact h')

theorem stretch_turn {q : ℂ} (hq : ‖q + 9‖ < n + 9) (s : ℝ) :
    stretch n (turn w s q) = turn w s (stretch n q) := by
  by_cases h : q ∈ box n
  · rw [stretch_of_mem_box h, stretch_of_mem_box ((turn_mem_box_iff w s q).2 h)]
  · rw [turn_of_notMem_box w s h, turn_of_notMem_box w s (stretch_notMem_box hq h)]

theorem book_eq_stereoInv {p : ℂ} (hp : p ∈ page n) (h : ‖p + 9‖ < n + 9) (t : ℝ) :
    book w (p, t) = Knot.stereoInv
      (cyl (pagePos n (turn w (w.length * t) (bookPos n p))) (2 * Real.pi * t)) := by
  have h₁ := norm_squeeze_add_nine_lt hp h
  rw [book, binding_eq_stereoInv (stretchDen_ne_zero ((norm_turn_add_nine_lt_iff _).2 h₁)),
    stretch_turn h₁, bookPos]

theorem re_bookPos_lt {p : ℂ} (hp : p ∈ page n) (h : ‖p + 9‖ < n + 9) :
    (bookPos n p).re < n :=
  re_stretch_lt (norm_squeeze_add_nine_lt hp h)

theorem bookPos_ne_slot {p : ℂ} (hp : p ∈ pageInterior n) (k : Fin n) :
    bookPos n p ≠ k.val := fun e =>
  squeeze_ne_slot hp k (stretch_injOn
    (norm_squeeze_add_nine_lt (pageInterior_subset_page n hp) hp.1)
    (norm_add_nine_lt_of_near (k := k) (by norm_num)) (e.trans (stretch_slot k).symm))

theorem bookPos_injOn : InjOn (bookPos n) (pageInterior n) := fun _ hp _ hq e =>
  squeeze_injOn hp hq (stretch_injOn
    (norm_squeeze_add_nine_lt (pageInterior_subset_page n hp) hp.1)
    (norm_squeeze_add_nine_lt (pageInterior_subset_page n hq) hq.1) e)

theorem exists_bookPos_eq {z : ℂ} (hz : z.re < n) (h : ∀ k : Fin n, z ≠ k.val) :
    ∃ p ∈ pageInterior n, bookPos n p = z := by
  obtain ⟨q, hq, rfl⟩ := exists_stretch_eq hz
  obtain ⟨p, hp, e⟩ := exists_squeeze_eq hq fun k hk => h k (by rw [hk, stretch_slot])
  exact ⟨p, hp, congrArg (stretch n) e⟩

theorem contDiffAt_bookPos {p : ℂ} (hp : p ∈ pageInterior n) :
    ContDiffAt ℝ ∞ (bookPos n) p :=
  (contDiffAt_stretch (norm_squeeze_add_nine_lt (pageInterior_subset_page n hp) hp.1)).comp p
    (contDiffAt_squeeze (ne_slot_of_mem_page (pageInterior_subset_page n hp)))

/-! ### The monodromy -/

theorem turn_length_sub_slot {k : Fin n} {p : ℂ} (h : ‖p - k.val‖ ≤ 1 / 10) :
    monodromy w p = (strandPerm w k).val + (p - k.val) := by
  conv_lhs => rw [show p = k.val + (p - k.val) by ring]
  exact turn_length_near w k h

theorem exists_slot_of_monodromy_near {p : ℂ} {j : Fin n}
    (h : ‖monodromy w p - j.val‖ ≤ 1 / 10) :
    ‖p - ((strandPerm w).symm j).val‖ = ‖monodromy w p - j.val‖ := by
  have e : monodromy w p =
      monodromy w ((((strandPerm w).symm j).val : ℂ) + (monodromy w p - j.val)) := by
    conv_rhs => rw [monodromy, turn_length_near w _ h, Equiv.apply_symm_apply]
    ring
  conv_lhs => rw [turn_injective w _ e, add_sub_cancel_left]

theorem monodromy_slot_dist_iff {p : ℂ} {r : ℝ} (hr : r ≤ 1 / 10) :
    (∃ k : Fin n, ‖p - k.val‖ < r) ↔ ∃ k : Fin n, ‖monodromy w p - k.val‖ < r := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨strandPerm w k, ?_⟩
    rwa [turn_length_sub_slot (w := w) (hk.le.trans hr), add_sub_cancel_left]
  · rintro ⟨j, hj⟩
    exact ⟨_, (exists_slot_of_monodromy_near (hj.le.trans hr)).trans_lt hj⟩

theorem monodromy_mem_page_iff {p : ℂ} : monodromy w p ∈ page n ↔ p ∈ page n := by
  have h₁ : ‖monodromy w p + 9‖ ≤ n + 9 ↔ ‖p + 9‖ ≤ n + 9 := by
    by_cases h : p ∈ box n
    · have h' := (turn_mem_box_iff w w.length p).2 h
      exact iff_of_true (norm_add_nine_lt_of_safe h'.2.1.le h'.1.le h'.2.2.le).le
        (norm_add_nine_lt_of_safe h.2.1.le h.1.le h.2.2.le).le
    · rw [monodromy, turn_of_notMem_box w _ h]
  have h₂ := not_congr (monodromy_slot_dist_iff (w := w) (p := p) (r := 1 / 20) (by norm_num))
  push Not at h₂
  simp only [page, mem_ofPred_eq, h₁, h₂]

theorem squeeze_monodromy (p : ℂ) :
    squeeze n (monodromy w p) = monodromy w (squeeze n p) := by
  by_cases h : ∃ k : Fin n, ‖p - k.val‖ < 1 / 10
  · obtain ⟨k, hk⟩ := h
    have e : ∀ j : Fin n, squeeze n ((j.val : ℂ) + (p - k.val)) =
        j.val + (holeScale ‖p - k.val‖ : ℝ) * (p - k.val) := fun j =>
      squeeze_add (by linarith)
    rw [turn_length_sub_slot hk.le, e, squeeze_of_near (k := k) (by linarith), monodromy,
      turn_length_near]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, holeScale, abs_div, abs_norm]
    rcases eq_or_ne ‖p - k.val‖ 0 with h0 | h0
    · rw [h0]
      simp
    rw [div_mul_cancel₀ _ h0, abs_le]
    have h₁ := holeProfile_le (d := ‖p - k.val‖)
    have h₂ := Real.smoothTransition.nonneg (20 * ‖p - k.val‖ - 1)
    have h₃ : 0 ≤ ‖p - k.val‖ := norm_nonneg _
    refine ⟨?_, by linarith⟩
    rw [holeProfile]
    linarith
  · have h' := mt (monodromy_slot_dist_iff (w := w) (p := p) le_rfl).2 h
    push Not at h h'
    rw [squeeze_of_far h, squeeze_of_far h']

theorem binding_add_two_pi (q : ℂ) (θ : ℝ) :
    binding n (q, θ + 2 * Real.pi) = binding n (q, θ) := by
  refine Subtype.ext ?_
  simp only [binding, bindingVec, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- **The time `1` is the time `0` after the monodromy.** -/
theorem book_one (p : ℂ) : book w (p, 1) = book w (monodromy w p, 0) := by
  rw [book, book, squeeze_monodromy, mul_one, mul_one, mul_zero, mul_zero, turn_zero,
    ← binding_add_two_pi _ 0, zero_add]
  rfl

theorem continuousOn_book : ContinuousOn (book w) (page n ×ˢ univ) := by
  refine (continuous_binding n).comp_continuousOn (ContinuousOn.prodMk ?_ (by fun_prop))
  refine (continuous_turn w).comp_continuousOn (ContinuousOn.prodMk ?_ (by fun_prop))
  exact continuousOn_squeeze.comp continuousOn_fst fun _ hx => hx.1

/-! ### The outer circle -/

theorem turn_squeeze_of_outer {p : ℂ} (h : ‖p + 9‖ = n + 9) (s : ℝ) :
    turn w s (squeeze n p) = p := by
  rw [squeeze_of_far fun k => ?_, turn_of_notMem_box]
  · exact fun hb => (norm_add_nine_lt_of_safe hb.2.1.le hb.1.le hb.2.2.le).ne h
  by_contra hk
  exact (norm_add_nine_lt_of_near (p := p) (k := k) (by linarith [not_le.1 hk])).ne h

theorem book_of_outer {p : ℂ} (h : ‖p + 9‖ = n + 9) (t : ℝ) :
    book w (p, t) = binding n (p, 2 * Real.pi * t) := by
  rw [book, turn_squeeze_of_outer h]

theorem bindingVec_of_outer {p : ℂ} (h : ‖p + 9‖ = n + 9) :
    ((p - n).re = -(2 * (n + 9) : ℝ)⁻¹ * normSq (p - n)) ∧
      ∀ θ, bindingVec n (p, θ) = !₂[0, 0, -2 * (p - n).im,
        normSq (p - n) * (1 + (2 * (n + 9) : ℝ)⁻¹ ^ 2) - 1] := by
  set z := p - n with hz
  set a := (2 * ((n : ℝ) + 9))⁻¹ with ha
  have hz9 : p + 9 = z + ((n + 9 : ℝ) : ℂ) := by rw [hz]; push_cast; ring
  have hre : z.re = -a * normSq z := by
    have hsq : normSq (z + ((n + 9 : ℝ) : ℂ)) = ((n : ℝ) + 9) ^ 2 := by
      rw [← hz9, Complex.normSq_eq_norm_sq, h]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, add_zero] at hsq
    rw [Complex.normSq_apply, ha]
    field_simp
    linarith
  refine ⟨hre, fun θ => ?_⟩
  rcases eq_or_ne z 0 with h0 | h0
  · have hp : p = n := sub_eq_zero.1 h0
    ext i
    fin_cases i <;> simp [bindingVec, hp, stretchDen, h0]
  have hx : (z⁻¹).re = -a := by
    rw [Complex.inv_re, hre, mul_div_assoc, div_self (Complex.normSq_pos.2 h0).ne', mul_one]
  have hD : stretchDen n p = 1 + z * (a : ℝ) := by
    rw [stretchDen, ← hz, hx, ha, axisShift_self]
  have hW : (z * starRingEnd ℂ (stretchDen n p)).re = 0 := by
    rw [hD]
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.add_re,
      Complex.add_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]
    rw [Complex.normSq_apply] at hre
    linarith
  have hWi : (z * starRingEnd ℂ (stretchDen n p)).im = z.im := by
    rw [hD]
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.add_re,
      Complex.add_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hDn : normSq (stretchDen n p) = 1 - a ^ 2 * normSq z := by
    rw [hD]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]
    rw [Complex.normSq_apply] at hre
    linear_combination 2 * a * hre
  ext i
  fin_cases i <;> simp [bindingVec, ← hz, hW, hWi, hDn]
  ring

theorem book_axis_of_outer {p : ℂ} (h : ‖p + 9‖ = n + 9) (t : ℝ) :
    (book w (p, t) : EuclideanSpace ℝ (Fin 4)) 0 = 0 ∧
      (book w (p, t) : EuclideanSpace ℝ (Fin 4)) 1 = 0 := by
  rw [book_of_outer h]
  simp [binding, (bindingVec_of_outer h).2]

theorem book_outer_time {p : ℂ} (h : ‖p + 9‖ = n + 9) (t t' : ℝ) :
    book w (p, t) = book w (p, t') := by
  rw [book_of_outer h, book_of_outer h]
  refine Subtype.ext ?_
  simp only [binding, (bindingVec_of_outer h).2]

theorem eq_of_book_eq_of_outer {p q : ℂ} (hp : ‖p + 9‖ = n + 9) (hq : ‖q + 9‖ = n + 9)
    {t t' : ℝ} (e : book w (p, t) = book w (q, t')) : p = q := by
  rw [book_of_outer hp, book_of_outer hq] at e
  obtain ⟨hpre, hpv⟩ := bindingVec_of_outer hp
  obtain ⟨hqre, hqv⟩ := bindingVec_of_outer hq
  set a := (2 * ((n : ℝ) + 9))⁻¹ with ha
  have ha1 : a ^ 2 < 1 := by
    have h1 : a ≤ (2 * (9 : ℝ))⁻¹ := by
      rw [ha]
      gcongr
      linarith [show (0 : ℝ) ≤ n by positivity]
    nlinarith [show 0 ≤ a by positivity]
  have hnorm : ∀ {z : ℂ}, ‖z + 9‖ = n + 9 →
      ∀ θ, ‖bindingVec n (z, θ)‖ = normSq (z - n) * (1 - a ^ 2) + 1 := fun {z} hz θ => by
    obtain ⟨hzre, hzv⟩ := bindingVec_of_outer hz
    have hpos : 0 ≤ normSq (z - n) * (1 - a ^ 2) + 1 := by
      nlinarith [Complex.normSq_nonneg (z - n)]
    refine (sq_eq_sq₀ (norm_nonneg _) hpos).1 ?_
    rw [Knot.norm_sq_eq_sum_four, hzv]
    have him : (z - n).im ^ 2 = normSq (z - n) - a ^ 2 * normSq (z - n) ^ 2 := by
      have := Complex.normSq_apply (z - n)
      rw [ha] at *
      linear_combination -this - ((z - n).re - (2 * ((n : ℝ) + 9))⁻¹ * normSq (z - n)) * hzre
    simp only [Matrix.cons_val]
    linear_combination 4 * him
  have he := congrArg Subtype.val e
  simp only [binding] at he
  rw [hnorm hp, hnorm hq, hpv, hqv] at he
  set X := normSq (p - n) with hX
  set Y := normSq (q - n) with hY
  have hX0 : 0 < X * (1 - a ^ 2) + 1 := by nlinarith [Complex.normSq_nonneg (p - n)]
  have hY0 : 0 < Y * (1 - a ^ 2) + 1 := by nlinarith [Complex.normSq_nonneg (q - n)]
  have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) he
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) he
  simp at h2 h3
  have hXY : X = Y := by
    rw [inv_mul_eq_div, inv_mul_eq_div, div_eq_div_iff hX0.ne' hY0.ne'] at h3
    linear_combination h3 / 2
  rw [hXY] at h2
  have him : (p - n).im = (q - n).im := by
    have := hY0.ne'
    field_simp at h2
    simp only [Complex.sub_im, Complex.natCast_im, sub_zero]
    linarith
  exact sub_left_inj.1 (Complex.ext (by rw [hpre, hqre, hXY]) him)

/-- Every point of the axis, the pole included, is the image of a point of the outer circle. -/
theorem exists_book_eq_of_axis {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h₀ : (y : EuclideanSpace ℝ (Fin 4)) 0 = 0) (h₁ : (y : EuclideanSpace ℝ (Fin 4)) 1 = 0) :
    ∃ p, ‖p + 9‖ = n + 9 ∧ book w (p, 0) = y := by
  set a := (2 * ((n : ℝ) + 9))⁻¹ with ha
  set y₂ := (y : EuclideanSpace ℝ (Fin 4)) 2 with hy₂
  set y₃ := (y : EuclideanSpace ℝ (Fin 4)) 3 with hy₃
  have hy : y₂ ^ 2 + y₃ ^ 2 = 1 := by
    have := Knot.norm_sq_eq_sum_four (y : EuclideanSpace ℝ (Fin 4))
    rw [mem_sphere_zero_iff_norm.1 y.2, h₀, h₁, ← hy₂, ← hy₃] at this
    linarith
  have hy3 : y₃ ≤ 1 ∧ -1 ≤ y₃ := by constructor <;> nlinarith
  have ha0 : 0 < a := by positivity
  have hden : 0 < 1 - y₃ + a ^ 2 * (1 + y₃) := by
    rcases hy3.1.lt_or_eq with h | h
    · nlinarith [mul_nonneg (sq_nonneg a) (show 0 ≤ 1 + y₃ by linarith)]
    · rw [h]
      nlinarith
  set X := (1 + y₃) / (1 - y₃ + a ^ 2 * (1 + y₃)) with hX
  set N := X * (1 - a ^ 2) + 1 with hN
  set z : ℂ := ⟨-a * X, -y₂ * N / 2⟩ with hz
  have hX' : X * (1 - y₃ + a ^ 2 * (1 + y₃)) = 1 + y₃ := div_mul_cancel₀ _ hden.ne'
  have hns : normSq z = X := by
    have h1 : N * (1 + y₃) = 2 * X := by rw [hN]; linear_combination -hX'
    have h2 : N * (1 - y₃) = 2 * (1 - a ^ 2 * X) := by rw [hN]; linear_combination hX'
    simp only [hz, Complex.normSq_mk]
    have : (N * (1 + y₃)) * (N * (1 - y₃)) = 4 * X * (1 - a ^ 2 * X) := by rw [h1, h2]; ring
    have h3 : y₂ ^ 2 = (1 + y₃) * (1 - y₃) := by linear_combination hy
    linear_combination (N ^ 2 / 4) * h3 + this / 4
  have hN0 : 0 < N := by
    have : 0 ≤ X := div_nonneg (by linarith) hden.le
    have : a ≤ (2 * (9 : ℝ))⁻¹ := by
      rw [ha]
      gcongr
      linarith [show (0 : ℝ) ≤ n by positivity]
    rw [hN]
    nlinarith
  have hp : ‖((n : ℂ) + z) + 9‖ = n + 9 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [← Complex.normSq_eq_norm_sq, show (n : ℂ) + z + 9 = z + ((n + 9 : ℝ) : ℂ) by
      push_cast; ring]
    have e : normSq z = X := hns
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, add_zero] at e ⊢
    have hre : z.re = -a * X := rfl
    have : a * (2 * (n + 9)) = 1 := inv_mul_cancel₀ (by positivity)
    linear_combination e + (2 * ((n : ℝ) + 9)) * hre - X * this
  refine ⟨(n : ℂ) + z, hp, ?_⟩
  rw [book_of_outer hp]
  have hv := (bindingVec_of_outer hp).2 (2 * Real.pi * 0)
  rw [add_sub_cancel_left, hns, ← ha] at hv
  have h3' : X * (1 + a ^ 2) - 1 = N * y₃ := by rw [hN]; linear_combination hX'
  have hv' : bindingVec n ((n : ℂ) + z, 2 * Real.pi * 0) = N • (y : EuclideanSpace ℝ (Fin 4)) := by
    rw [hv, h3']
    ext i
    fin_cases i <;> simp [h₀, h₁, ← hy₂, ← hy₃, hz]
    ring
  refine Subtype.ext ?_
  simp only [binding, hv', norm_smul, mem_sphere_zero_iff_norm.1 y.2, mul_one,
    Real.norm_of_nonneg hN0.le, inv_smul_smul₀ hN0.ne']

/-! ### The closed braid -/

variable {m : ℕ} {f : Fin m → Fin n} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}

variable (w) in
/-- During the turn number `j` the strands are those of the word, up to the end of the turn. -/
theorem strandPos_turn (k : Fin n) (j : ℤ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    strandPos w k (2 * Real.pi * (t + j)) =
      pagePos n (strand w ((strandPerm w ^ j) k) (w.length * t)) := by
  have e : 2 * Real.pi * (t + j) / (2 * Real.pi) = t + j := by field_simp
  rcases ht.2.lt_or_eq with h1 | rfl
  · unfold strandPos
    rw [e, Int.floor_add_intCast, Int.fract_add_intCast, Int.floor_eq_zero_iff.2 ⟨ht.1, h1⟩,
      zero_add, Int.fract_eq_self.2 ⟨ht.1, h1⟩]
  · unfold strandPos
    rw [e, Int.floor_add_intCast, Int.fract_add_intCast, Int.floor_one, Int.fract_one, mul_zero,
      mul_one, strand_zero, strand_length, zpow_add, zpow_one, Equiv.Perm.mul_apply]

theorem exists_link_eq_cyl_iff (hL : IsClosedBraidFrom w f L) {z : ℂ} (hz : z.re < n) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (∃ c u, L c u = cyl (pagePos n z) (2 * Real.pi * t)) ↔
      ∃ k : Fin n, z = strand w k (w.length * t) := by
  constructor
  · rintro ⟨c, u, e⟩
    rw [hL.2 c u] at e
    obtain ⟨h₁, j, hj⟩ := cyl_eq_cyl (lt_of_lt_of_le one_pos (one_le_strandPos_fst _ _ _))
      (show 0 < (pagePos n z).1 by simp [pagePos, hz]) e
    rw [show (Function.minimalPeriod (strandPerm w) (f c) : ℝ) * u = 2 * Real.pi * (t + j) by
      linarith, strandPos_turn w _ j ht] at h₁
    exact ⟨_, (pagePos_injective n h₁).symm⟩
  · rintro ⟨k, rfl⟩
    refine ⟨hL.baseOf k, 2 * Real.pi * (t + hL.turnOf k) /
      Function.minimalPeriod (strandPerm w) (f (hL.baseOf k)), ?_⟩
    rw [hL.2, mul_div_cancel₀ _ (hL.period_pos _).ne', ← Int.cast_natCast (hL.turnOf k),
      strandPos_turn w _ _ ht, zpow_natCast, hL.pow_turnOf,
      show 2 * Real.pi * (t + ((hL.turnOf k : ℤ) : ℝ)) =
        2 * Real.pi * t + ((hL.turnOf k : ℤ) : ℝ) * (2 * Real.pi) by ring,
      cyl_add_int_mul_two_pi]

theorem stereoInv_cyl_axis {z : ℂ} (hz : z.re < n) (θ : ℝ) :
    ¬((Knot.stereoInv (cyl (pagePos n z) θ) : EuclideanSpace ℝ (Fin 4)) 0 = 0 ∧
      (Knot.stereoInv (cyl (pagePos n z) θ) : EuclideanSpace ℝ (Fin 4)) 1 = 0) := by
  rintro ⟨h₀, h₁⟩
  have hne : (n : ℝ) - z.re ≠ 0 := by linarith
  have hpos : (‖cyl (pagePos n z) θ‖ ^ 2 + 1) ≠ 0 := by positivity
  rw [Knot.stereoInv_apply] at h₀ h₁
  simp only [Matrix.cons_val, div_eq_zero_iff, mul_eq_zero, OfNat.ofNat_ne_zero, false_or,
    cyl_apply_zero, cyl_apply_one, pagePos, hne] at h₀ h₁
  have := Real.cos_sq_add_sin_sq θ
  rw [h₀.resolve_right hpos, h₁.resolve_right hpos] at this
  norm_num at this

theorem turn_bookPos_lt {p : ℂ} (hp : p ∈ page n) (h : ‖p + 9‖ < n + 9) (s : ℝ) :
    (turn w s (bookPos n p)).re < n :=
  (re_turn_lt_iff _).2 (re_bookPos_lt hp h)

/-- **The open book avoids the closed braid off the holes.** -/
theorem book_ne_link (hL : IsClosedBraidFrom w f L) {p : ℂ} (hp : p ∈ page n)
    (h : ∀ k : Fin n, 1 / 20 < ‖p - k.val‖) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (c : Fin m) (u : ℝ) :
    L.toSphere c u ≠ book w (p, t) := by
  intro e
  change Knot.stereoInv (L c u) = _ at e
  rcases hp.1.lt_or_eq with hlt | heq
  · rw [book_eq_stereoInv hp hlt] at e
    obtain ⟨k, hk⟩ := (exists_link_eq_cyl_iff hL (turn_bookPos_lt hp hlt _) ht).1
      ⟨c, u, Knot.stereoInv_injective e⟩
    rw [← turn_natCast w k] at hk
    exact bookPos_ne_slot ⟨hlt, h⟩ k (turn_injective w _ hk)
  · obtain ⟨h₀, h₁⟩ := book_axis_of_outer (w := w) heq t
    rw [← e, hL.2 c u] at h₀ h₁
    set N := (Function.minimalPeriod (strandPerm w) (f c) : ℝ) * u
    obtain ⟨z, hzn, hz⟩ : ∃ z : ℂ, z.re < n ∧ pagePos n z = strandPos w (f c) N :=
      ⟨_, by linarith [(strand_re_mem w ((strandPerm w ^ ⌊N / (2 * Real.pi)⌋) (f c))
        (w.length * Int.fract (N / (2 * Real.pi)))).2], rfl⟩
    rw [← hz] at h₀ h₁
    exact stereoInv_cyl_axis hzn N ⟨h₀, h₁⟩

/-- **The open book covers the complement of the closed braid.** -/
theorem exists_book_eq (hL : IsClosedBraidFrom w f L)
    {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hy : ∀ c u, L.toSphere c u ≠ y) :
    ∃ p ∈ page n, (∀ k : Fin n, 1 / 20 < ‖p - k.val‖) ∧
      ∃ t ∈ Icc (0 : ℝ) 1, book w (p, t) = y := by
  by_cases hax : (y : EuclideanSpace ℝ (Fin 4)) 0 = 0 ∧ (y : EuclideanSpace ℝ (Fin 4)) 1 = 0
  · obtain ⟨p, hp, e⟩ := exists_book_eq_of_axis (w := w) hax.1 hax.2
    have hfar : ∀ k : Fin n, 1 / 20 < ‖p - k.val‖ := fun k => by
      by_contra hk
      exact (norm_add_nine_lt_of_near (p := p) (k := k) (by linarith [not_lt.1 hk])).ne hp
    exact ⟨p, ⟨hp.le, fun k => (hfar k).le⟩, hfar, 0, ⟨le_rfl, zero_le_one⟩, e⟩
  have hpole : y ≠ Knot.spherePole := fun h => hax (by simp [h, Knot.spherePole])
  obtain ⟨x, rfl⟩ : y ∈ range Knot.stereoInv :=
    ⟨_, Knot.stereoInv_stereoProj_of_ne_spherePole hpole⟩
  have hx : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h
    push Not at h
    refine hax ⟨?_, ?_⟩ <;> simp [Knot.stereoInv_apply, h.1, h.2]
  obtain ⟨z, t, hzn, ht, rfl⟩ := Straighten.exists_cylMap_eq (n := n) one_pos 0 x hx
  rw [zero_add] at ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
  simp only [Straighten.cylMap, div_one] at hy ⊢
  have hne : ∀ k : Fin n, turnInv w (w.length * t) z ≠ k.val := fun k hk => by
    obtain ⟨c, u, e⟩ := (exists_link_eq_cyl_iff hL hzn ht').2
      ⟨k, by rw [← turn_natCast w k, ← hk, turn_turnInv]⟩
    exact hy c u (congrArg Knot.stereoInv e)
  obtain ⟨p, hp, e⟩ := exists_bookPos_eq
    ((re_turn_lt_iff (w := w) (w.length * t)).1 (by rwa [turn_turnInv])) hne
  refine ⟨p, pageInterior_subset_page n hp, hp.2, t, ht', ?_⟩
  rw [book_eq_stereoInv (pageInterior_subset_page n hp) hp.1, e, turn_turnInv]

/-- **The fibres of the open book off the holes.** -/
theorem eq_of_book_eq {p q : ℂ} (hp : p ∈ page n) (hp' : ∀ k : Fin n, 1 / 20 < ‖p - k.val‖)
    (hq : q ∈ page n) (hq' : ∀ k : Fin n, 1 / 20 < ‖q - k.val‖) {t t' : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) (ht' : t' ∈ Ico (0 : ℝ) 1)
    (e : book w (p, t) = book w (q, t')) : p = q ∧ (t = t' ∨ ‖p + 9‖ = n + 9) := by
  rcases hp.1.lt_or_eq with hpl | hpe <;> rcases hq.1.lt_or_eq with hql | hqe
  · rw [book_eq_stereoInv hp hpl, book_eq_stereoInv hq hql] at e
    obtain ⟨h₁, j, hj⟩ := cyl_eq_cyl
      (show 0 < (pagePos n _).1 by simp [pagePos, turn_bookPos_lt hp hpl])
      (show 0 < (pagePos n _).1 by simp [pagePos, turn_bookPos_lt hq hql])
      (Knot.stereoInv_injective e)
    have hj' : t - t' = j := by
      have h2 : (t - t') * (2 * Real.pi) = j * (2 * Real.pi) := by linarith
      exact mul_right_cancel₀ (by positivity) h2
    have hj0 : j = 0 := by
      have h1 : (j : ℝ) < 1 := by linarith [ht.2, ht'.1]
      have h2 : (-1 : ℝ) < j := by linarith [ht'.2, ht.1]
      norm_cast at h1
      have h2' : (-1 : ℤ) < j := by exact_mod_cast h2
      omega
    obtain rfl : t = t' := by
      rw [hj0, Int.cast_zero] at hj'
      linarith
    exact ⟨bookPos_injOn ⟨hpl, hp'⟩ ⟨hql, hq'⟩
      (turn_injective w _ (pagePos_injective n h₁)), Or.inl rfl⟩
  · exfalso
    obtain ⟨h₀, h₁⟩ := book_axis_of_outer (w := w) hqe t'
    rw [← e, book_eq_stereoInv hp hpl] at h₀ h₁
    exact stereoInv_cyl_axis (turn_bookPos_lt hp hpl _) _ ⟨h₀, h₁⟩
  · exfalso
    obtain ⟨h₀, h₁⟩ := book_axis_of_outer (w := w) hpe t
    rw [e, book_eq_stereoInv hq hql] at h₀ h₁
    exact stereoInv_cyl_axis (turn_bookPos_lt hq hql _) _ ⟨h₀, h₁⟩
  · exact ⟨eq_of_book_eq_of_outer hpe hqe e, Or.inr hpe⟩

/-! ### The seam -/

theorem book_eq_seamBook {p : ℂ} (hp : p ∈ page n) (h : ‖p + 9‖ < n + 9) {t : ℝ} (ht : 0 ≤ t) :
    book w (p, t) = Knot.stereoInv (seamBook w (-t, p)) := by
  rw [book_eq_stereoInv hp h, seamBook]
  simp only [neg_neg]
  rw [seam_of_nonneg w (by positivity)]

theorem book_eq_seamBook_prev {p : ℂ} (hp : p ∈ page n) (h : ‖p + 9‖ < n + 9) {t : ℝ}
    (ht : t ≤ 0) :
    book w (p, t + 1) = Knot.stereoInv (seamBook w (-t, monodromy w p)) := by
  have hβ : monodromy w (bookPos n p) = bookPos n (monodromy w p) := by
    rw [bookPos, bookPos, squeeze_monodromy]
    exact (stretch_turn (norm_squeeze_add_nine_lt hp h) _).symm
  rw [book_eq_stereoInv hp h, seamBook]
  simp only [neg_neg]
  rw [seam_of_nonpos w (mul_nonpos_of_nonneg_of_nonpos (by positivity) ht), ← hβ, monodromy,
    turnInv_turn, mul_add, mul_one, mul_add, mul_one,
    show 2 * Real.pi * t + 2 * Real.pi = 2 * Real.pi * t + ((1 : ℤ) : ℝ) * (2 * Real.pi) by simp,
    cyl_add_int_mul_two_pi]

theorem contDiffAt_seamBook {x : ℝ × ℂ} (hx : x.2 ∈ pageInterior n) :
    ContDiffAt ℝ ∞ (seamBook w) x := by
  have h₁ : ContDiff ℝ ∞ fun y : ℝ × ℂ =>
      cyl (pagePos n (seam w (w.length * -y.1) y.2)) (2 * Real.pi * -y.1) :=
    contDiff_cyl ((contDiff_pagePos n).comp (contDiff_seam w (contDiff_const.mul contDiff_fst.neg)
      contDiff_snd)) (contDiff_const.mul contDiff_fst.neg)
  exact h₁.contDiffAt.comp x
    (contDiffAt_fst.prodMk ((contDiffAt_bookPos hx).comp x contDiffAt_snd))

theorem basisOneI_det (g : ℂ →L[ℝ] ℂ) :
    g.det = (g 1).re * (g I).im - (g I).re * (g 1).im := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

theorem det_cyl_basis {g : ℝ × ℂ →L[ℝ] ℂ} {z : ℂ} {θ a : ℝ} (hz : z.re < n) (ha : a < 0)
    (hg : 0 < (g.comp (ContinuousLinearMap.inr ℝ ℝ ℂ)).det)
    {F : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hF : ∀ v, F v = !₂[-(g v).re * Real.cos θ - (n - z.re) * Real.sin θ * (a * v.1),
      -(g v).re * Real.sin θ + (n - z.re) * Real.cos θ * (a * v.1), -(g v).im]) :
    0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      fun i => F (Manifold3.realComplexBasis i) := by
  rw [basisOneI_det] at hg
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at hg
  rw [Module.Basis.det_apply, Matrix.det_fin_three]
  simp [Module.Basis.toMatrix_apply, Manifold3.realComplexBasis_zero,
    Manifold3.realComplexBasis_one, Manifold3.realComplexBasis_two, hF]
  have hs := Real.cos_sq_add_sin_sq θ
  nlinarith [mul_pos (mul_pos (neg_pos.2 ha) (sub_pos.2 hz)) hg]

/-! ### The orientation of the map to the half-plane -/

theorem det_mul (c : ℂ) : (ContinuousLinearMap.mul ℝ ℂ c).det = normSq c := by
  have h := Clasper.LeafSqueeze.det_mul_add_smulRight c 0 0
  simpa using h

theorem det_comp (f g : ℂ →L[ℝ] ℂ) : (f.comp g).det = f.det * g.det :=
  LinearMap.det_comp _ _

theorem det_fderiv_squeeze_pos {p : ℂ} (hp : p ∈ pageInterior n) :
    0 < (fderiv ℝ (squeeze n) p).det := by
  by_cases h : ∃ k : Fin n, ‖p - k.val‖ < 1 / 2
  · obtain ⟨k, hk⟩ := h
    set o := p - k.val with ho
    set d := ‖o‖ with hd
    have hd0 : 1 / 20 < d := hp.2 k
    have hev : squeeze n =ᶠ[𝓝 p]
        fun q => (k.val : ℂ) + (holeScale ‖q - k.val‖ : ℝ) * (q - k.val) :=
      Filter.eventually_of_mem
        ((isOpen_lt (f := fun q : ℂ => ‖q - k.val‖) (by fun_prop) continuous_const).mem_nhds hk)
        fun q hq => squeeze_of_near (le_of_lt hq)
    have hP : HasDerivAt holeProfile (deriv holeProfile d) d :=
      (contDiff_holeProfile.differentiable (by simp) d).hasDerivAt
    have hpos : 1 ≤ deriv holeProfile d := by
      have h := monotone_holeProfile_sub.deriv_nonneg (x := d)
      rw [(hP.fun_sub (hasDerivAt_id' d)).deriv] at h
      linarith
    have hS : HasDerivAt holeScale ((deriv holeProfile d * d - holeProfile d * 1) / d ^ 2) d :=
      hP.div (hasDerivAt_id' d) (by linarith)
    set s' := (deriv holeProfile d * d - holeProfile d * 1) / d ^ 2 with hs'
    have hn : HasFDerivAt (fun v : ℂ => ‖v - k.val‖) (d⁻¹ • innerSL ℝ o) p := by
      have h := (hasStrictFDerivAt_norm_sq o).hasFDerivAt.sqrt (by
        rw [← hd]
        positivity)
      have e : (fun v : ℂ => √(‖v‖ ^ 2)) = fun v => ‖v‖ :=
        funext fun v => Real.sqrt_sq (norm_nonneg v)
      rw [e, Real.sqrt_sq (norm_nonneg o), ← hd] at h
      refine (h.comp p ((hasFDerivAt_id p).sub_const (k.val : ℂ))).congr_fderiv ?_
      ext v
      simp
      field_simp
    have hder : HasFDerivAt (squeeze n) (ContinuousLinearMap.mul ℝ ℂ (holeScale d : ℂ) +
        (innerSL ℝ o).smulRight ((s' / d : ℝ) * o)) p := by
      refine HasFDerivAt.congr_of_eventuallyEq ?_ hev
      refine ((((Complex.ofRealCLM.hasFDerivAt.comp p (hS.hasFDerivAt.comp p hn)).mul
        ((hasFDerivAt_id p).sub_const (k.val : ℂ))).const_add (k.val : ℂ))).congr_fderiv ?_
      ext v
      simp [← ho, ← hd]
      ring
    rw [hder.fderiv, Clasper.LeafSqueeze.det_mul_add_smulRight]
    have e : normSq (holeScale d : ℂ) +
        (starRingEnd ℂ o * (starRingEnd ℂ (holeScale d : ℂ) * ((s' / d : ℝ) * o))).re =
        holeScale d * deriv holeProfile d := by
      rw [Complex.conj_ofReal, Complex.normSq_ofReal,
        show starRingEnd ℂ o * ((holeScale d : ℂ) * ((s' / d : ℝ) * o)) =
          ((holeScale d * (s' / d) : ℝ) : ℂ) * (o * starRingEnd ℂ o) by push_cast; ring,
        Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq, ← hd,
        hs', holeScale]
      field_simp
      ring
    rw [e]
    exact mul_pos (div_pos (holeProfile_pos hd0) (by linarith)) (by linarith)
  · push Not at h
    have hev : squeeze n =ᶠ[𝓝 p] id := by
      refine Filter.eventually_of_mem ((isOpen_iInter_of_finite fun k : Fin n =>
        isOpen_lt (f := fun _ : ℂ => (1 / 10 : ℝ)) (g := fun q : ℂ => ‖q - k.val‖)
          continuous_const (by fun_prop)).mem_nhds (mem_iInter.2 fun k => ?_))
        fun q hq => squeeze_of_far fun k => (mem_iInter.1 hq k).le
      show (1 / 10 : ℝ) < ‖p - k.val‖
      linarith [h k]
    rw [hev.fderiv_eq, fderiv_id]
    simp [ContinuousLinearMap.det]

theorem det_fderiv_stretch_pos {p : ℂ} (hp : ‖p + 9‖ < n + 9) :
    0 < (fderiv ℝ (stretch n) p).det := by
  obtain ⟨hne, hlt⟩ := norm_add_nine_lt_iff.1 hp
  set v := (p - n)⁻¹ with hv
  have hv0 : v ≠ 0 := inv_ne_zero (sub_ne_zero.2 hne)
  have hu0 : v + (axisShift n v.re : ℝ) ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at this
    linarith [(add_axisShift_neg_iff (n := n)).2 hlt]
  have hev : stretch n =ᶠ[𝓝 p]
      fun q => (n : ℂ) + ((q - n)⁻¹ + (axisShift n ((q - n)⁻¹).re : ℝ))⁻¹ := by
    filter_upwards [isOpen_ne.mem_nhds hne] with q hq
    rw [← inv_stretch_sub hq, inv_inv, add_sub_cancel]
  have hinv : ∀ {z : ℂ}, z ≠ 0 →
      HasFDerivAt (fun z : ℂ => z⁻¹) (ContinuousLinearMap.mul ℝ ℂ (-(z ^ 2)⁻¹)) z :=
    fun {z} hz => by
    refine (((hasDerivAt_inv hz).hasFDerivAt).restrictScalars ℝ).congr_fderiv ?_
    ext u
    simp
    ring
  have hA : DifferentiableAt ℝ (axisShift n) v.re :=
    (contDiff_axisShift n).differentiable (by simp) _
  have hmono : 0 ≤ deriv (axisShift n) v.re := by
    have h : Monotone (axisShift n) := fun a b hab =>
      mul_le_mul_of_nonneg_right (Real.smoothTransition.monotone
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))) (by positivity)
    exact h.deriv_nonneg
  have hshift : HasFDerivAt (fun z : ℂ => z + (axisShift n z.re : ℝ))
      (ContinuousLinearMap.id ℝ ℂ +
        (innerSL ℝ (1 : ℂ)).smulRight ((deriv (axisShift n) v.re : ℝ) : ℂ)) v := by
    refine ((hasFDerivAt_id v).add (Complex.ofRealCLM.hasFDerivAt.comp v
      (hA.hasDerivAt.hasFDerivAt.comp v Complex.reCLM.hasFDerivAt))).congr_fderiv ?_
    ext u
    simp
  have h₁ := (hinv (sub_ne_zero.2 hne)).comp p ((hasFDerivAt_id p).sub_const (n : ℂ))
  have h₂ := hshift.comp p h₁
  have h₃ := ((hinv hu0).comp p h₂).const_add (n : ℂ)
  have hfd : HasFDerivAt (stretch n) _ p := h₃.congr_of_eventuallyEq hev
  rw [hfd.fderiv, det_comp, det_comp, det_comp, det_mul, det_mul,
    show ContinuousLinearMap.id ℝ ℂ = ContinuousLinearMap.mul ℝ ℂ 1 from
      ContinuousLinearMap.ext fun u => by simp,
    Clasper.LeafSqueeze.det_mul_add_smulRight, det_mul]
  simp
  have h₁' := Complex.normSq_pos.2 (sub_ne_zero.2 hne)
  have h₂' := Complex.normSq_pos.2 hu0
  positivity

theorem det_fderiv_bookPos_pos {p : ℂ} (hp : p ∈ pageInterior n) :
    0 < (fderiv ℝ (bookPos n) p).det := by
  have h := norm_squeeze_add_nine_lt (pageInterior_subset_page n hp) hp.1
  have e : fderiv ℝ (bookPos n) p =
      (fderiv ℝ (stretch n) (squeeze n p)).comp (fderiv ℝ (squeeze n) p) :=
    fderiv_comp p ((contDiffAt_stretch h).differentiableAt (by simp))
      ((contDiffAt_squeeze (ne_slot_of_mem_page (pageInterior_subset_page n hp))).differentiableAt
        (by simp))
  rw [e, det_comp]
  exact mul_pos (det_fderiv_stretch_pos h) (det_fderiv_squeeze_pos hp)

/-- **The orientation of the open book**: in the chart of pairs `(u, p)` it is positive. -/
theorem det_seamBook_pos {x : ℝ × ℂ} (hx : x.2 ∈ pageInterior n) :
    0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      fun i => fderiv ℝ (seamBook w) x (Manifold3.realComplexBasis i) := by
  set Φ : ℝ × ℂ → ℂ := fun y => seam w (w.length * -y.1) (bookPos n y.2) with hΦ
  have hsm : ContDiff ℝ ∞ fun y : ℝ × ℂ => seam w (w.length * -y.1) y.2 :=
    contDiff_seam w (contDiff_const.mul contDiff_fst.neg) contDiff_snd
  have hbd : DifferentiableAt ℝ (bookPos n) x.2 :=
    (contDiffAt_bookPos hx).differentiableAt (by simp)
  have hΦd : DifferentiableAt ℝ Φ x :=
    DifferentiableAt.comp (g := fun y : ℝ × ℂ => seam w (w.length * -y.1) y.2)
      (f := fun y : ℝ × ℂ => (y.1, bookPos n y.2)) x (hsm.differentiable (by simp) _)
      (differentiableAt_fst.prodMk (hbd.comp x differentiableAt_snd))
  set g := fderiv ℝ Φ x with hg
  have hre : HasFDerivAt (fun y => (n : ℝ) - (Φ y).re) (-(Complex.reCLM.comp g)) x :=
    (Complex.reCLM.hasFDerivAt.comp x hΦd.hasFDerivAt).const_sub _
  have him : HasFDerivAt (fun y => -(Φ y).im) (-(Complex.imCLM.comp g)) x :=
    (Complex.imCLM.hasFDerivAt.comp x hΦd.hasFDerivAt).neg
  have hθ : HasFDerivAt (fun y : ℝ × ℂ => 2 * Real.pi * -y.1)
      ((2 * Real.pi) • -ContinuousLinearMap.fst ℝ ℝ ℂ) x :=
    (hasFDerivAt_fst.neg).const_mul _
  have hF : ∀ v, fderiv ℝ (seamBook w) x v = !₂[-(g v).re * Real.cos (2 * Real.pi * -x.1) -
      (n - (Φ x).re) * Real.sin (2 * Real.pi * -x.1) * (-(2 * Real.pi) * v.1),
      -(g v).re * Real.sin (2 * Real.pi * -x.1) +
        (n - (Φ x).re) * Real.cos (2 * Real.pi * -x.1) * (-(2 * Real.pi) * v.1), -(g v).im] := by
    intro v
    have hd : DifferentiableAt ℝ (seamBook w) x :=
      (contDiffAt_seamBook hx).differentiableAt (by simp)
    ext i
    have hi : HasFDerivAt (fun y => seamBook w y i)
        ((EuclideanSpace.proj i).comp (fderiv ℝ (seamBook w) x)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hd.hasFDerivAt
    fin_cases i
    · have e := hi.unique (hre.mul hθ.cos)
      have := congrArg (fun T : ℝ × ℂ →L[ℝ] ℝ => T v) e
      simp at this ⊢
      rw [this]
      ring
    · have e := hi.unique (hre.mul hθ.sin)
      have := congrArg (fun T : ℝ × ℂ →L[ℝ] ℝ => T v) e
      simp at this ⊢
      rw [this]
      ring
    · have e := hi.unique him
      have := congrArg (fun T : ℝ × ℂ →L[ℝ] ℝ => T v) e
      simp at this ⊢
      exact this
  have hz : (Φ x).re < n := by
    have h := re_bookPos_lt (pageInterior_subset_page n hx) hx.1
    simp only [hΦ, seam, re_turn_lt_iff]
    exact (re_turn_lt_iff (w := w) w.length).1 (by rwa [turn_turnInv])
  refine det_cyl_basis (g := g) hz (neg_lt_zero.2 Real.two_pi_pos) ?_ hF
  have hsd : Differentiable ℝ (seam w (w.length * -x.1)) :=
    (contDiff_seam w contDiff_const contDiff_id).differentiable (by simp)
  have hcomp : g.comp (ContinuousLinearMap.inr ℝ ℝ ℂ) =
      (fderiv ℝ (seam w (w.length * -x.1)) (bookPos n x.2)).comp (fderiv ℝ (bookPos n) x.2) := by
    have h1 : HasFDerivAt (fun p : ℂ => Φ (x.1, p)) (g.comp (ContinuousLinearMap.inr ℝ ℝ ℂ))
        x.2 := by
      have hi : HasFDerivAt (fun p : ℂ => (x.1, p)) (ContinuousLinearMap.inr ℝ ℝ ℂ) x.2 :=
        hasFDerivAt_prodMk_right x.1 x.2
      exact HasFDerivAt.comp (g := Φ) x.2 hΦd.hasFDerivAt hi
    exact h1.unique ((hsd _).hasFDerivAt.comp x.2 hbd.hasFDerivAt)
  rw [hcomp]
  simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  exact mul_pos (det_fderiv_seam_pos w _ _) (det_fderiv_bookPos_pos hx)

end DefectTQFT.SurgeryHQFT.OpenBook
