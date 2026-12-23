/-
The words of paths after an exchange of two neighbouring marked points.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.Exchange

/-!
# The words of paths after an exchange

An exchange of two neighbouring marked points changes the paths that go between these points and the
path to the first of them.  Their new words are read off from the places where the images of
straight paths cross the real line.

## Main definitions

* `DefectTQFT.RTDefect.piece p s t`: the piece of a path between two times.

## Main results

* `DefectTQFT.RTDefect.word_upright`: paths between neighbouring marked points.
* `DefectTQFT.RTDefect.word_drop`: paths to the marked points.
-/

open OnePoint Set Surface.Planar

noncomputable section

namespace DefectTQFT.RTDefect

variable {N : ℕ}

/-! ### Paths in the plane -/

/-- A path in the plane that avoids the marked points, for all times. -/
def planePath (N : ℕ) (q : ℝ → ℂ) (hq : Continuous q) (h : ∀ t (j : Fin N), q t ≠ j) :
    C(ℝ, Unmarked N) :=
  ⟨fun t => ⟨q t, fun j => coe_injective.ne (h t j)⟩,
    Continuous.subtype_mk (continuous_coe.comp hq) _⟩

/-- The piece of a path between two times. -/
def piece (p : C(ℝ, Unmarked N)) (s t : ℝ) : Path.Homotopic.Quotient (p s) (p t) :=
  (Path.Homotopic.Quotient.mk ⟨⟨fun u : unitInterval => AffineMap.lineMap s t (u : ℝ), by
    simp only [AffineMap.lineMap_apply_module]
    fun_prop⟩, by simp, by simp⟩ : Path.Homotopic.Quotient s t).map p

theorem piece_trans (p : C(ℝ, Unmarked N)) (r s t : ℝ) :
    (piece p r s).trans (piece p s t) = piece p r t := by
  rw [piece, piece, piece, ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_trans, ← Path.map_trans, Path.Homotopic.Quotient.mk_map]
  exact congrArg _ (Subsingleton.elim _ _)

namespace IsPathValue

variable {V : ∀ a b : Unmarked N, Path.Homotopic.Quotient a b → FreeGroup (Fin (N - 1))}
  (hV : IsPathValue V)
include hV

/-- The word of a piece that crosses the real line at most between `i - 1` and `i`. -/
theorem piece {i : ℕ} (hi : i ≤ N) {p : C(ℝ, Unmarked N)} {q : ℝ → ℂ}
    (hq : ∀ t, (p t : OnePoint ℂ) = q t) {s t : ℝ}
    (h : ∀ u ∈ uIcc s t, (q u).im = 0 → (i : ℝ) - 1 < (q u).re ∧ (q u).re < i) :
    V _ _ (RTDefect.piece p s t) =
      (if 0 < (q s).im then gap N i else 1) * (if 0 < (q t).im then gap N i else 1)⁻¹ := by
  rw [RTDefect.piece, ← Path.Homotopic.Quotient.mk_map, hV.through hi ⟨_, rfl, fun u =>
      ⟨q (AffineMap.lineMap s t (u : ℝ)), hq _, h _ ?_⟩⟩,
    sideWord_of_coe (hq s).symm, sideWord_of_coe (hq t).symm]
  rw [← segment_eq_uIcc, segment_eq_image_lineMap]
  exact mem_image_of_mem _ u.2

/-- Maps respect decompositions of words. -/
theorem map_mul {a b b' c a' c' : Unmarked N} {η : Path.Homotopic.Quotient a' c'}
    {γ : Path.Homotopic.Quotient a b} {δ : Path.Homotopic.Quotient b' c} (ha : a' = a)
    (hb : b' = b) (hc : c' = c) (h : V _ _ η = V _ _ γ * V _ _ δ) (g : C(Unmarked N, Unmarked N)) :
    V _ _ (η.map g) = V _ _ (γ.map g) * V _ _ (δ.map g) := by
  subst ha hb hc
  obtain rfl : η = γ.trans δ := (hV.bijective _ _).injective (h.trans (hV.trans _ _).symm)
  induction γ using Path.Homotopic.Quotient.ind with | mk p => ?_
  induction δ using Path.Homotopic.Quotient.ind with | mk q => ?_
  rw [← hV.trans, ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map,
    Path.map_trans]
  rfl

/-- Maps respect inverses. -/
theorem map_symm {a b : Unmarked N} (γ : Path.Homotopic.Quotient a b)
    (g : C(Unmarked N, Unmarked N)) : V _ _ (γ.symm.map g) = (V _ _ (γ.map g))⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← hV.map_mul (η := .refl a) rfl rfl rfl (by rw [hV.refl, hV.symm, mul_inv_cancel])]
  exact hV.refl _

end IsPathValue

/-! ### Exchanges -/

/-- The horizontal path at the height `y`. -/
def level (N : ℕ) {y : ℝ} (hy : y ≠ 0) : C(ℝ, Unmarked N) :=
  planePath N (fun t => t + y * Complex.I) (by fun_prop) fun t j h => hy (by
    simpa using congrArg Complex.im h)

/-- The vertical path between `k - 1` and `k`. -/
def upright (N k : ℕ) : C(ℝ, Unmarked N) :=
  planePath N (fun t => (k - 1 / 2 : ℝ) + t * Complex.I) (by fun_prop) fun t j h => by
    have h := congrArg Complex.re h
    simp at h
    have h1 : (2 * k : ℝ) = 2 * (j : ℕ) + 1 := by linarith
    have : 2 * k = 2 * (j : ℕ) + 1 := by exact_mod_cast h1
    omega

/-- The vertical path to the point straight above the marked point `j`. -/
def drop (N j : ℕ) : C(ℝ, Unmarked N) :=
  planePath N (fun t => j + (max t (1 / 4) : ℝ) * Complex.I) (by fun_prop) fun t k h => by
    have h := congrArg Complex.im h
    have := le_max_right t (1 / 4 : ℝ)
    simp [-one_div] at h
    linarith

section Exchange

variable {V : ∀ a b : Unmarked N, Path.Homotopic.Quotient a b → FreeGroup (Fin (N - 1))}
  (hV : IsPathValue V) {i : ℕ} {g : C(Unmarked N, Unmarked N)}
  (hg : ∀ a, (g a : OnePoint ℂ) = (exchange i).onePointCongr a)

/-- Points far from the real line are fixed. -/
theorem exchange_of_im {i : ℕ} {z : ℂ} (h : 1 ≤ |z.im|) : exchange i z = z :=
  exchange_of_le (h.trans (by simpa using Complex.abs_im_le_norm (z - (i + 1 / 2))))

/-- The points of the line halfway between the two points. -/
theorem exchange_middle (i : ℕ) (v : ℝ) :
    ∃ θ : ℝ, exchange i ((i + 1 / 2 : ℝ) + v / 2 * Complex.I) =
    (i + 1 / 2 - v / 2 * Real.sin θ : ℝ) + (v / 2 * Real.cos θ : ℝ) * Complex.I ∧
      θ ∈ Icc 0 Real.pi ∧ (|v| ≤ 8 / 5 → θ = Real.pi) := by
  obtain ⟨hp0, hp1⟩ := profile_mem (8 / 5) 2 |v|
  refine ⟨Real.pi * profile (8 / 5) 2 |v|, ?_,
    ⟨by positivity, mul_le_of_le_one_right Real.pi_pos.le hp1⟩,
    fun h => by rw [profile_eq_one (by norm_num) h, mul_one]⟩
  have hn : ‖(v * Complex.I : ℂ)‖ = |v| := by simp
  have hle (b : ℝ) (hb : |b| = 1) : 3 / 5 ≤ ‖(v * Complex.I : ℂ) + b‖ := by
    have h := Complex.abs_re_le_norm ((v * Complex.I : ℂ) + b)
    simp [hb] at h
    linarith
  rw [exchange_apply, show (((i + 1 / 2 : ℝ) : ℂ) + v / 2 * Complex.I - (i + 1 / 2)) * 2 =
      v * Complex.I by push_cast; ring,
    halfTwist_of_le (by simpa using hle 1 (by simp))
      (by simpa [sub_eq_add_neg] using hle (-1) (by simp)),
    hn, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  linear_combination (v / 2 * Complex.sin (Real.pi * profile (8 / 5) 2 |v|) : ℂ) * Complex.I_sq

include hV hg

/-- The images of the paths between neighbouring marked points. -/
theorem word_upright (hi : i + 2 ≤ N) {k : ℕ} (hk : k ≤ N) :
    V _ _ ((piece (upright N k) 1 (-1)).map g) =
      if k = i + 1 then gap N i * (gap N (i + 1))⁻¹ * gap N (i + 2) else gap N k := by
  let p := g.comp (upright N k)
  change V (p 1) (p (-1)) (piece p 1 (-1)) = _
  split_ifs with h
  · subst h
    let q (t : ℝ) : ℂ := exchange i ((i + 1 / 2 : ℝ) + (2 * t : ℝ) / 2 * Complex.I)
    have hq (t : ℝ) : (p t : OnePoint ℂ) = q t := by
      refine (hg _).trans (congrArg (fun z => ((exchange i z : ℂ) : OnePoint ℂ)) ?_)
      push_cast
      ring
    have hre {t : ℝ} (ht : t ≠ 0) (h : (q t).im = 0) : (q t).re = i + 1 / 2 - t := by
      obtain ⟨θ, hθ, ⟨h0, hpi⟩, -⟩ := exchange_middle i (2 * t)
      simp only [q, hθ] at h ⊢
      have hc : Real.cos θ = 0 := by simpa [ht, -Complex.ofReal_cos] using h
      have hs : Real.sin θ = 1 := by
        have h1 := Real.sin_sq_add_cos_sq θ
        have h2 := Real.sin_nonneg_of_nonneg_of_le_pi h0 hpi
        rw [hc] at h1
        nlinarith
      simp [hs]
    have hin {t : ℝ} (ht : |t| ≤ 4 / 5) : q t = (i + 1 / 2 : ℝ) - t * Complex.I := by
      obtain ⟨θ, hθ, -, hpi⟩ := exchange_middle i (2 * t)
      simp only [q]
      rw [hθ, hpi (by rw [abs_mul, abs_two]; linarith), Real.sin_pi, Real.cos_pi]
      push_cast
      ring
    have hout {t : ℝ} (ht : 1 ≤ |t|) : (q t).im = t := by
      simp only [q]
      rw [exchange_of_im (by simpa using ht)]
      simp
    have h1 := hV.piece (i := i) (by omega) hq (s := 1) (t := 4 / 5) fun u hu h => by
      rw [uIcc_of_ge (by norm_num)] at hu
      rw [hre (by linarith [hu.1]) h]
      constructor <;> linarith [hu.1, hu.2]
    have h2 := hV.piece (i := i + 1) hk hq (s := 4 / 5) (t := -(4 / 5)) fun u hu h => by
      rw [uIcc_of_ge (by norm_num)] at hu
      rw [hin (abs_le.2 hu)]
      push_cast
      constructor <;> simp
      norm_num
    have h3 := hV.piece (i := i + 2) hi hq (s := -(4 / 5)) (t := -1) fun u hu h => by
      rw [uIcc_of_ge (by norm_num)] at hu
      rw [hre (by linarith [hu.2]) h]
      push_cast
      constructor <;> linarith [hu.1, hu.2]
    have e1 : (q (4 / 5)).im = -(4 / 5) := by rw [hin (by norm_num)]; simp
    have e2 : (q (-(4 / 5))).im = 4 / 5 := by rw [hin (by norm_num)]; simp
    rw [← piece_trans _ 1 (4 / 5), ← piece_trans _ (4 / 5) (-(4 / 5)), hV.trans, hV.trans, h1, h2,
      h3, hout (t := 1) (by simp), hout (t := -1) (by simp), e1, e2]
    norm_num
    group
  · refine (hV.piece hk (q := fun t => (k - 1 / 2 : ℝ) + t * Complex.I) (fun t => ?_)
      fun u _ _ => ?_).trans ?_
    · refine (hg _).trans (congrArg ((↑) : ℂ → OnePoint ℂ) (exchange_of_le ?_))
      refine le_trans ?_ (Complex.abs_re_le_norm _)
      have h1 : (1 : ℤ) ≤ |(k : ℤ) - 1 - i| := Int.one_le_abs (by omega)
      have h2 : (((k - 1 / 2 : ℝ) : ℂ) + t * Complex.I - (i + 1 / 2)).re = k - 1 - i := by
        simp
        ring
      rw [h2]
      exact_mod_cast h1
    · constructor <;> simp; norm_num
    · norm_num

/-- The images of horizontal paths far from the real line. -/
theorem word_level {y : ℝ} (hy : y ≠ 0) (hy' : 1 ≤ |y|) (s t : ℝ) :
    V _ _ ((piece (level N hy) s t).map g) = 1 := by
  let p := g.comp (level N hy)
  change V (p s) (p t) (piece p s t) = 1
  refine (hV.piece (Nat.zero_le N) (q := fun t => t + y * Complex.I) (fun t => ?_)
    fun u _ h => (hy (by simpa using h)).elim).trans ?_
  · exact (hg _).trans (congrArg ((↑) : ℂ → OnePoint ℂ) (exchange_of_im (by simpa using hy')))
  · simp

/-- The images of the paths to the marked points. -/
theorem word_drop (hi : i + 2 ≤ N) (j : ℕ) : V _ _ ((piece (drop N j) 1 (1 / 4)).map g) =
    if j = i then gap N i * (gap N (i + 1))⁻¹ else 1 := by
  let p := g.comp (drop N j)
  change V (p 1) (p (1 / 4)) (piece p 1 (1 / 4)) = _
  by_cases hj : j = i ∨ j = i + 1
  · obtain ⟨a, k, ha, hja, hka, hk, hval⟩ : ∃ (a : ℝ) (k : ℕ), (a = 1 ∨ a = -1) ∧
        (j : ℝ) = i + 1 / 2 + a / 2 ∧ (k : ℝ) = i + 1 / 2 - a / 2 ∧ k ≤ N ∧
          (if j = i then gap N i * (gap N (i + 1))⁻¹ else 1) = gap N i * (gap N k)⁻¹ := by
      rcases hj with rfl | rfl
      · exact ⟨-1, j + 1, Or.inr rfl, by ring, by push_cast; ring, by omega, if_pos rfl⟩
      · exact ⟨1, i, Or.inl rfl, by push_cast; ring, by ring, by omega, by simp⟩
    have ha' : |a| = 1 := by rcases ha with rfl | rfl <;> simp
    let q (t : ℝ) : ℂ := exchange i (j + (max t (1 / 4) : ℝ) * Complex.I)
    have hq (t : ℝ) : (p t : OnePoint ℂ) = q t := hg _
    have hqt {t : ℝ} (ht : 1 / 4 ≤ t) :
        q t = halfTwist (a + (2 * t : ℝ) * Complex.I) / 2 + (i + 1 / 2 : ℝ) := by
      simp only [q]
      rw [max_eq_left ht, exchange_apply, show (j : ℂ) = ((j : ℝ) : ℂ) by simp, hja]
      push_cast
      ring_nf
    have e1 : (q 1).im = 1 := by
      simp only [q]
      rw [exchange_of_im (by norm_num)]
      norm_num
    have e2 : (q (3 / 10)).im = -(3 / 10) := by
      obtain ⟨θ, -, hθ0, hθ⟩ := halfTwist_collar ha (v := 2 * (3 / 10)) (by norm_num) (by norm_num)
      rw [hqt (by norm_num), hθ, hθ0 (by norm_num), Real.cos_zero]
      norm_num
    have e3 : (q (1 / 4)).im = 1 / 4 := by
      simp only [q, max_self]
      rcases hj with rfl | rfl
      · rw [exchange_left (by norm_num)]
        norm_num
      · rw [exchange_right (by norm_num)]
        norm_num
    have h1 := hV.piece (i := i) (by omega) hq (s := 1) (t := 3 / 10) fun u hu h => by
      rw [uIcc_of_ge (by norm_num)] at hu
      rw [hqt (by linarith [hu.1])] at h ⊢
      have h0 := re_halfTwist_of_im_eq_zero ha' (v := 2 * u) (by linarith [hu.1]) (by simpa using h)
      have hs := Real.sq_sqrt (show 0 ≤ 1 + (2 * u) ^ 2 by positivity)
      have hs0 := Real.sqrt_nonneg (1 + (2 * u) ^ 2)
      have hre : (halfTwist (a + (2 * u : ℝ) * Complex.I) / 2 + (i + 1 / 2 : ℝ)).re =
          -√(1 + (2 * u) ^ 2) / 2 + (i + 1 / 2) := by
        rw [← h0]
        simp
      rw [hre]
      have h2 : 1 < √(1 + (2 * u) ^ 2) := by nlinarith [hu.1]
      have h3 : √(1 + (2 * u) ^ 2) < 3 := by nlinarith [hu.1, hu.2]
      constructor <;> linarith
    have h2 := hV.piece (i := k) hk hq (s := 3 / 10) (t := 1 / 4) fun u hu h => by
      rw [uIcc_of_ge (by norm_num)] at hu
      rw [hqt (by linarith [hu.1])] at h ⊢
      obtain ⟨θ, ⟨h0, hpi⟩, -, hθ⟩ := halfTwist_collar ha (v := 2 * u) (by linarith [hu.1])
        (by linarith [hu.2])
      rw [hθ] at h ⊢
      have hu0 : u ≠ 0 := by linarith [hu.1]
      have hc : Real.cos θ = 0 := by simpa [hu0, -Complex.ofReal_cos] using h
      have hs : Real.sin θ = 1 := by
        have h1 := Real.sin_sq_add_cos_sq θ
        have h2 := Real.sin_nonneg_of_nonneg_of_le_pi h0 hpi
        rw [hc] at h1
        nlinarith
      have hre : (((-a - 2 * u * Real.sin θ : ℝ) - (2 * u * Real.cos θ : ℝ) * Complex.I : ℂ) / 2 +
          (i + 1 / 2 : ℝ)).re = k - u := by
        rw [hs, hka]
        simp
        ring
      rw [hre]
      constructor <;> linarith [hu.1, hu.2]
    rw [← piece_trans _ 1 (3 / 10), hV.trans, h1, h2, e1, e2, e3, hval]
    norm_num
  · rw [if_neg fun h => hj (Or.inl h)]
    have hpos (u : ℝ) : 0 < (j + (max u (1 / 4) : ℝ) * Complex.I : ℂ).im := by
      have := le_max_right u (1 / 4 : ℝ)
      simp [-one_div]
    refine (hV.piece (Nat.zero_le N) (q := fun t => j + (max t (1 / 4) : ℝ) * Complex.I)
      (fun t => ?_) fun u _ h => ((hpos u).ne' h).elim).trans ?_
    · refine (hg _).trans (congrArg ((↑) : ℂ → OnePoint ℂ) (exchange_of_le ?_))
      refine le_trans ?_ (Complex.abs_re_le_norm _)
      have h2 : (j + (max t (1 / 4) : ℝ) * Complex.I - (i + 1 / 2) : ℂ).re = j - i - 1 / 2 := by
        simp
        ring
      rw [h2, le_abs]
      rcases lt_or_ge j i with h | h
      · have h : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
        exact Or.inr (by linarith)
      · have h : i + 2 ≤ j := by omega
        have h : (i : ℝ) + 2 ≤ j := by exact_mod_cast h
        exact Or.inl (by linarith)
    · simp

end Exchange

end DefectTQFT.RTDefect
