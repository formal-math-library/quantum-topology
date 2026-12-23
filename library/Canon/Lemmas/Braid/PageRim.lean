/-
The circle around all removed points of the page of a closed braid.
-/
import Canon.Lemmas.Braid.PageCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The circle around all removed points of the page

The circle of radius `n / 2` about `(n - 1) / 2` lies in the page and encloses all removed
points.  Every crossing function takes the value `x_0 ⋯ x_{n-1}` on it.

## Main definitions

* `Braid.Straighten.rimCircle`: the circle, from its lowest point, counterclockwise.

## Main results

* `Braid.Straighten.rimCircle_mem_page`, `Braid.Straighten.cocycle_rimCircle`.
-/

open Set MulOpposite unitInterval

noncomputable section

namespace Braid.Straighten

variable {n : ℕ}

/-- The centre of the circle around all removed points. -/
def rimCentre (n : ℕ) : ℝ := ((n : ℝ) - 1) / 2

/-- The circle of radius `n / 2` about `(n - 1) / 2`, run through counterclockwise from its
lowest point. -/
def rimCircle (n : ℕ) :
    Path ((rimCentre n : ℂ) - ((n : ℝ) / 2 : ℝ) * Complex.I)
      ((rimCentre n : ℂ) - ((n : ℝ) / 2 : ℝ) * Complex.I) where
  toFun t := (rimCentre n : ℂ) -
    ((n : ℝ) / 2 : ℝ) * Complex.I * Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- The real part of a point of the circle. -/
theorem re_rimCircle (n : ℕ) (t : I) :
    (rimCircle n t).re = rimCentre n + n / 2 * Real.sin (2 * Real.pi * t) := by
  show ((rimCentre n : ℂ) - ((n : ℝ) / 2 : ℝ) * Complex.I *
    Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)).re = _
  simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  ring

/-- The imaginary part of a point of the circle. -/
theorem im_rimCircle (n : ℕ) (t : I) :
    (rimCircle n t).im = -(n / 2 * Real.cos (2 * Real.pi * t)) := by
  show ((rimCentre n : ℂ) - ((n : ℝ) / 2 : ℝ) * Complex.I *
    Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)).im = _
  simp only [Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  ring

/-- The circle lies in the page. -/
theorem rimCircle_mem_page (hn : 1 ≤ n) (t : I) : rimCircle n t ∈ page n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨?_, fun k hk => ?_⟩
  · rw [re_rimCircle, rimCentre]
    nlinarith [Real.sin_le_one (2 * Real.pi * (t : ℝ))]
  · have hk' : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
    have h1 : ((rimCircle n t).re - rimCentre n) ^ 2 + (rimCircle n t).im ^ 2 =
        ((n : ℝ) / 2) ^ 2 := by
      rw [re_rimCircle, im_rimCircle, add_sub_cancel_left, neg_sq]
      linear_combination ((n : ℝ) / 2) ^ 2 * Real.sin_sq_add_cos_sq (2 * Real.pi * (t : ℝ))
    rw [hk] at h1
    simp only [rimCentre, Complex.natCast_re, Complex.natCast_im] at h1
    nlinarith [(Nat.cast_nonneg k.val : (0 : ℝ) ≤ k.val)]

/-- The parameter at which the upper half of the circle has the real part `x`. -/
def rimParam (n : ℕ) (x : ℝ) : I :=
  ⟨1 / 2 - Real.arcsin ((x - rimCentre n) / (n / 2)) / (2 * Real.pi), by
    have h1 := Real.arcsin_le_pi_div_two ((x - rimCentre n) / (n / 2))
    have h2 := Real.neg_pi_div_two_le_arcsin ((x - rimCentre n) / (n / 2))
    have hp := Real.pi_pos
    constructor
    · rw [sub_nonneg, div_le_iff₀ (by positivity)]
      linarith
    · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
      linarith⟩

/-- The parameters of the upper half go down as the real part goes up. -/
theorem rimParam_anti (n : ℕ) {x y : ℝ} (h : x ≤ y) : rimParam n y ≤ rimParam n x := by
  refine Subtype.mk_le_mk.2 ?_
  have : (x - rimCentre n) / ((n : ℝ) / 2) ≤ (y - rimCentre n) / (n / 2) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  gcongr

/-- The real part of the circle at the parameters of the upper half. -/
theorem re_rimCircle_rimParam (hn : 1 ≤ n) {x : ℝ} (h1 : -(1 / 2) ≤ x) (h2 : x ≤ n - 1 / 2) :
    (rimCircle n (rimParam n x)).re = x := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [re_rimCircle]
  show rimCentre n + n / 2 * Real.sin (2 * Real.pi *
    (1 / 2 - Real.arcsin ((x - rimCentre n) / (n / 2)) / (2 * Real.pi))) = x
  rw [show 2 * Real.pi * (1 / 2 - Real.arcsin ((x - rimCentre n) / (n / 2)) / (2 * Real.pi)) =
    Real.pi - Real.arcsin ((x - rimCentre n) / (n / 2)) by field_simp, Real.sin_pi_sub,
    Real.sin_arcsin]
  · field_simp
    ring
  · rw [le_div_iff₀ (by positivity), rimCentre]
    linarith
  · rw [div_le_iff₀ (by positivity), rimCentre]
    linarith

/-- Between two parameters of the upper half the real part lies between the two real parts. -/
theorem re_rimCircle_mem_Icc (hn : 1 ≤ n) {a b : ℝ} (ha : -(1 / 2) ≤ a) (hb : b ≤ n - 1 / 2)
    (hab : a ≤ b) {t : I} (h1 : rimParam n b ≤ t) (h2 : t ≤ rimParam n a) :
    (rimCircle n t).re ∈ Icc a b := by
  have hp := Real.pi_pos
  have hr : ∀ x, 1 / 4 ≤ (rimParam n x : ℝ) ∧ (rimParam n x : ℝ) ≤ 3 / 4 := fun x => by
    have h1 := Real.arcsin_le_pi_div_two ((x - rimCentre n) / (n / 2))
    have h2 := Real.neg_pi_div_two_le_arcsin ((x - rimCentre n) / (n / 2))
    show 1 / 4 ≤ 1 / 2 - Real.arcsin ((x - rimCentre n) / (n / 2)) / (2 * Real.pi) ∧
      1 / 2 - Real.arcsin ((x - rimCentre n) / (n / 2)) / (2 * Real.pi) ≤ 3 / 4
    constructor
    · rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
      linarith
    · rw [sub_le_comm, le_div_iff₀ (by positivity)]
      linarith
  have hmono : ∀ u v : ℝ, 1 / 4 ≤ u → u ≤ v → v ≤ 3 / 4 →
      Real.sin (2 * Real.pi * v) ≤ Real.sin (2 * Real.pi * u) := fun u v hu huv hv => by
    rw [← Real.sin_pi_sub (2 * Real.pi * v), ← Real.sin_pi_sub (2 * Real.pi * u)]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith) (by nlinarith) (by nlinarith)
  have h3 : (rimParam n b : ℝ) ≤ t := h1
  have h4 : (t : ℝ) ≤ rimParam n a := h2
  constructor
  · rw [← re_rimCircle_rimParam hn ha (hab.trans hb), re_rimCircle, re_rimCircle]
    nlinarith [hmono _ _ ((hr b).1.trans h3) h4 (hr a).2, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  · rw [← re_rimCircle_rimParam hn (ha.trans hab) hb, re_rimCircle, re_rimCircle]
    nlinarith [hmono _ _ (hr b).1 h3 (h4.trans (hr a).2), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- **The crossing function on the circle around all removed points.** -/
theorem cocycle_rimCircle {Ψ : ∀ a b : ℂ, Path a b → (FreeGroup (Fin n))ᵐᵒᵖ}
    (hM : ∀ {a b c : ℂ} (p : Path a b) (q : Path b c), (∀ t, p t ∈ page n) →
      (∀ t, q t ∈ page n) → Ψ _ _ (p.trans q) = Ψ _ _ p * Ψ _ _ q)
    (hH : ∀ {a b : ℂ} (p q : Path a b) (hp : ∀ t, p t ∈ page n) (hq : ∀ t, q t ∈ page n),
      (p.subtypeMk hp).Homotopic (q.subtypeMk hq) → Ψ _ _ p = Ψ _ _ q)
    (hC : ∀ {a b : ℂ} (p : Path a b), (∀ t, p t ∈ pageCut n) → Ψ _ _ p = 1)
    (hS : ∀ (k : Fin n) {a b : ℂ} (p : Path a b), (∀ t, p t ∈ sheet n k) →
      Ψ _ _ p = op (side k b * (side k a)⁻¹))
    (hn : 1 ≤ n) :
    Ψ _ _ (rimCircle n) = op (List.ofFn FreeGroup.of).prod := by
  set c := rimCircle n with hc
  have hcp : ∀ t, c t ∈ page n := rimCircle_mem_page hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  -- the value of an arc, multiplicative in its end points
  set F : I → I → (FreeGroup (Fin n))ᵐᵒᵖ := fun u v => Ψ _ _ (c.subpath u v) with hF
  have hmul : ∀ u v w, F u v * F v w = F u w := fun u v w => by
    simp only [hF]
    rw [← hM (c.subpath u v) (c.subpath v w) (fun t => hcp _) fun t => hcp _]
    refine hH _ _ (Path.trans_mem (fun t => hcp _) fun t => hcp _) (fun t => hcp _) ?_
    refine Path.Homotopic.of_forall_eq (fun t => ?_) (fun t => rfl)
      ⟨Path.Homotopy.subpathTransSubpath (c.subtypeMk hcp) u v w⟩
    refine Subtype.ext ?_
    simp only [Path.trans_apply, Path.subtypeMk, Path.coe_mk', ContinuousMap.coe_mk]
    split_ifs <;> rfl
  -- the part of the upper half between two neighbouring half integers
  have hstep : ∀ k : Fin n,
      F (rimParam n (k.val + 1 / 2)) (rimParam n (k.val - 1 / 2)) = op (FreeGroup.of k) := by
    intro k
    have hk : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
    have hk0 := (Nat.cast_nonneg k.val : (0 : ℝ) ≤ k.val)
    have hcut : ∀ a b : ℝ, -(1 / 2) ≤ a → b ≤ n - 1 / 2 → a ≤ b →
        (∀ j : Fin n, ¬(a ≤ j.val ∧ (j.val : ℝ) ≤ b)) →
          F (rimParam n b) (rimParam n a) = 1 := fun a b ha hb hab hj => hC _ fun t => by
      have hre := re_rimCircle_mem_Icc hn ha hb hab
        (Icc.le_convexComb (rimParam_anti n hab) t) (Icc.convexComb_le (rimParam_anti n hab) t)
      exact ⟨(hcp _).1, fun j h => hj j ⟨h.1 ▸ hre.1, h.1 ▸ hre.2⟩⟩
    have hoff : ∀ (j : Fin n) (a b : ℝ), (k.val : ℝ) - 1 / 2 ≤ a → b ≤ k.val + 1 / 2 →
        a ≤ j.val → (j.val : ℝ) ≤ b → j.val = k.val := fun j a b ha hb h1 h2 => by
      have h3 : j.val < k.val + 1 := by exact_mod_cast (by linarith : (j.val : ℝ) < k.val + 1)
      have h4 : k.val < j.val + 1 := by exact_mod_cast (by linarith : (k.val : ℝ) < j.val + 1)
      omega
    rw [← hmul _ (rimParam n (k.val + 1 / 8)) _,
      ← hmul (rimParam n (k.val + 1 / 8)) (rimParam n (k.val - 1 / 8)) _,
      hcut (k.val + 1 / 8) (k.val + 1 / 2) (by linarith) (by linarith) (by linarith)
        fun j ⟨h1, h2⟩ => by
        have := hoff j _ _ (by linarith) le_rfl h1 h2
        rw [this] at h1
        linarith,
      hcut (k.val - 1 / 2) (k.val - 1 / 8) (by linarith) (by linarith) (by linarith)
        fun j ⟨h1, h2⟩ => by
        have := hoff j _ _ le_rfl (by linarith) h1 h2
        rw [this] at h2
        linarith]
    rw [one_mul, mul_one]
    show Ψ _ _ _ = _
    rw [hS k _ fun t => ?_]
    · have e1 := re_rimCircle_rimParam hn (x := k.val + 1 / 8) (by linarith) (by linarith)
      have e2 := re_rimCircle_rimParam hn (x := k.val - 1 / 8) (by linarith) (by linarith)
      rw [side, side, hc, e1, e2, if_pos (by linarith), if_neg (by linarith), inv_one, mul_one]
    · have hle : rimParam n (k.val + 1 / 8) ≤ rimParam n (k.val - 1 / 8) :=
        rimParam_anti n (by linarith)
      have hre := re_rimCircle_mem_Icc hn (a := k.val - 1 / 8) (b := k.val + 1 / 8) (by linarith)
        (by linarith) (by linarith) (Icc.le_convexComb hle t) (Icc.convexComb_le hle t)
      set s := Icc.convexComb (rimParam n (k.val + 1 / 8)) (rimParam n (k.val - 1 / 8)) t
      show |(c s).re - k.val| < 1 / 4 ∧ 0 < (c s).im
      refine ⟨abs_lt.2 ⟨by rw [hc]; linarith [hre.1], by rw [hc]; linarith [hre.2]⟩, ?_⟩
      have hup : 1 / 4 ≤ (s : ℝ) ∧ (s : ℝ) ≤ 3 / 4 := by
        constructor
        · refine le_trans ?_ (Icc.le_convexComb hle t : (rimParam n _ : ℝ) ≤ _)
          show 1 / 4 ≤ 1 / 2 - _ / (2 * Real.pi)
          rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
          linarith [Real.arcsin_le_pi_div_two ((((k : ℕ) : ℝ) + 1 / 8 - rimCentre n) / (n / 2))]
        · refine le_trans (Icc.convexComb_le hle t : (_ : ℝ) ≤ rimParam n _) ?_
          show 1 / 2 - _ / (2 * Real.pi) ≤ 3 / 4
          rw [sub_le_comm, le_div_iff₀ (by positivity)]
          linarith [Real.neg_pi_div_two_le_arcsin
            ((((k : ℕ) : ℝ) - 1 / 8 - rimCentre n) / (n / 2))]
      rw [hc, im_rimCircle, neg_pos]
      refine mul_neg_of_pos_of_neg (by positivity) (lt_of_le_of_ne ?_ ?_)
      · exact Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith [Real.pi_pos])
          (by nlinarith [Real.pi_pos])
      · intro h0
        have h5 := Real.sin_sq_add_cos_sq (2 * Real.pi * (s : ℝ))
        rw [h0] at h5
        have h6 : (rimCircle n s).re = rimCentre n + n / 2 ∨
            (rimCircle n s).re = rimCentre n - n / 2 := by
          rw [re_rimCircle]
          rcases sq_eq_one_iff.1 (by linarith : Real.sin (2 * Real.pi * (s : ℝ)) ^ 2 = 1) with h | h
          · left; rw [h, mul_one]
          · right; rw [h]; ring
        rcases h6 with h | h <;> rw [h, rimCentre] at hre <;> linarith [hre.1, hre.2]
  -- the arcs avoiding the rays at both ends
  have hlow : ∀ u v : I, u ≤ v → (v ≤ rimParam n (n - 1 / 2) ∨ rimParam n (-(1 / 2)) ≤ u) →
      F u v = 1 := fun u v huv h => hC _ fun t => by
    set s := Icc.convexComb u v t
    have hs1 : u ≤ s := Icc.le_convexComb huv t
    have hs2 : s ≤ v := Icc.convexComb_le huv t
    refine ⟨(hcp _).1, fun j hj => ?_⟩
    have hjn : (j.val : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
    have hj0 := (Nat.cast_nonneg j.val : (0 : ℝ) ≤ j.val)
    obtain ⟨hre, him⟩ : (c s).re = j.val ∧ 0 ≤ (c s).im := hj
    have hp := Real.pi_pos
    have e1 : (rimParam n (n - 1 / 2) : ℝ) = 1 / 4 := by
      show 1 / 2 - Real.arcsin (((n : ℝ) - 1 / 2 - rimCentre n) / (n / 2)) / (2 * Real.pi) = _
      rw [show ((n : ℝ) - 1 / 2 - rimCentre n) / (n / 2) = 1 by rw [rimCentre]; field_simp; ring,
        Real.arcsin_one]
      field_simp
      ring
    have e2 : (rimParam n (-(1 / 2)) : ℝ) = 3 / 4 := by
      show 1 / 2 - Real.arcsin ((-(1 / 2) - rimCentre n) / (n / 2)) / (2 * Real.pi) = _
      rw [show (-(1 / 2) - rimCentre n) / ((n : ℝ) / 2) = -1 by rw [rimCentre]; field_simp; ring,
        Real.arcsin_neg_one]
      field_simp
      ring
    rw [hc, im_rimCircle] at him
    rw [hc, re_rimCircle] at hre
    have hcos : Real.cos (2 * Real.pi * s) ≤ 0 := by nlinarith
    have hedge : ∀ e : ℝ, (e = 1 ∨ e = -1) → Real.sin (2 * Real.pi * s) = e → False := by
      intro e he h
      rw [h, rimCentre] at hre
      rcases he with rfl | rfl <;> linarith
    rcases h with h | h
    · have hs : (s : ℝ) ≤ 1 / 4 := e1 ▸ (le_trans hs2 h : (s : ℝ) ≤ _)
      rcases hs.lt_or_eq with hlt | heq
      · exact absurd hcos (not_le.2 (Real.cos_pos_of_mem_Ioo
          ⟨by nlinarith [s.2.1], by nlinarith⟩))
      · exact hedge 1 (Or.inl rfl) (by
          rw [heq, show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two])
    · have hs : 3 / 4 ≤ (s : ℝ) := e2 ▸ (le_trans h hs1 : _ ≤ (s : ℝ))
      rcases hs.lt_or_eq with hlt | heq
      · refine absurd hcos (not_le.2 ?_)
        rw [← Real.cos_sub_two_pi]
        exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith [s.2.2]⟩
      · exact hedge (-1) (Or.inr rfl) (by
          rw [← heq, show 2 * Real.pi * (3 / 4) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
            Real.sin_pi_div_two])
  -- collect the crossings from the right to the left
  have key : ∀ m, m ≤ n → F 0 (rimParam n ((m : ℝ) - 1 / 2)) =
      op ((List.ofFn (FreeGroup.of : Fin n → FreeGroup (Fin n))).drop m).prod := by
    intro m hm
    induction hd : n - m generalizing m with
    | zero =>
      obtain rfl : m = n := by omega
      rw [hlow 0 _ bot_le (Or.inl le_rfl), List.drop_eq_nil_of_le (by simp), List.prod_nil, op_one]
    | succ d ih =>
      have hlt : m < n := by omega
      rw [← hmul 0 (rimParam n ((m : ℝ) + 1 / 2)),
        show (m : ℝ) + 1 / 2 = ((m + 1 : ℕ) : ℝ) - 1 / 2 by push_cast; ring,
        ih (m + 1) hlt (by omega),
        show ((m + 1 : ℕ) : ℝ) - 1 / 2 = ((⟨m, hlt⟩ : Fin n).val : ℝ) + 1 / 2 by push_cast; ring,
        hstep ⟨m, hlt⟩]
      conv_rhs => rw [List.drop_eq_getElem_cons (i := m) (by simpa using hlt)]
      rw [List.prod_cons, op_mul]
      simp
  have e0 : Ψ _ _ c = F 0 1 :=
    VanKampen.congr_of_forall_eq Ψ _ _ fun t => by simp [Path.subpath]
  rw [e0, ← hmul 0 (rimParam n ((0 : ℕ) - 1 / 2 : ℝ)) 1, key 0 (Nat.zero_le _),
    hlow _ 1 le_top (Or.inr (by simp)), mul_one, List.drop_zero]

end Braid.Straighten
