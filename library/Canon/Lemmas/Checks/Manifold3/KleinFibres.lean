/-
The fibres and the image of Klein's icosahedral forms.
-/
import Canon.Lemmas.Checks.Manifold3.KleinForms
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The fibres of Klein's forms

A binary form of degree `d` vanishes on at most `d` lines through the origin.  The vectors on which
Klein's forms `f`, `H` and `T` have given values lie on the zero lines of one form, and on each line
they differ by roots of unity.

## Main results

* `Checks.Klein.card_le_of_forms_eq`: at most `120` vectors have the same values of the three forms
  as a given nonzero one.
* `Checks.Klein.exists_forms_eq`: the three forms map the plane onto the surface
  `x² + y³ + z⁵ = 0`.
-/

open Polynomial

noncomputable section

namespace Checks.Klein

/-- The function `F` of two complex variables is a binary form of degree `d`: it is homogeneous, and
along a line in the direction `b` it is a polynomial of degree `d` with leading coefficient
`F b`. -/
structure IsForm (F : ℂ → ℂ → ℂ) (d : ℕ) : Prop where
  map_mul : ∀ c u v, F (c * u) (c * v) = c ^ d * F u v
  exists_polynomial : ∀ a b : ℂ × ℂ, ∃ p : ℂ[X], p.natDegree ≤ d ∧ p.coeff d = F b.1 b.2 ∧
    ∀ z, p.eval z = F (a.1 + z * b.1) (a.2 + z * b.2)

namespace IsForm

variable {F G : ℂ → ℂ → ℂ} {d e : ℕ}

theorem fst : IsForm (fun u _ => u) 1 :=
  ⟨fun c u _ => by rw [pow_one], fun a b => ⟨C b.1 * X + C a.1, natDegree_linear_le, by simp,
    fun z => by simp; ring⟩⟩

theorem snd : IsForm (fun _ v => v) 1 :=
  ⟨fun c _ v => by rw [pow_one], fun a b => ⟨C b.2 * X + C a.2, natDegree_linear_le, by simp,
    fun z => by simp; ring⟩⟩

theorem const_mul (c : ℂ) (h : IsForm F d) : IsForm (fun u v => c * F u v) d :=
  ⟨fun x u v => by rw [h.map_mul, mul_left_comm], fun a b => by
    obtain ⟨p, hp, hd, he⟩ := h.exists_polynomial a b
    exact ⟨C c * p, (natDegree_C_mul_le _ _).trans hp, by rw [coeff_C_mul, hd],
      fun z => by rw [eval_mul, eval_C, he]⟩⟩

theorem add (hF : IsForm F d) (hG : IsForm G d) : IsForm (fun u v => F u v + G u v) d :=
  ⟨fun x u v => by rw [hF.map_mul, hG.map_mul, mul_add], fun a b => by
    obtain ⟨p, hp, hd, he⟩ := hF.exists_polynomial a b
    obtain ⟨q, hq, hd', he'⟩ := hG.exists_polynomial a b
    exact ⟨p + q, (natDegree_add_le _ _).trans (max_le hp hq), by rw [coeff_add, hd, hd'],
      fun z => by rw [eval_add, he, he']⟩⟩

theorem mul (hF : IsForm F d) (hG : IsForm G e) : IsForm (fun u v => F u v * G u v) (d + e) :=
  ⟨fun x u v => by rw [hF.map_mul, hG.map_mul, pow_add, mul_mul_mul_comm], fun a b => by
    obtain ⟨p, hp, hd, he⟩ := hF.exists_polynomial a b
    obtain ⟨q, hq, hd', he'⟩ := hG.exists_polynomial a b
    exact ⟨p * q, natDegree_mul_le_of_le hp hq,
      by rw [coeff_mul_add_eq_of_natDegree_le hp hq, hd, hd'],
      fun z => by rw [eval_mul, he, he']⟩⟩

theorem pow (hF : IsForm F d) (n : ℕ) : IsForm (fun u v => F u v ^ n) (d * n) := by
  induction n with
  | zero => exact ⟨fun _ _ _ => by simp, fun _ _ => ⟨1, by simp, by simp, by simp⟩⟩
  | succ n ih => simpa only [pow_succ, mul_add, mul_one] using ih.mul hF

theorem congr (hF : IsForm F d) (h : ∀ u v, G u v = F u v) : IsForm G d := by
  obtain rfl : G = F := funext fun u => funext (h u)
  exact hF

/-- Let `S` be a set of zeros of a binary form of degree `d`, not identically zero.  If at most `m`
multiples of each element are in `S`, namely those by `m`-th roots of unity, then `S` has at most
`d * m` elements. -/
theorem card_le (hF : IsForm F d) {a b : ℂ × ℂ} (hab : a.1 * b.2 - a.2 * b.1 ≠ 0)
    (hb : F b.1 b.2 ≠ 0) {m : ℕ} (hm : 0 < m) {S : Finset (ℂ × ℂ)} (h0 : (0, 0) ∉ S)
    (hS : ∀ p ∈ S, F p.1 p.2 = 0)
    (hSm : ∀ p ∈ S, ∀ c : ℂ, (c * p.1, c * p.2) ∈ S → c ^ m = 1) : S.card ≤ d * m := by
  classical
  let α (p : ℂ × ℂ) : ℂ := (p.1 * b.2 - p.2 * b.1) / (a.1 * b.2 - a.2 * b.1)
  let β (p : ℂ × ℂ) : ℂ := (a.1 * p.2 - a.2 * p.1) / (a.1 * b.2 - a.2 * b.1)
  have h1 (p) : p.1 = α p * a.1 + β p * b.1 := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hab]
    ring
  have h2 (p) : p.2 = α p * a.2 + β p * b.2 := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hab]
    ring
  have hα {p} (hp : p ∈ S) : α p ≠ 0 := fun h => by
    have e1 := h1 p
    have e2 := h2 p
    have e := hS p hp
    rw [h, zero_mul, zero_add] at e1 e2
    rw [e1, e2, hF.map_mul] at e
    rw [eq_zero_of_pow_eq_zero ((mul_eq_zero.1 e).resolve_right hb), zero_mul] at e1 e2
    exact h0 ((Prod.ext e1 e2 : p = (0, 0)) ▸ hp)
  let z (p : ℂ × ℂ) : ℂ := β p / α p
  have hz1 {p} (hp : p ∈ S) : p.1 = α p * (a.1 + z p * b.1) := by
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ (hα hp), ← h1]
  have hz2 {p} (hp : p ∈ S) : p.2 = α p * (a.2 + z p * b.2) := by
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ (hα hp), ← h2]
  obtain ⟨P, hP, hPd, hPe⟩ := hF.exists_polynomial a b
  have hP0 : P ≠ 0 := fun h => hb (by rw [← hPd, h, coeff_zero])
  have himage : (S.image z).card ≤ d := by
    refine (Finset.card_le_card (Finset.image_subset_iff.2 fun p hp => ?_)).trans
      ((Multiset.toFinset_card_le P.roots).trans ((card_roots' P).trans hP))
    rw [Multiset.mem_toFinset, mem_roots hP0, IsRoot, hPe]
    have e := hS p hp
    rw [hz1 hp, hz2 hp, hF.map_mul] at e
    exact (mul_eq_zero.1 e).resolve_left (pow_ne_zero d (hα hp))
  refine (Finset.card_le_mul_card_image (f := z) S m fun w hw => ?_).trans
    ((Nat.mul_le_mul_left m himage).trans_eq (mul_comm m d))
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hw
  have hc {q} (hq : q ∈ S) (h : z q = z p) : q = (α q / α p * p.1, α q / α p * p.2) :=
    Prod.ext (by rw [hz1 hp, ← mul_assoc, div_mul_cancel₀ _ (hα hp), ← h, ← hz1 hq])
      (by rw [hz2 hp, ← mul_assoc, div_mul_cancel₀ _ (hα hp), ← h, ← hz2 hq])
  refine (Finset.card_le_card_of_injOn (t := (nthRoots m (1 : ℂ)).toFinset) (fun q => α q / α p)
    (fun q hq => ?_) fun q hq r hr h => ?_).trans
      ((Multiset.toFinset_card_le _).trans (card_nthRoots m 1))
  · obtain ⟨hq, hqp⟩ := Finset.mem_filter.1 hq
    exact Multiset.mem_toFinset.2 ((mem_nthRoots hm).2 (hSm p hp _ (hc hq hqp ▸ hq)))
  · obtain ⟨hq, hqp⟩ := Finset.mem_filter.1 hq
    obtain ⟨hr, hrp⟩ := Finset.mem_filter.1 hr
    rw [hc hq hqp, hc hr hrp]
    exact congrArg (fun c => (c * p.1, c * p.2)) h

/-- A binary form of positive degree has a zero besides the origin. -/
theorem exists_eq_zero (hF : IsForm F d) (hd : d ≠ 0) : ∃ u v, ¬(u = 0 ∧ v = 0) ∧ F u v = 0 := by
  by_cases h : F 1 0 = 0
  · exact ⟨1, 0, by simp, h⟩
  obtain ⟨p, hp, hpd, he⟩ := hF.exists_polynomial (0, 1) (1, 0)
  have hdeg : p.natDegree = d := hp.antisymm (le_natDegree_of_ne_zero (by rwa [hpd]))
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root p (degree_ne_of_natDegree_ne (n := 0) (hdeg ▸ hd))
  refine ⟨z, 1, by simp, ?_⟩
  simpa using (he z).symm.trans hz

end IsForm

theorem isForm_oct6 : IsForm oct6 6 :=
  ((IsForm.fst.mul .snd).mul ((IsForm.fst.pow 4).add ((IsForm.snd.pow 4).const_mul (-1)))).congr
    fun u v => by rw [oct6]; ring

theorem isForm_oct8 : IsForm oct8 8 :=
  (((IsForm.fst.pow 8).add (((IsForm.fst.pow 4).mul (.pow .snd 4)).const_mul 14)).add
    (.pow .snd 8)).congr fun u v => by rw [oct8]; ring

theorem isForm_oct12 : IsForm oct12 12 :=
  ((((IsForm.fst.pow 12).add (((IsForm.fst.pow 8).mul (.pow .snd 4)).const_mul (-33))).add
    (((IsForm.fst.pow 4).mul (.pow .snd 8)).const_mul (-33))).add (.pow .snd 12)).congr
      fun u v => by rw [oct12]; ring

theorem isForm_form12 : IsForm form12 12 :=
  (isForm_oct12.add ((isForm_oct6.pow 2).const_mul (-(22 / 5 * root5)))).congr
    fun u v => by rw [form12]; ring

theorem isForm_form20 : IsForm form20 20 :=
  isForm_oct8.mul (isForm_oct12.add ((isForm_oct6.pow 2).const_mul _))

theorem isForm_form30 : IsForm form30 30 :=
  isForm_oct6.mul (((isForm_oct12.pow 2).add
    (((isForm_oct12.const_mul _).mul (isForm_oct6.pow 2)))).add ((isForm_oct6.pow 4).const_mul _))

/-- **At most 120 vectors have the same values of the three forms** as a given nonzero one. -/
theorem card_le_of_forms_eq {u₀ v₀ : ℂ} (h₀ : ¬(u₀ = 0 ∧ v₀ = 0)) {S : Finset (ℂ × ℂ)}
    (hS : ∀ p ∈ S, form12 p.1 p.2 = form12 u₀ v₀ ∧ form20 p.1 p.2 = form20 u₀ v₀ ∧
      form30 p.1 p.2 = form30 u₀ v₀) : S.card ≤ 120 := by
  have hr0 : root5 ≠ 0 := fun h => by simpa [h] using root5_sq
  have rel := form20_pow_three u₀ v₀
  have ne : form12 u₀ v₀ = 0 → form20 u₀ v₀ ≠ 0 := fun h h' => h₀ (eq_zero_of_forms_eq_zero h h')
  have h1 : form12 1 0 = 1 := by simp [form12, oct12, oct6]
  have h2 : form20 1 0 = 1 := by simp [form20, oct12, oct8, oct6]
  have hS0 : (0, 0) ∉ S := fun h => by
    obtain ⟨e, e', -⟩ := hS _ h
    have z12 : form12 0 0 = 0 := by simp [form12, oct12, oct6]
    have z20 : form20 0 0 = 0 := by simp [form20, oct8]
    exact ne (e.symm.trans z12) (e'.symm.trans z20)
  have hc {p} (hp : p ∈ S) {c : ℂ} (hcp : (c * p.1, c * p.2) ∈ S) :
      (form12 u₀ v₀ ≠ 0 → c ^ 12 = 1) ∧ (form20 u₀ v₀ ≠ 0 → c ^ 20 = 1) ∧
        (form30 u₀ v₀ ≠ 0 → c ^ 30 = 1) := by
    obtain ⟨e, e', e''⟩ := hS _ hcp
    rw [isForm_form12.map_mul, (hS p hp).1] at e
    rw [isForm_form20.map_mul, (hS p hp).2.1] at e'
    rw [isForm_form30.map_mul, (hS p hp).2.2] at e''
    exact ⟨fun h => mul_eq_right₀ h |>.1 e, fun h => mul_eq_right₀ h |>.1 e',
      fun h => mul_eq_right₀ h |>.1 e''⟩
  have hd : (0 : ℂ) * 0 - 1 * 1 ≠ 0 := by norm_num
  by_cases hf : form12 u₀ v₀ = 0
  · have hT : form30 u₀ v₀ ≠ 0 := fun h => by simp [hf, h, ne hf] at rel
    refine isForm_form12.card_le (a := (0, 1)) (b := (1, 0)) (m := 10) hd (by simp [h1])
      (by norm_num) hS0 (fun p hp => (hS p hp).1.trans hf) fun p hp c hcp => ?_
    obtain ⟨-, e, e'⟩ := hc hp hcp
    linear_combination e' hT - c ^ 10 * e (ne hf)
  by_cases hH : form20 u₀ v₀ = 0
  · have hT : form30 u₀ v₀ ≠ 0 := fun h => hf (by simpa [hH, h] using rel.symm)
    refine isForm_form20.card_le (a := (0, 1)) (b := (1, 0)) (m := 6) hd (by simp [h2])
      (by norm_num) hS0 (fun p hp => (hS p hp).2.1.trans hH) fun p hp c hcp => ?_
    obtain ⟨e, -, e'⟩ := hc hp hcp
    linear_combination e' hT - c ^ 6 * (c ^ 12 + 1) * e hf
  by_cases hT : form30 u₀ v₀ = 0
  · obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) (n := 4) (by norm_num)
    have hz12 : oct12 z 1 = 0 := by
      rw [oct12]
      linear_combination (z ^ 8 - 34 * z ^ 4 + 1) * hz
    have hz6 : oct6 z 1 ≠ 0 := by
      have : z ≠ 0 := fun h => by simp [h] at hz
      simp [oct6, hz, this]
      norm_num
    refine isForm_form30.card_le (a := (1, 0)) (b := (z, 1)) (m := 4) (by simp)
      (by simp [form30, hz12, hz6]) (by norm_num) hS0 (fun p hp => (hS p hp).2.2.trans hT)
      fun p hp c hcp => ?_
    obtain ⟨e, e', -⟩ := hc hp hcp
    linear_combination (c ^ 20 + 1) * e' hH - c ^ 4 * (c ^ 24 + c ^ 12 + 1) * e hf
  · refine (((isForm_form20.pow 3).const_mul (form12 u₀ v₀ ^ 5)).add
      ((isForm_form12.pow 5).const_mul (-form20 u₀ v₀ ^ 3))).card_le (a := (0, 1)) (b := (1, 0))
      (m := 2) hd ?_ (by norm_num) hS0 (fun p hp => ?_) fun p hp c hcp => ?_
    · simp [h1, h2, rel, hr0, hT]
    · rw [(hS p hp).1, (hS p hp).2.1]
      ring
    · obtain ⟨e, e', e''⟩ := hc hp hcp
      linear_combination e hf - c ^ 2 * e'' hT + c ^ 12 * e' hH

/-- Values of the forms of degrees `12` and `20` in the right ratio are reached by a scaling. -/
theorem exists_pow_mul_eq {f h z w : ℂ} (h₀ : ¬(f = 0 ∧ h = 0))
    (e : z ^ 5 * h ^ 3 = w ^ 3 * f ^ 5) : ∃ c : ℂ, c ^ 12 * f = z ∧ c ^ 20 * h = w := by
  by_cases hf : f = 0
  · have hh : h ≠ 0 := fun h => h₀ ⟨hf, h⟩
    have hz : z = 0 := by simpa [hf, hh] using e
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (w / h) (n := 20) (by norm_num)
    exact ⟨c, by rw [hf, hz, mul_zero], by rw [hc, div_mul_cancel₀ _ hh]⟩
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (z / f) (n := 12) (by norm_num)
  rw [eq_div_iff hf] at hc
  by_cases hw : w = 0
  · by_cases hh : h = 0
    · exact ⟨c, hc, by rw [hh, hw, mul_zero]⟩
    · have hz : z = 0 := by simpa [hw, hh] using e
      exact ⟨0, by rw [hz]; simp, by rw [hw]; simp⟩
  obtain ⟨ω, hω⟩ : ∃ ω, c ^ 20 * h = ω * w := ⟨_, (div_mul_cancel₀ _ hw).symm⟩
  subst hc
  have h3 : ω ^ 3 = 1 := by
    refine mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 3 hw) (pow_ne_zero 5 hf)) ?_
    linear_combination e - f ^ 5 * ((c ^ 20 * h) ^ 2 + c ^ 20 * h * (ω * w) + (ω * w) ^ 2) * hω
  refine ⟨ω * c, ?_, ?_⟩
  · linear_combination c ^ 12 * f * (ω ^ 9 + ω ^ 6 + ω ^ 3 + 1) * h3
  · rw [mul_pow, mul_assoc, hω]
    linear_combination w * (ω ^ 18 + ω ^ 15 + ω ^ 12 + ω ^ 9 + ω ^ 6 + ω ^ 3 + 1) * h3

/-- **The three forms map the plane onto the surface.** -/
theorem exists_forms_eq {x y z k : ℂ} (hk : k ^ 2 = 60 * root5) (h : x ^ 2 + y ^ 3 + z ^ 5 = 0) :
    ∃ u v, k * form30 u v = x ∧ -form20 u v = y ∧ form12 u v = z := by
  obtain ⟨u, v, h0, e⟩ := (((isForm_form20.pow 3).const_mul (z ^ 5)).add
    ((isForm_form12.pow 5).const_mul (y ^ 3))).exists_eq_zero (by norm_num)
  obtain ⟨c, hc, hc'⟩ := exists_pow_mul_eq (z := z) (w := -y)
    (fun h => h0 (eq_zero_of_forms_eq_zero h.1 h.2)) (by linear_combination e)
  rw [← isForm_form12.map_mul] at hc
  rw [← isForm_form20.map_mul] at hc'
  have hT : (k * form30 (c * u) (c * v) - x) * (k * form30 (c * u) (c * v) + x) = 0 := by
    have := form20_pow_three (c * u) (c * v)
    rw [hc, hc', ← hk] at this
    linear_combination -this - h
  rcases mul_eq_zero.1 hT with hT | hT
  · exact ⟨c * u, c * v, sub_eq_zero.1 hT, by rw [hc', neg_neg], hc⟩
  · refine ⟨Complex.I * (c * u), Complex.I * (c * v), ?_, ?_, ?_⟩
    · rw [isForm_form30.map_mul, show 30 = 2 * 15 from rfl, pow_mul, Complex.I_sq]
      linear_combination -hT
    · rw [isForm_form20.map_mul, hc', show 20 = 4 * 5 from rfl, pow_mul, Complex.I_pow_four]
      ring
    · rw [isForm_form12.map_mul, hc, show 12 = 4 * 3 from rfl, pow_mul, Complex.I_pow_four]
      ring

end Checks.Klein
