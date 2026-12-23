import Canon.Lemmas.BMW.Datum

/-!
# One-step extension of a Birman–Murakami–Wenzl braiding datum

From a braiding datum on the index type `ι` with twist parameter `a` we build one on
`Ext3 ι` (a new lowest index, the old indices, a new highest index) with twist parameter
`a q ^ 2`. On the level of quantum groups this is the passage from the vector representation
of the orthogonal or symplectic quantum group of rank `r` to that of rank `r + 1`. This file
defines the extended braiding, cup, cap and charge and proves all the relations except the
Yang–Baxter equation, each by a case analysis over the three blocks of the index type.
-/

open Finset

namespace BMW

variable {k : Type*} [Field k] {R : Type*} [CommRing R] [Algebra k R]
  {ι : Type} [Fintype ι] [DecidableEq ι]

open Ext3

/-- The braiding of the one-step extension. -/
def extX (d : Datum k R ι) : Ext3 ι → Ext3 ι → Ext3 ι → Ext3 ι → R
  | lo, lo, lo, lo => d.q • 1
  | hi, hi, hi, hi => d.q • 1
  | mid i, lo, lo, mid j => if i = j then 1 else 0
  | lo, mid i, lo, mid j => if i = j then (d.q - d.q⁻¹) • 1 else 0
  | lo, mid i, mid j, lo => if i = j then 1 else 0
  | hi, mid i, mid j, hi => if i = j then 1 else 0
  | mid i, hi, mid j, hi => if i = j then (d.q - d.q⁻¹) • 1 else 0
  | mid i, hi, hi, mid j => if i = j then 1 else 0
  | hi, lo, lo, hi => d.q⁻¹ • 1
  | lo, hi, lo, hi => ((d.q - d.q⁻¹) * (1 - (d.a * d.q)⁻¹)) • 1
  | mid i, mid j, lo, hi => (-(d.q - d.q⁻¹)) • d.C i j
  | lo, hi, hi, lo => d.q⁻¹ • 1
  | mid i, mid j, mid u, mid v => d.X i j u v
  | lo, hi, mid u, mid v => (-(d.q - d.q⁻¹) * (d.a * d.q)⁻¹) • d.D u v
  | _, _, _, _ => 0

/-- The cup of the one-step extension. -/
def extC (d : Datum k R ι) : Ext3 ι → Ext3 ι → R
  | mid i, mid j => d.C i j
  | lo, hi => (d.a * d.q)⁻¹ • 1
  | hi, lo => 1
  | _, _ => 0

/-- The cap of the one-step extension. -/
def extD (d : Datum k R ι) : Ext3 ι → Ext3 ι → R
  | mid i, mid j => d.D i j
  | lo, hi => 1
  | hi, lo => (d.a * d.q) • 1
  | _, _ => 0

/-- The charge of the one-step extension. -/
def extμ (d : Datum k R ι) : Ext3 ι → k
  | lo => (d.a * d.q)⁻¹
  | mid i => d.μ i
  | hi => d.a * d.q

/-- The weight of an index of the extension: the braiding preserves the total weight. -/
def Ext3.wt : Ext3 ι → ℤ
  | lo => 1
  | mid _ => 0
  | hi => -1

/-- An entry of the extended braiding vanishes unless the weights of its two upper indices
and of its two lower indices have the same sum. -/
theorem extX_eq_zero (d : Datum k R ι) {c e a b : Ext3 ι}
    (h : Ext3.wt c + Ext3.wt e ≠ Ext3.wt a + Ext3.wt b) : extX d c e a b = 0 := by
  rcases c with _ | c | _ <;> rcases e with _ | e | _ <;> rcases a with _ | a | _ <;>
    rcases b with _ | b | _ <;> simp [extX, Ext3.wt] at h ⊢

/-- The Yang–Baxter equation for the extended braiding holds trivially, both sides being
zero, when the total weights of the upper and of the lower indices differ. -/
theorem ext_ybe_of_wt_ne (d : Datum k R ι) (x y w u v t : Ext3 ι)
    (h : Ext3.wt x + Ext3.wt y + Ext3.wt w ≠ Ext3.wt u + Ext3.wt v + Ext3.wt t) :
    ∑ p, ∑ r, ∑ s, extX d x y p r * extX d r w s t * extX d p s u v =
      ∑ p, ∑ r, ∑ s, extX d y w r s * extX d x r u p * extX d p s v t := by
  have hL : ∀ p r s, extX d x y p r * extX d r w s t * extX d p s u v = 0 := by
    intro p r s
    by_cases h1 : Ext3.wt x + Ext3.wt y = Ext3.wt p + Ext3.wt r
    · by_cases h2 : Ext3.wt r + Ext3.wt w = Ext3.wt s + Ext3.wt t
      · rw [extX_eq_zero d (c := p) (e := s) (by omega), mul_zero]
      · rw [extX_eq_zero d h2, mul_zero, zero_mul]
    · rw [extX_eq_zero d h1, zero_mul, zero_mul]
  have hR : ∀ p r s, extX d y w r s * extX d x r u p * extX d p s v t = 0 := by
    intro p r s
    by_cases h1 : Ext3.wt y + Ext3.wt w = Ext3.wt r + Ext3.wt s
    · by_cases h2 : Ext3.wt x + Ext3.wt r = Ext3.wt u + Ext3.wt p
      · rw [extX_eq_zero d (c := p) (e := s) (by omega), mul_zero]
      · rw [extX_eq_zero d h2, mul_zero, zero_mul]
    · rw [extX_eq_zero d h1, zero_mul, zero_mul]
  simp only [hL, hR, Finset.sum_const_zero]

/-- The charge of the extension does not vanish. -/
theorem extμ_ne_zero (d : Datum k R ι) (i : Ext3 ι) : extμ d i ≠ 0 := by
  have hq := d.hq
  have ha := d.ha
  rcases i with _ | i | _
  · exact inv_ne_zero (mul_ne_zero ha hq)
  · exact d.hμ i
  · exact mul_ne_zero ha hq

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

set_option maxHeartbeats 4000000 in
/-- The quadratic relation for the extended braiding, with twist parameter `a q ^ 2`. -/
theorem ext_quad (d : Datum k R ι) (x y u v : Ext3 ι) :
    ∑ p, ∑ r, extX d x y p r * extX d p r u v =
      (if x = u ∧ y = v then 1 else 0) + (d.q - d.q⁻¹) • extX d x y u v -
        ((d.q - d.q⁻¹) * (d.a * d.q ^ 2)⁻¹) • (extC d x y * extD d u v) := by
  have hq := d.hq
  have ha := d.ha
  have hz := d.hz
  rcases x with _ | x | _ <;> rcases y with _ | y | _ <;> rcases u with _ | u | _ <;>
    rcases v with _ | v | _ <;>
    simp only [Ext3.sum_eq] <;> simp [extX, extC, extD, extμ, ← Finset.smul_sum, smul_smul]
  all_goals try simp only [d.quad, d.twist_cup, d.twist_cap, d.loop, d.snake_DC, d.snake_CD,
      d.slide_cap, d.slide_cup, d.capXX, d.capXX', d.XXcup, d.XXcup', d.capXcup, d.capXcup',
      d.loop', d.twist_cup', d.twist_cap', d.snake_DC', d.snake_CD', d.capXcup₁, d.capXcup₂,
      d.capXcup'₁, d.capXcup'₂]
  all_goals try
    first
    | (match_scalars <;> field_simp <;> ring1)
    | (split_ifs <;> first
        | (match_scalars <;> field_simp <;> ring1)
        | (simp; done)
        | (subst_vars; simp_all; done))

set_option maxHeartbeats 4000000 in
/-- The twist relation for the extended cup. -/
theorem ext_twist_cup (d : Datum k R ι) (x y : Ext3 ι) :
    ∑ p, ∑ r, extX d x y p r * extC d p r = (d.a * d.q ^ 2)⁻¹ • extC d x y := by
  have hq := d.hq
  have ha := d.ha
  have hz := d.hz
  rcases x with _ | x | _ <;> rcases y with _ | y | _ <;>
    simp only [Ext3.sum_eq] <;> simp [extX, extC, extD, extμ, ← Finset.smul_sum, smul_smul]
  all_goals try simp only [d.quad, d.twist_cup, d.twist_cap, d.loop, d.snake_DC, d.snake_CD,
      d.slide_cap, d.slide_cup, d.capXX, d.capXX', d.XXcup, d.XXcup', d.capXcup, d.capXcup',
      d.loop', d.twist_cup', d.twist_cap', d.snake_DC', d.snake_CD', d.capXcup₁, d.capXcup₂,
      d.capXcup'₁, d.capXcup'₂]
  all_goals try
    first
    | (match_scalars <;> field_simp <;> ring1)
    | (split_ifs <;> first
        | (match_scalars <;> field_simp <;> ring1)
        | (simp; done)
        | (subst_vars; simp_all; done))

set_option maxHeartbeats 4000000 in
/-- The twist relation for the extended cap. -/
theorem ext_twist_cap (d : Datum k R ι) (u v : Ext3 ι) :
    ∑ p, ∑ r, extD d p r * extX d p r u v = (d.a * d.q ^ 2)⁻¹ • extD d u v := by
  have hq := d.hq
  have ha := d.ha
  have hz := d.hz
  rcases u with _ | u | _ <;> rcases v with _ | v | _ <;>
    simp only [Ext3.sum_eq] <;> simp [extX, extC, extD, extμ, ← Finset.smul_sum, smul_smul]
  all_goals try simp only [d.quad, d.twist_cup, d.twist_cap, d.loop, d.snake_DC, d.snake_CD,
      d.slide_cap, d.slide_cup, d.capXX, d.capXX', d.XXcup, d.XXcup', d.capXcup, d.capXcup',
      d.loop', d.twist_cup', d.twist_cap', d.snake_DC', d.snake_CD', d.capXcup₁, d.capXcup₂,
      d.capXcup'₁, d.capXcup'₂]
  all_goals try
    first
    | (match_scalars <;> field_simp <;> ring1)
    | (split_ifs <;> first
        | (match_scalars <;> field_simp <;> ring1)
        | (simp; done)
        | (subst_vars; simp_all; done))

set_option maxHeartbeats 4000000 in
/-- The first snake identity for the extended cup and cap. -/
theorem ext_snake_DC (d : Datum k R ι) (i l : Ext3 ι) :
    ∑ j, extD d i j * extC d j l = if i = l then 1 else 0 := by
  have hq := d.hq
  have ha := d.ha
  have hz := d.hz
  rcases i with _ | i | _ <;> rcases l with _ | l | _ <;>
    simp only [Ext3.sum_eq] <;> simp [extX, extC, extD, extμ, ← Finset.smul_sum, smul_smul]
  all_goals try simp only [d.quad, d.twist_cup, d.twist_cap, d.loop, d.snake_DC, d.snake_CD,
      d.slide_cap, d.slide_cup, d.capXX, d.capXX', d.XXcup, d.XXcup', d.capXcup, d.capXcup',
      d.loop', d.twist_cup', d.twist_cap', d.snake_DC', d.snake_CD', d.capXcup₁, d.capXcup₂,
      d.capXcup'₁, d.capXcup'₂]
  all_goals try
    first
    | (match_scalars <;> field_simp <;> ring1)
    | (split_ifs <;> first
        | (match_scalars <;> field_simp <;> ring1)
        | (simp; done)
        | (subst_vars; simp_all; done))

set_option maxHeartbeats 4000000 in
/-- The second snake identity for the extended cup and cap. -/
theorem ext_snake_CD (d : Datum k R ι) (i l : Ext3 ι) :
    ∑ j, extC d i j * extD d j l = if i = l then 1 else 0 := by
  have hq := d.hq
  have ha := d.ha
  have hz := d.hz
  rcases i with _ | i | _ <;> rcases l with _ | l | _ <;>
    simp only [Ext3.sum_eq] <;> simp [extX, extC, extD, extμ, ← Finset.smul_sum, smul_smul]
  all_goals try simp only [d.quad, d.twist_cup, d.twist_cap, d.loop, d.snake_DC, d.snake_CD,
      d.slide_cap, d.slide_cup, d.capXX, d.capXX', d.XXcup, d.XXcup', d.capXcup, d.capXcup',
      d.loop', d.twist_cup', d.twist_cap', d.snake_DC', d.snake_CD', d.capXcup₁, d.capXcup₂,
      d.capXcup'₁, d.capXcup'₂]
  all_goals try
    first
    | (match_scalars <;> field_simp <;> ring1)
    | (split_ifs <;> first
        | (match_scalars <;> field_simp <;> ring1)
        | (simp; done)
        | (subst_vars; simp_all; done))

set_option maxHeartbeats 4000000 in
/-- The loop value of the extension. -/
theorem ext_loop (d : Datum k R ι) :
    ∑ i, ∑ j, extD d i j * extC d i j =
      (1 + (d.a * d.q ^ 2 - (d.a * d.q ^ 2)⁻¹) / (d.q - d.q⁻¹)) • (1 : R) := by
  have hq := d.hq
  have ha := d.ha
  have hz := d.hz
  simp only [Ext3.sum_eq]
  simp [extX, extC, extD, extμ, ← Finset.smul_sum, smul_smul]
  all_goals try simp only [d.quad, d.twist_cup, d.twist_cap, d.loop, d.snake_DC, d.snake_CD,
      d.slide_cap, d.slide_cup, d.capXX, d.capXX', d.XXcup, d.XXcup', d.capXcup, d.capXcup',
      d.loop', d.twist_cup', d.twist_cap', d.snake_DC', d.snake_CD', d.capXcup₁, d.capXcup₂,
      d.capXcup'₁, d.capXcup'₂]
  all_goals try
    first
    | (match_scalars <;> field_simp <;> ring1)
    | (split_ifs <;> first
        | (match_scalars <;> field_simp <;> ring1)
        | (simp; done)
        | (subst_vars; simp_all; done))

set_option maxHeartbeats 4000000 in
/-- Sliding the extended braiding past the extended cap. -/
theorem ext_slide_cap (d : Datum k R ι) (o u v t : Ext3 ι) :
    ∑ p, extX d o p u v * extD d p t = ∑ p, extD d u p * extX d p o v t +
      (d.q - d.q⁻¹) • ((if o = u then extD d v t else 0) - (if o = t then extD d u v else 0)) := by
  have hq := d.hq
  have ha := d.ha
  have hz := d.hz
  rcases o with _ | o | _ <;> rcases u with _ | u | _ <;> rcases v with _ | v | _ <;>
    rcases t with _ | t | _ <;>
    simp only [Ext3.sum_eq] <;> simp [extX, extC, extD, extμ, ← Finset.smul_sum, smul_smul]
  all_goals try simp only [d.quad, d.twist_cup, d.twist_cap, d.loop, d.snake_DC, d.snake_CD,
      d.slide_cap, d.slide_cup, d.capXX, d.capXX', d.XXcup, d.XXcup', d.capXcup, d.capXcup',
      d.loop', d.twist_cup', d.twist_cap', d.snake_DC', d.snake_CD', d.capXcup₁, d.capXcup₂,
      d.capXcup'₁, d.capXcup'₂]
  all_goals try
    first
    | (match_scalars <;> field_simp <;> ring1)
    | (split_ifs <;> first
        | (match_scalars <;> field_simp <;> ring1)
        | (simp; done)
        | (subst_vars; simp_all; done))

set_option maxHeartbeats 4000000 in
/-- Sliding the extended braiding past the extended cup. -/
theorem ext_slide_cup (d : Datum k R ι) (x y w i : Ext3 ι) :
    ∑ p, extX d x y i p * extC d p w = ∑ p, extC d x p * extX d y w p i +
      (d.q - d.q⁻¹) • ((if x = i then extC d y w else 0) - (if w = i then extC d x y else 0)) := by
  have hq := d.hq
  have ha := d.ha
  have hz := d.hz
  rcases x with _ | x | _ <;> rcases y with _ | y | _ <;> rcases w with _ | w | _ <;>
    rcases i with _ | i | _ <;>
    simp only [Ext3.sum_eq] <;> simp [extX, extC, extD, extμ, ← Finset.smul_sum, smul_smul]
  all_goals try simp only [d.quad, d.twist_cup, d.twist_cap, d.loop, d.snake_DC, d.snake_CD,
      d.slide_cap, d.slide_cup, d.capXX, d.capXX', d.XXcup, d.XXcup', d.capXcup, d.capXcup',
      d.loop', d.twist_cup', d.twist_cap', d.snake_DC', d.snake_CD', d.capXcup₁, d.capXcup₂,
      d.capXcup'₁, d.capXcup'₂]
  all_goals try
    first
    | (match_scalars <;> field_simp <;> ring1)
    | (split_ifs <;> first
        | (match_scalars <;> field_simp <;> ring1)
        | (simp; done)
        | (subst_vars; simp_all; done))

set_option maxHeartbeats 4000000 in
/-- Sliding a strand through the extended cap from the left. -/
theorem ext_capXX (d : Datum k R ι) (w u v t : Ext3 ι) :
    ∑ i, ∑ j, ∑ l, extD d i j * extX d i l u v * extX d j w l t =
      if u = w then extD d v t else 0 := by
  have hq := d.hq
  have ha := d.ha
  have hz := d.hz
  rcases w with _ | w | _ <;> rcases u with _ | u | _ <;> rcases v with _ | v | _ <;>
    rcases t with _ | t | _ <;>
    simp only [Ext3.sum_eq] <;> simp [extX, extC, extD, extμ, ← Finset.smul_sum, smul_smul]
  all_goals try simp only [d.quad, d.twist_cup, d.twist_cap, d.loop, d.snake_DC, d.snake_CD,
      d.slide_cap, d.slide_cup, d.capXX, d.capXX', d.XXcup, d.XXcup', d.capXcup, d.capXcup',
      d.loop', d.twist_cup', d.twist_cap', d.snake_DC', d.snake_CD', d.capXcup₁, d.capXcup₂,
      d.capXcup'₁, d.capXcup'₂]
  all_goals try
    first
    | (match_scalars <;> field_simp <;> ring1)
    | (split_ifs <;> first
        | (match_scalars <;> field_simp <;> ring1)
        | (simp; done)
        | (subst_vars; simp_all; done))

set_option maxHeartbeats 4000000 in
/-- Sliding a strand through the extended cap from the right. -/
theorem ext_capXX' (d : Datum k R ι) (x u v t : Ext3 ι) :
    ∑ i, ∑ j, ∑ l, extD d i j * extX d l j v t * extX d x i u l =
      if t = x then extD d u v else 0 := by
  have hq := d.hq
  have ha := d.ha
  have hz := d.hz
  rcases x with _ | x | _ <;> rcases u with _ | u | _ <;> rcases v with _ | v | _ <;>
    rcases t with _ | t | _ <;>
    simp only [Ext3.sum_eq] <;> simp [extX, extC, extD, extμ, ← Finset.smul_sum, smul_smul]
  all_goals try simp only [d.quad, d.twist_cup, d.twist_cap, d.loop, d.snake_DC, d.snake_CD,
      d.slide_cap, d.slide_cup, d.capXX, d.capXX', d.XXcup, d.XXcup', d.capXcup, d.capXcup',
      d.loop', d.twist_cup', d.twist_cap', d.snake_DC', d.snake_CD', d.capXcup₁, d.capXcup₂,
      d.capXcup'₁, d.capXcup'₂]
  all_goals try
    first
    | (match_scalars <;> field_simp <;> ring1)
    | (split_ifs <;> first
        | (match_scalars <;> field_simp <;> ring1)
        | (simp; done)
        | (subst_vars; simp_all; done))

set_option maxHeartbeats 4000000 in
/-- Sliding a strand through the extended cup from the left. -/
theorem ext_XXcup (d : Datum k R ι) (x y w t : Ext3 ι) :
    ∑ i, ∑ j, ∑ l, extC d i j * extX d l w j t * extX d x y i l =
      if t = x then extC d y w else 0 := by
  have hq := d.hq
  have ha := d.ha
  have hz := d.hz
  rcases x with _ | x | _ <;> rcases y with _ | y | _ <;> rcases w with _ | w | _ <;>
    rcases t with _ | t | _ <;>
    simp only [Ext3.sum_eq] <;> simp [extX, extC, extD, extμ, ← Finset.smul_sum, smul_smul]
  all_goals try simp only [d.quad, d.twist_cup, d.twist_cap, d.loop, d.snake_DC, d.snake_CD,
      d.slide_cap, d.slide_cup, d.capXX, d.capXX', d.XXcup, d.XXcup', d.capXcup, d.capXcup',
      d.loop', d.twist_cup', d.twist_cap', d.snake_DC', d.snake_CD', d.capXcup₁, d.capXcup₂,
      d.capXcup'₁, d.capXcup'₂]
  all_goals try
    first
    | (match_scalars <;> field_simp <;> ring1)
    | (split_ifs <;> first
        | (match_scalars <;> field_simp <;> ring1)
        | (simp; done)
        | (subst_vars; simp_all; done))

set_option maxHeartbeats 4000000 in
/-- Sliding a strand through the extended cup from the right. -/
theorem ext_XXcup' (d : Datum k R ι) (x y w u : Ext3 ι) :
    ∑ i, ∑ j, ∑ l, extC d i j * extX d x l u i * extX d y w l j =
      if u = w then extC d x y else 0 := by
  have hq := d.hq
  have ha := d.ha
  have hz := d.hz
  rcases x with _ | x | _ <;> rcases y with _ | y | _ <;> rcases w with _ | w | _ <;>
    rcases u with _ | u | _ <;>
    simp only [Ext3.sum_eq] <;> simp [extX, extC, extD, extμ, ← Finset.smul_sum, smul_smul]
  all_goals try simp only [d.quad, d.twist_cup, d.twist_cap, d.loop, d.snake_DC, d.snake_CD,
      d.slide_cap, d.slide_cup, d.capXX, d.capXX', d.XXcup, d.XXcup', d.capXcup, d.capXcup',
      d.loop', d.twist_cup', d.twist_cap', d.snake_DC', d.snake_CD', d.capXcup₁, d.capXcup₂,
      d.capXcup'₁, d.capXcup'₂]
  all_goals try
    first
    | (match_scalars <;> field_simp <;> ring1)
    | (split_ifs <;> first
        | (match_scalars <;> field_simp <;> ring1)
        | (simp; done)
        | (subst_vars; simp_all; done))

set_option maxHeartbeats 4000000 in
/-- The rotated twist relation for the extension. -/
theorem ext_capXcup (d : Datum k R ι) (w t : Ext3 ι) :
    ∑ i, ∑ j, ∑ l, extC d i j * extD d i l * extX d l w j t =
      if t = w then (d.a * d.q ^ 2) • (1 : R) else 0 := by
  have hq := d.hq
  have ha := d.ha
  have hz := d.hz
  rcases w with _ | w | _ <;> rcases t with _ | t | _ <;>
    simp only [Ext3.sum_eq] <;> simp [extX, extC, extD, extμ, ← Finset.smul_sum, smul_smul]
  all_goals try simp only [d.quad, d.twist_cup, d.twist_cap, d.loop, d.snake_DC, d.snake_CD,
      d.slide_cap, d.slide_cup, d.capXX, d.capXX', d.XXcup, d.XXcup', d.capXcup, d.capXcup',
      d.loop', d.twist_cup', d.twist_cap', d.snake_DC', d.snake_CD', d.capXcup₁, d.capXcup₂,
      d.capXcup'₁, d.capXcup'₂]
  all_goals try
    first
    | (match_scalars <;> field_simp <;> ring1)
    | (split_ifs <;> first
        | (match_scalars <;> field_simp <;> ring1)
        | (simp; done)
        | (subst_vars; simp_all; done))

set_option maxHeartbeats 4000000 in
/-- The second rotated twist relation for the extension. -/
theorem ext_capXcup' (d : Datum k R ι) (x u : Ext3 ι) :
    ∑ i, ∑ j, ∑ l, extC d i j * extD d l j * extX d x l u i =
      if u = x then (d.a * d.q ^ 2) • (1 : R) else 0 := by
  have hq := d.hq
  have ha := d.ha
  have hz := d.hz
  rcases x with _ | x | _ <;> rcases u with _ | u | _ <;>
    simp only [Ext3.sum_eq] <;> simp [extX, extC, extD, extμ, ← Finset.smul_sum, smul_smul]
  all_goals try simp only [d.quad, d.twist_cup, d.twist_cap, d.loop, d.snake_DC, d.snake_CD,
      d.slide_cap, d.slide_cup, d.capXX, d.capXX', d.XXcup, d.XXcup', d.capXcup, d.capXcup',
      d.loop', d.twist_cup', d.twist_cap', d.snake_DC', d.snake_CD', d.capXcup₁, d.capXcup₂,
      d.capXcup'₁, d.capXcup'₂]
  all_goals try
    first
    | (match_scalars <;> field_simp <;> ring1)
    | (split_ifs <;> first
        | (match_scalars <;> field_simp <;> ring1)
        | (simp; done)
        | (subst_vars; simp_all; done))

set_option maxHeartbeats 4000000 in
/-- The extended charge is the diagonal of the extended cup matrix times the transpose of the
extended cap matrix. -/
theorem ext_charge (d : Datum k R ι) (i l : Ext3 ι) :
    ∑ j, extC d i j * extD d l j = if i = l then extμ d i • (1 : R) else 0 := by
  have hq := d.hq
  have ha := d.ha
  have hz := d.hz
  rcases i with _ | i | _ <;> rcases l with _ | l | _ <;>
    simp only [Ext3.sum_eq] <;> simp [extX, extC, extD, extμ, ← Finset.smul_sum, smul_smul]
  all_goals try simp only [d.quad, d.twist_cup, d.twist_cap, d.loop, d.snake_DC, d.snake_CD,
      d.slide_cap, d.slide_cup, d.capXX, d.capXX', d.XXcup, d.XXcup', d.capXcup, d.capXcup',
      d.loop', d.twist_cup', d.twist_cap', d.snake_DC', d.snake_CD', d.capXcup₁, d.capXcup₂,
      d.capXcup'₁, d.capXcup'₂, d.charge]
  all_goals try
    first
    | (match_scalars <;> field_simp <;> ring1)
    | (split_ifs <;> first
        | (match_scalars <;> field_simp <;> ring1)
        | (simp; done)
        | (subst_vars; simp_all; done))

set_option maxHeartbeats 4000000 in
/-- The extended charge fixes the extended cup. -/
theorem ext_charge_C (d : Datum k R ι) (i j : Ext3 ι) :
    (extμ d i * extμ d j) • extC d i j = extC d i j := by
  have hq := d.hq
  have ha := d.ha
  have hz := d.hz
  rcases i with _ | i | _ <;> rcases j with _ | j | _ <;>
    simp [extX, extC, extD, extμ, smul_smul]
  all_goals try simp only [d.quad, d.twist_cup, d.twist_cap, d.loop, d.snake_DC, d.snake_CD,
      d.slide_cap, d.slide_cup, d.capXX, d.capXX', d.XXcup, d.XXcup', d.capXcup, d.capXcup',
      d.loop', d.twist_cup', d.twist_cap', d.snake_DC', d.snake_CD', d.capXcup₁, d.capXcup₂,
      d.capXcup'₁, d.capXcup'₂, d.charge_C]
  all_goals try
    first
    | (match_scalars <;> field_simp <;> ring1)
    | (split_ifs <;> first
        | (match_scalars <;> field_simp <;> ring1)
        | (simp; done)
        | (subst_vars; simp_all; done))

set_option maxHeartbeats 4000000 in
/-- The extended charge fixes the extended cap. -/
theorem ext_charge_D (d : Datum k R ι) (i j : Ext3 ι) :
    (extμ d i * extμ d j) • extD d i j = extD d i j := by
  have hq := d.hq
  have ha := d.ha
  have hz := d.hz
  rcases i with _ | i | _ <;> rcases j with _ | j | _ <;>
    simp [extX, extC, extD, extμ, smul_smul]
  all_goals try simp only [d.quad, d.twist_cup, d.twist_cap, d.loop, d.snake_DC, d.snake_CD,
      d.slide_cap, d.slide_cup, d.capXX, d.capXX', d.XXcup, d.XXcup', d.capXcup, d.capXcup',
      d.loop', d.twist_cup', d.twist_cap', d.snake_DC', d.snake_CD', d.capXcup₁, d.capXcup₂,
      d.capXcup'₁, d.capXcup'₂, d.charge_D]
  all_goals try
    first
    | (match_scalars <;> field_simp <;> ring1)
    | (split_ifs <;> first
        | (match_scalars <;> field_simp <;> ring1)
        | (simp; done)
        | (subst_vars; simp_all; done))

/-- The extended charge commutes with the extended braiding. -/
theorem ext_charge_X (d : Datum k R ι) (x y u v : Ext3 ι) :
    (extμ d x * extμ d y) • extX d x y u v = (extμ d u * extμ d v) • extX d x y u v := by
  have hq := d.hq
  have ha := d.ha
  rcases x with _ | x | _ <;> rcases y with _ | y | _ <;> rcases u with _ | u | _ <;>
    rcases v with _ | v | _ <;> simp only [extX, extμ, smul_zero]
  all_goals first
    | rfl
    | exact d.charge_X _ _ _ _
    | (rw [smul_comm (d.μ _ * d.μ _), d.charge_C, inv_mul_cancel₀ (mul_ne_zero ha hq), one_smul])
    | (rw [smul_comm (d.μ _ * d.μ _), d.charge_D, inv_mul_cancel₀ (mul_ne_zero ha hq), one_smul])
    | (split_ifs with h <;> [(subst h; rw [mul_comm]); simp])
    | (simp [mul_comm]; done)

end BMW

/-!
# The Yang–Baxter equation for the one-step extension: the new lowest index

The Yang–Baxter equation for the extended braiding of `Canon.Lemmas.BMW.Extend`, in the case
where the first upper index is the new lowest index. The proof is a case analysis over the blocks of
the five other indices; the cases in which the total weight is not preserved are trivial.
-/

open Finset

namespace BMW

variable {k : Type*} [Field k] {R : Type*} [CommRing R] [Algebra k R]
  {ι : Type} [Fintype ι] [DecidableEq ι]

open Ext3

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

set_option maxHeartbeats 40000000 in
/-- The Yang–Baxter equation for the extended braiding when the first upper index is
the new lowest index. -/
theorem ext_ybe_lo (d : Datum k R ι) (y w u v t : Ext3 ι) :
    ∑ p, ∑ r, ∑ s, extX d lo y p r * extX d r w s t * extX d p s u v =
      ∑ p, ∑ r, ∑ s, extX d y w r s * extX d lo r u p * extX d p s v t := by
  have hq := d.hq
  have ha := d.ha
  have hz := d.hz
  rcases y with _ | y | _ <;> rcases w with _ | w | _ <;> rcases u with _ | u | _ <;>
    rcases v with _ | v | _ <;> rcases t with _ | t | _ <;>
    first
    | exact ext_ybe_of_wt_ne d _ _ _ _ _ _ (by decide)
    | skip
  all_goals simp only [Ext3.sum_eq]
  all_goals simp [extX, ← Finset.smul_sum, smul_smul]
  all_goals try simp only [d.quad, d.twist_cup, d.twist_cap, d.loop, d.snake_DC, d.snake_CD,
      d.slide_cap, d.slide_cup, d.capXX, d.capXX', d.XXcup, d.XXcup', d.capXcup, d.capXcup',
      d.loop', d.twist_cup', d.twist_cap', d.snake_DC', d.snake_CD', d.capXcup₁, d.capXcup₂,
      d.capXcup'₁, d.capXcup'₂, d.capXcup₃, d.capXcup'₃, d.slide_cap', d.sum_X_mul_C,
      d.sum_X_mul_D, d.capXX₁, d.capXX'₁, d.XXcup₁, d.XXcup'₁, d.ybe]
  all_goals try
    first
    | (match_scalars <;> field_simp <;> ring1)
    | (split_ifs <;> first
        | (match_scalars <;> field_simp <;> ring1)
        | (simp; done)
        | (subst_vars; simp_all; done))

end BMW

/-!
# The Yang–Baxter equation for the one-step extension: an old index

The Yang–Baxter equation for the extended braiding of `Canon.Lemmas.BMW.Extend`, in the case
where the first upper index is an old index. The proof is a case analysis over the blocks of
the five other indices; the cases in which the total weight is not preserved are trivial.
-/

open Finset

namespace BMW

variable {k : Type*} [Field k] {R : Type*} [CommRing R] [Algebra k R]
  {ι : Type} [Fintype ι] [DecidableEq ι]

open Ext3

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

set_option maxHeartbeats 40000000 in
/-- The Yang–Baxter equation for the extended braiding when the first upper index is
an old index. -/
theorem ext_ybe_mid (d : Datum k R ι) (x : ι) (y w u v t : Ext3 ι) :
    ∑ p, ∑ r, ∑ s, extX d (mid x) y p r * extX d r w s t * extX d p s u v =
      ∑ p, ∑ r, ∑ s, extX d y w r s * extX d (mid x) r u p * extX d p s v t := by
  have hq := d.hq
  have ha := d.ha
  have hz := d.hz
  rcases y with _ | y | _ <;> rcases w with _ | w | _ <;> rcases u with _ | u | _ <;>
    rcases v with _ | v | _ <;> rcases t with _ | t | _ <;>
    first
    | exact ext_ybe_of_wt_ne d _ _ _ _ _ _ (by decide)
    | skip
  all_goals simp only [Ext3.sum_eq]
  all_goals simp [extX, ← Finset.smul_sum, smul_smul]
  all_goals try simp only [d.quad, d.twist_cup, d.twist_cap, d.loop, d.snake_DC, d.snake_CD,
      d.slide_cap, d.slide_cup, d.capXX, d.capXX', d.XXcup, d.XXcup', d.capXcup, d.capXcup',
      d.loop', d.twist_cup', d.twist_cap', d.snake_DC', d.snake_CD', d.capXcup₁, d.capXcup₂,
      d.capXcup'₁, d.capXcup'₂, d.capXcup₃, d.capXcup'₃, d.slide_cap', d.sum_X_mul_C,
      d.sum_X_mul_D, d.capXX₁, d.capXX'₁, d.XXcup₁, d.XXcup'₁, d.ybe]
  all_goals try
    first
    | (match_scalars <;> field_simp <;> ring1)
    | (split_ifs <;> first
        | (match_scalars <;> field_simp <;> ring1)
        | (simp; done)
        | (subst_vars; simp_all; done))

end BMW

/-!
# The Yang–Baxter equation for the one-step extension: the new highest index

The Yang–Baxter equation for the extended braiding of `Canon.Lemmas.BMW.Extend`, in the case
where the first upper index is the new highest index. The proof is a case analysis over the
blocks of the five other indices; the cases in which the total weight is not preserved are
trivial.
-/

open Finset

namespace BMW

variable {k : Type*} [Field k] {R : Type*} [CommRing R] [Algebra k R]
  {ι : Type} [Fintype ι] [DecidableEq ι]

open Ext3

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

set_option maxHeartbeats 40000000 in
/-- The Yang–Baxter equation for the extended braiding when the first upper index is
the new highest index. -/
theorem ext_ybe_hi (d : Datum k R ι) (y w u v t : Ext3 ι) :
    ∑ p, ∑ r, ∑ s, extX d hi y p r * extX d r w s t * extX d p s u v =
      ∑ p, ∑ r, ∑ s, extX d y w r s * extX d hi r u p * extX d p s v t := by
  have hq := d.hq
  have ha := d.ha
  have hz := d.hz
  rcases y with _ | y | _ <;> rcases w with _ | w | _ <;> rcases u with _ | u | _ <;>
    rcases v with _ | v | _ <;> rcases t with _ | t | _ <;>
    first
    | exact ext_ybe_of_wt_ne d _ _ _ _ _ _ (by decide)
    | skip
  all_goals simp only [Ext3.sum_eq]
  all_goals simp [extX, ← Finset.smul_sum, smul_smul]
  all_goals try simp only [d.quad, d.twist_cup, d.twist_cap, d.loop, d.snake_DC, d.snake_CD,
      d.slide_cap, d.slide_cup, d.capXX, d.capXX', d.XXcup, d.XXcup', d.capXcup, d.capXcup',
      d.loop', d.twist_cup', d.twist_cap', d.snake_DC', d.snake_CD', d.capXcup₁, d.capXcup₂,
      d.capXcup'₁, d.capXcup'₂, d.capXcup₃, d.capXcup'₃, d.slide_cap', d.sum_X_mul_C,
      d.sum_X_mul_D, d.capXX₁, d.capXX'₁, d.XXcup₁, d.XXcup'₁, d.ybe]
  all_goals try
    first
    | (match_scalars <;> field_simp <;> ring1)
    | (split_ifs <;> first
        | (match_scalars <;> field_simp <;> ring1)
        | (simp; done)
        | (subst_vars; simp_all; done))

end BMW
