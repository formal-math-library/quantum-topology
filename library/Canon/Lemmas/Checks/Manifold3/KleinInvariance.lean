/-
Klein's forms are invariant under the binary icosahedral group.
-/
import Canon.Lemmas.Checks.Manifold3.KleinForms
import Canon.Lemmas.Quaternion.BinaryIcosahedral

/-!
# Klein's forms are invariant under the binary icosahedral group

The vector `(-2iuv, u² + v², -i(u² - v²))` is turned as the axes of the icosahedron are when a unit
quaternion acts on `(u, v)`.  So a product of linear forms of it, one for each axis of a given
order, is invariant; and Klein's forms are such products.

## Main results

* `Checks.Klein.form12_eq_of_mem`, `Checks.Klein.form20_eq_of_mem`, `Checks.Klein.form30_eq_of_mem`:
  the forms are constant on the orbits of the group.
-/

open Complex Metric
open scoped Quaternion

noncomputable section

namespace Checks.Klein

/-- The golden ratio, as a complex number. -/
def gold : ℂ := (1 + root5) / 2

/-- The square of the golden ratio. -/
theorem gold_sq : gold ^ 2 = gold + 1 := by
  rw [gold]
  linear_combination 1 / 4 * root5_sq

/-- The root of five in terms of the golden ratio. -/
theorem root5_eq : root5 = 2 * gold - 1 := by
  rw [gold]
  ring

/-- The golden ratio is real. -/
theorem conj_gold : (starRingEnd ℂ) gold = gold := by
  rw [gold, root5, map_div₀, map_add, map_one, conj_ofReal, map_ofNat]

/-- The product over the six axes of order five. -/
def axes5 (a b c : ℂ) : ℂ :=
  (b + gold * c) * (b - gold * c) * (c + gold * a) * (c - gold * a) * (a + gold * b) *
    (a - gold * b)

/-- The product over the ten axes of order three. -/
def axes3 (a b c : ℂ) : ℂ :=
  (a + b + c) * (a - b - c) * (-a + b - c) * (-a - b + c) * ((gold - 1) * a + gold * c) *
    ((gold - 1) * a - gold * c) * (gold * a + (gold - 1) * b) * (gold * a - (gold - 1) * b) *
    (gold * b + (gold - 1) * c) * (gold * b - (gold - 1) * c)

/-- The product over the fifteen axes of order two. -/
def axes2 (a b c : ℂ) : ℂ :=
  2 * a * (2 * b) * (2 * c) *
    ((a + (gold - 1) * b + gold * c) * (a + (gold - 1) * b - gold * c) *
      (a - (gold - 1) * b + gold * c) * (a - (gold - 1) * b - gold * c)) *
    ((gold * a + b + (gold - 1) * c) * (gold * a + b - (gold - 1) * c) *
      (gold * a - b + (gold - 1) * c) * (gold * a - b - (gold - 1) * c)) *
    (((gold - 1) * a + gold * b + c) * ((gold - 1) * a + gold * b - c) *
      ((gold - 1) * a - gold * b + c) * ((gold - 1) * a - gold * b - c))

section Turn

variable {a b c x y z : ℂ} (hx : 2 * x = a + (gold - 1) * b + gold * c)
  (hy : 2 * y = (gold - 1) * a + gold * b - c) (hz : 2 * z = -(gold * a) + b + (gold - 1) * c)

include hx hy hz

/-- A turn of order five permutes the axes of order five. -/
theorem axes5_turn : axes5 x y z = axes5 a b c := by
  have h1 : y + gold * z = -(a - gold * b) := by
    linear_combination (hy + gold * hz) / 2 + (-a / 2 + c / 2) * gold_sq
  have h2 : y - gold * z = -(c - gold * a) := by
    linear_combination (hy - gold * hz) / 2 + (a / 2 - c / 2) * gold_sq
  have h3 : z + gold * x = b + gold * c := by
    linear_combination (gold * hx + hz) / 2 + (b / 2 + c / 2) * gold_sq
  have h4 : z - gold * x = -(c + gold * a) := by
    linear_combination (-gold * hx + hz) / 2 + (-b / 2 - c / 2) * gold_sq
  have h5 : x + gold * y = a + gold * b := by
    linear_combination (hx + gold * hy) / 2 + (a / 2 + b / 2) * gold_sq
  have h6 : x - gold * y = -(b - gold * c) := by
    linear_combination (hx - gold * hy) / 2 + (-a / 2 - b / 2) * gold_sq
  rw [axes5, h1, h2, h3, h4, h5, h6, axes5]
  ring

/-- A turn of order five permutes the axes of order three. -/
theorem axes3_turn : axes3 x y z = axes3 a b c := by
  have h1 : x + y + z = gold * b + (gold - 1) * c := by
    linear_combination (hx + hy + hz) / 2
  have h2 : x - y - z = -(-a + b - c) := by
    linear_combination (hx - hy - hz) / 2
  have h3 : -x + y - z = (gold - 1) * a - gold * c := by
    linear_combination (-hx + hy - hz) / 2
  have h4 : -x - y + z = -(gold * a + (gold - 1) * b) := by
    linear_combination (-hx - hy + hz) / 2
  have h5 : (gold - 1) * x + gold * z = -(a - b - c) := by
    linear_combination ((gold - 1) * hx + gold * hz) / 2 + (-a / 2 + b / 2 + c) * gold_sq
  have h6 : (gold - 1) * x - gold * z = gold * a - (gold - 1) * b := by
    linear_combination ((gold - 1) * hx - gold * hz) / 2 + (a / 2 + b / 2) * gold_sq
  have h7 : gold * x + (gold - 1) * y = a + b + c := by
    linear_combination (gold * hx + (gold - 1) * hy) / 2 + (a / 2 + b + c / 2) * gold_sq
  have h8 : gold * x - (gold - 1) * y = (gold - 1) * a + gold * c := by
    linear_combination (gold * hx - (gold - 1) * hy) / 2 + (-a / 2 + c / 2) * gold_sq
  have h9 : gold * y + (gold - 1) * z = gold * b - (gold - 1) * c := by
    linear_combination (gold * hy + (gold - 1) * hz) / 2 + (b / 2 + c / 2) * gold_sq
  have h10 : gold * y - (gold - 1) * z = -(-a - b + c) := by
    linear_combination (gold * hy - (gold - 1) * hz) / 2 + (a + b / 2 - c / 2) * gold_sq
  rw [axes3, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, axes3]
  simp only [neg_mul, mul_neg, neg_neg]
  ac_rfl

/-- A turn of order five permutes the axes of order two. -/
theorem axes2_turn : axes2 x y z = axes2 a b c := by
  have h1 : 2 * x = a + (gold - 1) * b + gold * c := by
    linear_combination hx
  have h2 : 2 * y = (gold - 1) * a + gold * b - c := by
    linear_combination hy
  have h3 : 2 * z = -(gold * a - b - (gold - 1) * c) := by
    linear_combination hz
  have h4 : x + (gold - 1) * y + gold * z = -((gold - 1) * a - gold * b - c) := by
    linear_combination (hx + (gold - 1) * hy + gold * hz) / 2 + (b / 2 + c / 2) * gold_sq
  have h5 : x + (gold - 1) * y - gold * z = 2 * a := by
    linear_combination (hx + (gold - 1) * hy - gold * hz) / 2 + (a + b / 2 - c / 2) * gold_sq
  have h6 : x - (gold - 1) * y + gold * z = -(a - (gold - 1) * b - gold * c) := by
    linear_combination (hx - (gold - 1) * hy + gold * hz) / 2 + (-a - b / 2 + c / 2) * gold_sq
  have h7 : x - (gold - 1) * y - gold * z = gold * a - b + (gold - 1) * c := by
    linear_combination (hx - (gold - 1) * hy - gold * hz) / 2 + (-b / 2 - c / 2) * gold_sq
  have h8 : gold * x + y + (gold - 1) * z = (gold - 1) * a + gold * b + c := by
    linear_combination (gold * hx + hy + (gold - 1) * hz) / 2 + (-a / 2 + b / 2 + c) * gold_sq
  have h9 : gold * x + y - (gold - 1) * z = gold * a + b + (gold - 1) * c := by
    linear_combination (gold * hx + hy - (gold - 1) * hz) / 2 + (a / 2 + b / 2) * gold_sq
  have h10 : gold * x - y + (gold - 1) * z = 2 * c := by
    linear_combination (gold * hx - hy + (gold - 1) * hz) / 2 + (-a / 2 + b / 2 + c) * gold_sq
  have h11 : gold * x - y - (gold - 1) * z = a - (gold - 1) * b + gold * c := by
    linear_combination (gold * hx - hy - (gold - 1) * hz) / 2 + (a / 2 + b / 2) * gold_sq
  have h12 : (gold - 1) * x + gold * y + z = 2 * b := by
    linear_combination ((gold - 1) * hx + gold * hy + hz) / 2 + (a / 2 + b + c / 2) * gold_sq
  have h13 : (gold - 1) * x + gold * y - z = gold * a + b - (gold - 1) * c := by
    linear_combination ((gold - 1) * hx + gold * hy - hz) / 2 + (a / 2 + b + c / 2) * gold_sq
  have h14 : (gold - 1) * x - gold * y + z = -(a + (gold - 1) * b - gold * c) := by
    linear_combination ((gold - 1) * hx - gold * hy + hz) / 2 + (-a / 2 + c / 2) * gold_sq
  have h15 : (gold - 1) * x - gold * y - z = (gold - 1) * a - gold * b + c := by
    linear_combination ((gold - 1) * hx - gold * hy - hz) / 2 + (-a / 2 + c / 2) * gold_sq
  rw [axes2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, axes2]
  simp only [neg_mul, mul_neg, neg_neg]
  ac_rfl

end Turn

/-- The product of four linear forms that differ by signs. -/
theorem prod_signs (a b c : ℂ) : (a + b + c) * (a + b - c) * (a - b + c) * (a - b - c) =
    (a ^ 2) ^ 2 + (b ^ 2) ^ 2 + (c ^ 2) ^ 2 - 2 * a ^ 2 * b ^ 2 - 2 * b ^ 2 * c ^ 2 -
      2 * c ^ 2 * a ^ 2 := by
  ring

/-- The squares of the vector that is turned, and the forms of the octahedron in terms of them. -/
theorem exists_squares (u v : ℂ) : ∃ p q : ℂ, (-2 * I * (u * v)) ^ 2 = -p ∧
    (u ^ 2 + v ^ 2) ^ 2 = p + q ∧ (-I * (u ^ 2 - v ^ 2)) ^ 2 = -q ∧
    oct6 u v ^ 2 = p * q * (p + q) / 4 ∧ oct8 u v = q ^ 2 + q * p + p ^ 2 ∧
    oct12 u v = (q + p / 2) * (q - p) * (q + 2 * p) :=
  ⟨4 * u ^ 2 * v ^ 2, (u ^ 2 - v ^ 2) ^ 2, by linear_combination 4 * u ^ 2 * v ^ 2 * I_sq, by ring,
    by linear_combination (u ^ 2 - v ^ 2) ^ 2 * I_sq, by rw [oct6]; ring, by rw [oct8]; ring,
    by rw [oct12]; ring⟩

/-- The form of degree `12` is a multiple of the product over the axes of order five. -/
theorem axes5_eq (u v : ℂ) :
    axes5 (-2 * I * (u * v)) (u ^ 2 + v ^ 2) (-I * (u ^ 2 - v ^ 2)) =
      (3 + 4 * gold) * form12 u v := by
  obtain ⟨p, q, ha, hb, hc, h6, -, h12⟩ := exists_squares u v
  rw [form12, h6, h12, root5_eq, axes5]
  generalize -2 * I * (u * v) = a at *
  generalize u ^ 2 + v ^ 2 = b at *
  generalize -I * (u ^ 2 - v ^ 2) = c at *
  have h1 : (b + gold * c) * (b - gold * c) = p + q * gold + 2 * q := by
    linear_combination hb - gold ^ 2 * hc + q * gold_sq
  have h2 : (c + gold * a) * (c - gold * a) = p * gold + p - q := by
    linear_combination hc - gold ^ 2 * ha + p * gold_sq
  have h3 : (a + gold * b) * (a - gold * b) = -(p * gold) - 2 * p - q * gold - q := by
    linear_combination ha - gold ^ 2 * hb - (p + q) * gold_sq
  rw [h1, mul_assoc _ (c + gold * a), h2, mul_assoc _ (a + gold * b), h3]
  linear_combination (-p ^ 3 - p ^ 2 * q * gold + 9 / 5 * p ^ 2 * q - p * q ^ 2 * gold +
    24 / 5 * p * q ^ 2 + q ^ 3) * gold_sq

/-- The form of degree `20` is a multiple of the product over the axes of order three. -/
theorem axes3_eq (u v : ℂ) :
    axes3 (-2 * I * (u * v)) (u ^ 2 + v ^ 2) (-I * (u ^ 2 - v ^ 2)) = -12 * form20 u v := by
  obtain ⟨p, q, ha, hb, hc, h6, h8, h12⟩ := exists_squares u v
  rw [form20, h6, h8, h12, root5_eq, axes3]
  generalize -2 * I * (u * v) = a at *
  generalize u ^ 2 + v ^ 2 = b at *
  generalize -I * (u ^ 2 - v ^ 2) = c at *
  have h0 : (a + b + c) * (a - b - c) * (-a + b - c) * (-a - b + c) =
      4 * p ^ 2 + 4 * p * q + 4 * q ^ 2 := by
    have h := prod_signs a b c
    rw [ha, hb, hc] at h
    linear_combination h
  have h1 : ((gold - 1) * a + gold * c) * ((gold - 1) * a - gold * c) =
      p * gold - 2 * p + q * gold + q := by
    linear_combination (gold - 1) ^ 2 * ha - gold ^ 2 * hc + (-p + q) * gold_sq
  have h2 : (gold * a + (gold - 1) * b) * (gold * a - (gold - 1) * b) =
      -3 * p + q * gold - 2 * q := by
    linear_combination gold ^ 2 * ha - (gold - 1) ^ 2 * hb + (-2 * p - q) * gold_sq
  have h3 : (gold * b + (gold - 1) * c) * (gold * b - (gold - 1) * c) = p * gold + p + 3 * q := by
    linear_combination gold ^ 2 * hb - (gold - 1) ^ 2 * hc + (p + 2 * q) * gold_sq
  rw [h0, mul_assoc _ ((gold - 1) * a + gold * c), h1, mul_assoc _ (gold * a + (gold - 1) * b), h2,
    mul_assoc _ (gold * b + (gold - 1) * c), h3]
  linear_combination (-12 * p ^ 5 + 4 * p ^ 4 * q * gold - 32 * p ^ 4 * q +
    8 * p ^ 3 * q ^ 2 * gold - 16 * p ^ 3 * q ^ 2 + 8 * p ^ 2 * q ^ 3 * gold + 8 * p ^ 2 * q ^ 3 +
    4 * p * q ^ 4 * gold + 28 * p * q ^ 4 + 12 * q ^ 5) * gold_sq

/-- The form of degree `30` is a multiple of the product over the axes of order two. -/
theorem axes2_eq (u v : ℂ) :
    axes2 (-2 * I * (u * v)) (u ^ 2 + v ^ 2) (-I * (u ^ 2 - v ^ 2)) = -3600 * form30 u v := by
  have habc : (-2 * I * (u * v)) * (u ^ 2 + v ^ 2) * (-I * (u ^ 2 - v ^ 2)) = -2 * oct6 u v := by
    rw [oct6]
    linear_combination 2 * (u * v) * (u ^ 2 + v ^ 2) * (u ^ 2 - v ^ 2) * I_sq
  obtain ⟨p, q, ha, hb, hc, h6, -, h12⟩ := exists_squares u v
  rw [form30, show oct6 u v ^ 4 = (oct6 u v ^ 2) ^ 2 by ring, h6, h12, root5_eq, axes2]
  generalize -2 * I * (u * v) = a at *
  generalize u ^ 2 + v ^ 2 = b at *
  generalize -I * (u ^ 2 - v ^ 2) = c at *
  have h1 : (a + (gold - 1) * b + gold * c) * (a + (gold - 1) * b - gold * c) *
      (a - (gold - 1) * b + gold * c) * (a - (gold - 1) * b - gold * c) =
      -5 * p ^ 2 * gold + 10 * p ^ 2 - 10 * p * q * gold + 14 * p * q + 9 * q ^ 2 := by
    simp only [prod_signs, mul_pow, ha, hb, hc]
    linear_combination (p ^ 2 * gold ^ 2 - 3 * p ^ 2 * gold + 6 * p ^ 2 + 4 * p * q * gold ^ 2 -
      8 * p * q * gold + 10 * p * q + 4 * q ^ 2 * gold ^ 2 - 4 * q ^ 2 * gold + 8 * q ^ 2) * gold_sq
  have h2 : (gold * a + b + (gold - 1) * c) * (gold * a + b - (gold - 1) * c) *
      (gold * a - b + (gold - 1) * c) * (gold * a - b - (gold - 1) * c) =
      5 * p ^ 2 * gold + 5 * p ^ 2 + 6 * p * q - 5 * q ^ 2 * gold + 10 * q ^ 2 := by
    simp only [prod_signs, mul_pow, ha, hb, hc]
    linear_combination (p ^ 2 * gold ^ 2 + p ^ 2 * gold + 4 * p ^ 2 - 2 * p * q * gold ^ 2 +
      2 * p * q * gold + 2 * p * q + q ^ 2 * gold ^ 2 - 3 * q ^ 2 * gold + 6 * q ^ 2) * gold_sq
  have h3 : ((gold - 1) * a + gold * b + c) * ((gold - 1) * a + gold * b - c) *
      ((gold - 1) * a - gold * b + c) * ((gold - 1) * a - gold * b - c) =
      9 * p ^ 2 + 10 * p * q * gold + 4 * p * q + 5 * q ^ 2 * gold + 5 * q ^ 2 := by
    simp only [prod_signs, mul_pow, ha, hb, hc]
    linear_combination (4 * p ^ 2 * gold ^ 2 - 4 * p ^ 2 * gold + 8 * p ^ 2 + 4 * p * q * gold ^ 2 +
      6 * p * q + q ^ 2 * gold ^ 2 + q ^ 2 * gold + 4 * q ^ 2) * gold_sq
  rw [h1, h2, h3, show 2 * a * (2 * b) * (2 * c) = 8 * (a * b * c) by ring, habc]
  linear_combination -16 * oct6 u v * (-225 * p ^ 6 - 250 * p ^ 5 * q * gold - 550 * p ^ 5 * q -
    625 * p ^ 4 * q ^ 2 * gold - 700 * p ^ 4 * q ^ 2 - 900 * p ^ 3 * q ^ 3 +
    625 * p ^ 2 * q ^ 4 * gold - 1325 * p ^ 2 * q ^ 4 + 250 * p * q ^ 5 * gold -
    800 * p * q ^ 5 - 225 * q ^ 6) * gold_sq

/-- A turn of order five acts on the coordinates. -/
theorem turn_eq {F : ℂ → ℂ → ℂ} {P : ℂ → ℂ → ℂ → ℂ} {k : ℂ} (hk : k ≠ 0)
    (hF : ∀ u v, P (-2 * I * (u * v)) (u ^ 2 + v ^ 2) (-I * (u ^ 2 - v ^ 2)) = k * F u v)
    (hP : ∀ {a b c x y z : ℂ}, 2 * x = a + (gold - 1) * b + gold * c →
      2 * y = (gold - 1) * a + gold * b - c → 2 * z = -(gold * a) + b + (gold - 1) * c →
      P x y z = P a b c) (u v : ℂ) :
    F ((gold + (gold - 1) * I) / 2 * u - 1 / 2 * v) (1 / 2 * u + (gold - (gold - 1) * I) / 2 * v) =
      F u v := by
  refine mul_left_cancel₀ hk ?_
  rw [← hF, ← hF]
  refine hP ?_ ?_ ?_
  · linear_combination (-u ^ 2 * gold + u ^ 2 + u * v * gold ^ 2 * I - 2 * u * v * gold * I +
      u * v * I - v ^ 2 * gold + v ^ 2) * I_sq - 2 * u * v * I * gold_sq
  · linear_combination (1 / 2 * u ^ 2 * gold ^ 2 - u ^ 2 * gold + 1 / 2 * u ^ 2 +
      1 / 2 * v ^ 2 * gold ^ 2 - v ^ 2 * gold + 1 / 2 * v ^ 2) * I_sq +
      (u ^ 2 * I - v ^ 2 * I) * gold_sq
  · linear_combination (-1 / 2 * u ^ 2 * gold ^ 2 * I - u ^ 2 * gold ^ 2 + u ^ 2 * gold * I +
      u ^ 2 * gold - 1 / 2 * u ^ 2 * I + 1 / 2 * v ^ 2 * gold ^ 2 * I - v ^ 2 * gold ^ 2 -
      v ^ 2 * gold * I + v ^ 2 * gold + 1 / 2 * v ^ 2 * I) * I_sq + (u ^ 2 + v ^ 2) * gold_sq

/-- The first complex coordinate of a quaternion. -/
def quatFst (a : ℍ[ℝ]) : ℂ := ⟨a.re, a.imI⟩

/-- The second complex coordinate of a quaternion. -/
def quatSnd (a : ℍ[ℝ]) : ℂ := ⟨a.imJ, -a.imK⟩

/-- The first coordinate of a product. -/
theorem quatFst_mul (g a : ℍ[ℝ]) :
    quatFst (g * a) = quatFst g * quatFst a - star (quatSnd g) * quatSnd a := by
  apply Complex.ext <;> simp [quatFst, quatSnd] <;> ring

/-- The second coordinate of a product. -/
theorem quatSnd_mul (g a : ℍ[ℝ]) :
    quatSnd (g * a) = quatSnd g * quatFst a + star (quatFst g) * quatSnd a := by
  apply Complex.ext <;> simp [quatFst, quatSnd] <;> ring

/-- The coordinates of the generator of order six. -/
theorem quat_s : quatFst BinaryIcosahedral.s = (1 + I) / 2 ∧
    quatSnd BinaryIcosahedral.s = (1 - I) / 2 := by
  simp only [BinaryIcosahedral.coe_s, BinaryIcosahedral.toQuat, BinaryIcosahedral.sC,
    BinaryIcosahedral.c8, quatFst, quatSnd]
  constructor <;> apply Complex.ext <;> norm_num

/-- The coordinates of the generator of order ten. -/
theorem quat_t : quatFst BinaryIcosahedral.t = (gold + (gold - 1) * I) / 2 ∧
    quatSnd BinaryIcosahedral.t = 1 / 2 := by
  simp only [BinaryIcosahedral.coe_t, BinaryIcosahedral.toQuat, BinaryIcosahedral.tC,
    BinaryIcosahedral.c8, quatFst, quatSnd, gold, root5]
  constructor <;> apply Complex.ext <;> norm_num <;> ring

/-- A function that is invariant under both generators is invariant under the group. -/
theorem eq_of_mem {F : ℂ → ℂ → ℂ}
    (hs : ∀ u v, F ((1 + I) / 2 * (u - v)) ((1 - I) / 2 * (u + v)) = F u v)
    (ht : ∀ u v, F ((gold + (gold - 1) * I) / 2 * u - 1 / 2 * v)
      (1 / 2 * u + (gold - (gold - 1) * I) / 2 * v) = F u v)
    {g : sphere (0 : ℍ[ℝ]) 1} (hg : g ∈ Quaternion.binaryIcosahedral) (a : ℍ[ℝ]) :
    F (quatFst (g * a)) (quatSnd (g * a)) = F (quatFst a) (quatSnd a) := by
  induction hg using Subgroup.closure_induction generalizing a with
  | mem x hx =>
    rcases hx with rfl | rfl
    · rw [← hs (quatFst a), quatFst_mul, quatSnd_mul, quat_s.1, quat_s.2]
      congr 1 <;> simp <;> ring
    · rw [← ht (quatFst a), quatFst_mul, quatSnd_mul, quat_t.1, quat_t.2]
      have h : star ((gold + (gold - 1) * I) / 2) = (gold - (gold - 1) * I) / 2 := by
        simp [conj_gold]
        ring
      rw [h]
      simp
  | one => rw [Metric.unitSphere.coe_one, one_mul]
  | mul x y _ _ ihx ihy => rw [Metric.unitSphere.coe_mul, mul_assoc, ihx, ihy]
  | inv x _ ih =>
    rw [← ih, ← mul_assoc, ← Metric.unitSphere.coe_mul, mul_inv_cancel, Metric.unitSphere.coe_one,
      one_mul]

/-- The generator of order six preserves the forms of the octahedron. -/
theorem oct_turn (u v : ℂ) :
    oct6 ((1 + I) / 2 * (u - v)) ((1 - I) / 2 * (u + v)) = oct6 u v ∧
    oct8 ((1 + I) / 2 * (u - v)) ((1 - I) / 2 * (u + v)) = oct8 u v ∧
    oct12 ((1 + I) / 2 * (u - v)) ((1 - I) / 2 * (u + v)) = oct12 u v := by
  have h1 : (1 + I) / 2 * (u - v) * ((1 - I) / 2 * (u + v)) = (u ^ 2 - v ^ 2) / 2 := by
    linear_combination -(u ^ 2 - v ^ 2) / 4 * I_sq
  have h2 : ((1 + I) / 2 * (u - v)) ^ 4 = -(u - v) ^ 4 / 4 := by
    linear_combination (u - v) ^ 4 / 16 * (I ^ 2 + 4 * I + 5) * I_sq
  have h3 : ((1 - I) / 2 * (u + v)) ^ 4 = -(u + v) ^ 4 / 4 := by
    linear_combination (u + v) ^ 4 / 16 * (I ^ 2 - 4 * I + 5) * I_sq
  have h (x : ℂ) : x ^ 8 = (x ^ 4) ^ 2 ∧ x ^ 12 = (x ^ 4) ^ 3 := ⟨by ring, by ring⟩
  simp only [oct6, oct8, oct12, (h ((1 + I) / 2 * (u - v))).1, (h ((1 + I) / 2 * (u - v))).2,
    (h ((1 - I) / 2 * (u + v))).1, (h ((1 - I) / 2 * (u + v))).2, h1, h2, h3]
  refine ⟨?_, ?_, ?_⟩ <;> ring

section Group

variable {g : sphere (0 : ℍ[ℝ]) 1} (hg : g ∈ Quaternion.binaryIcosahedral) (a : ℍ[ℝ])

include hg

/-- **The form of degree `12` is invariant.** -/
theorem form12_eq_of_mem :
    form12 (quatFst (g * a)) (quatSnd (g * a)) = form12 (quatFst a) (quatSnd a) :=
  eq_of_mem (fun u v => by simp only [form12, oct_turn u v])
    (turn_eq (fun h => by
      have h1 : (5 : ℂ) = 0 := by
        linear_combination (7 - 4 * gold) * h + 16 * gold_sq
      norm_num at h1) axes5_eq axes5_turn) hg a

/-- **The form of degree `20` is invariant.** -/
theorem form20_eq_of_mem :
    form20 (quatFst (g * a)) (quatSnd (g * a)) = form20 (quatFst a) (quatSnd a) :=
  eq_of_mem (fun u v => by simp only [form20, oct_turn u v])
    (turn_eq (by norm_num) axes3_eq axes3_turn) hg a

/-- **The form of degree `30` is invariant.** -/
theorem form30_eq_of_mem :
    form30 (quatFst (g * a)) (quatSnd (g * a)) = form30 (quatFst a) (quatSnd a) :=
  eq_of_mem (fun u v => by simp only [form30, oct_turn u v])
    (turn_eq (by norm_num) axes2_eq axes2_turn) hg a

end Group

end Checks.Klein
