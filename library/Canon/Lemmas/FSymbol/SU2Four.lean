/-
The F-symbols and R-symbols of `SU(2)` at level four, in the conventions of
`Canon.Lemmas.FSymbol.Basic` and `Canon.Lemmas.FSymbol.Hexagon`, with the verification of the
pentagon and hexagon equations.
-/
import Canon.Lemmas.FSymbol.Basic
import Canon.Lemmas.FSymbol.Hexagon
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# The F-symbols and R-symbols of `SU(2)₄`

The five labels `0, …, 4` are twice the spins `0, 1/2, 1, 3/2, 2`.  The fusion rules are the
Clebsch–Gordan rules truncated at level four: `c` occurs in `a ⊗ b` when `a + b + c` is even,
`a`, `b`, `c` satisfy the triangle inequalities and `a + b + c ≤ 8`.

The F-symbols are the quantum `6j`-symbols at `q = e^{πi/6}` in the gauge in which every block is
a real orthogonal matrix.  Every non-zero entry is one of `±1`, `±1/2`, `±√2/2`, `±√3/3`,
`±√3/2`, `±√6/3`, and the 328 non-zero entries are listed in `fEntries`.  The R-symbols are
`R^{ab}_c = (-1)^{(a+b-c)/2} e^{πi(h_c - h_a - h_b)}` with `h_a = a (a + 2) / 24`; they are 24th
roots of unity.

All identities between these numbers are verified in the ring `ℤ[√2, √3]` with integer
coordinates (`ZSqrt23`), after clearing denominators, by Boolean functions that the kernel
evaluates; the results are then transported to the real and complex numbers.

## Main results

* `FSymbol.SU2Four.supported`, `pentagon`, `isInverse`, `normalized`: the F-symbols are the data of
  a monoidal structure, with the transposed blocks as inverses.
* `FSymbol.SU2Four.hexagon`, `hexagon_inv`, `isInverseBraiding`: the R-symbols and their
  conjugates satisfy the hexagon equation.
* `FSymbol.SU2Four.exists_rSymbol_mul_ne_one`: every label other than `0` has a channel on which
  the double braiding is not the identity.
-/

namespace FSymbol

section Generic

variable {S : Type*} {k k' : Type*}

/-- The pentagon equation follows from its instances on admissible labels. -/
theorem Pentagon.of_admissible [Fintype S] [CommSemiring k] {N : S → S → S → Prop}
    {F : S → S → S → S → S → S → k} (hS : Supported N F)
    (h : ∀ s t u w v x y q p, N s t x → N x u y → N y w v → N u w q → N t q p → N s p v →
      F x u w v y q * F s t q v x p = ∑ r, F s t u y x r * F s r w v y p * F t u w p r q) :
    Pentagon F := by
  intro s t u w v x y q p
  by_cases hall : N s t x ∧ N x u y ∧ N y w v ∧ N u w q ∧ N t q p ∧ N s p v
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hall
    exact h s t u w v x y q p h1 h2 h3 h4 h5 h6
  · have hl : F x u w v y q * F s t q v x p = 0 := by
      by_contra hne
      have ha := hS _ _ _ _ _ _ (left_ne_zero_of_mul hne)
      have hb := hS _ _ _ _ _ _ (right_ne_zero_of_mul hne)
      exact hall ⟨hb.1, ha.1, ha.2.1, ha.2.2.1, hb.2.2.1, hb.2.2.2⟩
    have hr : ∀ r, F s t u y x r * F s r w v y p * F t u w p r q = 0 := by
      intro r
      by_contra hne
      have ha := hS _ _ _ _ _ _ (left_ne_zero_of_mul (left_ne_zero_of_mul hne))
      have hb := hS _ _ _ _ _ _ (right_ne_zero_of_mul (left_ne_zero_of_mul hne))
      have hc := hS _ _ _ _ _ _ (right_ne_zero_of_mul hne)
      exact hall ⟨ha.1, ha.2.1, hb.2.1, hc.2.2.1, hc.2.2.2, hb.2.2.2⟩
    rw [hl, Finset.sum_eq_zero fun r _ => hr r]

/-- The hexagon equation follows from its instances on admissible labels, for symmetric fusion
rules and R-symbols that vanish outside them. -/
theorem HexagonForward.of_admissible [Fintype S] [CommSemiring k] {N : S → S → S → Prop}
    {F : S → S → S → S → S → S → k} {R : S → S → S → k} (hS : Supported N F)
    (hN : ∀ s t u, N s t u → N t s u) (hR : ∀ s t u, R s t u ≠ 0 → N s t u)
    (h : ∀ s t u v x z, N s t x → N x u v → N s u z → N t z v →
      ∑ y, F s t u v x y * R s y v * F t u s v y z = R s t x * F t s u v x z * R s u z) :
    HexagonForward F R := by
  intro s t u v x z
  by_cases hall : N s t x ∧ N x u v ∧ N s u z ∧ N t z v
  · exact h s t u v x z hall.1 hall.2.1 hall.2.2.1 hall.2.2.2
  · have hl : ∀ y, F s t u v x y * R s y v * F t u s v y z = 0 := by
      intro y
      by_contra hne
      have ha := hS _ _ _ _ _ _ (left_ne_zero_of_mul (left_ne_zero_of_mul hne))
      have hc := hS _ _ _ _ _ _ (right_ne_zero_of_mul hne)
      exact hall ⟨ha.1, ha.2.1, hN _ _ _ hc.2.2.1, hc.2.2.2⟩
    have hr : R s t x * F t s u v x z * R s u z = 0 := by
      by_contra hne
      have ha := hR _ _ _ (left_ne_zero_of_mul (left_ne_zero_of_mul hne))
      have hb := hS _ _ _ _ _ _ (right_ne_zero_of_mul (left_ne_zero_of_mul hne))
      have hc := hR _ _ _ (right_ne_zero_of_mul hne)
      exact hall ⟨ha, hb.2.1, hc, hb.2.2.2⟩
    rw [Finset.sum_eq_zero fun y _ => hl y, hr]

/-- Blocks of F-symbols whose rows and columns are orthonormal on the admissible labels have
their transposes as blockwise inverses. -/
theorem IsInverse.of_orthonormal [Fintype S] [DecidableEq S] [CommSemiring k]
    {N : S → S → S → Prop} [∀ s t u, Decidable (N s t u)] {F : S → S → S → S → S → S → k}
    (hS : Supported N F)
    (h1 : ∀ s t u v x x', N s t x → N x u v → N s t x' → N x' u v →
      ∑ y, F s t u v x y * F s t u v x' y = if x = x' then 1 else 0)
    (h2 : ∀ s t u v y y', N t u y → N s y v → N t u y' → N s y' v →
      ∑ x, F s t u v x y * F s t u v x y' = if y = y' then 1 else 0) :
    IsInverse N F fun s t u v y x => F s t u v x y := by
  constructor
  · intro s t u v x x'
    change ∑ y, F s t u v x y * F s t u v x' y = _
    by_cases hx : N s t x ∧ N x u v
    · by_cases hx' : N s t x' ∧ N x' u v
      · rw [h1 s t u v x x' hx.1 hx.2 hx'.1 hx'.2]
        by_cases hxx : x = x' <;> simp [hxx, hx, hx']
      · rw [Finset.sum_eq_zero fun y _ => by
          rw [hS.eq_zero (s := s) (x := x') fun hh => hx' ⟨hh.1, hh.2.1⟩, mul_zero], if_neg]
        rintro ⟨rfl, h⟩
        exact hx' h
    · rw [Finset.sum_eq_zero fun y _ => by
        rw [hS.eq_zero (s := s) (x := x) fun hh => hx ⟨hh.1, hh.2.1⟩, zero_mul],
        if_neg fun h => hx h.2]
  · intro s t u v y y'
    change ∑ x, F s t u v x y * F s t u v x y' = _
    by_cases hy : N t u y ∧ N s y v
    · by_cases hy' : N t u y' ∧ N s y' v
      · rw [h2 s t u v y y' hy.1 hy.2 hy'.1 hy'.2]
        by_cases hyy : y = y' <;> simp [hyy, hy, hy']
      · rw [Finset.sum_eq_zero fun x _ => by
          rw [hS.eq_zero (s := s) (y := y') fun hh => hy' ⟨hh.2.2.1, hh.2.2.2⟩, mul_zero], if_neg]
        rintro ⟨rfl, h⟩
        exact hy' h
    · rw [Finset.sum_eq_zero fun x _ => by
        rw [hS.eq_zero (s := s) (y := y) fun hh => hy ⟨hh.2.2.1, hh.2.2.2⟩, zero_mul],
        if_neg fun h => hy h.2]

/-- A ring homomorphism preserves the support of F-symbols. -/
theorem Supported.map [Semiring k] [Semiring k'] (φ : k →+* k') {N : S → S → S → Prop}
    {F : S → S → S → S → S → S → k} (h : Supported N F) :
    Supported N fun s t u v x y => φ (F s t u v x y) :=
  fun s t u v x y hne => h s t u v x y fun h0 => hne (by simp only [h0, map_zero])

/-- A ring homomorphism preserves the pentagon equation. -/
theorem Pentagon.map [Fintype S] [CommSemiring k] [CommSemiring k'] (φ : k →+* k')
    {F : S → S → S → S → S → S → k} (h : Pentagon F) :
    Pentagon fun s t u v x y => φ (F s t u v x y) := by
  intro s t u w v x y q p
  simp only [← map_mul, ← map_sum]
  exact congrArg φ (h s t u w v x y q p)

/-- A ring homomorphism preserves blockwise inverses of F-symbols. -/
theorem IsInverse.map [Fintype S] [DecidableEq S] [CommSemiring k] [CommSemiring k']
    (φ : k →+* k') {N : S → S → S → Prop} [∀ s t u, Decidable (N s t u)]
    {F G : S → S → S → S → S → S → k} (h : IsInverse N F G) :
    IsInverse N (fun s t u v x y => φ (F s t u v x y)) fun s t u v x y => φ (G s t u v x y) := by
  constructor
  · intro s t u v x x'
    simp only [← map_mul, ← map_sum]
    rw [h.1 s t u v x x']
    split_ifs <;> simp
  · intro s t u v y y'
    simp only [← map_mul, ← map_sum]
    rw [h.2 s t u v y y']
    split_ifs <;> simp

/-- A ring homomorphism preserves the triangle normalisation. -/
theorem Normalized.map [Semiring k] [Semiring k'] (φ : k →+* k') {N : S → S → S → Prop} {e : S}
    {F : S → S → S → S → S → S → k} (h : Normalized N e F) :
    Normalized N e fun s t u v x y => φ (F s t u v x y) :=
  fun s t v hN => by simp only [h s t v hN, map_one]

/-- If real F-symbols satisfy the hexagon equation with some R-symbols, they satisfy it with the
complex conjugate R-symbols. -/
theorem HexagonForward.conj [Fintype S] {F : S → S → S → S → S → S → ℂ} {R : S → S → S → ℂ}
    (hF : ∀ s t u v x y, starRingEnd ℂ (F s t u v x y) = F s t u v x y)
    (h : HexagonForward F R) : HexagonForward F fun s t u => starRingEnd ℂ (R s t u) := by
  intro s t u v x z
  have h' := congrArg (starRingEnd ℂ) (h s t u v x z)
  simpa only [map_sum, map_mul, hF] using h'

end Generic

namespace SU2Four

/-! ### The ring `ℤ[√2, √3]` -/

/-- The element `a + b√2 + c√3 + d√6` of `ℤ[√2, √3]`, given by its four integer coordinates. -/
@[ext]
structure ZSqrt23 where
  /-- The coordinate of `1`. -/
  a : ℤ
  /-- The coordinate of `√2`. -/
  b : ℤ
  /-- The coordinate of `√3`. -/
  c : ℤ
  /-- The coordinate of `√6`. -/
  d : ℤ
  deriving DecidableEq

namespace ZSqrt23

/-- The sum of two elements of `ℤ[√2, √3]`. -/
def add (x y : ZSqrt23) : ZSqrt23 :=
  ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩

/-- The product of two elements of `ℤ[√2, √3]`. -/
def mul (x y : ZSqrt23) : ZSqrt23 :=
  ⟨x.a * y.a + 2 * (x.b * y.b) + 3 * (x.c * y.c) + 6 * (x.d * y.d),
    x.a * y.b + x.b * y.a + 3 * (x.c * y.d + x.d * y.c),
    x.a * y.c + x.c * y.a + 2 * (x.b * y.d + x.d * y.b),
    x.a * y.d + x.d * y.a + x.b * y.c + x.c * y.b⟩

/-- The Boolean equality test on `ℤ[√2, √3]`. -/
def beq (x y : ZSqrt23) : Bool :=
  decide (x.a = y.a) && (decide (x.b = y.b) && (decide (x.c = y.c) && decide (x.d = y.d)))

theorem eq_of_beq {x y : ZSqrt23} (h : beq x y = true) : x = y := by
  simp only [beq, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ZSqrt23.ext h.1 h.2.1 h.2.2.1 h.2.2.2

/-- The real number `a + b√2 + c√3 + d√6`. -/
noncomputable def ev (x : ZSqrt23) : ℝ :=
  x.a + x.b * √2 + x.c * √3 + x.d * (√2 * √3)

theorem ev_add (x y : ZSqrt23) : (add x y).ev = x.ev + y.ev := by
  simp only [add, ev]
  push_cast
  ring

theorem ev_mul (x y : ZSqrt23) : (mul x y).ev = x.ev * y.ev := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [mul, ev]
  push_cast
  linear_combination (-(x.b * y.b : ℝ) - x.d * y.d * √3 ^ 2 - (x.b * y.d + x.d * y.b) * √3) * h2 +
    (-(x.c * y.c : ℝ) - 2 * (x.d * y.d) - (x.c * y.d + x.d * y.c) * √2) * h3

theorem ev_natCast (n : ℤ) : (⟨n, 0, 0, 0⟩ : ZSqrt23).ev = n := by
  simp [ev]

end ZSqrt23

open ZSqrt23

/-! ### The fusion rules -/

/-- The Boolean test for the fusion rules of `SU(2)₄` on labels given as natural numbers. -/
def fusB (a b c : ℕ) : Bool :=
  decide ((a + b + c) % 2 = 0) && (Nat.ble c (a + b) && (Nat.ble a (b + c) &&
    (Nat.ble b (a + c) && Nat.ble (a + b + c) 8)))

/-- The fusion rules of `SU(2)₄`: for labels that are twice the spin, `c` occurs in `a ⊗ b` when
`a + b + c` is even, the triangle inequalities hold and `a + b + c ≤ 8`. -/
def fusion (a b c : Fin 5) : Prop :=
  fusB a b c = true

instance (a b c : Fin 5) : Decidable (fusion a b c) :=
  inferInstanceAs (Decidable (fusB a b c = true))

/-- The fusion rules of `SU(2)₄` are symmetric in the two factors. -/
theorem fusion_symm : ∀ s t u : Fin 5, fusion s t u → fusion t s u := by
  decide

/-- The label `0` is a left unit for the fusion rules of `SU(2)₄`. -/
theorem fusion_zero_left : ∀ s u : Fin 5, fusion 0 s u ↔ s = u := by
  decide

/-- The label `0` is a right unit for the fusion rules of `SU(2)₄`. -/
theorem fusion_zero_right : ∀ s u : Fin 5, fusion s 0 u ↔ s = u := by
  decide

/-! ### The table of F-symbols -/

/-- The non-zero F-symbols of `SU(2)₄`: the pair `(n, c)` with `n` of decimal digits `s t u v x y`
says that `F^{stu}_v(x, y)` is the value with the code `c`, where the codes `1, …, 12` stand for
`1, -1, 1/2, -1/2, √2/2, -√2/2, √3/3, -√3/3, √3/2, -√3/2, √6/3, -√6/3`. -/
def fEntries : List (ℕ × ℕ) :=
  [(0, 1), (1101, 1), (2202, 1), (3303, 1), (4404, 1), (10111, 1), (11010, 1), (11212, 1),
   (12111, 1), (12313, 1), (13212, 1), (13414, 1), (14313, 1), (20222, 1), (21121, 1), (21323, 1),
   (22020, 1), (22222, 1), (22424, 1), (23121, 1), (23323, 1), (24222, 1), (30333, 1), (31232, 1),
   (31434, 1), (32131, 1), (32333, 1), (33030, 1), (33232, 1), (34131, 1), (40444, 1), (41343, 1),
   (42242, 1), (43141, 1), (44040, 1), (100110, 1), (101011, 1), (101211, 1), (102112, 1),
   (102312, 1), (103213, 1), (103413, 1), (104314, 1), (110001, 1), (110221, 1), (111100, 8),
   (111102, 11), (111120, 11), (111122, 7), (111322, 1), (112021, 1), (112201, 6), (112203, 5),
   (112221, 5), (112223, 5), (112423, 1), (113122, 1), (113302, 12), (113304, 7), (113322, 7),
   (113324, 11), (114223, 1), (114403, 2), (120112, 1), (120332, 1), (121011, 1), (121211, 4),
   (121213, 9), (121231, 9), (121233, 3), (121433, 1), (122110, 6), (122112, 5), (122130, 5),
   (122132, 5), (122312, 6), (122314, 5), (122332, 5), (122334, 5), (123031, 1), (123211, 10),
   (123213, 3), (123231, 3), (123233, 9), (123413, 2), (124132, 1), (124312, 2), (130223, 1),
   (130443, 1), (131122, 1), (131322, 8), (131324, 11), (131342, 11), (131344, 7), (132021, 1),
   (132221, 6), (132223, 5), (132241, 5), (132243, 5), (132423, 2), (133120, 12), (133122, 7),
   (133140, 7), (133142, 11), (133322, 2), (134041, 1), (134221, 2), (140334, 1), (141233, 1),
   (141433, 2), (142132, 1), (142332, 2), (143031, 1), (143231, 2), (144130, 2), (200220, 1),
   (201121, 1), (201321, 1), (202022, 1), (202222, 1), (202422, 1), (203123, 1), (203323, 1),
   (204224, 1), (210111, 1), (210331, 1), (211012, 1), (211210, 6), (211212, 5), (211230, 5),
   (211232, 5), (211432, 1), (212111, 4), (212113, 9), (212131, 9), (212133, 3), (212311, 10),
   (212313, 3), (212331, 3), (212333, 9), (213032, 1), (213212, 6), (213214, 5), (213232, 5),
   (213234, 5), (213412, 2), (214133, 1), (214313, 2), (220002, 1), (220222, 1), (220442, 1),
   (221101, 6), (221103, 5), (221121, 5), (221123, 5), (221321, 6), (221323, 5), (221341, 5),
   (221343, 5), (222022, 1), (222200, 3), (222202, 6), (222204, 3), (222220, 6), (222224, 5),
   (222240, 3), (222242, 5), (222244, 3), (222422, 2), (223121, 6), (223123, 5), (223141, 5),
   (223143, 5), (223301, 5), (223303, 6), (223321, 6), (223323, 6), (224042, 1), (224222, 2),
   (224402, 1), (230113, 1), (230333, 1), (231012, 1), (231212, 6), (231214, 5), (231232, 5),
   (231234, 5), (231432, 2), (232111, 10), (232113, 3), (232131, 3), (232133, 9), (232311, 3),
   (232313, 10), (232331, 10), (232333, 4), (233032, 1), (233210, 5), (233212, 6), (233230, 6),
   (233232, 6), (233412, 1), (234131, 2), (234311, 1), (240224, 1), (241123, 1), (241323, 2),
   (242022, 1), (242222, 2), (242422, 1), (243121, 2), (243321, 1), (244220, 1), (300330, 1),
   (301231, 1), (301431, 1), (302132, 1), (302332, 1), (303033, 1), (303233, 1), (304134, 1),
   (310221, 1), (310441, 1), (311122, 1), (311320, 12), (311322, 7), (311340, 7), (311342, 11),
   (312023, 1), (312221, 6), (312223, 5), (312241, 5), (312243, 5), (312421, 2), (313122, 8),
   (313124, 11), (313142, 11), (313144, 7), (313322, 2), (314043, 1), (314223, 2), (320112, 1),
   (320332, 1), (321013, 1), (321211, 10), (321213, 3), (321231, 3), (321233, 9), (321431, 2),
   (322112, 6), (322114, 5), (322132, 5), (322134, 5), (322310, 5), (322312, 6), (322330, 6),
   (322332, 6), (323033, 1), (323211, 3), (323213, 10), (323231, 10), (323233, 4), (323411, 1),
   (324132, 2), (324312, 1), (330003, 1), (330223, 1), (331102, 12), (331104, 7), (331122, 7),
   (331124, 11), (331322, 2), (332023, 1), (332201, 5), (332203, 6), (332221, 6), (332223, 6),
   (332421, 1), (333122, 2), (333300, 8), (333302, 11), (333320, 11), (333322, 7), (334221, 1),
   (334401, 2), (340114, 1), (341013, 1), (341213, 2), (342112, 2), (342312, 1), (343211, 1),
   (343411, 2), (344310, 2), (400440, 1), (401341, 1), (402242, 1), (403143, 1), (404044, 1),
   (410331, 1), (411232, 1), (411430, 2), (412133, 1), (412331, 2), (413034, 1), (413232, 2),
   (414133, 2), (420222, 1), (421123, 1), (421321, 2), (422024, 1), (422222, 2), (422420, 1),
   (423123, 2), (423321, 1), (424222, 1), (430113, 1), (431014, 1), (431212, 2), (432113, 2),
   (432311, 1), (433212, 1), (433410, 2), (434311, 2), (440004, 1), (441103, 2), (442202, 1),
   (443301, 2), (444400, 1)]

/-- The position of the F-symbol `F^{stu}_v(x, y)` in the table `fTab`. -/
def idx (s t u v x y : ℕ) : ℕ :=
  ((((s * 5 + t) * 5 + u) * 5 + v) * 5 + x) * 5 + y

/-- The position in the table `fTab` of the F-symbol whose labels are the decimal digits of
`n`. -/
def decIdx (n : ℕ) : ℕ :=
  idx (n / 100000) (n / 10000 % 10) (n / 1000 % 10) (n / 100 % 10) (n / 10 % 10) (n % 10)

/-- The table of the codes of all F-symbols, packed into one natural number with four binary
digits for each entry. -/
def fTab : ℕ :=
  fEntries.foldl (fun acc e => acc + e.2 <<< (4 * decIdx e.1)) 0

/-- The code of the F-symbol `F^{stu}_v(x, y)`; it is `0` when the F-symbol vanishes. -/
def fCode (s t u v x y : ℕ) : ℕ :=
  (fTab >>> (4 * idx s t u v x y)) &&& 15

/-- Multiplication by six times the value with the code `c`. -/
def mulCode (c : ℕ) (x : ZSqrt23) : ZSqrt23 :=
  match c with
  | 1 => ⟨6 * x.a, 6 * x.b, 6 * x.c, 6 * x.d⟩
  | 2 => ⟨-6 * x.a, -6 * x.b, -6 * x.c, -6 * x.d⟩
  | 3 => ⟨3 * x.a, 3 * x.b, 3 * x.c, 3 * x.d⟩
  | 4 => ⟨-3 * x.a, -3 * x.b, -3 * x.c, -3 * x.d⟩
  | 5 => ⟨6 * x.b, 3 * x.a, 6 * x.d, 3 * x.c⟩
  | 6 => ⟨-6 * x.b, -3 * x.a, -6 * x.d, -3 * x.c⟩
  | 7 => ⟨6 * x.c, 6 * x.d, 2 * x.a, 2 * x.b⟩
  | 8 => ⟨-6 * x.c, -6 * x.d, -2 * x.a, -2 * x.b⟩
  | 9 => ⟨9 * x.c, 9 * x.d, 3 * x.a, 3 * x.b⟩
  | 10 => ⟨-9 * x.c, -9 * x.d, -3 * x.a, -3 * x.b⟩
  | 11 => ⟨12 * x.d, 6 * x.c, 4 * x.b, 2 * x.a⟩
  | 12 => ⟨-12 * x.d, -6 * x.c, -4 * x.b, -2 * x.a⟩
  | _ => ⟨0, 0, 0, 0⟩

/-- Six times the value with the code `c`. -/
def codeVal (c : ℕ) : ZSqrt23 :=
  mulCode c ⟨1, 0, 0, 0⟩

theorem mulCode_eq (c : ℕ) (x : ZSqrt23) : mulCode c x = mul (codeVal c) x := by
  unfold codeVal mulCode
  split <;> ext <;> simp [mul] <;> ring

theorem ev_mulCode (c : ℕ) (x : ZSqrt23) : (mulCode c x).ev = (codeVal c).ev * x.ev := by
  rw [mulCode_eq, ev_mul]

theorem codeVal_zero : codeVal 0 = ⟨0, 0, 0, 0⟩ :=
  rfl

theorem ev_codeVal_one : (codeVal 1).ev = 6 := by
  simp [codeVal, mulCode, ev]

/-- Six times the F-symbol `F^{stu}_v(x, y)`, as an element of `ℤ[√2, √3]`. -/
def fInt (s t u v x y : ℕ) : ZSqrt23 :=
  codeVal (fCode s t u v x y)

/-- The F-symbols of `SU(2)₄` as real numbers. -/
noncomputable def fReal (s t u v x y : Fin 5) : ℝ :=
  (fInt s t u v x y).ev / 6

/-- The F-symbols of `SU(2)₄`. -/
noncomputable def fSymbol (s t u v x y : Fin 5) : ℂ :=
  Complex.ofRealHom (fReal s t u v x y)

/-- The inverse F-symbols of `SU(2)₄`: the blocks of F-symbols are orthogonal matrices, so the
inverse blocks are their transposes. -/
noncomputable def fSymbolInv (s t u v y x : Fin 5) : ℂ :=
  fSymbol s t u v x y

/-! ### Evaluation of the Boolean tests -/

/-- The conjunction of a Boolean function over the five labels. -/
def all5 (p : ℕ → Bool) : Bool :=
  p 0 && (p 1 && (p 2 && (p 3 && p 4)))

theorem all5_spec {p : ℕ → Bool} (h : all5 p = true) (i : Fin 5) : p i = true := by
  simp only [all5, Bool.and_eq_true] at h
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  fin_cases i
  exacts [h0, h1, h2, h3, h4]

/-- The sum of a function over the five labels. -/
def sum5 (f : ℕ → ZSqrt23) : ZSqrt23 :=
  add (add (add (add (f 0) (f 1)) (f 2)) (f 3)) (f 4)

theorem ev_sum5 (f : ℕ → ZSqrt23) : (sum5 f).ev = ∑ r : Fin 5, (f r).ev := by
  simp only [sum5, ev_add, Fin.sum_univ_five]
  rfl

/-- The test that the F-symbols vanish outside the admissible labels. -/
def suppCheck : Bool :=
  all5 fun s => all5 fun t => all5 fun u => all5 fun v => all5 fun x => all5 fun y =>
    cond (decide (fCode s t u v x y = 0)) true
      (fusB s t x && (fusB x u v && (fusB t u y && fusB s y v)))

set_option maxHeartbeats 0 in
theorem suppCheck_eq : suppCheck = true := by
  decide +kernel

/-- The test of the pentagon equation on admissible labels, cleared of denominators. -/
def pentCheck : Bool :=
  all5 fun s => all5 fun t => all5 fun x => cond (fusB s t x) (
  all5 fun u => all5 fun y => cond (fusB x u y) (
  all5 fun w => all5 fun v => cond (fusB y w v) (
  all5 fun q => cond (fusB u w q) (
  all5 fun p => cond (fusB t q p && fusB s p v) (
    beq (mulCode (fCode x u w v y q) (mulCode (fCode s t q v x p) ⟨6, 0, 0, 0⟩))
      (sum5 fun r => mulCode (fCode s t u y x r) (mulCode (fCode s r w v y p)
        (mulCode (fCode t u w p r q) ⟨1, 0, 0, 0⟩)))) true) true) true) true) true

set_option maxHeartbeats 0 in
theorem pentCheck_eq : pentCheck = true := by
  decide +kernel

/-- The test that the rows of every block of F-symbols are orthonormal. -/
def rowCheck : Bool :=
  all5 fun s => all5 fun t => all5 fun x => cond (fusB s t x) (
  all5 fun u => all5 fun v => cond (fusB x u v) (
  all5 fun x' => cond (fusB s t x' && fusB x' u v) (
    beq (sum5 fun y => mulCode (fCode s t u v x y) (mulCode (fCode s t u v x' y) ⟨1, 0, 0, 0⟩))
      (cond (decide (x = x')) ⟨36, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩)) true) true) true

set_option maxHeartbeats 0 in
theorem rowCheck_eq : rowCheck = true := by
  decide +kernel

/-- The test that the columns of every block of F-symbols are orthonormal. -/
def colCheck : Bool :=
  all5 fun t => all5 fun u => all5 fun y => cond (fusB t u y) (
  all5 fun s => all5 fun v => cond (fusB s y v) (
  all5 fun y' => cond (fusB t u y' && fusB s y' v) (
    beq (sum5 fun x => mulCode (fCode s t u v x y) (mulCode (fCode s t u v x y') ⟨1, 0, 0, 0⟩))
      (cond (decide (y = y')) ⟨36, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩)) true) true) true

set_option maxHeartbeats 0 in
theorem colCheck_eq : colCheck = true := by
  decide +kernel

/-- The test of the triangle normalisation. -/
def normCheck : Bool :=
  all5 fun s => all5 fun t => all5 fun v =>
    cond (fusB s t v) (decide (fCode s 0 t v s t = 1)) true

theorem normCheck_eq : normCheck = true := by
  decide +kernel

/-! ### The F-symbols as real and complex numbers -/

theorem fReal_eq (s t u v x y : Fin 5) :
    fReal s t u v x y = (codeVal (fCode s t u v x y)).ev / 6 :=
  rfl

/-- The real F-symbols of `SU(2)₄` vanish outside the admissible labels. -/
theorem supported_real : Supported fusion fReal := by
  intro s t u v x y hne
  have h := all5_spec (all5_spec (all5_spec (all5_spec (all5_spec
    (all5_spec suppCheck_eq s) t) u) v) x) y
  by_cases hc : fCode s t u v x y = 0
  · exact absurd (by simp [fReal_eq, hc, codeVal_zero, ev]) hne
  · simp only [hc, decide_false, cond_false, Bool.and_eq_true] at h
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-- The real F-symbols of `SU(2)₄` satisfy the pentagon equation. -/
theorem pentagon_real : Pentagon fReal := by
  refine Pentagon.of_admissible supported_real fun s t u w v x y q p h1 h2 h3 h4 h5 h6 => ?_
  have h := all5_spec (all5_spec (all5_spec pentCheck_eq s) t) x
  simp only [show fusB s t x = true from h1, cond_true] at h
  have h := all5_spec (all5_spec h u) y
  simp only [show fusB x u y = true from h2, cond_true] at h
  have h := all5_spec (all5_spec h w) v
  simp only [show fusB y w v = true from h3, cond_true] at h
  have h := all5_spec h q
  simp only [show fusB u w q = true from h4, cond_true] at h
  have h := all5_spec h p
  simp only [show fusB t q p = true from h5, show fusB s p v = true from h6, Bool.and_self,
    cond_true] at h
  have h := congrArg ZSqrt23.ev (eq_of_beq h)
  simp only [ev_mulCode, ev_sum5, ev_natCast, Int.cast_ofNat, Int.cast_one, mul_one] at h
  have e : ∀ a b : ℝ, a / 6 * (b / 6) = a * (b * 6) / 216 := fun a b => by ring
  simp only [fReal_eq]
  rw [e, h, Finset.sum_div]
  exact Finset.sum_congr rfl fun r _ => by ring

/-- The blocks of real F-symbols of `SU(2)₄` are orthogonal matrices. -/
theorem isInverse_real : IsInverse fusion fReal fun s t u v y x => fReal s t u v x y := by
  refine IsInverse.of_orthonormal supported_real (fun s t u v x x' h1 h2 h3 h4 => ?_)
    fun s t u v y y' h1 h2 h3 h4 => ?_
  · have h := all5_spec (all5_spec (all5_spec rowCheck_eq s) t) x
    simp only [show fusB s t x = true from h1, cond_true] at h
    have h := all5_spec (all5_spec h u) v
    simp only [show fusB x u v = true from h2, cond_true] at h
    have h := all5_spec h x'
    simp only [show fusB s t x' = true from h3, show fusB x' u v = true from h4, Bool.and_self,
      cond_true] at h
    have h := congrArg ZSqrt23.ev (eq_of_beq h)
    simp only [ev_mulCode, ev_sum5, ev_natCast, Int.cast_one, mul_one] at h
    have e : ∀ a b : ℝ, a / 6 * (b / 6) = a * b / 36 := fun a b => by ring
    simp only [fReal_eq, e]
    rw [← Finset.sum_div, h]
    by_cases hxx : x = x'
    · simp [hxx, ev]
    · have hne : ¬((x : ℕ) = x') := fun h => hxx (Fin.ext h)
      simp [hxx, hne, ev]
  · have h := all5_spec (all5_spec (all5_spec colCheck_eq t) u) y
    simp only [show fusB t u y = true from h1, cond_true] at h
    have h := all5_spec (all5_spec h s) v
    simp only [show fusB s y v = true from h2, cond_true] at h
    have h := all5_spec h y'
    simp only [show fusB t u y' = true from h3, show fusB s y' v = true from h4, Bool.and_self,
      cond_true] at h
    have h := congrArg ZSqrt23.ev (eq_of_beq h)
    simp only [ev_mulCode, ev_sum5, ev_natCast, Int.cast_one, mul_one] at h
    have e : ∀ a b : ℝ, a / 6 * (b / 6) = a * b / 36 := fun a b => by ring
    simp only [fReal_eq, e]
    rw [← Finset.sum_div, h]
    by_cases hyy : y = y'
    · simp [hyy, ev]
    · have hne : ¬((y : ℕ) = y') := fun h => hyy (Fin.ext h)
      simp [hyy, hne, ev]

/-- The real F-symbols of `SU(2)₄` are normalised at the label `0`. -/
theorem normalized_real : Normalized fusion 0 fReal := by
  intro s t v hN
  have h := all5_spec (all5_spec (all5_spec normCheck_eq s) t) v
  simp only [show fusB s t v = true from hN, cond_true, decide_eq_true_eq] at h
  rw [fReal_eq, Fin.val_zero, h, ev_codeVal_one]
  norm_num

/-- The F-symbols of `SU(2)₄` vanish outside the admissible labels. -/
theorem supported : Supported fusion fSymbol :=
  supported_real.map Complex.ofRealHom

/-- The F-symbols of `SU(2)₄` satisfy the pentagon equation. -/
theorem pentagon : Pentagon fSymbol :=
  pentagon_real.map Complex.ofRealHom

/-- The transposed blocks of F-symbols of `SU(2)₄` are their blockwise inverses. -/
theorem isInverse : IsInverse fusion fSymbol fSymbolInv :=
  isInverse_real.map Complex.ofRealHom

/-- The F-symbols of `SU(2)₄` are normalised at the label `0`. -/
theorem normalized : Normalized fusion 0 fSymbol :=
  normalized_real.map Complex.ofRealHom

/-- The F-symbols of `SU(2)₄` are real. -/
theorem conj_fSymbol (s t u v x y : Fin 5) :
    starRingEnd ℂ (fSymbol s t u v x y) = fSymbol s t u v x y :=
  Complex.conj_ofReal _

theorem fCode_self : ∀ s : Fin 5, 1 ≤ fCode s s s s 0 0 ∧ fCode s s s s 0 0 ≤ 12 := by
  decide +kernel

theorem ev_codeVal_ne_zero {c : ℕ} (h1 : 1 ≤ c) (h2 : c ≤ 12) : (codeVal c).ev ≠ 0 := by
  interval_cases c <;> simp [codeVal, mulCode, ev]

/-- The F-symbols `F^{sss}_s(0, 0)` of `SU(2)₄` do not vanish. -/
theorem fSymbol_self_ne_zero (s : Fin 5) : fSymbol s s s s 0 0 ≠ 0 := by
  have h := fCode_self s
  simp only [fSymbol, Complex.ofRealHom_eq_coe, ne_eq, Complex.ofReal_eq_zero, fReal_eq,
    Fin.val_zero]
  exact div_ne_zero (ev_codeVal_ne_zero h.1 h.2) (by norm_num)

/-! ### The R-symbols -/

/-- The numbers `4 cos (k π / 12)` for `k = 0, …, 23`, as elements of `ℤ[√2, √3]`. -/
def cosTab : List ZSqrt23 :=
  [⟨4, 0, 0, 0⟩, ⟨0, 1, 0, 1⟩, ⟨0, 0, 2, 0⟩, ⟨0, 2, 0, 0⟩, ⟨2, 0, 0, 0⟩, ⟨0, -1, 0, 1⟩,
   ⟨0, 0, 0, 0⟩, ⟨0, 1, 0, -1⟩, ⟨-2, 0, 0, 0⟩, ⟨0, -2, 0, 0⟩, ⟨0, 0, -2, 0⟩, ⟨0, -1, 0, -1⟩,
   ⟨-4, 0, 0, 0⟩, ⟨0, -1, 0, -1⟩, ⟨0, 0, -2, 0⟩, ⟨0, -2, 0, 0⟩, ⟨-2, 0, 0, 0⟩, ⟨0, 1, 0, -1⟩,
   ⟨0, 0, 0, 0⟩, ⟨0, -1, 0, 1⟩, ⟨2, 0, 0, 0⟩, ⟨0, 2, 0, 0⟩, ⟨0, 0, 2, 0⟩, ⟨0, 1, 0, 1⟩]

/-- The element `4 cos (k π / 12)` of `ℤ[√2, √3]`. -/
def cosInt (k : ℕ) : ZSqrt23 :=
  cosTab.getD (k % 24) ⟨0, 0, 0, 0⟩

/-- The element `4 sin (k π / 12)` of `ℤ[√2, √3]`. -/
def sinInt (k : ℕ) : ZSqrt23 :=
  cosInt (k + 18)

/-- The 24th root of unity `e^{k π i / 12}`. -/
noncomputable def rootOfUnity (k : ℕ) : ℂ :=
  ⟨(cosInt k).ev / 4, (sinInt k).ev / 4⟩

/-- The test of the addition formulas for the table of cosines. -/
def rootCheck : Bool :=
  (List.range 24).all fun j => (List.range 24).all fun k =>
    beq (mul (cosInt j) (cosInt k))
      (add (mul (sinInt j) (sinInt k)) (mul ⟨4, 0, 0, 0⟩ (cosInt (j + k)))) &&
    beq (add (mul (cosInt j) (sinInt k)) (mul (sinInt j) (cosInt k)))
      (mul ⟨4, 0, 0, 0⟩ (sinInt (j + k)))

theorem rootCheck_eq : rootCheck = true := by
  decide +kernel

theorem rootOfUnity_mul {j k : ℕ} (hj : j < 24) (hk : k < 24) :
    rootOfUnity j * rootOfUnity k = rootOfUnity (j + k) := by
  have h := List.all_eq_true.1 (List.all_eq_true.1 rootCheck_eq j (List.mem_range.2 hj)) k
    (List.mem_range.2 hk)
  rw [Bool.and_eq_true] at h
  have h1 := congrArg ZSqrt23.ev (eq_of_beq h.1)
  have h2 := congrArg ZSqrt23.ev (eq_of_beq h.2)
  simp only [ev_mul, ev_add, ev_natCast, Int.cast_ofNat] at h1 h2
  apply Complex.ext
  · simp only [rootOfUnity, Complex.mul_re]
    linear_combination h1 / 16
  · simp only [rootOfUnity, Complex.mul_im]
    linear_combination h2 / 16

/-- The test that the table of cosines describes points of the unit circle. -/
def unitCheck : Bool :=
  (List.range 24).all fun k =>
    beq (add (mul (cosInt k) (cosInt k)) (mul (sinInt k) (sinInt k))) ⟨16, 0, 0, 0⟩

theorem unitCheck_eq : unitCheck = true := by
  decide +kernel

theorem rootOfUnity_mul_conj {k : ℕ} (hk : k < 24) :
    rootOfUnity k * starRingEnd ℂ (rootOfUnity k) = 1 := by
  have h := congrArg ZSqrt23.ev (eq_of_beq (List.all_eq_true.1 unitCheck_eq k
    (List.mem_range.2 hk)))
  simp only [ev_mul, ev_add, ev_natCast, Int.cast_ofNat] at h
  have e : (cosInt k).ev / 4 * ((cosInt k).ev / 4) +
      (sinInt k).ev / 4 * ((sinInt k).ev / 4) = 1 := by
    linear_combination h / 16
  rw [Complex.mul_conj, Complex.normSq_apply]
  simp only [rootOfUnity]
  exact_mod_cast e

/-- The exponent `k` of the R-symbol `R^{ab}_c = e^{k π i / 12}` of `SU(2)₄`. -/
def rExp (a b c : ℕ) : ℕ :=
  ((c * (c + 2) + 48 - a * (a + 2) - b * (b + 2)) / 2 + 6 * (a + b - c)) % 24

theorem rExp_lt (a b c : ℕ) : rExp a b c < 24 :=
  Nat.mod_lt _ (by norm_num)

theorem rExp_symm (a b c : ℕ) : rExp a b c = rExp b a c := by
  unfold rExp
  rw [Nat.sub_right_comm, Nat.add_comm a b]

/-- The R-symbols of `SU(2)₄`: `R^{ab}_c = (-1)^{(a+b-c)/2} e^{πi(h_c - h_a - h_b)}` with
`h_a = a (a + 2) / 24` on the admissible labels, and zero elsewhere. -/
noncomputable def rSymbol (s t u : Fin 5) : ℂ :=
  if fusion s t u then rootOfUnity (rExp s t u) else 0

/-- The R-symbols of the inverse braiding of `SU(2)₄`: the complex conjugates. -/
noncomputable def rSymbolInv (s t u : Fin 5) : ℂ :=
  starRingEnd ℂ (rSymbol t s u)

/-- The R-symbols of `SU(2)₄` are symmetric in the two factors. -/
theorem rSymbol_symm (s t u : Fin 5) : rSymbol s t u = rSymbol t s u := by
  unfold rSymbol
  rw [rExp_symm]
  exact if_congr ⟨fusion_symm s t u, fusion_symm t s u⟩ rfl rfl

/-- The conjugate R-symbols of `SU(2)₄` are inverse to the R-symbols. -/
theorem isInverseBraiding : IsInverseBraiding fusion rSymbol rSymbolInv := by
  intro s t u
  unfold rSymbolInv rSymbol
  split_ifs with h
  · exact rootOfUnity_mul_conj (rExp_lt _ _ _)
  · simp

/-- The test of the hexagon equation on admissible labels, cleared of denominators: the real
parts and the imaginary parts of the two sides agree. -/
def hexCheck : Bool :=
  all5 fun s => all5 fun t => all5 fun x => cond (fusB s t x) (
  all5 fun u => all5 fun v => cond (fusB x u v) (
  all5 fun z => cond (fusB s u z && fusB t z v) (
    beq (sum5 fun y => mulCode (fCode s t u v x y) (mulCode (fCode t u s v y z)
        (cosInt (rExp s y v))))
      (mulCode (fCode t s u v x z) (mulCode 1 (cosInt (rExp s t x + rExp s u z)))) &&
    beq (sum5 fun y => mulCode (fCode s t u v x y) (mulCode (fCode t u s v y z)
        (sinInt (rExp s y v))))
      (mulCode (fCode t s u v x z) (mulCode 1 (sinInt (rExp s t x + rExp s u z))))) true) true)
    true

set_option maxHeartbeats 0 in
theorem hexCheck_eq : hexCheck = true := by
  decide +kernel

/-- The F-symbols and R-symbols of `SU(2)₄` satisfy the hexagon equation. -/
theorem hexagon : HexagonForward fSymbol rSymbol := by
  refine HexagonForward.of_admissible supported fusion_symm (fun s t u hne => ?_)
    fun s t u v x z h1 h2 h3 h4 => ?_
  · by_contra hN
    exact hne (if_neg hN)
  · have h := all5_spec (all5_spec (all5_spec hexCheck_eq s) t) x
    simp only [show fusB s t x = true from h1, cond_true] at h
    have h := all5_spec (all5_spec h u) v
    simp only [show fusB x u v = true from h2, cond_true] at h
    have h := all5_spec h z
    simp only [show fusB s u z = true from h3, show fusB t z v = true from h4, Bool.and_self,
      cond_true, Bool.and_eq_true] at h
    have hre := congrArg ZSqrt23.ev (eq_of_beq h.1)
    have him := congrArg ZSqrt23.ev (eq_of_beq h.2)
    simp only [ev_mulCode, ev_sum5, ev_codeVal_one] at hre him
    have hL : ∀ y : Fin 5, fSymbol s t u v x y * rSymbol s y v * fSymbol t u s v y z =
        fSymbol s t u v x y * rootOfUnity (rExp s y v) * fSymbol t u s v y z := by
      intro y
      by_cases hy : fusion s y v
      · rw [rSymbol, if_pos hy]
      · rw [supported.eq_zero (s := s) (y := y) fun hh => hy hh.2.2.2, zero_mul, zero_mul,
          zero_mul, zero_mul]
    rw [Finset.sum_congr rfl fun y _ => hL y, rSymbol, if_pos h1, rSymbol, if_pos h3,
      mul_right_comm, rootOfUnity_mul (rExp_lt _ _ _) (rExp_lt _ _ _)]
    have e : ∀ a b c : ℝ, a / 6 * (c / 4) * (b / 6) = a * (b * c) / 144 := fun a b c => by ring
    apply Complex.ext
    · rw [Complex.re_sum]
      simp only [fSymbol, Complex.ofRealHom_eq_coe, Complex.re_ofReal_mul, Complex.re_mul_ofReal,
        rootOfUnity, fReal_eq, e]
      rw [← Finset.sum_div, hre]
      ring
    · rw [Complex.im_sum]
      simp only [fSymbol, Complex.ofRealHom_eq_coe, Complex.im_ofReal_mul, Complex.im_mul_ofReal,
        rootOfUnity, fReal_eq, e]
      rw [← Finset.sum_div, him]
      ring

/-- The F-symbols and the conjugate R-symbols of `SU(2)₄` satisfy the hexagon equation. -/
theorem hexagon_inv : HexagonForward fSymbol rSymbolInv := by
  have h : rSymbolInv = fun s t u => starRingEnd ℂ (rSymbol s t u) := by
    funext s t u
    rw [rSymbolInv, rSymbol_symm]
  rw [h]
  exact hexagon.conj conj_fSymbol

theorem rootOfUnity_mul_self_ne_one {k : ℕ} (hk : k < 24) (c : ZSqrt23)
    (hc : cosInt (k + k) = c) (hne : c.ev ≠ 4) : rootOfUnity k * rootOfUnity k ≠ 1 := by
  rw [rootOfUnity_mul hk hk]
  intro h
  have h' := congrArg Complex.re h
  simp only [rootOfUnity, Complex.one_re, hc] at h'
  exact hne (by linarith)

/-- Every label of `SU(2)₄` other than `0` has an admissible channel on which the product of the
two R-symbols, the scalar of the double braiding, is not `1`. -/
theorem exists_rSymbol_mul_ne_one (s : Fin 5) (hs : s ≠ 0) :
    ∃ t u, fusion s t u ∧ rSymbol s t u * rSymbol t s u ≠ 1 := by
  have key : ∀ s t u : Fin 5, fusion s t u → ∀ c : ZSqrt23,
      cosInt (rExp s t u + rExp s t u) = c → c.ev ≠ 4 → rSymbol s t u * rSymbol t s u ≠ 1 := by
    intro s t u h c hc hne
    rw [← rSymbol_symm s t u, rSymbol, if_pos h]
    exact rootOfUnity_mul_self_ne_one (rExp_lt _ _ _) c hc hne
  fin_cases s
  · exact absurd rfl hs
  · exact ⟨1, 0, by decide, key 1 1 0 (by decide) ⟨0, 0, 0, 0⟩ (by decide +kernel)
      (by simp [ev])⟩
  · exact ⟨2, 0, by decide, key 2 2 0 (by decide) ⟨-2, 0, 0, 0⟩ (by decide +kernel)
      (by simp [ev]; norm_num)⟩
  · exact ⟨3, 0, by decide, key 3 3 0 (by decide) ⟨0, 0, 0, 0⟩ (by decide +kernel)
      (by simp [ev])⟩
  · exact ⟨1, 3, by decide, key 4 1 3 (by decide) ⟨-4, 0, 0, 0⟩ (by decide +kernel)
      (by simp [ev]; norm_num)⟩

end SU2Four

end FSymbol
