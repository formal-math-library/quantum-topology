import Canon.Graph.TuttePlane
import Canon.Lemmas.Complex.CubeRoot
import Mathlib.Tactic

namespace Graph

open Complex

/-! ### The eight points -/

theorem one_one_mem : ((1 : ℂ), (1 : ℂ)) ∈ tutteSpecialPoints := by
  simp [tutteSpecialPoints]

theorem neg_one_neg_one_mem : ((-1 : ℂ), (-1 : ℂ)) ∈ tutteSpecialPoints := by
  simp [tutteSpecialPoints]

theorem zero_neg_one_mem : ((0 : ℂ), (-1 : ℂ)) ∈ tutteSpecialPoints := by
  simp [tutteSpecialPoints]

theorem neg_one_zero_mem : ((-1 : ℂ), (0 : ℂ)) ∈ tutteSpecialPoints := by
  simp [tutteSpecialPoints]

theorem I_neg_I_mem : (Complex.I, -Complex.I) ∈ tutteSpecialPoints := by
  simp [tutteSpecialPoints]

theorem neg_I_I_mem : (-Complex.I, Complex.I) ∈ tutteSpecialPoints := by
  simp [tutteSpecialPoints]

/-- The point `(j, j²)` with `j = -1/2 + (√3/2) i`, so `j² = -1/2 - (√3/2) i`. -/
theorem j_j_sq_mem :
    ((⟨-1 / 2, Real.sqrt 3 / 2⟩ : ℂ), (⟨-1 / 2, -(Real.sqrt 3 / 2)⟩ : ℂ)) ∈ tutteSpecialPoints := by
  rw [← Complex.exp_two_pi_I_div_three_sq, ← Complex.exp_two_pi_I_div_three]
  simp [tutteSpecialPoints]

theorem j_sq_j_mem :
    ((⟨-1 / 2, -(Real.sqrt 3 / 2)⟩ : ℂ), (⟨-1 / 2, Real.sqrt 3 / 2⟩ : ℂ)) ∈ tutteSpecialPoints := by
  rw [← Complex.exp_two_pi_I_div_three_sq, ← Complex.exp_two_pi_I_div_three]
  simp [tutteSpecialPoints]

/-- The same two points written with exponentials: `j² = exp (4 π i / 3)`. -/
theorem exp_exp_mem :
    (Complex.exp (2 * Real.pi * Complex.I / 3), Complex.exp (4 * Real.pi * Complex.I / 3)) ∈
      tutteSpecialPoints := by
  have h : Complex.exp (4 * Real.pi * Complex.I / 3) =
      Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2 := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [h]
  simp [tutteSpecialPoints]

/-- The special points without reference to the exponential: besides the four rational points
they are the pairs `(a, -a)` with `a² = -1` and the pairs `(a, a²)` with `a² + a + 1 = 0`. -/
theorem mem_tutteSpecialPoints_iff (a b : ℂ) :
    (a, b) ∈ tutteSpecialPoints ↔
      (a = 1 ∧ b = 1) ∨ (a = -1 ∧ b = -1) ∨ (a = 0 ∧ b = -1) ∨ (a = -1 ∧ b = 0) ∨
        (a ^ 2 = -1 ∧ b = -a) ∨ (a ^ 2 + a + 1 = 0 ∧ b = a ^ 2) := by
  have h3 := Complex.exp_two_pi_I_div_three_pow_three
  have hq := Complex.exp_two_pi_I_div_three_sq_add
  simp only [tutteSpecialPoints, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  generalize Complex.exp (2 * Real.pi * Complex.I / 3) = w at h3 hq
  constructor
  · rintro (h | h | h | h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨ha, hb⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp, by simp⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hq, rfl⟩))))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))))
      · rw [ha]
        linear_combination w * h3 + hq
      · rw [ha, hb]
        linear_combination (-w) * h3
  · rintro (h | h | h | h | ⟨ha, rfl⟩ | ⟨ha, rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · have : (a - Complex.I) * (a + Complex.I) = 0 := by
        linear_combination ha - Complex.I_sq
      rcases mul_eq_zero.1 this with h | h
      · have ha' : a = Complex.I := by linear_combination h
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha', by rw [ha']⟩))))
      · have ha' : a = -Complex.I := by linear_combination h
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha', by rw [ha']; simp⟩)))))
    · have : (a - w) * (a - w ^ 2) = 0 := by
        linear_combination ha - a * hq + h3
      rcases mul_eq_zero.1 this with h | h
      · have ha' : a = w := by linear_combination h
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha', by rw [ha']⟩))))))
      · have ha' : a = w ^ 2 := by linear_combination h
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ha', ?_⟩))))))
        rw [ha']
        linear_combination w * h3

/-! ### Points that are not special -/

/-- `(2, 1)`, where the Tutte polynomial counts forests, is not special. -/
theorem two_one_not_mem : ((2 : ℂ), (1 : ℂ)) ∉ tutteSpecialPoints := by
  rw [mem_tutteSpecialPoints_iff]
  norm_num

/-- `(1, 2)`, where it counts connected spanning subgraphs, is not special. -/
theorem one_two_not_mem : ((1 : ℂ), (2 : ℂ)) ∉ tutteSpecialPoints := by
  rw [mem_tutteSpecialPoints_iff]
  norm_num

/-- `(2, 2)` and `(0, 0)` lie on the hyperbola `(x - 1) (y - 1) = 1` but are not among the
eight points. -/
theorem two_two_not_mem : ((2 : ℂ), (2 : ℂ)) ∉ tutteSpecialPoints := by
  rw [mem_tutteSpecialPoints_iff]
  norm_num

theorem zero_zero_not_mem : ((0 : ℂ), (0 : ℂ)) ∉ tutteSpecialPoints := by
  rw [mem_tutteSpecialPoints_iff]
  norm_num

/-- `(-2, 0)`, where it counts the proper colourings with three colours, is not special. -/
theorem neg_two_zero_not_mem : ((-2 : ℂ), (0 : ℂ)) ∉ tutteSpecialPoints := by
  rw [mem_tutteSpecialPoints_iff]
  norm_num

/-- The sign matters: `(i, i)` is not special. -/
theorem I_I_not_mem : (Complex.I, Complex.I) ∉ tutteSpecialPoints := by
  rw [mem_tutteSpecialPoints_iff]
  have h1 : Complex.I ≠ 1 := by
    intro h; have := congrArg Complex.im h; simp at this
  have h2 : Complex.I ≠ -1 := by
    intro h; have := congrArg Complex.im h; simp at this
  have h3 : Complex.I ≠ -Complex.I := by
    intro h; have := congrArg Complex.im h; norm_num at this
  simp [h1, h2, h3]

/-! ### Properties -/

/-- The set of special points is symmetric in the two coordinates, as planar duality
`T(G; x, y) = T(G*; y, x)` requires. -/
theorem swap_mem_tutteSpecialPoints {a b : ℂ} (h : (a, b) ∈ tutteSpecialPoints) :
    (b, a) ∈ tutteSpecialPoints := by
  rw [mem_tutteSpecialPoints_iff] at h ⊢
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨ha, rfl⟩ | ⟨ha, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linear_combination ha, by ring⟩))))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))))
    · linear_combination (a ^ 2 - a + 1) * ha
    · linear_combination (-(a * (a - 1))) * ha

/-- Each special point lies on one of the hyperbolas `(x - 1) (y - 1) = q` with
`q = 0, 2, 3, 4`. -/
theorem hyperbola_of_mem_tutteSpecialPoints {a b : ℂ} (h : (a, b) ∈ tutteSpecialPoints) :
    (a - 1) * (b - 1) = 0 ∨ (a - 1) * (b - 1) = 2 ∨ (a - 1) * (b - 1) = 3 ∨
      (a - 1) * (b - 1) = 4 := by
  rw [mem_tutteSpecialPoints_iff] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨ha, rfl⟩ | ⟨ha, rfl⟩
  · exact Or.inl (by ring)
  · exact Or.inr (Or.inr (Or.inr (by ring)))
  · exact Or.inr (Or.inl (by ring))
  · exact Or.inr (Or.inl (by ring))
  · exact Or.inr (Or.inl (by linear_combination (-1 : ℂ) * ha))
  · exact Or.inr (Or.inr (Or.inl (by linear_combination (a - 2) * ha)))

/-- No special point lies on the special hyperbola `(x - 1) (y - 1) = 1`. -/
theorem sub_one_mul_sub_one_ne_one {a b : ℂ} (h : (a, b) ∈ tutteSpecialPoints) :
    (a - 1) * (b - 1) ≠ 1 := by
  rcases hyperbola_of_mem_tutteSpecialPoints h with h | h | h | h <;> rw [h] <;> norm_num

/-- The four points `(0, -1)`, `(-1, 0)`, `(i, -i)`, `(-i, i)` lie on `(x - 1) (y - 1) = 2`
and the two points `(j, j²)`, `(j², j)` on `(x - 1) (y - 1) = 3`. -/
theorem I_neg_I_hyperbola : (Complex.I - 1) * (-Complex.I - 1) = 2 := by
  linear_combination (-1 : ℂ) * Complex.I_sq

theorem j_j_sq_hyperbola :
    (Complex.exp (2 * Real.pi * Complex.I / 3) - 1) *
      (Complex.exp (2 * Real.pi * Complex.I / 3) ^ 2 - 1) = 3 := by
  have h3 := Complex.exp_two_pi_I_div_three_pow_three
  have hq := Complex.exp_two_pi_I_div_three_sq_add
  generalize Complex.exp (2 * Real.pi * Complex.I / 3) = w at h3 hq
  linear_combination h3 - hq

/-- There are exactly eight special points. -/
theorem ncard_tutteSpecialPoints : tutteSpecialPoints.ncard = 8 := by
  classical
  have h3 := Complex.exp_two_pi_I_div_three_pow_three
  have hq := Complex.exp_two_pi_I_div_three_sq_add
  have hw := Complex.exp_two_pi_I_div_three
  unfold tutteSpecialPoints
  generalize Complex.exp (2 * Real.pi * Complex.I / 3) = w at h3 hq hw
  have hI1 : Complex.I ≠ 1 := by
    intro h; have := congrArg Complex.im h; simp at this
  have hI2 : Complex.I ≠ -1 := by
    intro h; have := congrArg Complex.im h; simp at this
  have hI3 : Complex.I ≠ 0 := Complex.I_ne_zero
  have hI4 : Complex.I ≠ -Complex.I := by
    intro h; have := congrArg Complex.im h; norm_num at this
  have h11 : (1 : ℂ) ≠ -1 := by norm_num
  have hw1 : w ≠ 1 := by
    rw [hw]; intro h; have := congrArg Complex.re h; norm_num at this
  have hw2 : w ≠ -1 := by
    rw [hw]; intro h; have := congrArg Complex.re h; norm_num at this
  have hw0 : w ≠ 0 := by
    rw [hw]; intro h; have := congrArg Complex.re h; norm_num at this
  have hwI : w ≠ Complex.I := by
    rw [hw]; intro h; have := congrArg Complex.re h; norm_num at this
  have hwI' : w ≠ -Complex.I := by
    rw [hw]; intro h; have := congrArg Complex.re h; norm_num at this
  have hww : w ≠ w ^ 2 := by
    intro h
    have : w * (w - 1) = 0 := by linear_combination -h
    rcases mul_eq_zero.1 this with h | h
    · exact hw0 h
    · exact hw1 (sub_eq_zero.1 h)
  have hsq1 : w ^ 2 ≠ 1 := by
    intro h; apply hw1; linear_combination h3 - w * h
  have hsq2 : w ^ 2 ≠ -1 := by
    intro h; apply hw0; linear_combination hq - h
  have hsq0 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw0
  have hsqI : w ^ 2 ≠ Complex.I := by
    intro h
    have h4 : w = Complex.I ^ 2 := by rw [← h]; linear_combination (-w) * h3
    rw [Complex.I_sq] at h4
    exact hw2 h4
  have hsqI' : w ^ 2 ≠ -Complex.I := by
    intro h
    have h4 : w = (-Complex.I) ^ 2 := by rw [← h]; linear_combination (-w) * h3
    rw [neg_sq, Complex.I_sq] at h4
    exact absurd h4 hw2
  have e : ({(1, 1), (-1, -1), (0, -1), (-1, 0), (Complex.I, -Complex.I), (-Complex.I, Complex.I),
      (w, w ^ 2), (w ^ 2, w)} : Set (ℂ × ℂ)) =
      (({(1, 1), (-1, -1), (0, -1), (-1, 0), (Complex.I, -Complex.I), (-Complex.I, Complex.I),
      (w, w ^ 2), (w ^ 2, w)} : Finset (ℂ × ℂ)) : Set (ℂ × ℂ)) := by
    push_cast; rfl
  rw [e, Set.ncard_coe_finset]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  all_goals
    simp [hww, hww.symm, hwI'.symm, hI4, hI4.symm, hsqI'.symm, Ne.symm hwI, Ne.symm hsqI,
      hI2.symm, hw2.symm, hsq2.symm, hw0.symm, hsq0.symm, hI3.symm, hI3, hI1.symm, hw1.symm,
      hsq1.symm, h11]

end Graph
