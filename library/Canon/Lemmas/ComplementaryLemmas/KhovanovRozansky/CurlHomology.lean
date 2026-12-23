import Canon.Lemmas.ComplementaryLemmas.KhovanovRozansky.KinkAlgebra
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The homology of a curl, in coordinates

The two resolutions of a crossing that is closed up to a curl are factorizations of zero of rank
two. We write their differentials and the map between them in coordinates and find the cycles, the
boundaries, and the relations of the one generator of the homology.
-/

open MvPolynomial

namespace ComplementaryLemmas.KhovanovRozansky

open _root_.KhovanovRozansky

section Coordinates

variable {R : Type*} [CommRing R]

/-- The names of the basis vectors of two factorizations of rank two: even and odd ones of the
first, even and odd ones of the second. -/
abbrev CurlIndex : Type := (Fin 2 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2)

/-- The differential of two factorizations of zero, the first given by the elements `a`, `b` and the
second by `a'`, `b'`. -/
def curlD (a b a' b' : R) (u : CurlIndex → R) : CurlIndex → R :=
  Sum.elim
    (Sum.elim ![0, b * u (.inl (.inr 0)) - a * u (.inl (.inr 1))]
      ![a * u (.inl (.inl 0)), b * u (.inl (.inl 0))])
    (Sum.elim ![0, b' * u (.inr (.inr 0)) - a' * u (.inr (.inr 1))]
      ![a' * u (.inr (.inl 0)), b' * u (.inr (.inl 0))])

/-- A map from the first factorization to the second, given by matrices of the even and of the odd
parts. -/
def curlMap (F G : Matrix (Fin 2) (Fin 2) R) (u : CurlIndex → R) : CurlIndex → R :=
  Sum.elim (0 : Fin 2 ⊕ Fin 2 → R) (Sum.elim
    ![F 0 0 * u (.inl (.inl 0)) + F 0 1 * u (.inl (.inl 1)),
      F 1 0 * u (.inl (.inl 0)) + F 1 1 * u (.inl (.inl 1))]
    ![G 0 0 * u (.inl (.inr 0)) + G 0 1 * u (.inl (.inr 1)),
      G 1 0 * u (.inl (.inr 0)) + G 1 1 * u (.inl (.inr 1))])

theorem toLin'_curlD (a b a' b' : R) (u : CurlIndex → R) :
    Matrix.toLin' (Matrix.fromBlocks (Matrix.fromBlocks 0 !![0, 0; b, -a] !![a, 0; b, 0] 0) 0 0
      (Matrix.fromBlocks 0 !![0, 0; b', -a'] !![a', 0; b', 0] 0)) u = curlD a b a' b' u := by
  funext i
  rcases i with (i | i) | (i | i) <;> fin_cases i <;>
    simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg,
      curlD]

theorem toLin'_curlMap (F G : Matrix (Fin 2) (Fin 2) R) (u : CurlIndex → R) :
    Matrix.toLin' (Matrix.fromBlocks 0 0 (Matrix.fromBlocks F 0 0 G) 0) u = curlMap F G u := by
  funext i
  rcases i with i | (i | i)
  · simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, curlMap]
  all_goals
    fin_cases i <;>
      simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, curlMap]

/-- The element with the even coordinates `s`, `t` in the first factorization. -/
def firstEven (s t : R) : CurlIndex → R := Sum.elim (Sum.elim ![s, t] 0) 0

/-- The element with the odd coordinates `s`, `t` in the first factorization. -/
def firstOdd (s t : R) : CurlIndex → R := Sum.elim (Sum.elim 0 ![s, t]) 0

/-- The element with the even coordinates `s`, `t` in the second factorization. -/
def secondEven (s t : R) : CurlIndex → R := Sum.elim 0 (Sum.elim ![s, t] 0)

/-- The element with the odd coordinates `s`, `t` in the second factorization. -/
def secondOdd (s t : R) : CurlIndex → R := Sum.elim 0 (Sum.elim 0 ![s, t])

variable (a b a' b' s t : R) (F G : Matrix (Fin 2) (Fin 2) R)

theorem firstOdd_zero : firstOdd (0 : R) 0 = 0 := by
  funext i
  rcases i with (i | i) | i
  · rfl
  · fin_cases i <;> rfl
  · rfl

theorem secondOdd_zero : secondOdd (0 : R) 0 = 0 := by
  funext i
  rcases i with i | (i | i)
  · rfl
  · rfl
  · fin_cases i <;> rfl

theorem curlD_add (u v : CurlIndex → R) :
    curlD a b a' b' (u + v) = curlD a b a' b' u + curlD a b a' b' v := by
  rw [← toLin'_curlD, ← toLin'_curlD, ← toLin'_curlD, map_add]

theorem curlD_zero : curlD a b a' b' 0 = 0 := by
  rw [← toLin'_curlD, map_zero]

theorem curlMap_zero : curlMap F G 0 = 0 := by
  rw [← toLin'_curlMap, map_zero]

theorem smul_firstEven (r : R) : r • firstEven 0 t = firstEven 0 (r * t) := by
  funext i
  rcases i with (i | i) | i
  · fin_cases i
    exacts [mul_zero r, rfl]
  · exact mul_zero r
  · exact mul_zero r

theorem smul_secondEven (r : R) : r • secondEven 0 t = secondEven 0 (r * t) := by
  funext i
  rcases i with i | i | i
  · exact mul_zero r
  · fin_cases i
    exacts [mul_zero r, rfl]
  · exact mul_zero r

theorem firstEven_add : firstEven 0 s + firstEven 0 t = firstEven 0 (s + t) := by
  funext i
  rcases i with (i | i) | i
  · fin_cases i
    exacts [add_zero 0, rfl]
  · exact add_zero 0
  · exact add_zero 0

theorem secondEven_add : secondEven 0 s + secondEven 0 t = secondEven 0 (s + t) := by
  funext i
  rcases i with i | i | i
  · exact add_zero 0
  · fin_cases i
    exacts [add_zero 0, rfl]
  · exact add_zero 0

theorem curlD_firstEven : curlD a b a' b' (firstEven s t) = firstOdd (a * s) (b * s) := by
  funext i
  rcases i with (i | i) | (i | i) <;> fin_cases i <;> simp [curlD, firstEven, firstOdd]

theorem curlD_firstOdd : curlD a b a' b' (firstOdd s t) = firstEven 0 (b * s - a * t) := by
  funext i
  rcases i with (i | i) | (i | i) <;> fin_cases i <;> simp [curlD, firstEven, firstOdd]

theorem curlD_secondEven : curlD a b a' b' (secondEven s t) = secondOdd (a' * s) (b' * s) := by
  funext i
  rcases i with (i | i) | (i | i) <;> fin_cases i <;> simp [curlD, secondEven, secondOdd]

theorem curlD_secondOdd : curlD a b a' b' (secondOdd s t) = secondEven 0 (b' * s - a' * t) := by
  funext i
  rcases i with (i | i) | (i | i) <;> fin_cases i <;> simp [curlD, secondEven, secondOdd]

theorem curlMap_firstEven : curlMap F G (firstEven s t) =
    secondEven (F 0 0 * s + F 0 1 * t) (F 1 0 * s + F 1 1 * t) := by
  funext i
  rcases i with (i | i) | (i | i) <;> fin_cases i <;> simp [curlMap, firstEven, secondEven]

theorem curlMap_secondEven : curlMap F G (secondEven s t) = 0 := by
  funext i
  rcases i with (i | i) | (i | i) <;> fin_cases i <;> simp [curlMap, secondEven]

variable {v : CurlIndex → R}

/-- An element whose only coordinate is the second even one of the first factorization. -/
theorem exists_eq_firstEven (h₀ : v (.inl (.inl 0)) = 0) (h₁ : ∀ i, v (.inl (.inr i)) = 0)
    (h₂ : ∀ i, v (.inr i) = 0) : ∃ t, v = firstEven 0 t := by
  refine ⟨v (.inl (.inl 1)), ?_⟩
  funext i
  rcases i with (i | i) | i
  · fin_cases i
    exacts [h₀, rfl]
  · exact h₁ i
  · exact h₂ i

/-- An element whose only coordinate is the second even one of the second factorization. -/
theorem exists_eq_secondEven (h₀ : v (.inr (.inl 0)) = 0) (h₁ : ∀ i, v (.inl i) = 0)
    (h₂ : ∀ i, v (.inr (.inr i)) = 0) : ∃ t, v = secondEven 0 t := by
  refine ⟨v (.inr (.inl 1)), ?_⟩
  funext i
  rcases i with i | i | i
  · exact h₁ i
  · fin_cases i
    exacts [h₀, rfl]
  · exact h₂ i

/-- An element without even coordinates. -/
theorem eq_firstOdd_add_secondOdd (h₁ : ∀ i, v (.inl (.inl i)) = 0)
    (h₂ : ∀ i, v (.inr (.inl i)) = 0) :
    v = firstOdd (v (.inl (.inr 0))) (v (.inl (.inr 1))) +
      secondOdd (v (.inr (.inr 0))) (v (.inr (.inr 1))) := by
  funext i
  rcases i with (i | i) | (i | i)
  · exact (h₁ i).trans (add_zero _).symm
  · fin_cases i <;> exact (add_zero _).symm
  · exact (h₂ i).trans (zero_add _).symm
  · fin_cases i <;> exact (zero_add _).symm

/-- The matrices of the oriented resolution of a curl. -/
theorem resolutionZeroMatrices_curl (n : ℕ) (x y : R) :
    resolutionZeroMatrices n x y y x =
      (!![arcPoly n x x, 0; arcPoly n y y, 0], !![0, 0; arcPoly n y y, -arcPoly n x x]) := by
  simp [resolutionZeroMatrices]

/-- The matrices of the resolution of a curl with a wide edge. -/
theorem resolutionOneMatrices_curl (n : ℕ) (x y : R) :
    resolutionOneMatrices n x y y x =
      (!![wideEdgeU₁ n x y y x, 0; wideEdgeU₂ n x y y x, 0],
        !![0, 0; wideEdgeU₂ n x y y x, -wideEdgeU₁ n x y y x]) := by
  have h : x * y - y * x = 0 := by ring
  simp [resolutionOneMatrices, h]

end Coordinates

section Homology

variable {k : Type*} [Field k] [CharZero k] {σ : Type*} {x y : σ} {n : ℕ}
  {G : Matrix (Fin 2) (Fin 2) (MvPolynomial σ k)} {r : MvPolynomial σ k}

/-- The differentials of the resolutions of a curl, the oriented one first. -/
noncomputable def curlD₀ (k : Type*) [Field k] {σ : Type*} (x y : σ) (n : ℕ) :
    (CurlIndex → MvPolynomial σ k) → CurlIndex → MvPolynomial σ k :=
  curlD (arcPoly n (X x) (X x)) (arcPoly n (X y) (X y)) (wideEdgeU₁ n (X x) (X y) (X y) (X x))
    (wideEdgeU₂ n (X x) (X y) (X y) (X x))

/-- The differentials of the resolutions of a curl, the oriented one last. -/
noncomputable def curlD₁ (k : Type*) [Field k] {σ : Type*} (x y : σ) (n : ℕ) :
    (CurlIndex → MvPolynomial σ k) → CurlIndex → MvPolynomial σ k :=
  curlD (wideEdgeU₁ n (X x) (X y) (X y) (X x)) (wideEdgeU₂ n (X x) (X y) (X y) (X x))
    (arcPoly n (X x) (X x)) (arcPoly n (X y) (X y))

/-- Every odd cycle of a positive curl is a boundary. -/
theorem exists_eq_curlD₀_odd (hxy : x ≠ y) {F : Matrix (Fin 2) (Fin 2) (MvPolynomial σ k)}
    {v : CurlIndex → MvPolynomial σ k} (hv₁ : ∀ i, v (.inl (.inl i)) = 0)
    (hv₂ : ∀ i, v (.inr (.inl i)) = 0) (h : curlD₀ k x y n v = 0) :
    ∃ u v', curlD₀ k x y n v' = 0 ∧ v = curlD₀ k x y n u + curlMap F G v' := by
  obtain ⟨s, hs₁, hs₂⟩ := exists_eq_mul_arcPoly hxy (sub_eq_zero.1 (congrFun h (.inl (.inl 1))))
  obtain ⟨t, ht₁, ht₂⟩ := exists_eq_mul_wideEdge hxy (sub_eq_zero.1 (congrFun h (.inr (.inl 1))))
  refine ⟨firstEven s 0 + secondEven t 0, 0, curlD_zero _ _ _ _,
    (eq_firstOdd_add_secondOdd hv₁ hv₂).trans ?_⟩
  rw [curlMap_zero, add_zero, curlD₀, curlD_add, curlD_firstEven, curlD_secondEven, hs₁, hs₂, ht₁,
    ht₂, mul_comm s, mul_comm s, mul_comm t, mul_comm t]

/-- Every odd cycle of a negative curl is a boundary. -/
theorem exists_eq_curlD₁_odd (hxy : x ≠ y) {F : Matrix (Fin 2) (Fin 2) (MvPolynomial σ k)}
    {v : CurlIndex → MvPolynomial σ k} (hv₁ : ∀ i, v (.inl (.inl i)) = 0)
    (hv₂ : ∀ i, v (.inr (.inl i)) = 0) (h : curlD₁ k x y n v = 0) :
    ∃ u v', curlD₁ k x y n v' = 0 ∧ v = curlD₁ k x y n u + curlMap F G v' := by
  obtain ⟨s, hs₁, hs₂⟩ := exists_eq_mul_wideEdge hxy (sub_eq_zero.1 (congrFun h (.inl (.inl 1))))
  obtain ⟨t, ht₁, ht₂⟩ := exists_eq_mul_arcPoly hxy (sub_eq_zero.1 (congrFun h (.inr (.inl 1))))
  refine ⟨firstEven s 0 + secondEven t 0, 0, curlD_zero _ _ _ _,
    (eq_firstOdd_add_secondOdd hv₁ hv₂).trans ?_⟩
  rw [curlMap_zero, add_zero, curlD₁, curlD_add, curlD_firstEven, curlD_secondEven, hs₁, hs₂, ht₁,
    ht₂, mul_comm s, mul_comm s, mul_comm t, mul_comm t]

/-- The even cycles of the resolution with a wide edge of a positive curl are boundaries. -/
theorem exists_eq_curlMap_even {v : CurlIndex → MvPolynomial σ k} (hv₁ : ∀ i, v (.inl i) = 0)
    (hv₂ : ∀ i, v (.inr (.inr i)) = 0) (h : curlD₀ k x y n v = 0) :
    ∃ u v', curlD₀ k x y n v' = 0 ∧
      v = curlD₀ k x y n u + curlMap !![X x - X y, 0; r, 1] G v' := by
  obtain ⟨t, rfl⟩ := exists_eq_secondEven (eq_zero_of_wideEdge_mul n (congrFun h (.inr (.inr 0)))
    (congrFun h (.inr (.inr 1)))) hv₁ hv₂
  refine ⟨0, firstEven 0 t, ?_, ?_⟩
  · rw [curlD₀, curlD_firstEven, mul_zero, mul_zero, firstOdd_zero]
  · rw [curlD₀, curlD_zero, zero_add, curlMap_firstEven]
    exact congrArg₂ secondEven (by simp) (by simp)

/-- The even cycles of the resolution with a wide edge of a negative curl are boundaries if their
images are. -/
theorem exists_eq_curlD₁_even (hxy : x ≠ y) {v : CurlIndex → MvPolynomial σ k}
    (hv₁ : ∀ i, v (.inl (.inr i)) = 0) (hv₂ : ∀ i, v (.inr i) = 0) (h : curlD₁ k x y n v = 0)
    (h' : ∃ u, curlMap !![1, 0; r, X x - X y] G v = curlD₁ k x y n u) :
    ∃ u v', curlD₁ k x y n v' = 0 ∧
      v = curlD₁ k x y n u + curlMap !![1, 0; r, X x - X y] G v' := by
  obtain ⟨t, rfl⟩ := exists_eq_firstEven (eq_zero_of_wideEdge_mul n (congrFun h (.inl (.inr 0)))
    (congrFun h (.inl (.inr 1)))) hv₁ hv₂
  obtain ⟨u, hu⟩ := h'
  rw [curlMap_firstEven] at hu
  have e : r * 0 + (X x - X y) * t = _ := congrFun hu (.inr (.inl 1))
  rw [mul_zero, zero_add] at e
  obtain ⟨s', t', rfl⟩ := exists_eq_of_sub_mul_eq hxy e
  refine ⟨firstOdd s' t', 0, curlD_zero _ _ _ _, ?_⟩
  rw [curlMap_zero, add_zero, curlD₁, curlD_firstOdd]

omit [CharZero k] in
/-- The generator of the homology of a positive curl is a cycle. -/
theorem curlD₀_generator (s : MvPolynomial σ k) : curlD₀ k x y n (firstEven 0 s) = 0 := by
  rw [curlD₀, curlD_firstEven, mul_zero, mul_zero, firstOdd_zero]

omit [CharZero k] in
/-- The image of the generator of the homology of a positive curl is a boundary. -/
theorem exists_curlMap_generator :
    ∃ u, curlMap !![X x - X y, 0; r, 1] G
      (firstEven 0 (wideEdgeU₂ n (X x) (X y) (X y) (X x))) = curlD₀ k x y n u := by
  refine ⟨secondOdd 1 0, ?_⟩
  rw [curlMap_firstEven, curlD₀, curlD_secondOdd]
  exact congrArg₂ secondEven (by simp) (by simp)

/-- The relations of the generator of the homology of a positive curl. -/
theorem curlD₀_relations (hxy : x ≠ y) (s : MvPolynomial σ k) :
    (∃ u v, curlD₀ k x y n v = 0 ∧ s • firstEven 0 (wideEdgeU₂ n (X x) (X y) (X y) (X x)) =
      curlD₀ k x y n u + curlMap !![X x - X y, 0; r, 1] G v) ↔ s ∈ diagonalIdeal k x y n := by
  constructor
  · rintro ⟨u, v, -, h⟩
    exact mem_diagonalIdeal_of_mul_eq hxy ((congrFun h (.inl (.inl 1))).trans (add_zero _))
  · intro h
    obtain ⟨s', t', rfl⟩ := exists_eq_of_mem_diagonalIdeal h
    refine ⟨firstOdd s' (s' - wideEdgeU₂ n (X x) (X y) (X y) (X x) * t'), 0, curlD_zero _ _ _ _, ?_⟩
    rw [curlMap_zero, add_zero, smul_firstEven, curlD₀, curlD_firstOdd]
    refine congrArg (firstEven 0) ?_
    linear_combination s' * sub_mul_wideEdge n (X x : MvPolynomial σ k) (X y)

/-- The generator of the homology of a positive curl generates it. -/
theorem exists_eq_smul_generator {v : CurlIndex → MvPolynomial σ k}
    (hv₁ : ∀ i, v (.inl (.inr i)) = 0) (hv₂ : ∀ i, v (.inr i) = 0) (h : curlD₀ k x y n v = 0)
    (h' : ∃ u, curlMap !![X x - X y, 0; r, 1] G v = curlD₀ k x y n u) :
    ∃ (s : MvPolynomial σ k) (u v' : CurlIndex → MvPolynomial σ k), curlD₀ k x y n v' = 0 ∧
      v = s • firstEven 0 (wideEdgeU₂ n (X x) (X y) (X y) (X x)) +
        (curlD₀ k x y n u + curlMap !![X x - X y, 0; r, 1] G v') := by
  have h₀ : v (.inl (.inl 0)) = 0 := (mul_eq_zero.1 (congrFun h (.inl (.inr 0)))).resolve_left
    (arcPoly_self_ne_zero n x)
  obtain ⟨t, rfl⟩ := exists_eq_firstEven h₀ hv₁ hv₂
  obtain ⟨u, hu⟩ := h'
  rw [curlMap_firstEven] at hu
  have e : r * 0 + 1 * t = wideEdgeU₂ n (X x) (X y) (X y) (X x) * u (.inr (.inr 0)) -
    wideEdgeU₁ n (X x) (X y) (X y) (X x) * u (.inr (.inr 1)) := congrFun hu (.inr (.inl 1))
  refine ⟨u (.inr (.inr 0)) + X y * u (.inr (.inr 1)), firstOdd 0 (u (.inr (.inr 1))), 0,
    curlD_zero _ _ _ _, ?_⟩
  rw [curlMap_zero, add_zero, smul_firstEven, curlD₀, curlD_firstOdd, firstEven_add]
  refine congrArg (firstEven 0) ?_
  linear_combination e - u (.inr (.inr 1)) * wideEdge_add_mul n (X x : MvPolynomial σ k) (X y)

/-- The relations of the generator of the homology of a negative curl. -/
theorem curlD₁_relations (s : MvPolynomial σ k) :
    (∃ u v, curlD₁ k x y n v = 0 ∧ s • secondEven 0 1 =
      curlD₁ k x y n u + curlMap !![1, 0; r, X x - X y] G v) ↔ s ∈ diagonalIdeal k x y n := by
  constructor
  · rintro ⟨u, v, hv, h⟩
    have hv₀ : v (.inl (.inl 0)) = 0 := eq_zero_of_wideEdge_mul n (congrFun hv (.inl (.inr 0)))
      (congrFun hv (.inl (.inr 1)))
    have e : s * 1 = arcPoly n (X y) (X y) * u (.inr (.inr 0)) -
      arcPoly n (X x) (X x) * u (.inr (.inr 1)) + (r * v (.inl (.inl 0)) +
        (X x - X y) * v (.inl (.inl 1))) := congrFun h (.inr (.inl 1))
    have e' : s = arcPoly n (X x) (X x) * (u (.inr (.inr 0)) - u (.inr (.inr 1))) +
        (X x - X y) * (wideEdgeU₂ n (X x) (X y) (X y) (X x) * u (.inr (.inr 0)) +
          v (.inl (.inl 1))) := by
      rw [hv₀] at e
      linear_combination e - u (.inr (.inr 0)) * sub_mul_wideEdge n (X x : MvPolynomial σ k) (X y)
    rw [e']
    exact add_mem (Ideal.mul_mem_right _ _ arcPoly_mem_diagonalIdeal)
      (Ideal.mul_mem_right _ _ sub_mem_diagonalIdeal')
  · intro h
    obtain ⟨s', t', rfl⟩ := exists_eq_of_mem_diagonalIdeal h
    refine ⟨secondOdd 0 (-t'), firstEven 0 s', ?_, ?_⟩
    · rw [curlD₁, curlD_firstEven, mul_zero, mul_zero, firstOdd_zero]
    · have e : curlMap !![1, 0; r, X x - X y] G (firstEven 0 s') =
          secondEven 0 ((X x - X y) * s') := by
        rw [curlMap_firstEven]
        exact congrArg₂ secondEven (by simp) (by simp)
      rw [smul_secondEven, curlD₁, curlD_secondOdd, e, secondEven_add]
      exact congrArg (secondEven 0) (by ring)

/-- The generator of the homology of a negative curl generates it. -/
theorem exists_eq_smul_secondEven {F : Matrix (Fin 2) (Fin 2) (MvPolynomial σ k)}
    {v : CurlIndex → MvPolynomial σ k} (hv₁ : ∀ i, v (.inl i) = 0)
    (hv₂ : ∀ i, v (.inr (.inr i)) = 0) (h : curlD₁ k x y n v = 0) :
    ∃ (s : MvPolynomial σ k) (u v' : CurlIndex → MvPolynomial σ k), curlD₁ k x y n v' = 0 ∧
      v = s • secondEven 0 1 + (curlD₁ k x y n u + curlMap F G v') := by
  have h₀ : v (.inr (.inl 0)) = 0 := (mul_eq_zero.1 (congrFun h (.inr (.inr 0)))).resolve_left
    (arcPoly_self_ne_zero n x)
  obtain ⟨t, rfl⟩ := exists_eq_secondEven h₀ hv₁ hv₂
  refine ⟨t, 0, 0, curlD_zero _ _ _ _, ?_⟩
  rw [smul_secondEven, mul_one, curlD₁, curlD_zero, curlMap_zero, add_zero, add_zero]

omit [CharZero k] in
/-- The generator of the homology of a negative curl is a cycle. -/
theorem curlD₁_generator : curlD₁ k x y n (secondEven 0 1) = 0 := by
  rw [curlD₁, curlD_secondEven, mul_zero, mul_zero, secondOdd_zero]

omit [CharZero k] in
/-- The image of the generator of the homology of a negative curl is a boundary. -/
theorem exists_curlMap_secondEven {F : Matrix (Fin 2) (Fin 2) (MvPolynomial σ k)} :
    ∃ u, curlMap F G (secondEven 0 1) = curlD₁ k x y n u := by
  refine ⟨0, ?_⟩
  rw [curlMap_secondEven, curlD₁, curlD_zero]

end Homology

end ComplementaryLemmas.KhovanovRozansky
