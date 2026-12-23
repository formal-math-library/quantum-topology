/-
The total complex of a double complex with exact rows.
-/
import Mathlib.Tactic.Abel

/-!
# Double complexes with exact rows

A double complex has groups `K i j` and two differentials `h` and `v` that raise `i` and `j` and
anticommute.  If `h` is exact for `i ≥ 1`, then the cohomology of the total complex is that of the
kernels of `h` in the groups `K 0 j`, with the differential `v`.

## Main definitions

* `ComparisonTheorems.DeligneWeight.totalD h v`: the differential of the total complex.

## Main results

* `ComparisonTheorems.DeligneWeight.exists_eq_single_add_totalD`: each cocycle is cohomologous to one in
  `K 0 n`.
* `ComparisonTheorems.DeligneWeight.exists_eq_of_single_eq_totalD`: a cocycle in `K 0 n` that is a
  coboundary of the total complex is one of the complex of the kernels.
-/

namespace ComparisonTheorems.DeligneWeight

universe u

variable {K : ℕ → ℕ → Type u} [∀ i j, AddCommGroup (K i j)] (h : ∀ i j, K i j →+ K (i + 1) j)
  (v : ∀ i j, K i j →+ K i (j + 1))

/-- The differential `h + v` of the total complex. -/
def totalD : (∀ i j, K i j) →+ ∀ i j, K i j where
  toFun x i j := (match i with | 0 => 0 | i + 1 => h i j (x i j)) +
    (match j with | 0 => 0 | j + 1 => v i j (x i j))
  map_zero' := by
    funext i j
    cases i <;> cases j <;> simp
  map_add' x y := by
    funext i j
    cases i <;> cases j <;> simp [add_add_add_comm]

variable {h v}

/-- Exchanging rows and columns does not change the total complex. -/
theorem totalD_swap (x : ∀ i j, K i j) (i j : ℕ) :
    totalD (fun j i => v i j) (fun j i => h i j) (fun j i => x i j) j i = totalD h v x i j :=
  add_comm _ _

/-- A family with one element is zero at the other places. -/
theorem single_single_of_add_ne {i j i' j' : ℕ} (h : i' + j' ≠ i + j) (z : K i j) :
    (Pi.single i (Pi.single j z) : ∀ i j, K i j) i' j' = 0 := by
  obtain rfl | hi := eq_or_ne i' i
  · simp [show j' ≠ j by omega]
  · simp [hi]

/-- Exchanging rows and columns does not change the families with one element. -/
theorem single_single_swap {i j : ℕ} (z : K i j) (i' j' : ℕ) :
    (Pi.single i (Pi.single j z) : ∀ i j, K i j) i' j' =
      (Pi.single j (Pi.single i z) : ∀ j i, K i j) j' i' := by
  obtain rfl | hi := eq_or_ne i' i
  · obtain rfl | hj := eq_or_ne j' j
    · simp
    · simp [hj]
  · obtain rfl | hj := eq_or_ne j' j
    · simp [hi]
    · simp [hi, hj]

/-- The differential of a family with one element that `h` kills. -/
theorem totalD_single {i j : ℕ} {z : K i j} (hz : h i j z = 0) :
    totalD h v (Pi.single i (Pi.single j z)) = Pi.single i (Pi.single (j + 1) (v i j z)) := by
  funext i' j'
  refine (congrArg₂ (· + ·) ?_ ?_).trans (zero_add _)
  · cases i' with
    | zero => rfl
    | succ i' =>
      obtain rfl | hi := eq_or_ne i' i
      · obtain rfl | hj := eq_or_ne j' j
        · simpa using hz
        · simp [hj]
      · simp [hi]
  · obtain rfl | hi := eq_or_ne i' i
    · cases j' with
      | zero => simp
      | succ j' =>
        obtain rfl | hj := eq_or_ne j' j
        · simp
        · simp [hj]
    · cases j' <;> simp [hi]

/-- The differential raises the degree by one. -/
theorem totalD_eq_zero {n : ℕ} {x : ∀ i j, K i j} (hx : ∀ i j, i + j + 1 ≠ n → x i j = 0) {i j : ℕ}
    (hij : i + j ≠ n) : totalD h v x i j = 0 := by
  refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero 0)
  · cases i with
    | zero => rfl
    | succ i => exact (congrArg (h i j) (hx i j (by omega))).trans (map_zero _)
  · cases j with
    | zero => rfl
    | succ j => exact (congrArg (v i j) (hx i j (by omega))).trans (map_zero _)

/-- Where the next column is zero, the differential has only the part `h`. -/
theorem totalD_succ_apply {x : ∀ i j, K i j} {i : ℕ} (hx : x (i + 1) = 0) (j : ℕ) :
    totalD h v x (i + 1) j = h i j (x i j) := by
  cases j <;> simp [totalD, hx]

section

variable (hh : ∀ i j x, h (i + 1) j (h i j x) = 0) (vv : ∀ i j x, v i (j + 1) (v i j x) = 0)
  (hv : ∀ i j x, h i (j + 1) (v i j x) + v (i + 1) j (h i j x) = 0)

include hh vv hv

/-- The square of the total differential is zero. -/
theorem totalD_totalD (x : ∀ i j, K i j) : totalD h v (totalD h v x) = 0 := by
  funext i j
  rcases i with _ | _ | i <;> rcases j with _ | _ | j <;>
    simp [totalD, hh, vv, hv]

variable (hex : ∀ i j x, h (i + 1) j x = 0 → ∃ y, h i j y = x)

include hex

/-- If `h` is exact for `i ≥ 1`, then a coboundary of the total complex can be subtracted from a
cocycle, or from a family whose differential lies in the first two columns, such that the difference
lies in the first column. -/
theorem exists_sub_totalD_eq_zero {n : ℕ} {x : ∀ i j, K i j} (hx : ∀ i j, i + j ≠ n → x i j = 0)
    (hd : ∀ i j, totalD h v x (i + 2) j = 0) : ∃ u : ∀ i j, K i j,
      (∀ i j, i + j + 1 ≠ n → u i j = 0) ∧ ∀ i j, x (i + 1) j = totalD h v u (i + 1) j := by
  suffices ∀ k, ∃ u : ∀ i j, K i j, (∀ i j, i + j + 1 ≠ n → u i j = 0) ∧
      ∀ i j, n ≤ i + k → x (i + 1) j = totalD h v u (i + 1) j by
    obtain ⟨u, hu, h⟩ := this n
    exact ⟨u, hu, fun i j => h i j (Nat.le_add_left n i)⟩
  intro k
  induction k with
  | zero => exact ⟨0, fun _ _ _ => rfl, fun i j hi => by
      rw [hx _ _ (by omega), map_zero]
      rfl⟩
  | succ k ih =>
    obtain ⟨u, hu, hux⟩ := ih
    rcases Nat.lt_or_ge n (k + 1) with hk | hk
    · exact ⟨u, hu, fun i j _ => hux i j (by omega)⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    let y := x - totalD h v u
    have hy i j (hi : m < i) : y (i + 1) j = 0 := sub_eq_zero.2 (hux i j (by omega))
    have hyd j : h (m + 1) j (y (m + 1) j) = 0 := by
      rw [← totalD_succ_apply (v := v) (funext fun j => hy (m + 1) j (by omega)), map_sub,
        totalD_totalD hh vv hv, sub_zero, hd]
    have hz j : ∃ z, h m j z = y (m + 1) j ∧ (m + j + 1 ≠ k + 1 + m → z = 0) := by
      by_cases hj : m + j + 1 = k + 1 + m
      · obtain ⟨z, hz⟩ := hex m j _ (hyd j)
        exact ⟨z, hz, fun h => absurd hj h⟩
      · refine ⟨0, (map_zero _).trans (sub_eq_zero.2 ?_).symm, fun _ => rfl⟩
        rw [hx _ _ (by omega), totalD_eq_zero hu (by omega)]
    choose z hz hz' using hz
    refine ⟨u + Pi.single m z, fun i j hij => ?_, fun i j hi => ?_⟩
    · rw [Pi.add_apply, Pi.add_apply, hu i j hij, zero_add]
      obtain rfl | hi := eq_or_ne i m
      · rw [Pi.single_eq_same, hz' j (by omega)]
      · rw [Pi.single_eq_of_ne hi, Pi.zero_apply]
    · have him : (Pi.single m z : ∀ i j, K i j) (i + 1) = 0 :=
        Pi.single_eq_of_ne (M := fun i => ∀ j, K i j) (by omega) z
      rw [map_add, Pi.add_apply, Pi.add_apply, totalD_succ_apply him, ← sub_eq_iff_eq_add']
      obtain rfl | hi := eq_or_ne i m
      · rw [Pi.single_eq_same, hz]
        rfl
      · rw [Pi.single_eq_of_ne hi, Pi.zero_apply, map_zero]
        exact hy i j (by omega)

/-- **Exact rows, surjectivity**: each cocycle of the total complex is cohomologous to one in the
kernel of `h` in `K 0 n`. -/
theorem exists_eq_single_add_totalD {n : ℕ} {x : ∀ i j, K i j} (hx : ∀ i j, i + j ≠ n → x i j = 0)
    (hd : totalD h v x = 0) : ∃ (z : K 0 n) (u : ∀ i j, K i j), h 0 n z = 0 ∧ v 0 n z = 0 ∧
      (∀ i j, i + j + 1 ≠ n → u i j = 0) ∧ x = Pi.single 0 (Pi.single n z) + totalD h v u := by
  obtain ⟨u, hu, hux⟩ := exists_sub_totalD_eq_zero hh vv hv hex hx fun i j => by rw [hd]; rfl
  let y := x - totalD h v u
  have hyd : totalD h v y = 0 := by rw [map_sub, hd, totalD_totalD hh vv hv, sub_zero]
  have hy i : y (i + 1) = 0 := funext fun j => sub_eq_zero.2 (hux i j)
  refine ⟨y 0 n, u, ?_, ?_, hu, sub_eq_iff_eq_add.1 ?_⟩
  · rw [← totalD_succ_apply (v := v) (hy 0), hyd]
    rfl
  · exact (zero_add _).symm.trans (congrFun (congrFun hyd 0) (n + 1))
  · funext i j
    cases i with
    | zero =>
      rw [Pi.single_eq_same]
      obtain rfl | hj := eq_or_ne j n
      · rw [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hj, Pi.sub_apply, Pi.sub_apply, hx 0 j (by omega),
          totalD_eq_zero hu (by omega), sub_zero]
    | succ i =>
      rw [Pi.single_eq_of_ne i.succ_ne_zero]
      exact congrFun (hy i) j

/-- **Exact rows, injectivity**: if an element of `K 0 (n + 1)` is a coboundary of the total
complex, then it is `v` of an element of the kernel of `h`. -/
theorem exists_eq_of_single_eq_totalD {n : ℕ} {z : K 0 (n + 1)} {u : ∀ i j, K i j}
    (hu : ∀ i j, i + j ≠ n → u i j = 0)
    (hz : Pi.single 0 (Pi.single (n + 1) z) = totalD h v u) : ∃ y, h 0 n y = 0 ∧ v 0 n y = z := by
  obtain ⟨w, hw, hwu⟩ := exists_sub_totalD_eq_zero hh vv hv hex hu fun i j => by
    rw [← hz, Pi.single_eq_of_ne (i + 1).succ_ne_zero]
    rfl
  let y := u - totalD h v w
  have hyd : totalD h v y = Pi.single 0 (Pi.single (n + 1) z) := by
    rw [map_sub, totalD_totalD hh vv hv, sub_zero, hz]
  have hy i : y (i + 1) = 0 := funext fun j => sub_eq_zero.2 (hwu i j)
  refine ⟨y 0 n, ?_, ?_⟩
  · rw [← totalD_succ_apply (v := v) (hy 0), hyd, Pi.single_eq_of_ne (Nat.succ_ne_zero 0)]
    rfl
  · refine (zero_add _).symm.trans ((congrFun (congrFun hyd 0) (n + 1)).trans ?_)
    rw [Pi.single_eq_same, Pi.single_eq_same]

end

/-! ### Exact columns -/

section

variable (hh : ∀ i j x, h (i + 1) j (h i j x) = 0) (vv : ∀ i j x, v i (j + 1) (v i j x) = 0)
  (hv : ∀ i j x, h i (j + 1) (v i j x) + v (i + 1) j (h i j x) = 0)
  (hex : ∀ i j x, v i (j + 1) x = 0 → ∃ y, v i j y = x)

include hh vv hv hex

/-- **Exact columns, surjectivity**: each cocycle of the total complex is cohomologous to one in the
kernel of `v` in `K n 0`. -/
theorem exists_eq_single_add_totalD' {n : ℕ} {x : ∀ i j, K i j} (hx : ∀ i j, i + j ≠ n → x i j = 0)
    (hd : totalD h v x = 0) : ∃ (z : K n 0) (u : ∀ i j, K i j), v n 0 z = 0 ∧ h n 0 z = 0 ∧
      (∀ i j, i + j + 1 ≠ n → u i j = 0) ∧ x = Pi.single n (Pi.single 0 z) + totalD h v u := by
  have hx' : ∀ j i, j + i ≠ n → x i j = 0 := fun j i hij => hx i j (by omega)
  obtain ⟨z, u, hz, hz', hu, he⟩ := exists_eq_single_add_totalD (K := fun j i => K i j)
    (h := fun j i => v i j) (v := fun j i => h i j) (fun j i => vv i j) (fun j i => hh i j)
    (fun j i x => (add_comm _ _).trans (hv i j x)) (fun j i => hex i j) hx'
    (funext fun j => funext fun i => (totalD_swap x i j).trans (congrFun (congrFun hd i) j))
  refine ⟨z, fun i j => u j i, hz, hz', fun i j hij => hu j i (by omega), funext fun i =>
    funext fun j => (congrFun (congrFun he j) i).trans ?_⟩
  exact congrArg₂ (· + ·) (single_single_swap (K := K) z i j).symm
    (totalD_swap (fun i j => u j i) i j)

/-- **Exact columns, injectivity**: if an element of `K (n + 1) 0` is a coboundary of the total
complex, then it is `h` of an element of the kernel of `v`. -/
theorem exists_eq_of_single_eq_totalD' {n : ℕ} {z : K (n + 1) 0} {u : ∀ i j, K i j}
    (hu : ∀ i j, i + j ≠ n → u i j = 0)
    (hz : Pi.single (n + 1) (Pi.single 0 z) = totalD h v u) : ∃ y, v n 0 y = 0 ∧ h n 0 y = z := by
  have hu' : ∀ j i, j + i ≠ n → u i j = 0 := fun j i hij => hu i j (by omega)
  exact exists_eq_of_single_eq_totalD (K := fun j i => K i j) (h := fun j i => v i j)
    (v := fun j i => h i j) (fun j i => vv i j) (fun j i => hh i j)
    (fun j i x => (add_comm _ _).trans (hv i j x)) (fun j i => hex i j) hu'
    (funext fun j => funext fun i => (single_single_swap (K := K) z i j).symm.trans
      ((congrFun (congrFun hz i) j).trans (totalD_swap u i j).symm))

end

end ComparisonTheorems.DeligneWeight
