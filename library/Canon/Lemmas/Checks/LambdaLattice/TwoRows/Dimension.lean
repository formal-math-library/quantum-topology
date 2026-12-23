import Canon.Lemmas.Checks.LambdaLattice.TwoRows

/-!
# The further rows of two rows of commuting squares

From two rows of commuting squares the further rows are formed as commutants: `A i j` consists of
the elements of `A 1 j` that commute with `e 1, …, e (i - 1)`. Here we prove the Markov condition
`dim A i j = dim A (i + 1) (j + 1)` for them, by comparing the corners at the Jones projections, and
the pull-down identities along the rows and the columns.

## Main definitions and results

* `Checks.TwoRows.row S i j`: the algebra `A i j`.
* `Checks.TwoRows.dim_eq`: the Markov condition.
* `Checks.TwoRows.exists_e_mul_mul_e`: `e (i + 1) x e (i + 1) = y e (i + 1)` with `y` in the row
  `i + 2`, for `x` in the row `i`.
-/

open Module

namespace Checks.TwoRows

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] (S : TwoRows 𝔄)

/-- The parameter `d⁻²` is not zero. -/
theorem inv_sq_ne_zero : ((S.modulus : ℂ)⁻¹ ^ 2) ≠ 0 :=
  pow_ne_zero 2 (inv_ne_zero (Complex.ofReal_ne_zero.2 S.modulus_pos.ne'))

open Classical in
/-- The horizontal expectation as a map of the union, zero outside its domain. -/
noncomputable def er (i : Fin 2) (j : ℕ) (x : 𝔄) : 𝔄 :=
  if h : x ∈ S.alg i (j + 1) then (S.condR i j ⟨x, h⟩ : 𝔄) else 0

open Classical in
/-- The vertical expectation as a map of the union, zero outside its domain. -/
noncomputable def el (j : ℕ) (x : 𝔄) : 𝔄 :=
  if h : x ∈ S.alg 0 j then (S.condL j ⟨x, h⟩ : 𝔄) else 0

/-- The map `er` on the domain of the expectation. -/
theorem er_eq {i : Fin 2} {j : ℕ} {x : 𝔄} (hx : x ∈ S.alg i (j + 1)) :
    S.er i j x = S.condR i j ⟨x, hx⟩ := dif_pos hx

/-- The map `el` on the domain of the expectation. -/
theorem el_eq {j : ℕ} {x : 𝔄} (hx : x ∈ S.alg 0 j) : S.el j x = S.condL j ⟨x, hx⟩ := dif_pos hx

/-- The values of `er` lie in `A i j`. -/
theorem er_mem (i : Fin 2) (j : ℕ) (x : 𝔄) : S.er i j x ∈ S.alg i j := by
  unfold er
  split_ifs
  exacts [Subtype.mem _, zero_mem _]

/-- The values of `el` lie in `A 1 j`. -/
theorem el_mem (j : ℕ) (x : 𝔄) : S.el j x ∈ S.alg 1 j := by
  unfold el
  split_ifs
  exacts [Subtype.mem _, zero_mem _]

/-- `A i j` lies in `A i (j + 1)`. -/
theorem alg_le_succ (i : Fin 2) (j : ℕ) : S.alg i j ≤ S.alg i (j + 1) :=
  S.alg_mono i j (j + 1) (Nat.le_succ j)

/-- The horizontal expectation fixes `A i j`. -/
theorem er_of_mem {i : Fin 2} {j : ℕ} {x : 𝔄} (hx : x ∈ S.alg i j) : S.er i j x = x := by
  rw [S.er_eq (S.alg_le_succ i j hx)]
  exact S.condR_of_mem i j _ hx

/-- The vertical expectation fixes `A 1 j`. -/
theorem el_of_mem {j : ℕ} {x : 𝔄} (hx : x ∈ S.alg 1 j) : S.el j x = x := by
  rw [S.el_eq (S.alg_one_le j hx)]
  exact S.condL_of_mem j _ hx

/-- The horizontal expectation is additive. -/
theorem er_add {i : Fin 2} {j : ℕ} {x y : 𝔄} (hx : x ∈ S.alg i (j + 1)) (hy : y ∈ S.alg i (j + 1)) :
    S.er i j (x + y) = S.er i j x + S.er i j y := by
  rw [S.er_eq hx, S.er_eq hy, S.er_eq (add_mem hx hy)]
  exact congrArg Subtype.val (map_add (S.condR i j) ⟨x, hx⟩ ⟨y, hy⟩)

/-- The horizontal expectation commutes with scalars. -/
theorem er_smul {i : Fin 2} {j : ℕ} (c : ℂ) {x : 𝔄} (hx : x ∈ S.alg i (j + 1)) :
    S.er i j (c • x) = c • S.er i j x := by
  rw [S.er_eq hx, S.er_eq (SMulMemClass.smul_mem c hx)]
  exact congrArg Subtype.val (map_smul (S.condR i j) c ⟨x, hx⟩)

/-- The horizontal expectation is a map of bimodules. -/
theorem er_mul_mul {i : Fin 2} {j : ℕ} {a b x : 𝔄} (ha : a ∈ S.alg i j) (hb : b ∈ S.alg i j)
    (hx : x ∈ S.alg i (j + 1)) : S.er i j (a * x * b) = a * S.er i j x * b := by
  have h : a * x * b ∈ S.alg i (j + 1) :=
    mul_mem (mul_mem (S.alg_le_succ i j ha) hx) (S.alg_le_succ i j hb)
  rw [S.er_eq hx, S.er_eq h]
  exact S.condR_mul_mul i j ⟨a, ha⟩ ⟨b, hb⟩ ⟨x, hx⟩ ⟨a * x * b, h⟩ rfl

/-- The vertical expectation is a map of bimodules. -/
theorem el_mul_mul {j : ℕ} {a b x : 𝔄} (ha : a ∈ S.alg 1 j) (hb : b ∈ S.alg 1 j)
    (hx : x ∈ S.alg 0 j) : S.el j (a * x * b) = a * S.el j x * b := by
  have h : a * x * b ∈ S.alg 0 j :=
    mul_mem (mul_mem (S.alg_one_le j ha) hx) (S.alg_one_le j hb)
  rw [S.el_eq hx, S.el_eq h]
  exact S.condL_mul_mul j ⟨a, ha⟩ ⟨b, hb⟩ ⟨x, hx⟩ ⟨a * x * b, h⟩ rfl

/-- The horizontal expectation is linear for left multiplication. -/
theorem er_mul_left {i : Fin 2} {j : ℕ} {a x : 𝔄} (ha : a ∈ S.alg i j) (hx : x ∈ S.alg i (j + 1)) :
    S.er i j (a * x) = a * S.er i j x := by
  simpa using S.er_mul_mul ha (one_mem _) hx

/-- The horizontal expectation is linear for right multiplication. -/
theorem er_mul_right {i : Fin 2} {j : ℕ} {x b : 𝔄} (hx : x ∈ S.alg i (j + 1)) (hb : b ∈ S.alg i j) :
    S.er i j (x * b) = S.er i j x * b := by
  simpa using S.er_mul_mul (one_mem _) hb hx

/-- The vertical expectation is linear for left multiplication. -/
theorem el_mul_left {j : ℕ} {a x : 𝔄} (ha : a ∈ S.alg 1 j) (hx : x ∈ S.alg 0 j) :
    S.el j (a * x) = a * S.el j x := by
  simpa using S.el_mul_mul ha (one_mem _) hx

/-- The vertical expectation is linear for right multiplication. -/
theorem el_mul_right {j : ℕ} {x b : 𝔄} (hx : x ∈ S.alg 0 j) (hb : b ∈ S.alg 1 j) :
    S.el j (x * b) = S.el j x * b := by
  simpa using S.el_mul_mul (one_mem _) hb hx

/-- The Jones projection `e j` lies in `A i l` for `i < j < l`. -/
theorem e_mem_alg {i : Fin 2} {j l : ℕ} (hij : (i : ℕ) + 1 ≤ j) (hjl : j + 1 ≤ l) :
    S.e j ∈ S.alg i l := S.alg_mono i (j + 1) l hjl (S.e_mem i j hij)

/-- The horizontal expectation of `e j` is `d⁻²`. -/
theorem er_e {i : Fin 2} {j : ℕ} (hij : (i : ℕ) + 1 ≤ j) :
    S.er i j (S.e j) = ((S.modulus : ℂ)⁻¹ ^ 2) • 1 := by
  rw [S.er_eq (S.e_mem i j hij)]
  exact S.condR_e i j hij ⟨_, S.e_mem i j hij⟩ rfl

/-- The vertical expectation of `e 1` is `d⁻²`. -/
theorem el_e {j : ℕ} (hj : 2 ≤ j) : S.el j (S.e 1) = ((S.modulus : ℂ)⁻¹ ^ 2) • 1 := by
  have h : S.e 1 ∈ S.alg 0 j := S.e_mem_alg le_rfl hj
  rw [S.el_eq h]
  exact S.condL_e j hj ⟨_, h⟩ rfl

/-- `e (j + 1)` implements the horizontal expectation. -/
theorem e_mul_mul_e_eq {i : Fin 2} {j : ℕ} (hij : (i : ℕ) ≤ j) {x : 𝔄} (hx : x ∈ S.alg i (j + 1)) :
    S.e (j + 1) * x * S.e (j + 1) = S.er i j x * S.e (j + 1) := by
  rw [S.er_eq hx]
  exact S.e_mul_mul_e i j hij ⟨x, hx⟩

/-- The Jones projections are self-adjoint. -/
theorem star_e {j : ℕ} (hj : 1 ≤ j) : star (S.e j) = S.e j :=
  (S.e_isStarProjection j hj).isSelfAdjoint

/-- The Jones projections are idempotent. -/
theorem e_mul_e {j : ℕ} (hj : 1 ≤ j) : S.e j * S.e j = S.e j :=
  (S.e_isStarProjection j hj).isIdempotentElem

/-- An element of `A 0 j` commutes with the Jones projections from `e (j + 1)` on. -/
theorem e_mul_comm_of_mem {j k : ℕ} (hjk : j + 1 ≤ k) {x : 𝔄} (hx : x ∈ S.alg 0 j) :
    S.e k * x = x * S.e k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have key : ∀ y ∈ S.alg 0 j, S.e (m + 1) * y * S.e (m + 1) = y * S.e (m + 1) := fun y hy => by
    rw [S.e_mul_mul_e_eq (i := 0) (Nat.zero_le m) (S.alg_mono 0 j (m + 1) (by omega) hy),
      S.er_of_mem (S.alg_mono 0 j m (by omega) hy)]
  exact LambdaLattice.mul_comm_of_mul_mul_eq (S.star_e (by omega)) (key x hx) (key _ (star_mem hx))

/-- Right multiplication by `e j` is injective on `A 0 j`. -/
theorem eq_zero_of_mul_e {j : ℕ} (hj : 1 ≤ j) {x : 𝔄} (hx : x ∈ S.alg 0 j) (h : x * S.e j = 0) :
    x = 0 := by
  have h1 := S.er_mul_left hx (S.e_mem (i := 0) (j := j) hj)
  rw [h, S.er_of_mem (zero_mem _), S.er_e (i := 0) hj, mul_smul_comm, mul_one] at h1
  exact (smul_eq_zero.1 h1.symm).resolve_left S.inv_sq_ne_zero

/-- The expectation of the second row is the restriction of that of the first. -/
theorem er_one_eq {j : ℕ} {x : 𝔄} (hx : x ∈ S.alg 1 (j + 1)) : S.er 1 j x = S.er 0 j x := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have h : x ∈ S.alg 1 0 := by
      rw [S.alg_eq_bot 1 0 (Nat.zero_le _)]
      rwa [S.alg_eq_bot 1 (0 + 1) le_rfl] at hx
    rw [S.er_of_mem h, S.er_of_mem (S.alg_one_le 0 h)]
  · have hx' := S.alg_one_le _ hx
    have h1 := S.e_mul_mul_e_eq (i := 0) (Nat.zero_le j) hx'
    rw [S.e_mul_mul_e_eq (i := 1) hj hx] at h1
    refine sub_eq_zero.1 (S.eq_zero_of_mul_e (j := j + 1) (by omega) (S.alg_le_succ 0 j
      (sub_mem (S.alg_one_le j (S.er_mem 1 j x)) (S.er_mem 0 j x))) ?_)
    rw [sub_mul, h1, sub_self]

/-- The horizontal expectation carries the second row into itself. -/
theorem er_mem_one {j : ℕ} {x : 𝔄} (hx : x ∈ S.alg 1 (j + 1)) : S.er 0 j x ∈ S.alg 1 j :=
  S.er_one_eq hx ▸ S.er_mem 1 j x

/-! ### The rows -/

/-- The rows of the extension: from the second one on, `A i j` is the commutant of
`e 1, …, e (i - 1)` in `A 1 j`. -/
def row : ℕ → ℕ → StarSubalgebra ℂ 𝔄
  | 0, j => S.alg 0 j
  | i + 1, j => S.alg 1 j ⊓ StarSubalgebra.centralizer ℂ {x | ∃ k, 1 ≤ k ∧ k ≤ i ∧ S.e k = x}

/-- The elements of the row `i + 1`. -/
theorem mem_row_succ {i j : ℕ} {x : 𝔄} :
    x ∈ S.row (i + 1) j ↔ x ∈ S.alg 1 j ∧ ∀ k, 1 ≤ k → k ≤ i → S.e k * x = x * S.e k := by
  rw [row, StarSubalgebra.mem_inf, StarSubalgebra.mem_centralizer_iff]
  refine and_congr_right fun _ => ⟨fun h k h1 h2 => (h _ ⟨k, h1, h2, rfl⟩).1, ?_⟩
  rintro h _ ⟨k, h1, h2, rfl⟩
  rw [S.star_e h1]
  exact ⟨h k h1 h2, h k h1 h2⟩

/-- Every row lies in the first one. -/
theorem row_le (i j : ℕ) : S.row i j ≤ S.alg 0 j := by
  rcases i with _ | i
  · exact le_rfl
  · exact fun x hx => S.alg_one_le j (S.mem_row_succ.1 hx).1

/-- The algebras of the rows increase in `j` and decrease in `i`. -/
theorem row_mono {i k j l : ℕ} (hik : k ≤ i) (hjl : j ≤ l) : S.row i j ≤ S.row k l := by
  rcases k with _ | k
  · exact (S.row_le i j).trans (S.alg_mono 0 j l hjl)
  · obtain ⟨i, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    intro x hx
    obtain ⟨h1, h2⟩ := S.mem_row_succ.1 hx
    exact S.mem_row_succ.2 ⟨S.alg_mono 1 j l hjl h1, fun m hm hmk => h2 m hm (by omega)⟩

/-- The algebras of the rows have finite dimension. -/
instance (i j : ℕ) : FiniteDimensional ℂ (S.row i j).toSubalgebra.toSubmodule :=
  have : FiniteDimensional ℂ (S.alg 0 j).toSubalgebra.toSubmodule := S.alg_finite 0 j
  Submodule.finiteDimensional_of_le (S₂ := (S.alg 0 j).toSubalgebra.toSubmodule)
    fun _ hx => S.row_le i j hx

/-- The Jones projection `e j` lies in the row `i` for `i < j`. -/
theorem e_mem_row {i j l : ℕ} (hij : i + 1 ≤ j) (hjl : j + 1 ≤ l) : S.e j ∈ S.row i l := by
  rcases i with _ | i
  · exact S.e_mem_alg (i := 0) hij hjl
  · exact S.mem_row_succ.2 ⟨S.e_mem_alg (i := 1) (show 1 + 1 ≤ j by omega) hjl,
      fun k h1 h2 => S.e_mul_comm k j h1 (by omega)⟩

/-- The horizontal expectation carries each row into itself. -/
theorem er_mem_row {i j : ℕ} (hij : i ≤ j) {x : 𝔄} (hx : x ∈ S.row i (j + 1)) :
    S.er 0 j x ∈ S.row i j := by
  rcases i with _ | i
  · exact S.er_mem 0 j x
  · obtain ⟨h1, h2⟩ := S.mem_row_succ.1 hx
    refine S.mem_row_succ.2 ⟨S.er_mem_one h1, fun k hk hki => ?_⟩
    have he : S.e k ∈ S.alg 0 j := S.e_mem_alg (i := 0) hk (by omega)
    rw [← S.er_mul_left he (S.alg_one_le _ h1), h2 k hk hki, S.er_mul_right (S.alg_one_le _ h1) he]

omit [StarRing 𝔄] [StarModule ℂ 𝔄] in
/-- A linear map that is injective on `V` and carries it into `W` bounds the dimension. -/
theorem finrank_le_of_injOn {V W : Submodule ℂ 𝔄} [FiniteDimensional ℂ W] (f : 𝔄 →ₗ[ℂ] 𝔄)
    (hf : ∀ x ∈ V, f x = 0 → x = 0) (h : ∀ x ∈ V, f x ∈ W) : finrank ℂ V ≤ finrank ℂ W :=
  LinearMap.finrank_le_finrank_of_injective (f := f.restrict h)
    ((injective_iff_map_eq_zero _).2 fun x hx => Subtype.ext (hf x x.2 (congrArg Subtype.val hx)))

/-- The subspace `B x` for a subalgebra `B`. -/
abbrev right (B : StarSubalgebra ℂ 𝔄) (x : 𝔄) : Submodule ℂ 𝔄 :=
  B.toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ x)

/-- The dimension of `B x` when right multiplication by `x` is injective on `B`. -/
theorem finrank_right_eq {B : StarSubalgebra ℂ 𝔄} {x : 𝔄}
    [FiniteDimensional ℂ B.toSubalgebra.toSubmodule] (h : ∀ y ∈ B, y * x = 0 → y = 0) :
    finrank ℂ (right B x) = finrank ℂ B.toSubalgebra.toSubmodule :=
  (Submodule.finrank_map_le _ _).antisymm
    (finrank_le_of_injOn (LinearMap.mulRight ℂ x) h fun y hy => ⟨y, hy, rfl⟩)

/-- The subspace `x B x` for a subalgebra `B`. -/
abbrev corner (B : StarSubalgebra ℂ 𝔄) (x : 𝔄) : Submodule ℂ 𝔄 :=
  B.toSubalgebra.toSubmodule.map (LinearMap.mulLeftRight ℂ (x, x))

/-- Pull-down in the first two rows: `A i (j + 1) e j = A i j e j`. -/
theorem exists_mul_e_alg {i : Fin 2} {j : ℕ} (hij : (i : ℕ) + 1 ≤ j) {x : 𝔄}
    (hx : x ∈ S.alg i (j + 1)) : ∃ y ∈ S.alg i j, x * S.e j = y * S.e j := by
  have : FiniteDimensional ℂ (S.alg i (j + 1)).toSubalgebra.toSubmodule := S.alg_finite i (j + 1)
  have : FiniteDimensional ℂ (S.alg i j).toSubalgebra.toSubmodule := S.alg_finite i j
  have hle : right (S.alg i j) (S.e j) ≤ right (S.alg i (j + 1)) (S.e j) :=
    Submodule.map_mono (S.alg_le_succ i j)
  have h0 : S.alg i j ≤ S.alg 0 j := by
    fin_cases i
    exacts [le_rfl, S.alg_one_le j]
  have h := Submodule.eq_of_le_of_finrank_le hle ((S.finrank_alg_mul_e i j hij).trans_le
    (finrank_le_of_injOn (V := (S.alg i j).toSubalgebra.toSubmodule) (LinearMap.mulRight ℂ (S.e j))
      (fun y hy h => S.eq_zero_of_mul_e (by omega) (h0 hy) h) fun y hy => ⟨y, hy, rfl⟩))
  obtain ⟨y, hy, hyx⟩ : x * S.e j ∈ right (S.alg i j) (S.e j) := h ▸ ⟨x, hx, rfl⟩
  exact ⟨y, hy, hyx.symm⟩

/-- Pull-down in every row. -/
theorem exists_mul_e_row {i j : ℕ} (hij : i + 1 ≤ j) {x : 𝔄} (hx : x ∈ S.row i (j + 1)) :
    ∃ y ∈ S.row i j, x * S.e j = y * S.e j := by
  rcases i with _ | i
  · exact S.exists_mul_e_alg (i := 0) hij hx
  · obtain ⟨h1, h2⟩ := S.mem_row_succ.1 hx
    obtain ⟨y, hy, hyx⟩ := S.exists_mul_e_alg (i := 1) (show 1 + 1 ≤ j by omega) h1
    refine ⟨y, S.mem_row_succ.2 ⟨hy, fun k hk hki => ?_⟩, hyx⟩
    have he : S.e k ∈ S.alg 0 j := S.e_mem_alg (i := 0) hk (by omega)
    have hy0 := S.alg_one_le j hy
    refine sub_eq_zero.1 (S.eq_zero_of_mul_e (by omega)
      (sub_mem (mul_mem he hy0) (mul_mem hy0 he)) ?_)
    have hc := S.e_mul_comm k j hk (by omega)
    rw [sub_mul, mul_assoc, ← hyx, mul_assoc y, hc, ← mul_assoc y, ← hyx, ← mul_assoc, h2 k hk hki,
      mul_assoc, hc, mul_assoc, sub_self]

/-- In the row `i + 1` the equation `y e (i + 1) = e (i + 1) z` forces `y = z`. -/
theorem eq_of_mul_e_eq {i : ℕ} : ∀ {j : ℕ} {y z : 𝔄}, y ∈ S.row (i + 1) j → z ∈ S.row (i + 1) j →
    y * S.e (i + 1) = S.e (i + 1) * z → y = z := by
  induction i with
  | zero =>
    intro j y z hy hz h
    have h2 : 2 ≤ max j 2 := le_max_right j 2
    have he : S.e 1 ∈ S.alg 0 (max j 2) := S.e_mem_alg (i := 0) le_rfl h2
    have hy' := S.alg_mono 1 _ _ (le_max_left j 2) (S.mem_row_succ.1 hy).1
    have hz' := S.alg_mono 1 _ _ (le_max_left j 2) (S.mem_row_succ.1 hz).1
    have h1 := congrArg (S.el (max j 2)) h
    rw [zero_add, S.el_mul_left hy' he, S.el_mul_right he hz', S.el_e h2, mul_smul_comm,
      smul_mul_assoc, mul_one, one_mul] at h1
    exact smul_right_injective 𝔄 S.inv_sq_ne_zero h1
  | succ i ih =>
    intro j y z hy hz h
    refine ih (S.row_mono (Nat.le_succ _) le_rfl hy) (S.row_mono (Nat.le_succ _) le_rfl hz) ?_
    have hy1 := (S.mem_row_succ.1 hy).2 (i + 1) (by omega) le_rfl
    have hz1 := (S.mem_row_succ.1 hz).2 (i + 1) (by omega) le_rfl
    have h1 := congrArg (fun t => S.e (i + 1) * t * S.e (i + 1)) h
    have e1 : S.e (i + 1) * (y * S.e (i + 1 + 1)) * S.e (i + 1) =
        ((S.modulus : ℂ)⁻¹ ^ 2) • (y * S.e (i + 1)) := by
      rw [← mul_assoc, hy1, mul_assoc, mul_assoc, ← mul_assoc (S.e (i + 1)),
        S.e_mul_e_succ_mul_e _ (by omega), mul_smul_comm]
    have e2 : S.e (i + 1) * (S.e (i + 1 + 1) * z) * S.e (i + 1) =
        ((S.modulus : ℂ)⁻¹ ^ 2) • (S.e (i + 1) * z) := by
      rw [mul_assoc, mul_assoc, ← hz1, ← mul_assoc, ← mul_assoc, S.e_mul_e_succ_mul_e _ (by omega),
        smul_mul_assoc]
    simp only [e1, e2] at h1
    exact smul_right_injective 𝔄 S.inv_sq_ne_zero h1

/-- The dimension of a row, as a subspace. -/
noncomputable abbrev dim (i j : ℕ) : ℕ := finrank ℂ (S.row i j).toSubalgebra.toSubmodule

/-- Right multiplication by the next Jones projection is injective on `A i l e m`. -/
theorem finrank_right_le {i l m : ℕ} (him : i + 1 ≤ m) (hml : m + 2 ≤ l) :
    finrank ℂ (right (S.row i l) (S.e m)) ≤ finrank ℂ (right (S.row i l) (S.e (m + 1))) := by
  refine finrank_le_of_injOn (LinearMap.mulRight ℂ (S.e (m + 1))) ?_ ?_
  · rintro _ ⟨b, -, rfl⟩ h
    have h1 := congrArg (· * S.e m) h
    simp only [LinearMap.mulRight_apply, zero_mul] at h1
    rw [mul_assoc, mul_assoc, ← mul_assoc (S.e m), S.e_mul_e_succ_mul_e m (by omega),
      mul_smul_comm] at h1
    exact (smul_eq_zero.1 h1).resolve_left S.inv_sq_ne_zero
  · rintro _ ⟨b, hb, rfl⟩
    exact ⟨b * S.e m, (S.row i l).mul_mem hb (S.e_mem_row him (by omega)), rfl⟩

/-- The corners of `A i l` at neighbouring Jones projections have the same dimension. -/
theorem finrank_corner_eq {i l m : ℕ} (him : i + 1 ≤ m) (hml : m + 2 ≤ l) :
    finrank ℂ (corner (S.row i l) (S.e m)) = finrank ℂ (corner (S.row i l) (S.e (m + 1))) := by
  have hm : S.e m ∈ S.row i l := S.e_mem_row him (by omega)
  have hm' : S.e (m + 1) ∈ S.row i l := S.e_mem_row (by omega) hml
  have key {p q : 𝔄} (hp : p ∈ S.row i l) (hpqp : p * q * p = ((S.modulus : ℂ)⁻¹ ^ 2) • p) :
      finrank ℂ (corner (S.row i l) p) ≤ finrank ℂ (corner (S.row i l) q) := by
    refine finrank_le_of_injOn (LinearMap.mulLeftRight ℂ (q, q)) ?_ ?_
    · rintro _ ⟨b, -, rfl⟩ h
      have h1 := congrArg (fun t => p * t * p) h
      simp only [LinearMap.mulLeftRight_apply, mul_zero, zero_mul] at h1 ⊢
      have h2 : p * (q * (p * b * p) * q) * p = (p * q * p) * b * (p * q * p) := by noncomm_ring
      rw [h2, hpqp, smul_mul_assoc, smul_mul_assoc, mul_smul_comm] at h1
      exact (smul_eq_zero.1 ((smul_eq_zero.1 h1).resolve_left S.inv_sq_ne_zero)).resolve_left
        S.inv_sq_ne_zero
    · rintro _ ⟨b, hb, rfl⟩
      exact ⟨p * b * p, (S.row i l).mul_mem ((S.row i l).mul_mem hp hb) hp, rfl⟩
  exact (key hm (S.e_mul_e_succ_mul_e m (by omega))).antisymm
    (key hm' (S.e_succ_mul_e_mul_e_succ m (by omega)))

section Step

variable {i : ℕ} (hd : ∀ j, i ≤ j → S.dim i j = S.dim (i + 1) (j + 1))

include hd

/-- Pull-down along the columns: `A i j e (i + 1) = A (i + 1) j e (i + 1)`. -/
theorem exists_mul_e_col {j : ℕ} (hij : i + 2 ≤ j) {x : 𝔄} (hx : x ∈ S.row i j) :
    ∃ y ∈ S.row (i + 1) j, x * S.e (i + 1) = y * S.e (i + 1) := by
  have hle : right (S.row (i + 1) j) (S.e (i + 1)) ≤ right (S.row i j) (S.e (i + 1)) :=
    Submodule.map_mono (S.row_mono (Nat.le_succ i) le_rfl)
  have h1 : ∀ m, i + 1 ≤ m → m + 1 ≤ j → finrank ℂ (right (S.row i j) (S.e (i + 1))) ≤
      finrank ℂ (right (S.row i j) (S.e m)) := fun m him => by
    induction m, him using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ m him ih => exact fun h => (ih (by omega)).trans (S.finrank_right_le him h)
  obtain ⟨j, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  have h2 : right (S.row i (j + 1)) (S.e j) ≤ right (S.row i j) (S.e j) := by
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨y, hy, h⟩ := S.exists_mul_e_row (by omega) hb
    exact ⟨y, hy, h.symm⟩
  have h3 : finrank ℂ (right (S.row i (j + 1)) (S.e (i + 1))) ≤
      finrank ℂ (right (S.row (i + 1) (j + 1)) (S.e (i + 1))) :=
    calc _ ≤ finrank ℂ (right (S.row i (j + 1)) (S.e j)) := h1 j (by omega) le_rfl
      _ ≤ finrank ℂ (right (S.row i j) (S.e j)) := Submodule.finrank_mono h2
      _ ≤ S.dim i j := Submodule.finrank_map_le _ _
      _ = S.dim (i + 1) (j + 1) := hd j (by omega)
      _ ≤ finrank ℂ (right (S.row (i + 1) (j + 1)) (S.e (i + 1))) :=
        finrank_le_of_injOn (LinearMap.mulRight ℂ (S.e (i + 1)))
          (fun y hy h => S.eq_of_mul_e_eq hy (zero_mem _) (h.trans (mul_zero _).symm))
          fun y hy => ⟨y, hy, rfl⟩
  obtain ⟨y, hy, hyx⟩ : x * S.e (i + 1) ∈ right (S.row (i + 1) (j + 1)) (S.e (i + 1)) :=
    (Submodule.eq_of_le_of_finrank_le hle h3) ▸ ⟨x, hx, rfl⟩
  exact ⟨y, hy, hyx.symm⟩

/-- The corner of `A i j` at `e (i + 1)` is `A (i + 2) j e (i + 1)`. -/
theorem exists_e_mul_mul_e {j : ℕ} (hij : i + 2 ≤ j) {x : 𝔄} (hx : x ∈ S.row i j) :
    ∃ y ∈ S.row (i + 2) j, S.e (i + 1) * x * S.e (i + 1) = y * S.e (i + 1) := by
  have he : S.e (i + 1) ∈ S.row i j := S.e_mem_row le_rfl hij
  obtain ⟨y, hy, h⟩ := S.exists_mul_e_col hd hij (mul_mem he hx)
  obtain ⟨z, hz, h'⟩ := S.exists_mul_e_col hd hij (mul_mem he (star_mem hx))
  have h1 := congrArg star h'
  rw [star_mul, star_mul, star_mul, star_star, S.star_e (by omega), ← mul_assoc, h] at h1
  have h2 := S.eq_of_mul_e_eq hy (star_mem hz) h1
  refine ⟨y, S.mem_row_succ.2 ⟨(S.mem_row_succ.1 hy).1, fun k hk hki => ?_⟩, h⟩
  rcases Nat.lt_or_ge i k with h3 | h3
  · obtain rfl : k = i + 1 := by omega
    rw [h1, h2]
  · exact (S.mem_row_succ.1 hy).2 k hk h3

/-- The dimensions of the next pair of rows. -/
theorem dim_succ {j : ℕ} (hij : i + 1 ≤ j) : S.dim (i + 1) j = S.dim (i + 2) (j + 1) := by
  obtain ⟨j, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  have h1 : ∀ m, i + 1 ≤ m → m ≤ j + 1 → finrank ℂ (corner (S.row i (j + 2)) (S.e (i + 1))) =
      finrank ℂ (corner (S.row i (j + 2)) (S.e m)) := fun m him => by
    induction m, him using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ m him ih => exact fun h => (ih (by omega)).trans (S.finrank_corner_eq him (by omega))
  have h2 : corner (S.row i (j + 2)) (S.e (i + 1)) =
      right (S.row (i + 2) (j + 2)) (S.e (i + 1)) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨b, hb, rfl⟩
      obtain ⟨y, hy, h⟩ := S.exists_e_mul_mul_e hd (by omega) hb
      exact ⟨y, hy, h.symm⟩
    · rintro _ ⟨y, hy, rfl⟩
      refine ⟨y, S.row_mono (by omega) le_rfl hy, ?_⟩
      simp only [LinearMap.mulLeftRight_apply, LinearMap.mulRight_apply]
      rw [(S.mem_row_succ.1 hy).2 (i + 1) (by omega) le_rfl, mul_assoc, S.e_mul_e (by omega)]
  have h3 : corner (S.row i (j + 2)) (S.e (j + 1)) = right (S.row i j) (S.e (j + 1)) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨b, hb, rfl⟩
      obtain ⟨y, hy, h⟩ := S.exists_mul_e_row (j := j + 1) (by omega) hb
      refine ⟨S.er 0 j y, S.er_mem_row (by omega) hy, ?_⟩
      simp only [LinearMap.mulLeftRight_apply, LinearMap.mulRight_apply]
      rw [mul_assoc, h, ← mul_assoc, S.e_mul_mul_e_eq (i := 0) (Nat.zero_le j) (S.row_le _ _ hy)]
    · rintro _ ⟨y, hy, rfl⟩
      refine ⟨y, S.row_mono le_rfl (by omega) hy, ?_⟩
      simp only [LinearMap.mulLeftRight_apply, LinearMap.mulRight_apply]
      rw [S.e_mul_comm_of_mem le_rfl (S.row_le _ _ hy), mul_assoc, S.e_mul_e (by omega)]
  have h4 := h1 (j + 1) (by omega) le_rfl
  rw [h2, h3, finrank_right_eq fun y hy h => S.eq_of_mul_e_eq (S.row_mono (Nat.le_succ _) le_rfl hy)
    (zero_mem _) (h.trans (mul_zero _).symm), finrank_right_eq fun y hy h =>
    S.eq_zero_of_mul_e (by omega) (S.alg_le_succ 0 j (S.row_le _ _ hy)) h] at h4
  exact (hd j (by omega)).symm.trans h4.symm

end Step

/-- The second row is the given one. -/
theorem row_one (j : ℕ) : S.row 1 j = S.alg 1 j :=
  le_antisymm (fun _ hx => (S.mem_row_succ.1 hx).1)
    fun _ hx => S.mem_row_succ.2 ⟨hx, fun k h1 h2 => absurd h1 (by omega)⟩

/-- The Markov condition `dim A i j = dim A (i + 1) (j + 1)` of the extension. -/
theorem dim_eq : ∀ {i j : ℕ}, i ≤ j → S.dim i j = S.dim (i + 1) (j + 1)
  | 0, j, _ => by
    rw [dim, dim, row_one]
    exact S.finrank_alg_one j
  | i + 1, _, h => S.dim_succ (fun _ => dim_eq) h

end Checks.TwoRows
