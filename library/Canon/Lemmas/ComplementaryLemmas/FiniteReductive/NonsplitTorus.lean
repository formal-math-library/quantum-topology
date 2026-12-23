import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.FermatCubic
import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.LefschetzNumber
import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.Transport
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# The non-split torus of `SL₂` over the field with two elements

Let `k` be an algebraically closed field of characteristic two, and let `F` square the entries of
the matrices in `SL₂(k)`. For a matrix `P` over the field with four elements, the conjugate
`P T P⁻¹` of the diagonal torus is `F`-stable, but the conjugate `U` of the upper unitriangular
matrices is not. The second column of `x P` maps the Deligne–Lusztig variety of `U` to the curve
`a b (a + b) = 1`, whose twisted points are counted in `FermatCubic`. This gives the traces for a
representative of each conjugacy class of `SL₂(𝔽₂)`.
-/

noncomputable section

open Matrix

namespace ComplementaryLemmas.DeligneLusztig

variable (k : Type*) [Field k]

/-- The diagonal matrices. -/
def diagonalTorus : Subgroup (SpecialLinearGroup (Fin 2) k) where
  carrier := {l | l.1 0 1 = 0 ∧ l.1 1 0 = 0}
  mul_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    constructor <;> simp [mul_apply, Fin.sum_univ_two, hx, hx', hy, hy']
  one_mem' := by simp
  inv_mem' := by
    rintro x ⟨hx, hx'⟩
    constructor <;> simp [adjugate_fin_two, hx, hx']

/-- The upper unitriangular matrices. -/
def upperUnipotent : Subgroup (SpecialLinearGroup (Fin 2) k) where
  carrier := {u | u.1 1 0 = 0 ∧ u.1 0 0 = 1 ∧ u.1 1 1 = 1}
  mul_mem' := by
    rintro x y ⟨hx, hx', hx''⟩ ⟨hy, hy', hy''⟩
    refine ⟨?_, ?_, ?_⟩ <;> simp [mul_apply, Fin.sum_univ_two, *]
  one_mem' := by simp
  inv_mem' := by
    rintro x ⟨hx, hx', hx''⟩
    refine ⟨?_, ?_, ?_⟩ <;> simp [adjugate_fin_two, *]

variable {k}

theorem coe_mul_apply (x y : SpecialLinearGroup (Fin 2) k) (i j : Fin 2) :
    (x * y).1 i j = x.1 i 0 * y.1 0 j + x.1 i 1 * y.1 1 j :=
  (mul_apply ..).trans (Fin.sum_univ_two _)

theorem coe_inv_eq (x : SpecialLinearGroup (Fin 2) k) :
    x⁻¹.1 = !![x.1 1 1, -x.1 0 1; -x.1 1 0, x.1 0 0] :=
  adjugate_fin_two _

variable [CharP k 2]

variable (k) in
/-- The Frobenius endomorphism of `SL₂` over the field with two elements: the entries are
squared. -/
def squareEntries : SpecialLinearGroup (Fin 2) k →* SpecialLinearGroup (Fin 2) k :=
  SpecialLinearGroup.map (frobenius k 2)

theorem squareEntries_apply (x : SpecialLinearGroup (Fin 2) k) (i j : Fin 2) :
    (squareEntries k x).1 i j = x.1 i j ^ 2 := rfl

theorem squareEntries_iterate_apply (x : SpecialLinearGroup (Fin 2) k) (m : ℕ) (i j : Fin 2) :
    ((squareEntries k)^[2 * m] x).1 i j = x.1 i j ^ 4 ^ m := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [mul_add, Function.iterate_add_apply, ih]
    change ((x.1 i j ^ 2) ^ 2) ^ _ = _
    ring

variable {ω : k} (hω : ω ^ 2 + ω + 1 = 0)

/-- A matrix over the field with four elements that its Frobenius multiplies with the exchange of
the coordinates. -/
def base : SpecialLinearGroup (Fin 2) k :=
  ⟨!![ω, ω ^ 2; 1, 1], by
    rw [det_fin_two_of]
    linear_combination -hω + ω * CharTwo.two_eq_zero (R := k)⟩

/-- The exchange of the coordinates. -/
def exchange : SpecialLinearGroup (Fin 2) k :=
  ⟨!![0, 1; 1, 0], by simp [CharTwo.neg_eq]⟩

theorem exchange_mul_exchange : (exchange * exchange : SpecialLinearGroup (Fin 2) k) = 1 := by
  ext i j
  change (exchange * exchange).1 i j = _
  rw [coe_mul_apply]
  fin_cases i <;> fin_cases j <;> simp [exchange]

theorem squareEntries_base : squareEntries k (base hω) = base hω * exchange := by
  ext i j
  change (squareEntries k (base hω)).1 i j = (base hω * exchange).1 i j
  rw [squareEntries_apply, coe_mul_apply]
  fin_cases i <;> fin_cases j <;> simp [base, exchange]
  linear_combination ω * (ω - 1) * hω

/-- A torus that is stable under the Frobenius endomorphism, which exchanges its two Borel
subgroups. -/
def nonsplitTorus : Subgroup (SpecialLinearGroup (Fin 2) k) :=
  (diagonalTorus k).map (MulAut.conj (base hω)).toMonoidHom

/-- The unipotent radical of a Borel subgroup that contains the non-split torus. -/
def nonsplitUnipotent : Subgroup (SpecialLinearGroup (Fin 2) k) :=
  (upperUnipotent k).map (MulAut.conj (base hω)).toMonoidHom

theorem mem_nonsplitUnipotent {x : SpecialLinearGroup (Fin 2) k} :
    x ∈ nonsplitUnipotent hω ↔ (base hω)⁻¹ * x * base hω ∈ upperUnipotent k := by
  rw [nonsplitUnipotent, Subgroup.mem_map]
  constructor
  · rintro ⟨u, hu, rfl⟩
    simpa [mul_assoc] using hu
  · exact fun h ↦ ⟨_, h, by simp [mul_assoc]⟩

theorem mem_deligneLusztigVariety_nonsplit {x : SpecialLinearGroup (Fin 2) k} :
    x ∈ (squareEntries k).deligneLusztigVariety (nonsplitUnipotent hω) ↔
      ∀ i, (x * base hω).1 i 0 = (x * base hω).1 i 1 ^ 2 := by
  have h : (base hω)⁻¹ * (x⁻¹ * squareEntries k x) * base hω =
      (x * base hω)⁻¹ * squareEntries k (x * base hω) * exchange := by
    rw [map_mul, squareEntries_base]
    simp [mul_assoc, exchange_mul_exchange]
  rw [MonoidHom.deligneLusztigVariety, Set.mem_ofPred_eq, MonoidHom.langMap,
    mem_nonsplitUnipotent, h]
  generalize x * base hω = y
  have hy := y.det_coe
  rw [det_fin_two] at hy
  have key : (y⁻¹ * squareEntries k y * exchange).1 =
      !![y.1 1 1 * y.1 0 1 ^ 2 - y.1 0 1 * y.1 1 1 ^ 2,
          y.1 1 1 * y.1 0 0 ^ 2 - y.1 0 1 * y.1 1 0 ^ 2;
        y.1 0 0 * y.1 1 1 ^ 2 - y.1 1 0 * y.1 0 1 ^ 2,
          y.1 0 0 * y.1 1 0 ^ 2 - y.1 1 0 * y.1 0 0 ^ 2] := by
    ext i j
    simp only [coe_mul_apply, coe_inv_eq, squareEntries_apply]
    fin_cases i <;> fin_cases j <;> simp [exchange] <;> ring
  change _ ∧ _ ∧ _ ↔ _
  rw [key, Fin.forall_fin_two]
  simp only [of_apply, cons_val_zero, cons_val_one, cons_val']
  generalize y.1 0 0 = a, y.1 0 1 = b, y.1 1 0 = c, y.1 1 1 = d at *
  constructor
  · rintro ⟨h₁, h₂, -⟩
    exact ⟨by linear_combination b ^ 2 * hy - b * h₁ - a * h₂,
      by linear_combination d ^ 2 * hy - d * h₁ - c * h₂⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨by ring, by linear_combination hy, by
      linear_combination (b ^ 2 * d - b * d ^ 2 + 1) * hy +
        (b ^ 3 * d ^ 3 - b ^ 4 * d ^ 2) * CharTwo.two_eq_zero (R := k)⟩

theorem squareEntries_iterate_base (m : ℕ) :
    (squareEntries k)^[2 * m] (base hω) = base hω := by
  ext i j
  change ((squareEntries k)^[2 * m] (base hω)).1 i j = (base hω).1 i j
  rw [squareEntries_iterate_apply]
  refine pow_four_eq ?_ m
  fin_cases i <;> fin_cases j <;> simp [base]
  · linear_combination ω * (ω - 1) * hω
  · linear_combination ω ^ 2 * (ω ^ 3 + 1) * (ω - 1) * hω

variable {α : k} (hα : α ^ 3 = 1)

/-- The diagonal matrix with the entries `α²` and `α`. -/
def diagonalPoint : SpecialLinearGroup (Fin 2) k :=
  ⟨!![α ^ 2, 0; 0, α], by rw [det_fin_two_of]; linear_combination hα⟩

/-- The points of the non-split torus over the field with two elements. -/
def torusPoint : SpecialLinearGroup (Fin 2) k :=
  base hω * diagonalPoint hα * (base hω)⁻¹

/-- The solutions `v` of `a b (a + b) = 1` with `α g v ^ 4 ^ m = v`. -/
def twisted (m : ℕ) (g : Matrix (Fin 2) (Fin 2) k) (α : k) : Set (k × k) :=
  {p | α * (g 0 0 * p.1 ^ 4 ^ m + g 0 1 * p.2 ^ 4 ^ m) = p.1 ∧
    α * (g 1 0 * p.1 ^ 4 ^ m + g 1 1 * p.2 ^ 4 ^ m) = p.2 ∧ p.1 * p.2 * (p.1 + p.2) = 1}

theorem mul_iterate_mul_torusPoint_eq_iff (g x : SpecialLinearGroup (Fin 2) k) (m : ℕ) :
    g * (squareEntries k)^[2 * m] x * torusPoint hω hα = x ↔
      g * (squareEntries k)^[2 * m] (x * base hω) * diagonalPoint hα = x * base hω := by
  rw [iterate_map_mul, squareEntries_iterate_base, torusPoint, ← mul_assoc, mul_inv_eq_iff_eq_mul]
  simp only [mul_assoc]

theorem mul_iterate_mul_diagonalPoint_eq_iff {g y : SpecialLinearGroup (Fin 2) k}
    (hg : squareEntries k g = g) (hy : ∀ i, y.1 i 0 = y.1 i 1 ^ 2) (m : ℕ) :
    g * (squareEntries k)^[2 * m] y * diagonalPoint hα = y ↔
      ∀ i, α * (g.1 i 0 * y.1 0 1 ^ 4 ^ m + g.1 i 1 * y.1 1 1 ^ 4 ^ m) = y.1 i 1 := by
  have h1 (i : Fin 2) : (g * (squareEntries k)^[2 * m] y * diagonalPoint hα).1 i 1 =
      α * (g.1 i 0 * y.1 0 1 ^ 4 ^ m + g.1 i 1 * y.1 1 1 ^ 4 ^ m) := by
    simp only [coe_mul_apply, squareEntries_iterate_apply]
    simp [diagonalPoint]
    ring
  have h0 (i : Fin 2) : (g * (squareEntries k)^[2 * m] y * diagonalPoint hα).1 i 0 =
      (α * (g.1 i 0 * y.1 0 1 ^ 4 ^ m + g.1 i 1 * y.1 1 1 ^ 4 ^ m)) ^ 2 := by
    have hg' (j : Fin 2) : g.1 i j ^ 2 = g.1 i j := by
      rw [← squareEntries_apply, hg]
    simp only [coe_mul_apply, squareEntries_iterate_apply, hy, pow_right_comm _ 2]
    simp [diagonalPoint]
    linear_combination -α ^ 2 * ((y.1 0 1 ^ 4 ^ m) ^ 2 * hg' 0 + (y.1 1 1 ^ 4 ^ m) ^ 2 * hg' 1 +
      g.1 i 0 * g.1 i 1 * y.1 0 1 ^ 4 ^ m * y.1 1 1 ^ 4 ^ m * CharTwo.two_eq_zero (R := k))
  constructor
  · intro h i
    rw [← h1, h]
  · intro h
    ext i j
    change (g * (squareEntries k)^[2 * m] y * diagonalPoint hα).1 i j = y.1 i j
    fin_cases j
    · exact (h0 i).trans ((congrArg (· ^ 2) (h i)).trans (hy i).symm)
    · exact (h1 i).trans (h i)

/-- A fixed point is given by the second column of its product with the base matrix. -/
theorem mem_and_fixed_iff {g : SpecialLinearGroup (Fin 2) k} (hg : squareEntries k g = g) (m : ℕ)
    (x : SpecialLinearGroup (Fin 2) k) :
    x ∈ (squareEntries k).deligneLusztigVariety (nonsplitUnipotent hω) ∧
        g * (squareEntries k)^[2 * m] x * torusPoint hω hα = x ↔
      (∀ i, (x * base hω).1 i 0 = (x * base hω).1 i 1 ^ 2) ∧
        ((x * base hω).1 0 1, (x * base hω).1 1 1) ∈ twisted m g.1 α := by
  rw [mem_deligneLusztigVariety_nonsplit, mul_iterate_mul_torusPoint_eq_iff]
  refine and_congr_right fun hy ↦ ?_
  rw [mul_iterate_mul_diagonalPoint_eq_iff hα hg hy, Fin.forall_fin_two]
  have hdet := (x * base hω).det_coe
  rw [det_fin_two, hy, hy] at hdet
  exact ⟨fun h ↦ ⟨h.1, h.2, by
    linear_combination hdet + (x * base hω).1 0 1 * (x * base hω).1 1 1 ^ 2 *
      CharTwo.two_eq_zero (R := k)⟩, fun h ↦ ⟨h.1, h.2.1⟩⟩

theorem deligneLusztigFixedPoints_nonsplit {g : SpecialLinearGroup (Fin 2) k}
    (hg : squareEntries k g = g) (m : ℕ) :
    deligneLusztigFixedPoints (squareEntries k) (nonsplitUnipotent hω) g (torusPoint hω hα)
      (2 * m) = (twisted m g.1 α).ncard := by
  let y (p : twisted m g.1 α) : SpecialLinearGroup (Fin 2) k :=
    ⟨!![p.1.1 ^ 2, p.1.1; p.1.2 ^ 2, p.1.2], by
      rw [det_fin_two_of]
      linear_combination p.2.2.2 - p.1.1 * p.1.2 ^ 2 * CharTwo.two_eq_zero (R := k)⟩
  rw [← Nat.card_coe_set_eq]
  refine (Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ mem_and_fixed_iff hω hα hg m x)).trans
    (Nat.card_congr
      { toFun := fun x ↦ ⟨_, x.2.2⟩
        invFun := fun p ↦ ⟨y p * (base hω)⁻¹, ?_⟩
        left_inv := fun x ↦ ?_
        right_inv := fun p ↦ ?_ })
  · rw [inv_mul_cancel_right]
    exact ⟨fun i ↦ by fin_cases i <;> rfl, p.2⟩
  · refine Subtype.ext (mul_inv_eq_of_eq_mul (Subtype.ext ?_))
    ext i j
    fin_cases j
    · fin_cases i
      · exact (x.2.1 0).symm
      · exact (x.2.1 1).symm
    · fin_cases i <;> rfl
  · refine Subtype.ext ?_
    simp only [inv_mul_cancel_right]
    rfl

theorem not_isFixedPt_nonsplitUnipotent :
    ¬Function.IsFixedPt (Subgroup.map (squareEntries k)) (nonsplitUnipotent hω) := by
  intro h
  let u : SpecialLinearGroup (Fin 2) k := ⟨!![1, 1; 0, 1], by simp⟩
  have hu : base hω * u * (base hω)⁻¹ ∈ nonsplitUnipotent hω :=
    ⟨u, ⟨by simp [u], by simp [u], by simp [u]⟩, rfl⟩
  have h1 := Subgroup.mem_map_of_mem (squareEntries k) hu
  rw [h, mem_nonsplitUnipotent, map_mul, map_mul, map_inv, squareEntries_base] at h1
  have h2 : ((base hω)⁻¹ * (base hω * exchange * squareEntries k u * (base hω * exchange)⁻¹) *
      base hω) = exchange * squareEntries k u * exchange := by
    rw [_root_.mul_inv_rev, inv_eq_of_mul_eq_one_right exchange_mul_exchange]
    simp [mul_assoc]
  rw [h2] at h1
  have h3 := h1.1
  simp only [coe_mul_apply, squareEntries_apply] at h3
  simp [exchange, u] at h3

theorem isPeriodicPt_nonsplitUnipotent [IsAlgClosed k] :
    Function.IsPeriodicPt (Subgroup.map (squareEntries k)) 2 (nonsplitUnipotent hω) := by
  have hb : squareEntries k (squareEntries k (base hω)) = base hω := squareEntries_iterate_base hω 1
  have hF (x i j) : (squareEntries k (squareEntries k x)).1 i j = x.1 i j ^ 4 :=
    squareEntries_iterate_apply x 1 i j
  change (nonsplitUnipotent hω |>.map (squareEntries k)).map (squareEntries k) = _
  rw [Subgroup.map_map]
  apply le_antisymm
  · rintro _ ⟨_, ⟨u, ⟨h0, h1, h2⟩, rfl⟩, rfl⟩
    refine ⟨squareEntries k (squareEntries k u), ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [hF, h0, zero_pow four_ne_zero]
    · rw [hF, h1, one_pow]
    · rw [hF, h2, one_pow]
    · simp [hb]
  · rintro _ ⟨u, ⟨h0, h1, h2⟩, rfl⟩
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (u.1 0 1) (n := 4) (by norm_num)
    let v : SpecialLinearGroup (Fin 2) k := ⟨!![1, s; 0, 1], by simp⟩
    have hv : squareEntries k (squareEntries k v) = u := by
      ext i j
      refine (hF v i j).trans ?_
      fin_cases i <;> fin_cases j
      · exact (one_pow 4).trans h1.symm
      · exact hs
      · exact (zero_pow four_ne_zero).trans h0.symm
      · exact (one_pow 4).trans h2.symm
    refine ⟨base hω * v * (base hω)⁻¹, ⟨v, ⟨by simp [v], by simp [v], by simp [v]⟩, rfl⟩, ?_⟩
    simp [hb, hv]

theorem minimalPeriod_nonsplitUnipotent [IsAlgClosed k] :
    Function.minimalPeriod (Subgroup.map (squareEntries k)) (nonsplitUnipotent hω) = 2 :=
  Function.minimalPeriod_eq_prime (isPeriodicPt_nonsplitUnipotent hω)
    (not_isFixedPt_nonsplitUnipotent hω)

/-- The trace of `(g, l)` from the numbers of fixed points. -/
theorem deligneLusztigTrace_nonsplit [IsAlgClosed k] {g : SpecialLinearGroup (Fin 2) k}
    (hg : squareEntries k g = g) {b c : ℤ}
    (h : ∀ m : ℕ, m ≠ 0 → ((twisted m g.1 α).ncard : ℤ) = 4 ^ m + b * (-2) ^ m + c) :
    deligneLusztigTrace (squareEntries k) (nonsplitUnipotent hω) g (torusPoint hω hα) =
      1 + b + c := by
  refine IsLefschetzNumber.lefschetzNumber_eq
    (isLefschetzNumber_of_sum Finset.univ ![4, -2, 1] ![1, b, c] ?_ (fun m hm ↦ ?_) ?_)
  · intro i _
    fin_cases i <;> norm_num
  · rw [minimalPeriod_nonsplitUnipotent, deligneLusztigFixedPoints_nonsplit hω hα hg]
    have h' := congrArg (Int.cast : ℤ → ℂ) (h m (by lia))
    push_cast at h'
    rw [h', Fin.sum_univ_three]
    simp
  · rw [Fin.sum_univ_three]
    simp

include hα in
/-- The number of points of the curve `s² + s = u³`, in one formula. -/
theorem card_points_sq [IsAlgClosed k] [DecidableEq k] {m : ℕ} (hm : m ≠ 0) :
    (Nat.card (Points m (α ^ 2)) : ℤ) = 4 ^ m + (if α = 1 then -2 else 1) * (-2) ^ m := by
  split_ifs with h
  · rw [h, one_pow, card_points_one hm]
    ring
  · rw [card_points_of_ne_one hm (by linear_combination (α ^ 3 + 1) * hα)
      fun h' ↦ h (by linear_combination hα - α * h')]
    ring

theorem deligneLusztigTrace_one [IsAlgClosed k] [DecidableEq k] :
    deligneLusztigTrace (squareEntries k) (nonsplitUnipotent hω) 1 (torusPoint hω hα) =
      if α = 1 then -3 else 0 := by
  rw [deligneLusztigTrace_nonsplit hω hα (map_one _) (b := if α = 1 then -2 else 1) (c := -2)]
  · split_ifs <;> norm_num
  · intro m hm
    have h := ncard_drinfeld_add hm hα
    have h' := card_points_sq hα hm
    have e : twisted m (1 : SpecialLinearGroup (Fin 2) k).1 α = drinfeld m α := by
      ext p
      simp [twisted, drinfeld, mem_line]
    rw [e]
    lia

variable (k) in
/-- An element of order two over the field with two elements. -/
def transvection : SpecialLinearGroup (Fin 2) k :=
  ⟨!![1, 1; 0, 1], by simp⟩

variable (k) in
/-- An element of order three over the field with two elements. -/
def rotation : SpecialLinearGroup (Fin 2) k :=
  ⟨!![0, 1; 1, 1], by simp [CharTwo.neg_eq]⟩

theorem deligneLusztigTrace_transvection [IsAlgClosed k] [DecidableEq k] :
    deligneLusztigTrace (squareEntries k) (nonsplitUnipotent hω) (transvection k)
      (torusPoint hω hα) = if α = 1 then 3 else 0 := by
  have hg : squareEntries k (transvection k) = transvection k := by
    ext i j
    refine (squareEntries_apply _ i j).trans ?_
    fin_cases i <;> fin_cases j <;> simp [transvection]
  rw [deligneLusztigTrace_nonsplit hω hα hg (b := if α = 1 then 2 else -1) (c := 0)]
  · split_ifs <;> norm_num
  · intro m hm
    have h := ncard_drinfeldSwap hm hα
    have h' := card_points_sq hα hm
    have e : twisted m (transvection k).1 α = drinfeldSwap m α := by
      ext p
      simp [twisted, drinfeldSwap, mem_line, transvection]
    rw [e]
    split_ifs at * <;> lia

theorem deligneLusztigTrace_rotation [IsAlgClosed k] [DecidableEq k] :
    deligneLusztigTrace (squareEntries k) (nonsplitUnipotent hω) (rotation k)
      (torusPoint hω hα) = if α = 1 then 0 else 3 := by
  have hg : squareEntries k (rotation k) = rotation k := by
    ext i j
    refine (squareEntries_apply _ i j).trans ?_
    fin_cases i <;> fin_cases j <;> simp [rotation]
  rw [deligneLusztigTrace_nonsplit hω hα hg (b := if α = 1 then -2 else 1) (c := 1)]
  · split_ifs <;> norm_num
  · intro m hm
    have h := ncard_drinfeldRotate hm hα
    have h' := card_points_sq hα hm
    have e : twisted m (rotation k).1 α = drinfeldRotate m α := by
      ext p
      simp [twisted, drinfeldRotate, rotation]
    rw [e]
    lia

end ComplementaryLemmas.DeligneLusztig
