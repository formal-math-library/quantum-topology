/-
Joint eigenvectors of the Y and the intertwiners of the T.
-/
import Canon.Lemmas.DAHA.TypeA.Stable.IntertwinerWords

/-!
# Intertwiners

A joint eigenvector `f` of the `Y` with eigenvalues `z` gives, for each `j`, one with `z j` and
`z (j + 1)` exchanged.  Along a tail on which the `T` act by `v` the composite of these is a
combination of `T_(n-1) ⋯ T_p f` and `T_(n-1)⁻¹ ⋯ T_p⁻¹ f`.

## Main definitions

* `DAHA.TypeA.IsEigen`: the joint eigenvectors.
* `DAHA.TypeA.moveSlot`: a sequence with the entry at `p` moved to `p + k`.

## Main results

* `DAHA.TypeA.IsEigen.intertwine`: the intertwiner.
* `DAHA.TypeA.isEigen_combination`: the composite along a tail.
-/

noncomputable section

namespace DAHA.TypeA

variable {K : Type*} [Field K] {n : ℕ} {q e v : Kˣ}

/-- A joint eigenvector of the `Y` with `Y_(i+1)` acting by `z i`, for `e = 1`. -/
def IsEigen (q v : Kˣ) (z : ℕ → K) (f : Laurent K n) : Prop :=
  ∀ i ≤ n, scaledRep n q 1 v (y i : (ScaledAlgebra n q 1 v)ˣ) f = z i • f

/-- The sequence with the entry at `p` moved to `p + k`. -/
def moveSlot {α : Type*} (z : ℕ → α) (p k : ℕ) : ℕ → α := fun i =>
  if i < p then z i else if i < p + k then z (i + 1) else if i = p + k then z p else z i

/-- The action of the element `T_(i+1)`. -/
theorem polynomialRep_tUnit_apply (i : ℕ) (f : Laurent K n) :
    scaledRep n q e v (tUnit i : (ScaledAlgebra n q e v)ˣ) f = (heckeUnit (n := n) v i).val f :=
  LinearMap.congr_fun (congrArg Units.val ((polynomialRep_units n q e v).2.2 i)) f

/-- The action of the element `T_(i+1)⁻¹`. -/
theorem polynomialRep_tUnit_inv_apply (i : ℕ) (f : Laurent K n) :
    scaledRep n q e v (↑(tUnit i : (ScaledAlgebra n q e v)ˣ)⁻¹) f =
      ((heckeUnit (n := n) v i)⁻¹).val f :=
  LinearMap.congr_fun (congrArg (fun u => (u⁻¹).val) ((polynomialRep_units n q e v).2.2 i)) f

/-- The element `T⁻¹` is `T - (v - v⁻¹)`. -/
theorem heckeUnit_apply_eq_inv_add {i : ℕ} (hi : i < n) (f : Laurent K n) :
    (heckeUnit (n := n) v i).val f =
      ((heckeUnit (n := n) v i)⁻¹).val f + ((v : K) - ↑v⁻¹) • f := by
  rw [heckeUnit_inv_apply v hi, heckeUnit_apply v hi, sub_add_cancel]

/-- Operators of letters that are not neighbours commute. -/
theorem heckeUnit_commute {i j : ℕ} (h : i + 1 < j) (hj : j < n) :
    Commute (heckeUnit (n := n) v i) (heckeUnit v j) :=
  (operator_rels (n := n) (1 : Kˣ) 1 v).far i j h hj

/-- The `Y` on `T g`. -/
theorem polynomialRep_y_heckeUnit {j : ℕ} (hj : j < n) (g : Laurent K n) :
    scaledRep n q e v (y j : (ScaledAlgebra n q e v)ˣ) ((heckeUnit v j).val g) =
        (heckeUnit v j).val (scaledRep n q e v (y (j + 1) : (ScaledAlgebra n q e v)ˣ) g) +
          ((v : K) - ↑v⁻¹) • scaledRep n q e v (y j : (ScaledAlgebra n q e v)ˣ) g ∧
      scaledRep n q e v (y (j + 1) : (ScaledAlgebra n q e v)ˣ) ((heckeUnit v j).val g) =
        (heckeUnit v j).val (scaledRep n q e v (y j : (ScaledAlgebra n q e v)ˣ) g) -
          ((v : K) - ↑v⁻¹) • scaledRep n q e v (y j : (ScaledAlgebra n q e v)ˣ) g := by
  set T := heckeUnit (n := n) v j
  set Y := scaledRep n q e v (y j : (ScaledAlgebra n q e v)ˣ)
  set Y' := scaledRep n q e v (y (j + 1) : (ScaledAlgebra n q e v)ˣ)
  have hY : ∀ h : Laurent K n, Y' h = (T⁻¹).val (Y ((T⁻¹).val h)) := fun h => by
    simp only [Y, Y', T, y, Units.val_mul, map_mul, Module.End.mul_apply,
      polynomialRep_tUnit_inv_apply]
  have hTY : ∀ h : Laurent K n, T.val (Y' (T.val h)) = Y h := fun h => by
    rw [hY, ← Module.End.mul_apply, Units.mul_inv, Module.End.one_apply,
      ← Module.End.mul_apply (T⁻¹).val, Units.inv_mul, Module.End.one_apply]
  have hinv : (T⁻¹).val (T.val g) = g := by
    rw [← Module.End.mul_apply, Units.inv_mul, Module.End.one_apply]
  refine ⟨?_, ?_⟩
  · rw [← hTY (T.val g), heckeUnit_apply_eq_inv_add hj (T.val g), hinv, map_add, map_add,
      map_smul, map_smul, hTY]
  · rw [hY, hinv, eq_sub_iff_add_eq, heckeUnit_apply_eq_inv_add hj]

/-- The `Y` on `T g` for the other indices. -/
theorem polynomialRep_y_heckeUnit_of_ne {i j : ℕ} (hj : j < n) (hi : i ≤ n) (h1 : i ≠ j)
    (h2 : i ≠ j + 1) (g : Laurent K n) :
    scaledRep n q e v (y i : (ScaledAlgebra n q e v)ˣ) ((heckeUnit v j).val g) =
      (heckeUnit v j).val (scaledRep n q e v (y i : (ScaledAlgebra n q e v)ˣ) g) := by
  simp only [← polynomialRep_tUnit_apply (q := q) (e := e), ← Module.End.mul_apply, ← map_mul]
  rw [(commute_tUnit_y hj hi h1 h2).eq]

namespace IsEigen

variable {z z' : ℕ → K} {f : Laurent K n}

/-- A multiple of an eigenvector is one. -/
theorem smul (hf : IsEigen q v z f) (c : K) : IsEigen q v z (c • f) := fun i hi => by
  rw [map_smul, hf i hi, smul_comm]

/-- Only the first `N` eigenvalues matter. -/
theorem congr (hf : IsEigen q v z f) (h : ∀ i ≤ n, z i = z' i) : IsEigen q v z' f := fun i hi => by
  rw [hf i hi, h i hi]

/-- A nonzero factor can be taken away. -/
theorem of_smul {c : K} (hc : c ≠ 0) (hf : IsEigen q v z (c • f)) : IsEigen q v z f := by
  have h := hf.smul c⁻¹
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h

/-- The intertwiner exchanges two neighbouring eigenvalues. -/
theorem intertwine (hf : IsEigen q v z f) {j : ℕ} (hj : j < n) :
    IsEigen q v (fun i => z (Equiv.swap j (j + 1) i))
      ((z (j + 1) - z j) • (heckeUnit v j).val f + (((v : K) - ↑v⁻¹) * z j) • f) := by
  intro i hi
  obtain ⟨h0, h1⟩ := polynomialRep_y_heckeUnit (q := q) (e := 1) (v := v) hj f
  simp only [hf j hj.le, hf (j + 1) hj, map_smul] at h0 h1
  rcases eq_or_ne i j with rfl | hij
  · simp only [Equiv.swap_apply_left, map_add, map_smul, h0, hf i hi]
    match_scalars <;> ring
  rcases eq_or_ne i (j + 1) with rfl | hij'
  · simp only [Equiv.swap_apply_right, map_add, map_smul, h1, hf (j + 1) hi]
    match_scalars <;> ring
  · simp only [Equiv.swap_apply_of_ne_of_ne hij hij', map_add, map_smul,
      polynomialRep_y_heckeUnit_of_ne hj hi hij hij', hf i hi]
    module

end IsEigen

section Chain

variable {p : ℕ} {f : Laurent K n} (hT : ∀ j, p < j → j < n →
  (heckeUnit (n := n) v j).val f = (v : K) • f)
include hT

/-- The products `T_(p+k-1) ⋯ T_p` and `T_(p+k-1)⁻¹ ⋯ T_p⁻¹` on an element with a tail. -/
theorem heckeUnit_chain (k : ℕ) :
    (∀ j, p + k < j → j < n →
      (heckeUnit (n := n) v j).val
          ((Words.down (fun i => heckeUnit v (p + i)) k).val f) =
        (v : K) • (Words.down (fun i => heckeUnit v (p + i)) k).val f ∧
      (heckeUnit (n := n) v j).val
          (((Words.up (fun i => heckeUnit v (p + i)) k)⁻¹).val f) =
        (v : K) • ((Words.up (fun i => heckeUnit v (p + i)) k)⁻¹).val f) ∧
    (p + k < n → (heckeUnit (n := n) v (p + k)).val
        ((Words.down (fun i => heckeUnit v (p + i)) k).val f -
          ((Words.up (fun i => heckeUnit v (p + i)) k)⁻¹).val f) =
      (v : K) • ((Words.down (fun i => heckeUnit v (p + i)) k).val f -
          ((Words.up (fun i => heckeUnit v (p + i)) k)⁻¹).val f)) := by
  induction k with
  | zero => exact ⟨fun j h1 h2 => by simp [Words.down, Words.up, hT j h1 h2], by
      simp [Words.down, Words.up]⟩
  | succ k ih =>
    obtain ⟨ih, ih'⟩ := ih
    simp only [Words.down, Words.up, mul_inv_rev, Units.val_mul, Module.End.mul_apply]
    set u := (Words.down (fun i => heckeUnit (n := n) v (p + i)) k).val f
    set w := ((Words.up (fun i => heckeUnit (n := n) v (p + i)) k)⁻¹).val f
    set T := heckeUnit (n := n) v (p + k)
    refine ⟨fun j h1 h2 => ?_, fun h => ?_⟩
    · have hc : Commute (heckeUnit (n := n) v j) T :=
        (heckeUnit_commute (v := v) (by omega) h2).symm
      obtain ⟨hu, hw⟩ := ih j (by omega) h2
      constructor <;> rw [← Module.End.mul_apply, ← Units.val_mul]
      · rw [hc.eq, Units.val_mul, Module.End.mul_apply, hu, map_smul]
      · rw [hc.inv_right.eq, Units.val_mul, Module.End.mul_apply, hw, map_smul]
    · have hkey : T.val u - (T⁻¹).val w = (v : K) • u - (↑v⁻¹ : K) • w := by
        have e2 := ih' (by omega)
        rw [map_sub, heckeUnit_apply_eq_inv_add (by omega) w] at e2
        linear_combination (norm := module) e2
      obtain ⟨hu, hw⟩ := ih (p + (k + 1)) (by omega) h
      rw [hkey, map_sub, map_smul, map_smul, hu, hw]
      module

/-- The combination of the two products of length `k` is a joint eigenvector with the eigenvalue
at `p` moved to `p + k`. -/
theorem isEigen_combination {z : ℕ → K} (hf : IsEigen q v z f)
    (hz : ∀ j, p < j → j ≤ n → z j = ((v ^ ((n : ℤ) + 2 * p + 2 - 2 * j) : Kˣ) : K))
    (ha : ∀ m : ℤ, z p ≠ ((v ^ m : Kˣ) : K)) {k : ℕ} (hk : p + k ≤ n) :
    IsEigen q v (moveSlot z p k)
      (((v ^ ((n : ℤ) + 2 - 2 * k) : Kˣ) : K) •
          (Words.down (fun i => heckeUnit v (p + i)) k).val f -
        z p • ((Words.up (fun i => heckeUnit v (p + i)) k)⁻¹).val f) := by
  induction k with
  | zero =>
    refine IsEigen.congr ?_ (z := z) fun i _ => ?_
    · simpa [Words.down, Words.up, ← sub_smul] using hf.smul _
    · unfold moveSlot
      split_ifs <;> first | rfl | omega | simp_all
  | succ k ih =>
    obtain ⟨-, h'⟩ := heckeUnit_chain hT k
    have ih := ih (by omega)
    set T := heckeUnit (n := n) v (p + k)
    set u := (Words.down (fun i => heckeUnit (n := n) v (p + i)) k).val f
    set w := ((Words.up (fun i => heckeUnit (n := n) v (p + i)) k)⁻¹).val f
    set b := ((v ^ ((n : ℤ) + 2 - 2 * k) : Kˣ) : K) with hb
    set b' := ((v ^ ((n : ℤ) + 2 - 2 * (k + 1 : ℕ)) : Kˣ) : K) with hb'
    have hbb : b = (v : K) ^ 2 * b' := by
      rw [hb, hb', ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast v 2, ← zpow_add]
      congr 2
      push_cast
      ring
    have hd : (moveSlot z p k) (p + k) = z p := by
      unfold moveSlot; split_ifs <;> first | rfl | omega
    have hd' : (moveSlot z p k) (p + k + 1) = b' := by
      rw [moveSlot, if_neg (by omega), if_neg (by omega), if_neg (by omega),
        hz (p + k + 1) (by omega) (by omega), hb']
      congr 2
      push_cast
      ring
    have h := ih.intertwine (show p + k < n by omega)
    rw [hd, hd'] at h
    simp only [Words.down, Words.up, mul_inv_rev, Units.val_mul, Module.End.mul_apply]
    refine IsEigen.of_smul (c := b - z p) (sub_ne_zero.2 fun e' => ha _ e'.symm) ?_
    refine IsEigen.congr ?_ (z := fun i => moveSlot z p k (Equiv.swap (p + k) (p + k + 1) i))
      fun i _ => ?_
    · refine cast (congrArg (IsEigen q v _) ?_) h
      have e1 := h' (by omega)
      rw [map_sub, heckeUnit_apply_eq_inv_add (show p + k < n by omega) w] at e1
      rw [map_sub, map_smul, map_smul, heckeUnit_apply_eq_inv_add (show p + k < n by omega) w,
        show T.val u = (v : K) • (u - w) + (T⁻¹).val w + ((v : K) - ↑v⁻¹) • w by
          linear_combination (norm := module) e1, hbb]
      simp only [Units.val_inv_eq_inv_val]
      match_scalars <;> field_simp <;> ring
    · simp only [moveSlot, Equiv.swap_apply_def]
      split_ifs <;> first | rfl | omega | congr 1; omega

end Chain

end DAHA.TypeA
