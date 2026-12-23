/-
The dual Coxeter numbers of all types of simple Lie algebras.
-/
import Canon.Lemmas.ComplementaryLemmas.CartanDatum.GreatestRoot
import Canon.Lemmas.FurtherNotions.FusionRing.NormTwo
import Canon.Lemmas.RootSystem.E8Highest
import Canon.Lemmas.RootSystem.Highest
import Canon.Lemmas.RootSystem.HighestLong
import Canon.Lemmas.RootSystem.TypeAHighest
import Canon.Lemmas.RootSystem.TypeB.Roots

/-!
# The table of the dual Coxeter numbers

The dual Coxeter number of a Cartan datum depends on its Cartan matrix alone.  For the types `C_n`,
`D_n`, `E₆`, `E₇`, `F₄` the highest root is found as the root of greatest length with a dominant
weight, and the dual Coxeter number is read off it.

## Main results

* `ComplementaryLemmas.CartanDatum.dualCoxeterNumber_eq_of_cartan_eq`
* `ComplementaryLemmas.CartanDatum.dualCoxeterNumber_typeC`, `dualCoxeterNumber_typeD`
-/

namespace ComplementaryLemmas.CartanDatum

open QuantumGroup QuantumGroup.CartanDatum QuantumGroup.CartanDatum.FiniteTypes

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- In an indecomposable datum of finite type a root with a dominant weight that is at least as long
as every simple root is the highest root. -/
theorem highestRoot_eq_of_toWeight_nonneg (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    {β : I → ℤ} (hβ : β ∈ C.roots) (hlong : ∀ i, 2 * (C.d i : ℤ) ≤ C.rootNorm β)
    (hdom : ∀ i, 0 ≤ C.toWeight β i) : C.highestRoot = β := by
  have hθ := hC.isGreatest_highestRoot hind
  have h0 : 0 ≤ C.highestRoot - β := sub_nonneg.2 (hθ.2 hβ)
  have h1 := C.form_nonneg h0 hdom
  obtain ⟨i, hi⟩ := C.exists_rootNorm_eq_of_mem_roots hθ.1
  have h2 := C.rootNorm_add (C.highestRoot - β) β
  rw [sub_add_cancel, hi] at h2
  have h3 := hC.rootNorm_nonneg (C.highestRoot - β)
  have h4 := hlong i
  exact sub_eq_zero.1 (hC.eq_zero_of_rootNorm_eq_zero (by omega))

/-- **The dual Coxeter number depends on the Cartan matrix alone**: two Cartan data with the same
Cartan matrix have the same dual Coxeter number, whatever their symmetrizers. -/
theorem dualCoxeterNumber_eq_of_cartan_eq {C' : CartanDatum I} (h : C'.cartan = C.cartan) :
    C'.dualCoxeterNumber = C.dualCoxeterNumber := by
  have hs : C'.simpleRoot = C.simpleRoot := funext fun i => funext fun j => congrFun₂ h j i
  have hw : C'.toWeight = C.toWeight := funext fun β => by rw [toWeight, toWeight, hs]
  have hi : C'.IsSimpleReflection = C.IsSimpleReflection := funext₂ fun β γ => by
    rw [IsSimpleReflection, IsSimpleReflection, hw]
  have hr : C'.roots = C.roots := by rw [roots, roots, hi]
  have hθ : C'.highestRoot = C.highestRoot := by rw [highestRoot, highestRoot, hr]
  rw [dualCoxeterNumber, dualCoxeterNumber, hθ]
  by_cases hex : ∃ θ, IsGreatest C.roots θ
  · have hind := (exists_isGreatest_roots_iff.1 hex).1
    obtain ⟨i₀⟩ := hind.1
    have hd : ∀ i, (C'.d i₀ : ℤ) * C.d i = C.d i₀ * C'.d i := fun i => by
      exact_mod_cast (mul_comm _ _).trans
        (hind.d_mul_eq C'.d (fun i j => by rw [← h]; exact C'.symm i j) i i₀)
    have hform : ∀ β x, (C'.d i₀ : ℤ) * C.form β x = C.d i₀ * C'.form β x := fun β x => by
      simp only [form, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by linear_combination β i * x i * hd i
    have h0 : (0 : ℤ) < C.d i₀ := by exact_mod_cast C.d_pos i₀
    have h0' : (0 : ℤ) < C'.d i₀ := by exact_mod_cast C'.d_pos i₀
    rw [corootPairing, corootPairing, rootNorm, rootNorm, hw, ← Int.mul_ediv_mul_of_pos _ _ h0,
      ← Int.mul_ediv_mul_of_pos (2 * C.form _ _) _ h0', hform, mul_left_comm, ← hform,
      mul_left_comm]
    rfl
  · have h0 : C.highestRoot = 0 := greatestRoot_eq_zero hex
    rw [h0, corootPairing, corootPairing, form_zero_left, form_zero_left, mul_zero, Int.zero_ediv,
      Int.zero_ediv]

/-! ### Coordinates -/

/-- The sum of the values `f i` at the standard basis vectors `ε_i`. -/
theorem sum_mul_stdVec {n : ℕ} (f : ℕ → ℤ) (a : Fin n) :
    ∑ i : Fin n, f i * stdVec i.val a = f a := by
  rw [Finset.sum_eq_single a (fun i _ hi => ?_) (by simp)]
  · simp [stdVec]
  · rw [stdVec, if_neg fun h => hi (Fin.ext h.symm), mul_zero]

/-- The sum of the values `f i` at the standard basis vectors `ε_(i+1)`. -/
theorem sum_mul_stdVec_succ {n : ℕ} (f : ℕ → ℤ) (a : Fin n) :
    ∑ i : Fin n, f i * stdVec (i.val + 1) a = if a.val = 0 then 0 else f (a - 1) := by
  split_ifs with ha
  · exact Finset.sum_eq_zero fun i _ => by rw [stdVec, if_neg (by omega), mul_zero]
  · rw [Finset.sum_eq_single ⟨a - 1, by omega⟩ (fun i _ hi => ?_) (by simp)]
    · rw [stdVec, if_pos (by simp only; omega), mul_one]
    · rw [stdVec, if_neg fun h => hi (Fin.ext (by simp only; omega)), mul_zero]

/-! ### Type `C` -/

/-- The coefficients of the long root `2 ε_k` of type `C_n`. -/
def longRoot (n k : ℕ) (i : Fin n) : ℤ :=
  if i.val + 1 = n then 1 else if k ≤ i.val then 2 else 0

/-- The coordinates of the long root `2 ε_k`. -/
theorem sum_longRoot {n k : ℕ} (hk : k < n) (a : Fin n) :
    ∑ i, longRoot n k i * coordC n a i = 2 * stdVec k a := by
  have h1 := sum_mul_stdVec (fun i => if k ≤ i then 2 else 0) a
  have h2 := sum_mul_stdVec_succ (fun i => if k ≤ i ∧ i + 1 ≠ n then 2 else 0) a
  have h3 : ∀ i : Fin n, longRoot n k i * coordC n a i =
      (if k ≤ i.val then 2 else 0) * stdVec i.val a -
        (if k ≤ i.val ∧ i.val + 1 ≠ n then 2 else 0) * stdVec (i.val + 1) a := fun i => by
    have h4 : i.val + 1 = n → stdVec (i.val + 1) a = 0 := fun h => if_neg (by omega)
    by_cases hi : i.val + 1 = n
    · rw [longRoot, if_pos hi, coordC, if_pos hi, h4 hi, if_pos (by omega)]
      ring
    · simp [longRoot, coordC, hi, mul_sub]
  rw [Finset.sum_congr rfl fun i _ => h3 i, Finset.sum_sub_distrib, h1, h2]
  simp only [stdVec]
  split_ifs <;> omega

/-- The pairings of the long root `2 ε_k` with the simple coroots. -/
theorem d_mul_toWeight_longRoot {n k : ℕ} (hk : k < n) (i : Fin n) :
    ((typeC n).d i : ℤ) * (typeC n).toWeight (longRoot n k) i = 2 * coordC n ⟨k, hk⟩ i := by
  have h1 : ((typeC n).d i : ℤ) * (typeC n).toWeight (longRoot n k) i =
      ∑ a, coordC n a i * ∑ j, longRoot n k j * coordC n a j := by
    rw [toWeight_apply, Finset.mul_sum]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_left_comm, show ((typeC n).d i : ℤ) * (typeC n).cartan i j = _ from coordC_form n i j,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [h1, Finset.sum_congr rfl fun a _ => by rw [sum_longRoot hk a],
    Finset.sum_eq_single ⟨k, hk⟩ (fun a _ ha => ?_) (by simp)]
  · simp [stdVec, mul_comm]
  · rw [stdVec, if_neg fun h => ha (Fin.ext h), mul_zero, mul_zero]

/-- The long roots `2 ε_k` are roots. -/
theorem longRoot_mem_roots {n : ℕ} (m : ℕ) (hm : m < n) :
    longRoot n (n - 1 - m) ∈ (typeC n).roots := by
  induction m with
  | zero =>
    have h : longRoot n (n - 1 - 0) = Pi.single ⟨n - 1, by omega⟩ 1 := funext fun i => by
      rw [longRoot, Pi.single_apply]
      simp only [Fin.ext_iff]
      split_ifs <;> omega
    rw [h]
    exact (typeC n).single_mem_roots _
  | succ m ih =>
    have hk : n - 1 - (m + 1) < n := by omega
    have h := d_mul_toWeight_longRoot (n := n) (k := n - 1 - m) (by omega) ⟨n - 1 - (m + 1), hk⟩
    have hd : ((typeC n).d ⟨n - 1 - (m + 1), hk⟩ : ℤ) = 1 := by
      show ((if n - 1 - (m + 1) + 1 = n then 2 else 1 : ℕ) : ℤ) = 1
      rw [if_neg (by omega)]
      rfl
    have h2 : coordC n ⟨n - 1 - m, by omega⟩ ⟨n - 1 - (m + 1), hk⟩ = -1 := by
      simp only [coordC, stdVec]
      split_ifs <;> omega
    rw [hd, one_mul, h2] at h
    convert (typeC n).rootReflection_mem_roots ⟨n - 1 - (m + 1), hk⟩ (ih (by omega)) using 1
    funext i
    simp only [rootReflection, h, Pi.sub_apply, Pi.smul_apply, Pi.single_apply, Fin.ext_iff,
      longRoot, smul_eq_mul]
    split_ifs <;> omega

/-- The highest root of type `C_n`, `n ≥ 2`, is `2 ε_0`, of square length `4`. -/
theorem highestRoot_typeC (n : ℕ) : (typeC (n + 2)).highestRoot = longRoot (n + 2) 0 ∧
    (typeC (n + 2)).rootNorm (longRoot (n + 2) 0) = 4 := by
  have hmem := longRoot_mem_roots (n := n + 2) (n + 1) (by omega)
  rw [show n + 2 - 1 - (n + 1) = 0 by omega] at hmem
  have hw : ∀ i, ((typeC (n + 2)).d i : ℤ) * (typeC (n + 2)).toWeight (longRoot (n + 2) 0) i =
      if i = 0 then 2 else 0 := fun i => by
    rw [d_mul_toWeight_longRoot (Nat.succ_pos (n + 1))]
    simp only [coordC, stdVec, Fin.ext_iff, Fin.val_zero]
    split_ifs <;> first | contradiction | omega
  have hn : (typeC (n + 2)).rootNorm (longRoot (n + 2) 0) = 4 := by
    rw [rootNorm, form, Finset.sum_congr rfl fun i _ => by rw [hw i]]
    simp [longRoot]
  refine ⟨highestRoot_eq_of_toWeight_nonneg (isFiniteType_typeC _)
    (isIndecomposable_of_cartan_eq_B (CartanMatrix.C_transpose _)) hmem (fun i => ?_) fun i => ?_, hn⟩
  · rw [hn]
    simp only [typeC]
    split_ifs <;> omega
  · refine nonneg_of_mul_nonneg_right (a := ((typeC (n + 2)).d i : ℤ)) ?_ ?_
    · rw [hw]
      split_ifs <;> omega
    · exact_mod_cast (typeC (n + 2)).d_pos i

/-- The dual Coxeter number of type `C_n` is `n + 1`. -/
theorem dualCoxeterNumber_typeC (n : ℕ) : (typeC (n + 2)).dualCoxeterNumber = n + 3 := by
  obtain ⟨h, hn⟩ := highestRoot_typeC n
  have hf : (typeC (n + 2)).form (longRoot (n + 2) 0) (typeC (n + 2)).rho = 2 * (n + 2) := by
    have h1 : ∀ i : Fin (n + 2),
        longRoot (n + 2) 0 i * ((typeC (n + 2)).d i * (typeC (n + 2)).rho i) = 2 := fun i => by
      simp only [longRoot, typeC, rho]
      split_ifs <;> omega
    rw [form, Finset.sum_congr rfl fun i _ => h1 i]
    simp [mul_comm]
  rw [dualCoxeterNumber, h, corootPairing, hn, hf]
  omega

/-! ### Type `D` -/

/-- The coefficients of the root `ε_0 + ε_1` of type `D_n`. -/
def topRoot (n : ℕ) (i : Fin n) : ℤ :=
  if i.val = 0 ∨ n ≤ i.val + 2 then 1 else 2

/-- The coordinates of the root `ε_0 + ε_1`. -/
theorem sum_topRoot (n : ℕ) (a : Fin (n + 4)) :
    ∑ i, topRoot (n + 4) i * coordD (n + 4) a i = stdVec 0 a + stdVec 1 a := by
  have h1 := sum_mul_stdVec (fun i => if i = 0 ∨ n + 4 ≤ i + 2 then 1 else 2) a
  have h2 := sum_mul_stdVec_succ (fun i => if i = 0 ∨ n + 4 ≤ i + 2 then 1 else 2) a
  have h3 : ∑ i : Fin (n + 4), (if i.val + 1 = n + 4 then stdVec (n + 2) a else 0) =
      stdVec (n + 2) a := by
    rw [Finset.sum_eq_single (Fin.last (n + 3)) (fun i _ hi => if_neg fun h => hi (Fin.ext (by
      simp only [Fin.val_last]; omega))) (by simp)]
    simp
  have h4 : ∀ i : Fin (n + 4), topRoot (n + 4) i * coordD (n + 4) a i =
      (if i.val = 0 ∨ n + 4 ≤ i.val + 2 then 1 else 2) * stdVec i.val a -
        (if i.val = 0 ∨ n + 4 ≤ i.val + 2 then 1 else 2) * stdVec (i.val + 1) a +
        (if i.val + 1 = n + 4 then stdVec (n + 2) a else 0) := fun i => by
    have h5 : i.val + 1 = n + 4 → stdVec (i.val + 1) a = 0 := fun h => if_neg (by omega)
    by_cases hi : i.val + 1 = n + 4
    · rw [topRoot, if_pos (.inr (by omega)), coordD, if_pos hi, h5 hi, if_pos hi,
        show n + 4 - 1 = i.val by omega]
      simp only [show n + 4 - 2 = n + 2 by omega]
      ring
    · rw [topRoot, coordD, if_neg hi, if_neg hi]
      ring
  rw [Finset.sum_congr rfl fun i _ => h4 i, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2,
    h3]
  simp only [stdVec]
  split_ifs <;> first | contradiction | omega

/-- The weight of the root `ε_0 + ε_1` is the second fundamental weight. -/
theorem toWeight_topRoot (n : ℕ) (i : Fin (n + 4)) :
    (typeD (n + 4)).toWeight (topRoot (n + 4)) i = if i.val = 1 then 1 else 0 := by
  have h1 : (typeD (n + 4)).toWeight (topRoot (n + 4)) i =
      ∑ a, coordD (n + 4) a i * ∑ j, topRoot (n + 4) j * coordD (n + 4) a j := by
    rw [toWeight_apply]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (typeD (n + 4)).cartan i j = _ from coordD_form (n + 2) i j, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [h1, Finset.sum_congr rfl fun a _ => by rw [sum_topRoot, mul_add], Finset.sum_add_distrib,
    Finset.sum_eq_single ⟨0, by omega⟩ (fun a _ ha => ?_) (by simp),
    Finset.sum_eq_single ⟨1, by omega⟩ (fun a _ ha => ?_) (by simp)]
  · simp only [coordD, stdVec]
    split_ifs <;> first | contradiction | omega
  · rw [stdVec, if_neg (fun h => ha (Fin.ext h)), mul_zero]
  · rw [stdVec, if_neg (fun h => ha (Fin.ext h)), mul_zero]

/-- The highest root of type `D_n`, `n ≥ 4`, is `ε_0 + ε_1`, of square length `2`. -/
theorem highestRoot_typeD (n : ℕ) : (typeD (n + 4)).highestRoot = topRoot (n + 4) ∧
    (typeD (n + 4)).rootNorm (topRoot (n + 4)) = 2 := by
  have hC := isFiniteType_typeD (n + 2)
  have hn : (typeD (n + 4)).rootNorm (topRoot (n + 4)) = 2 := by
    rw [rootNorm, form, Finset.sum_eq_single ⟨1, by omega⟩ (fun i _ hi => ?_) (by simp)]
    · rw [toWeight_topRoot]
      simp [topRoot, typeD, ofSymm]
    · rw [toWeight_topRoot, if_neg (fun h => hi (Fin.ext h)), mul_zero, mul_zero]
  refine ⟨highestRoot_eq_of_toWeight_nonneg hC (isIndecomposable_of_cartan_eq_D rfl)
    (FurtherNotions.FusionRing.mem_shortRoots_of_rootNorm_eq_two hC hn).1 (fun i => ?_) fun i => ?_, hn⟩
  · rw [hn]
    exact le_of_eq (mul_one 2)
  · rw [toWeight_topRoot]
    split_ifs <;> simp

/-- The dual Coxeter number of type `D_n`, `n ≥ 4`, is `2 n - 2`. -/
theorem dualCoxeterNumber_typeD (n : ℕ) : (typeD (n + 4)).dualCoxeterNumber = 2 * n + 6 := by
  obtain ⟨h, hn⟩ := highestRoot_typeD n
  have hf : (typeD (n + 4)).form (topRoot (n + 4)) (typeD (n + 4)).rho = 2 * n + 5 := by
    have h1 : ∀ i : Fin (n + 1), topRoot (n + 4) i.castSucc.castSucc.succ = 2 := fun i =>
      if_neg (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)
    have h2 : topRoot (n + 4) 0 = 1 := if_pos (.inl rfl)
    have h3 : topRoot (n + 4) (Fin.last (n + 1)).castSucc.succ = 1 := if_pos (.inr (by simp))
    have h4 : topRoot (n + 4) (Fin.last (n + 2)).succ = 1 := if_pos (.inr (by simp))
    have h5 : ∀ i, topRoot (n + 4) i * ((typeD (n + 4)).d i * (typeD (n + 4)).rho i) =
        topRoot (n + 4) i := fun i => by simp [typeD, ofSymm, rho]
    rw [form, Finset.sum_congr rfl fun i _ => h5 i, Fin.sum_univ_succ, Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc, Finset.sum_congr rfl fun i _ => h1 i, h2, h3, h4]
    simp
    ring
  rw [dualCoxeterNumber, h, corootPairing, hn, hf]
  omega

/-! ### The types `E₆`, `E₇` and `F₄` -/

/-- The highest root and the dual Coxeter number of type `E₆`. -/
theorem dualCoxeterNumber_typeE6 :
    typeE6.highestRoot = ![1, 2, 2, 3, 2, 1] ∧ typeE6.dualCoxeterNumber = 12 := by
  have hn : typeE6.rootNorm ![1, 2, 2, 3, 2, 1] = 2 := by decide
  have h : typeE6.highestRoot = ![1, 2, 2, 3, 2, 1] :=
    highestRoot_eq_of_toWeight_nonneg isFiniteType_typeE6 (isIndecomposable_of_cartan_eq_E₆ rfl)
      (FurtherNotions.FusionRing.mem_shortRoots_of_rootNorm_eq_two isFiniteType_typeE6 hn).1
      (by decide) (by decide)
  refine ⟨h, ?_⟩
  rw [dualCoxeterNumber, h]
  decide

/-- The highest root and the dual Coxeter number of type `E₇`. -/
theorem dualCoxeterNumber_typeE7 :
    typeE7.highestRoot = ![2, 2, 3, 4, 3, 2, 1] ∧ typeE7.dualCoxeterNumber = 18 := by
  have hn : typeE7.rootNorm ![2, 2, 3, 4, 3, 2, 1] = 2 := by decide
  have h : typeE7.highestRoot = ![2, 2, 3, 4, 3, 2, 1] :=
    highestRoot_eq_of_toWeight_nonneg isFiniteType_typeE7 (isIndecomposable_of_cartan_eq_E₇ rfl)
      (FurtherNotions.FusionRing.mem_shortRoots_of_rootNorm_eq_two isFiniteType_typeE7 hn).1
      (by decide) (by decide)
  refine ⟨h, ?_⟩
  rw [dualCoxeterNumber, h]
  decide

/-- The highest root and the dual Coxeter number of type `F₄`; the first two simple roots are
short. -/
theorem dualCoxeterNumber_typeF4 :
    typeF4.highestRoot = ![2, 4, 3, 2] ∧ typeF4.dualCoxeterNumber = 9 := by
  have hr : typeF4.rootOfWord ([3, 2, 1, 2, 3, 0, 1], 2) = ![2, 4, 3, 2] := by decide
  have h : typeF4.highestRoot = ![2, 4, 3, 2] :=
    highestRoot_eq_of_toWeight_nonneg isFiniteType_typeF4 (isIndecomposable_of_cartan_eq_F₄ rfl)
      (hr ▸ typeF4.rootOfWord_mem_roots _) (by decide) (by decide)
  refine ⟨h, ?_⟩
  rw [dualCoxeterNumber, h]
  decide

end ComplementaryLemmas.CartanDatum
