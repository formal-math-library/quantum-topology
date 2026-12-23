import Canon.Lemmas.CubicCode.Box
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.Polynomial.RingDivision

/-!
# The cubic code has no strings

On the lattice `Fin 3 → ℤ` a pair `(p, q)` of finitely supported patterns of flips creates the
syndrome `p (1 + x + y + z) + q (1 + xy + yz + zx)`. If such a syndrome is supported in two boxes of
width `w` whose corners differ by more than `3 (w - 1)` in some coordinate, the part in each box is
created by flips inside that box.

The charge of the part in a box is a polynomial of degree at most `3 (w - 1)`, and translating the
box multiplies it by powers of three linear forms with different zeros. So the two charges can
only cancel when both vanish, and a syndrome of charge zero is created locally.

## Main results

* `CubicCode.exists_creator_in_box`: the splitting of a syndrome supported in two distant boxes.
-/

open MvPolynomial

namespace CubicCode

/-- The value at a site of the syndrome of a pair of patterns of flips. -/
def syndrome (p q : (Fin 3 → ℤ) → ZMod 2) (v : Fin 3 → ℤ) : ZMod 2 :=
  p v + p (v - Pi.single 0 1) + p (v - Pi.single 1 1) + p (v - Pi.single 2 1) +
    (q v + q (v - (Pi.single 0 1 + Pi.single 1 1)) + q (v - (Pi.single 1 1 + Pi.single 2 1)) +
      q (v - (Pi.single 2 1 + Pi.single 0 1)))

/-- The function on the lattice with the coefficients of a polynomial, translated to start at
`c`. -/
noncomputable def latticeCoeff (c : Fin 3 → ℤ) (P : MvPolynomial (Fin 3) (ZMod 2))
    (v : Fin 3 → ℤ) : ZMod 2 :=
  if ∀ i, c i ≤ v i then coeff (Finsupp.equivFunOnFinite.symm fun i => (v i - c i).toNat) P else 0

/-- The translated coefficients at the site `c + s`. -/
theorem latticeCoeff_add (c : Fin 3 → ℤ) (P : MvPolynomial (Fin 3) (ZMod 2)) (s : Fin 3 →₀ ℕ) :
    latticeCoeff c P (c + fun i => (s i : ℤ)) = coeff s P := by
  rw [latticeCoeff, if_pos (fun i => by simp)]
  congr 1
  ext i
  simp

/-- The translated coefficients are additive. -/
theorem latticeCoeff_add_poly (c : Fin 3 → ℤ) (P Q : MvPolynomial (Fin 3) (ZMod 2))
    (v : Fin 3 → ℤ) : latticeCoeff c (P + Q) v = latticeCoeff c P v + latticeCoeff c Q v := by
  simp only [latticeCoeff]
  split_ifs <;> simp

/-- A polynomial is determined by its translated coefficients. -/
theorem latticeCoeff_injective (c : Fin 3 → ℤ) : Function.Injective (latticeCoeff c) := by
  intro P Q h
  ext s
  rw [← latticeCoeff_add c P, h, latticeCoeff_add]

/-- A monomial translates the coefficients by its exponent. -/
theorem latticeCoeff_mul_monomial (c : Fin 3 → ℤ) (P : MvPolynomial (Fin 3) (ZMod 2))
    (α : Fin 3 →₀ ℕ) (v : Fin 3 → ℤ) :
    latticeCoeff c (P * monomial α 1) v = latticeCoeff (c + fun i => (α i : ℤ)) P v := by
  simp only [latticeCoeff, coeff_mul_monomial', mul_one]
  by_cases h : ∀ i, (c + fun i => (α i : ℤ)) i ≤ v i
  · have h' : ∀ i, c i + (α i : ℤ) ≤ v i := fun i => by simpa using h i
    rw [if_pos (show ∀ i, c i ≤ v i from fun i => by have := h' i; omega), if_pos h,
      if_pos (Finsupp.le_def.2 fun i => by have := h' i; simp; omega)]
    congr 1
    ext i
    have := h' i
    simp
    omega
  · rw [if_neg h]
    by_cases h1 : ∀ i, c i ≤ v i
    · rw [if_pos h1, if_neg]
      intro h2
      refine h fun i => ?_
      have := h1 i
      have := h2 i
      simp at *
      omega
    · rw [if_neg h1]

/-- Translating the starting point is translating the argument. -/
theorem latticeCoeff_shift (c d : Fin 3 → ℤ) (P : MvPolynomial (Fin 3) (ZMod 2))
    (v : Fin 3 → ℤ) : latticeCoeff (c + d) P v = latticeCoeff c P (v - d) := by
  simp only [latticeCoeff, Pi.add_apply, Pi.sub_apply]
  refine if_congr (forall_congr' fun i => le_sub_iff_add_le.symm) ?_ rfl
  congr 2
  funext i
  rw [sub_sub, add_comm]

/-- A variable translates the coefficients by a unit vector. -/
theorem latticeCoeff_mul_X (c : Fin 3 → ℤ) (P : MvPolynomial (Fin 3) (ZMod 2)) (i : Fin 3)
    (v : Fin 3 → ℤ) : latticeCoeff c (P * X i) v = latticeCoeff c P (v - Pi.single i 1) := by
  rw [X, latticeCoeff_mul_monomial, latticeCoeff_shift]
  congr 2
  ext j
  simp [Finsupp.single_apply, Pi.single_apply, eq_comm]

/-- The syndrome of translated coefficients is given by the two syndrome polynomials. -/
theorem syndrome_latticeCoeff (c : Fin 3 → ℤ) (P Q : MvPolynomial (Fin 3) (ZMod 2)) :
    syndrome (latticeCoeff c P) (latticeCoeff c Q) =
      latticeCoeff c (P * syndromePoly₁ + Q * syndromePoly₂) := by
  funext v
  simp only [syndrome, syndromePoly₁, syndromePoly₂, mul_add, mul_one, ← mul_assoc,
    latticeCoeff_add_poly, latticeCoeff_mul_X, sub_sub]
  rw [add_comm (Pi.single 0 1 : Fin 3 → ℤ) (Pi.single 1 1),
    add_comm (Pi.single 1 1 : Fin 3 → ℤ) (Pi.single 2 1),
    add_comm (Pi.single 2 1 : Fin 3 → ℤ) (Pi.single 0 1)]

/-- The exponents below `N` as a finite set. -/
noncomputable def exponentsBelow (N : ℕ) : Finset (Fin 3 →₀ ℕ) :=
  (Fintype.piFinset fun _ : Fin 3 => Finset.range N).map
    Finsupp.equivFunOnFinite.symm.toEmbedding

/-- The polynomial with the values of a function on the cube of side `N` with corner `c`. -/
noncomputable def cubePoly (c : Fin 3 → ℤ) (N : ℕ) (g : (Fin 3 → ℤ) → ZMod 2) :
    MvPolynomial (Fin 3) (ZMod 2) :=
  ∑ s ∈ exponentsBelow N, monomial s (g (c + fun i => (s i : ℤ)))

/-- The coefficients of the polynomial of a function on a cube. -/
theorem coeff_cubePoly (c : Fin 3 → ℤ) (N : ℕ) (g : (Fin 3 → ℤ) → ZMod 2) (s : Fin 3 →₀ ℕ) :
    coeff s (cubePoly c N g) = if ∀ i, s i < N then g (c + fun i => (s i : ℤ)) else 0 := by
  classical
  simp only [cubePoly, coeff_sum, coeff_monomial, Finset.sum_ite_eq']
  refine if_congr ?_ rfl rfl
  simp [exponentsBelow, Finset.mem_map_equiv, Fintype.mem_piFinset]

/-- The polynomial of a function on a cube lies in that cube. -/
theorem cubePoly_mem_cube (c : Fin 3 → ℤ) (N : ℕ) (g : (Fin 3 → ℤ) → ZMod 2) :
    cubePoly c N g ∈ cube N := by
  rw [mem_cube]
  intro s hs
  rw [mem_support_iff, coeff_cubePoly] at hs
  by_contra h
  rw [if_neg h] at hs
  exact hs rfl

/-- The translated coefficients of the polynomial of a function are that function on the cube. -/
theorem latticeCoeff_cubePoly (c : Fin 3 → ℤ) (N : ℕ) (g : (Fin 3 → ℤ) → ZMod 2)
    (v : Fin 3 → ℤ) :
    latticeCoeff c (cubePoly c N g) v = if ∀ i, c i ≤ v i ∧ v i < c i + N then g v else 0 := by
  rw [latticeCoeff]
  by_cases h : ∀ i, c i ≤ v i
  · have h' : ∀ i, c i ≤ v i := h
    rw [if_pos h, coeff_cubePoly]
    refine if_congr (forall_congr' fun i => ?_) (congrArg g (funext fun i => ?_)) rfl
    · have := h' i
      simp
      omega
    · have := h' i
      simp
      omega
  · rw [if_neg h, if_neg fun h' => h fun i => (h' i).1]

/-- The translated coefficients of a polynomial in a cube vanish outside that cube. -/
theorem mem_box_of_latticeCoeff_ne_zero {c : Fin 3 → ℤ} {N : ℕ}
    {P : MvPolynomial (Fin 3) (ZMod 2)} (hP : P ∈ cube N) {v : Fin 3 → ℤ}
    (h : latticeCoeff c P v ≠ 0) (i : Fin 3) : c i ≤ v i ∧ v i < c i + N := by
  rw [latticeCoeff] at h
  split_ifs at h with h1
  · have h2 := mem_cube.1 hP _ (mem_support_iff.2 h) i
    have := h1 i
    simp at h2
    omega
  · exact absurd rfl h

section Charge

variable {K : Type*} [Field K] [Algebra (ZMod 2) K] {ω : K}

/-- A polynomial in the cube of side `w` has charge of degree at most `3 (w - 1)`. -/
theorem natDegree_charge_le (ω : K) {w : ℕ} {e : MvPolynomial (Fin 3) (ZMod 2)}
    (he : e ∈ cube w) : (charge ω e).natDegree ≤ 3 * (w - 1) := by
  rw [e.as_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
  have hX : ∀ i, (charge ω (X i)).natDegree ≤ 1 := by
    intro i
    fin_cases i
    · show (charge ω (X 0)).natDegree ≤ 1
      rw [charge_X_zero]
      compute_degree
    · show (charge ω (X 1)).natDegree ≤ 1
      rw [charge_X_one]
      exact Polynomial.natDegree_X_le
    · show (charge ω (X 2)).natDegree ≤ 1
      rw [charge_X_two]
      compute_degree
  rw [monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _), map_prod,
    ← algebraMap_eq, AlgHom.commutes, Polynomial.algebraMap_apply]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  have hb : ∀ i, ((charge ω) (X i ^ s i)).natDegree ≤ w - 1 := by
    intro i
    rw [map_pow]
    refine Polynomial.natDegree_pow_le.trans ?_
    have := mem_cube.1 he s hs i
    calc s i * (charge ω (X i)).natDegree ≤ s i * 1 := Nat.mul_le_mul_left _ (hX i)
      _ ≤ w - 1 := by omega
  exact (Finset.sum_le_card_nsmul _ _ _ fun i _ => hb i).trans (by simp)

variable (hω : ω ^ 2 + ω + 1 = 0)
include hω

/-- The charge of a monomial factors into powers of linear forms with zeros `ω`, `0`, `ω²`. -/
theorem charge_monomial_eq (α : Fin 3 →₀ ℕ) :
    charge ω (monomial α 1) =
      Polynomial.C (ω ^ α 0 * (ω ^ 2) ^ α 2) * ((Polynomial.X - Polynomial.C ω) ^ α 0 *
        (Polynomial.X - Polynomial.C 0) ^ α 1 *
        (Polynomial.X - Polynomial.C (ω ^ 2)) ^ α 2) := by
  have h2 := polynomial_two_eq_zero (K := K)
  have hC : (Polynomial.C ω) ^ 3 = 1 := by rw [← map_pow, omega_cube hω, map_one]
  have h0 : charge ω (X 0) = Polynomial.C ω * (Polynomial.X - Polynomial.C ω) := by
    rw [charge_X_zero, map_pow]
    linear_combination (Polynomial.C ω) ^ 2 * h2
  have h1 : charge ω (X 2) =
      Polynomial.C (ω ^ 2) * (Polynomial.X - Polynomial.C (ω ^ 2)) := by
    rw [charge_X_two, map_pow]
    linear_combination Polynomial.C ω * hC + Polynomial.C ω * h2
  rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _), map_prod]
  simp only [Fin.prod_univ_three, map_pow, h0, h1, charge_X_one, map_mul, mul_pow, map_zero,
    sub_zero]
  ring

/-- The charge of a monomial is not zero. -/
theorem charge_monomial_ne_zero (α : Fin 3 →₀ ℕ) : charge ω (monomial α 1) ≠ 0 := by
  rw [charge_monomial_eq hω]
  have := omega_ne_zero hω
  refine mul_ne_zero ?_ (mul_ne_zero (mul_ne_zero ?_ ?_) ?_)
  · rw [Ne, Polynomial.C_eq_zero]
    positivity
  all_goals exact pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)

/-- The multiplicity of the zero belonging to a variable in the charge of a monomial is the
exponent of that variable. -/
theorem rootMultiplicity_charge_monomial (α : Fin 3 →₀ ℕ) (i : Fin 3) :
    (charge ω (monomial α 1)).rootMultiplicity (![ω, 0, ω ^ 2] i) = α i := by
  classical
  have h0 := omega_ne_zero hω
  have hne : ω ≠ ω ^ 2 := fun h => omega_ne_one hω (mul_left_cancel₀ h0 (by rw [← sq, ← h, mul_one]))
  rw [charge_monomial_eq hω]
  have hX : ∀ r : K, Polynomial.X - Polynomial.C r ≠ 0 := Polynomial.X_sub_C_ne_zero
  have hc : Polynomial.C (ω ^ α 0 * (ω ^ 2) ^ α 2) ≠ 0 := by
    rw [Ne, Polynomial.C_eq_zero]
    exact mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ (pow_ne_zero _ h0))
  have hp : ∀ (r : K) n, (Polynomial.X - Polynomial.C r) ^ n ≠ 0 := fun r n =>
    pow_ne_zero _ (hX r)
  have hz : ∀ (r x : K) (n : ℕ), x ≠ r →
      ((Polynomial.X - Polynomial.C r) ^ n).rootMultiplicity x = 0 := fun r x n hxr =>
    Polynomial.rootMultiplicity_eq_zero (by
      simp only [Polynomial.IsRoot.def, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
      exact pow_ne_zero _ (sub_ne_zero.2 hxr))
  have hmul := fun x => congrArg id
    ((Polynomial.rootMultiplicity_mul (x := x)
      (mul_ne_zero hc (mul_ne_zero (mul_ne_zero (hp ω (α 0)) (hp 0 (α 1))) (hp (ω ^ 2) (α 2))))))
  simp only [id_eq] at hmul
  rw [hmul, Polynomial.rootMultiplicity_C, Polynomial.rootMultiplicity_mul
    (mul_ne_zero (mul_ne_zero (hp _ _) (hp _ _)) (hp _ _)),
    Polynomial.rootMultiplicity_mul (mul_ne_zero (hp _ _) (hp _ _))]
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val, Polynomial.rootMultiplicity_X_sub_C_pow,
      hz 0 ω _ h0, hz (ω ^ 2) ω _ hne, zero_add, add_zero]
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val, Polynomial.rootMultiplicity_X_sub_C_pow,
      hz ω 0 _ h0.symm, hz (ω ^ 2) 0 _ (pow_ne_zero 2 h0).symm, zero_add, add_zero]
  · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val,
      Polynomial.rootMultiplicity_X_sub_C_pow, hz ω (ω ^ 2) _ hne.symm,
      hz 0 (ω ^ 2) _ (pow_ne_zero 2 h0), zero_add, add_zero]

/-- Charges of two small cubes that are far apart can only cancel if both vanish. -/
theorem charge_eq_zero_of_far {w : ℕ} {e₁ e₂ : MvPolynomial (Fin 3) (ZMod 2)} (h₁ : e₁ ∈ cube w)
    (h₂ : e₂ ∈ cube w) {α β : Fin 3 →₀ ℕ} {i : Fin 3}
    (hfar : α i + 3 * (w - 1) < β i ∨ β i + 3 * (w - 1) < α i)
    (h : charge ω (e₁ * monomial α 1 + e₂ * monomial β 1) = 0) : charge ω e₁ = 0 := by
  by_contra hne
  rw [map_add, map_mul, map_mul] at h
  have hA := charge_monomial_ne_zero hω α
  have hB := charge_monomial_ne_zero hω β
  have he₂ : charge ω e₂ ≠ 0 := fun h0 => by
    rw [h0, zero_mul, add_zero] at h
    exact mul_ne_zero hne hA h
  have heq : charge ω e₁ * charge ω (monomial α 1) = charge ω e₂ * charge ω (monomial β 1) := by
    linear_combination h - (charge ω e₂ * charge ω (monomial β 1)) *
      polynomial_two_eq_zero (K := K)
  have hm := congrArg (Polynomial.rootMultiplicity (![ω, 0, ω ^ 2] i)) heq
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hne hA),
    Polynomial.rootMultiplicity_mul (mul_ne_zero he₂ hB), rootMultiplicity_charge_monomial hω,
    rootMultiplicity_charge_monomial hω] at hm
  have hd : ∀ e ∈ cube w,
      (charge ω e).rootMultiplicity (![ω, 0, ω ^ 2] i) ≤ 3 * (w - 1) := by
    intro e he
    classical
    exact le_trans (by rw [← Polynomial.count_roots]; exact Multiset.count_le_card _ _)
      ((Polynomial.card_roots' _).trans (natDegree_charge_le ω he))
  have := hd e₁ h₁
  have := hd e₂ h₂
  omega

end Charge

/-- If the syndrome of a finitely supported pair of patterns vanishes outside two boxes of width
`w` whose corners differ by more than `3 (w - 1)` in some coordinate, then its part in the first
box is the syndrome of a pair of patterns supported in that box. -/
theorem exists_creator_in_box {p q : (Fin 3 → ℤ) → ZMod 2} (hp : p.support.Finite)
    (hq : q.support.Finite) (w : ℕ) (a b : Fin 3 → ℤ)
    (hsupp : ∀ v, syndrome p q v ≠ 0 →
      (∀ i, a i ≤ v i ∧ v i < a i + w) ∨ ∀ i, b i ≤ v i ∧ v i < b i + w)
    {i : Fin 3} (hfar : 3 * (w - 1) < (a i - b i).natAbs) :
    ∃ p' q' : (Fin 3 → ℤ) → ZMod 2,
      (∀ v, p' v ≠ 0 → ∀ j, a j ≤ v j ∧ v j < a j + w) ∧
      (∀ v, q' v ≠ 0 → ∀ j, a j ≤ v j ∧ v j < a j + w) ∧
      ∀ v, syndrome p' q' v =
        if ∀ j, a j ≤ v j ∧ v j < a j + w then syndrome p q v else 0 := by
  classical
  have : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  obtain ⟨ω, hω⟩ := exists_cubeRoot (K := GaloisField 2 2) (by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 2 two_ne_zero]
    norm_num)
  set T : Finset (Fin 3 → ℤ) := hp.toFinset ∪ hq.toFinset ∪ {a, b} with hT
  set R : ℕ := T.sup fun v => Finset.univ.sup fun j => (v j).natAbs
  have hR : ∀ v ∈ T, ∀ j, (v j).natAbs ≤ R := fun v hv j =>
    (Finset.le_sup (f := fun j => (v j).natAbs) (Finset.mem_univ j)).trans
      (Finset.le_sup (f := fun v => Finset.univ.sup fun j => (v j).natAbs) hv)
  set c : Fin 3 → ℤ := fun _ => -(R : ℤ) with hc
  set α : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => (a j + R).toNat with hαd
  set β : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => (b j + R).toNat with hβd
  have ha := hR a (by simp [hT])
  have hb := hR b (by simp [hT])
  have hα : (c + fun j => (α j : ℤ)) = a := funext fun j => by
    have := ha j
    simp [hc, hαd]
    omega
  have hβ : (c + fun j => (β j : ℤ)) = b := funext fun j => by
    have := hb j
    simp [hc, hβd]
    omega
  set P := cubePoly c (2 * R + 1) p
  set Q := cubePoly c (2 * R + 1) q
  have hcov : ∀ (g : (Fin 3 → ℤ) → ZMod 2), (∀ v, g v ≠ 0 → v ∈ T) →
      latticeCoeff c (cubePoly c (2 * R + 1) g) = g := by
    intro g hg
    funext v
    rw [latticeCoeff_cubePoly]
    split_ifs with h
    · rfl
    · by_contra hne
      refine h fun j => ?_
      have := hR v (hg v (Ne.symm hne)) j
      simp only [hc]
      push_cast
      omega
  have hPc : latticeCoeff c P = p := hcov p fun v hv => by simp [hT, hv]
  have hQc : latticeCoeff c Q = q := hcov q fun v hv => by simp [hT, hv]
  set inA : (Fin 3 → ℤ) → Prop := fun v => ∀ j, a j ≤ v j ∧ v j < a j + w
  set e₁ := cubePoly a w (syndrome p q)
  set e₂ := cubePoly b w fun v => if inA v then 0 else syndrome p q v
  have hsum : P * syndromePoly₁ + Q * syndromePoly₂ = e₁ * monomial α 1 + e₂ * monomial β 1 := by
    refine latticeCoeff_injective c (funext fun v => ?_)
    rw [← syndrome_latticeCoeff, hPc, hQc, latticeCoeff_add_poly, latticeCoeff_mul_monomial,
      latticeCoeff_mul_monomial, hα, hβ, latticeCoeff_cubePoly, latticeCoeff_cubePoly]
    by_cases h : inA v
    · rw [if_pos h, if_pos h, ite_self, add_zero]
    · rw [if_neg h, if_neg h, zero_add]
      split_ifs with h'
      · rfl
      · by_contra hne
        exact (hsupp v hne).elim h h'
  have hcharge : charge ω e₁ = 0 := by
    refine charge_eq_zero_of_far hω (e₂ := e₂) (cubePoly_mem_cube _ _ _) (cubePoly_mem_cube _ _ _)
      (α := α) (β := β) (i := i) ?_ ?_
    · have h1 := congrFun hα i
      have h2 := congrFun hβ i
      simp only [Pi.add_apply] at h1 h2
      omega
    · rw [← hsum]
      exact charge_eq_zero_of_mem hω (mem_syndromeIdeal.2 ⟨P, Q, rfl⟩)
  obtain ⟨p', hp', q', hq', hpq⟩ : ∃ p' ∈ cube w, ∃ q' ∈ cube w,
      p' * syndromePoly₁ + q' * syndromePoly₂ = e₁ := by
    rcases w with _ | m
    · refine ⟨0, zero_mem _, 0, zero_mem _, ?_⟩
      rw [zero_mul, zero_mul, add_zero]
      ext s
      rw [coeff_zero, coeff_cubePoly, if_neg fun h => Nat.not_lt_zero _ (h 0)]
    · obtain ⟨p', hp', q', hq', hpq⟩ :=
        exists_mem_cube_of_charge_eq_zero hω (cubePoly_mem_cube a (m + 1) _) hcharge
      have hmono : cube m ≤ cube (m + 1) := restrictSupport_mono _ fun s hs j =>
        (hs j).trans (Nat.lt_succ_self m)
      exact ⟨p', hmono hp', q', hmono hq', hpq⟩
  refine ⟨latticeCoeff a p', latticeCoeff a q', fun v h => mem_box_of_latticeCoeff_ne_zero hp' h,
    fun v h => mem_box_of_latticeCoeff_ne_zero hq' h, fun v => ?_⟩
  rw [syndrome_latticeCoeff, hpq, latticeCoeff_cubePoly]

end CubicCode
