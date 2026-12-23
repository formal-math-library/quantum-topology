import Canon.Lemmas.Complexity.NumberField.Frac
import Canon.Lemmas.Complexity.PolyTime.ListOps
import Canon.Lemmas.Complexity.PolyTime.NatSub

/-!
# Arithmetic of a number field in polynomial time

The operations on fractions of coordinate vectors with integer entries (`Complexity.Frac`) are
computed in polynomial time, and so are the sum and the product of a list of fractions and the
power of a fraction with an exponent given in unary.

No common factor is removed from a fraction, so the natural numbers of a long sum or product
grow; they stay of polynomial size because each operation multiplies the mass of a fraction at
most by a constant times the mass of the other one (`Complexity.PolyTime.foldl_of_measure`).
-/

namespace Complexity

open PCode

variable {n : ℕ} {α β γ : Type} [PCode α] [PCode β] [PCode γ]

/-! ### The operations -/

/-- The sum of two families of integers computed in polynomial time. -/
@[fun_prop]
theorem PolyTime.intVecAdd {f g : α → IntVec n} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => IntVec.add (f a) (g a) := by
  unfold IntVec.add
  fun_prop

/-- The opposite of a family of integers computed in polynomial time. -/
@[fun_prop]
theorem PolyTime.intVecNeg {f : α → IntVec n} (hf : PolyTime f) :
    PolyTime fun a => IntVec.neg (f a) := by
  unfold IntVec.neg
  fun_prop

/-- The family with one entry computed in polynomial time. -/
@[fun_prop]
theorem PolyTime.intVecSingle (i₀ : Fin n) {p : α → ℕ × ℕ} (hp : PolyTime p) :
    PolyTime fun a => IntVec.single i₀ (p a) := by
  unfold IntVec.single
  refine PolyTime.pi fun i => ?_
  by_cases h : i = i₀
  · simpa [h] using hp
  · simpa [h] using polyTime_const (α := α) ((0, 0) : ℕ × ℕ)

/-- The product along a table of two families of integers computed in polynomial time. -/
@[fun_prop]
theorem PolyTime.intVecMul (T : MulTable n) {f g : α → IntVec n} (hf : PolyTime f)
    (hg : PolyTime g) : PolyTime fun a => IntVec.mul T (f a) (g a) := by
  unfold IntVec.mul
  fun_prop

/-- The product of two fractions computed in polynomial time. -/
@[fun_prop]
theorem PolyTime.fracMul (T : MulTable n) {f g : α → Frac n} (hf : PolyTime f)
    (hg : PolyTime g) : PolyTime fun a => Frac.mul T (f a) (g a) := by
  unfold Frac.mul
  fun_prop

/-- The sum of two fractions computed in polynomial time. -/
@[fun_prop]
theorem PolyTime.fracAdd (T : MulTable n) {f g : α → Frac n} (hf : PolyTime f)
    (hg : PolyTime g) : PolyTime fun a => Frac.add T (f a) (g a) := by
  unfold Frac.add
  fun_prop

/-- The opposite of a fraction computed in polynomial time. -/
@[fun_prop]
theorem PolyTime.fracNeg {f : α → Frac n} (hf : PolyTime f) :
    PolyTime fun a => Frac.neg (f a) := by
  unfold Frac.neg
  fun_prop

/-- The sum of the absolute values of a family of integers computed in polynomial time. -/
@[fun_prop]
theorem PolyTime.intVecAbsSum {f : α → IntVec n} (hf : PolyTime f) :
    PolyTime fun a => IntVec.absSum (f a) := by
  unfold IntVec.absSum
  fun_prop

/-- The inverse of a fraction computed in polynomial time. -/
@[fun_prop]
theorem PolyTime.fracInv (i₀ : Fin n) {f : α → Frac n} (hf : PolyTime f) :
    PolyTime fun a => Frac.inv i₀ (f a) := by
  unfold Frac.inv
  have h : PolyTime fun a => decide (IntVec.absSum (f a).1 = 0) :=
    PolyTime.natEq (by fun_prop) (polyTime_const 0)
  fun_prop

/-- The fraction of a natural number computed in polynomial time. -/
@[fun_prop]
theorem PolyTime.fracOfNat (i₀ : Fin n) {k : α → ℕ} (hk : PolyTime k) :
    PolyTime fun a => Frac.ofNat i₀ (k a) := by
  unfold Frac.ofNat
  fun_prop

/-- The fraction of a family of integers computed in polynomial time. -/
@[fun_prop]
theorem PolyTime.fracOfIntVec (T : MulTable n) (i₀ : Fin n) {f : α → IntVec n}
    (hf : PolyTime f) : PolyTime fun a => Frac.ofIntVec T i₀ (f a) := by
  unfold Frac.ofIntVec
  fun_prop

/-! ### Sizes and masses -/

/-- One more than the mass of a family of integers is at most two to the size of its code. -/
theorem IntVec.mass_add_one_le (a : IntVec n) : IntVec.mass a + 1 ≤ 2 ^ size a := by
  have key : ∀ s : Finset (Fin n),
      ∑ i ∈ s, ((a i).1 + (a i).2) + 1 ≤ 2 ^ ∑ i ∈ s, (size (a i) + 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, pow_add]
      have h₁ : (a i).1 + (a i).2 + 1 ≤ 2 ^ (size (a i) + 1) := by
        have e₁ := Nat.lt_size_self (a i).1
        have e₂ := Nat.lt_size_self (a i).2
        rw [size_prod, size_nat, size_nat, pow_succ, pow_add]
        have e₃ : 1 ≤ 2 ^ (a i).1.size := Nat.one_le_two_pow
        have e₄ : 1 ≤ 2 ^ (a i).2.size := Nat.one_le_two_pow
        nlinarith
      have h₂ : ∀ u v : ℕ, u + v + 1 ≤ (u + 1) * (v + 1) := fun u v => by
        nlinarith [Nat.zero_le (u * v)]
      exact (h₂ _ _).trans (Nat.mul_le_mul h₁ ih)
  rw [size_pi]
  exact key Finset.univ

/-- The size of the mass of a fraction is at most one more than the size of its code. -/
theorem Frac.size_mass_le (x : Frac n) : size (Frac.mass x) ≤ size x + 1 := by
  rw [size_nat, Nat.size_le, size_prod, pow_succ, pow_add]
  have h₁ := IntVec.mass_add_one_le x.1
  have h₂ := IntVec.mass_add_one_le x.2
  change IntVec.mass x.1 + IntVec.mass x.2 + 1 < _
  nlinarith

/-- The size of the code of a fraction is at most a constant times the size of its mass, plus a
constant. -/
theorem Frac.size_le_mass (x : Frac n) : size x ≤ 4 * n * size (Frac.mass x) + 2 * n := by
  have key : ∀ a : IntVec n, IntVec.mass a ≤ Frac.mass x →
      size a ≤ 2 * n * size (Frac.mass x) + n := by
    intro a ha
    rw [size_pi]
    have h : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        size (a i) + 1 ≤ 2 * size (Frac.mass x) + 1 := by
      intro i _
      have e := IntVec.add_le_mass a i
      have e₁ : size (a i).1 ≤ size (Frac.mass x) := by
        rw [size_nat, size_nat]
        exact Nat.size_le_size (by omega)
      have e₂ : size (a i).2 ≤ size (Frac.mass x) := by
        rw [size_nat, size_nat]
        exact Nat.size_le_size (by omega)
      rw [size_prod]
      omega
    refine (Finset.sum_le_sum h).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have h₁ := key x.1 (by change _ ≤ IntVec.mass x.1 + IntVec.mass x.2 + 1; omega)
  have h₂ := key x.2 (by change _ ≤ IntVec.mass x.1 + IntVec.mass x.2 + 1; omega)
  rw [size_prod]
  have e : 4 * n * size (Frac.mass x) =
      2 * n * size (Frac.mass x) + 2 * n * size (Frac.mass x) := by
    ring
  omega

/-! ### Folds with a measure -/

/-- **The left fold of a list whose steps multiply a measure.** Let `μ` be a measure of the
values, a natural number whose size bounds the size of the value and is bounded by it, up to
constants. If `f`, as a function of the parameter, the value and a member, the first value
`init` and the list `l` are computed in polynomial time, and each step of the fold multiplies
the measure at most by a number `w` of polynomial size, then the fold is computed in polynomial
time. -/
theorem PolyTime.foldl_of_measure {f : γ → β → α → β} {init : γ → β} {l : γ → List α}
    (hf : PolyTime fun p : γ × β × α => f p.1 p.2.1 p.2.2) (hinit : PolyTime init)
    (hl : PolyTime l) (μ : β → ℕ) (k₁ k₂ : ℕ) (hμ : ∀ b, size b ≤ k₁ * size (μ b) + k₂)
    (hμ' : ∀ b, size (μ b) ≤ size b + k₂) (w : γ → α → ℕ) (r : Polynomial ℕ)
    (hw : ∀ c, ∀ a ∈ l c, size (w c a) ≤ r.eval (size c))
    (hstep : ∀ c b, ∀ a ∈ l c, μ (f c b a) ≤ μ b * w c a) :
    PolyTime fun c => (l c).foldl (f c) (init c) := by
  obtain ⟨ql, hql⟩ := hl.size_le
  obtain ⟨qi, hqi⟩ := hinit.size_le
  refine PolyTime.foldl hf hinit hl
    (Polynomial.C k₁ * (qi + Polynomial.C k₂ + ql * r) + Polynomial.C k₂) fun c i _ => ?_
  have key : ∀ l' : List α, (∀ a ∈ l', a ∈ l c) → ∀ b,
      size (μ (l'.foldl (f c) b)) ≤ size (μ b) + l'.length * r.eval (size c) := by
    intro l'
    induction l' with
    | nil => intro _ b; simp
    | cons a l' ih =>
      intro hmem b
      rw [List.foldl_cons, List.length_cons]
      have h₁ := ih (fun a' ha' => hmem a' (List.mem_cons_of_mem _ ha')) (f c b a)
      have h₂ : size (μ (f c b a)) ≤ size (μ b) + r.eval (size c) := by
        have e₁ : size (μ (f c b a)) ≤ size (μ b * w c a) := by
          rw [size_nat, size_nat]
          exact Nat.size_le_size (hstep c b a (hmem a List.mem_cons_self))
        exact e₁.trans ((size_mul_le _ _).trans
          (Nat.add_le_add_left (hw c a (hmem a List.mem_cons_self)) _))
      have h₃ : (l'.length + 1) * r.eval (size c) =
          l'.length * r.eval (size c) + r.eval (size c) := by ring
      omega
  have h₁ := key ((l c).take i) (fun a ha => List.mem_of_mem_take ha) (init c)
  have h₂ : ((l c).take i).length ≤ ql.eval (size c) :=
    (List.length_take_le' i (l c)).trans ((length_le_size (l c)).trans (hql c))
  have h₃ := Nat.mul_le_mul_right (r.eval (size c)) h₂
  have h₄ := (hμ' (init c)).trans (Nat.add_le_add_right (hqi c) k₂)
  have h₅ := hμ (((l c).take i).foldl (f c) (init c))
  have h₆ : size (μ (((l c).take i).foldl (f c) (init c))) ≤
      qi.eval (size c) + k₂ + ql.eval (size c) * r.eval (size c) := by omega
  have h₇ := Nat.mul_le_mul_left k₁ h₆
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  omega

/-- A fold over a list of fractions whose step multiplies the masses at most by a constant is
computed in polynomial time. -/
theorem PolyTime.fracFoldl {op : Frac n → Frac n → Frac n} (κ : ℕ)
    (hop : PolyTime fun p : Frac n × Frac n => op p.1 p.2)
    (hmass : ∀ x y, Frac.mass (op x y) ≤ κ * (Frac.mass x * Frac.mass y))
    {init : γ → Frac n} {l : γ → List (Frac n)} (hinit : PolyTime init) (hl : PolyTime l) :
    PolyTime fun c => (l c).foldl op (init c) := by
  obtain ⟨ql, hql⟩ := hl.size_le
  refine PolyTime.foldl_of_measure (f := fun _ => op) (by fun_prop) hinit hl Frac.mass
    (4 * n) (2 * n + 1) (fun x => (Frac.size_le_mass x).trans (by omega))
    (fun x => (Frac.size_mass_le x).trans (by omega)) (fun _ a => κ * Frac.mass a)
    (Polynomial.C (size κ + 1) + ql) (fun c a ha => ?_) fun c x a _ => ?_
  · have h₁ := size_mul_le κ (Frac.mass a)
    have h₂ := Frac.size_mass_le a
    have h₃ := (size_le_of_mem ha).trans (hql c)
    simp only [Polynomial.eval_add, Polynomial.eval_C]
    omega
  · exact (hmass x a).trans (le_of_eq (by ring))

end Complexity
