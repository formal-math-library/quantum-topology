/-
Independence of ordered products from a vacuum vector.
-/
import Canon.Lemmas.EllipticHall.Difference.Newton
import Canon.Lemmas.EllipticHall.Difference.Separation
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer

/-!
# Modules with a vacuum vector

Let elements `P x` of an algebra over `ℚ(s, v)` satisfy the bracket and act on a module with a
vector that is an eigenvector of all `P (0, n)`, on which the `P (± m, ± 1)` satisfy Newton's
recursion, and with a linear form that is multiplicative on horizontal products.  At `v = s^(-N)`
all values of the form are those of the difference operators in `N` variables, so the ordered
products of the `P x` act independently.

## Main results

* `EllipticHall.Difference.linearIndependent_prod_of_vacuum`: independence of ordered products.
* `EllipticHall.Difference.linearIndependent_vacuum`: independence of the horizontal products
  applied to the vacuum.
-/

noncomputable section

namespace EllipticHall.Difference

open AddMonoidAlgebra

/-- The ring `ℚ[X₀, X₁]`. -/
abbrev Coeff : Type := MvPolynomial (Fin 2) ℚ

/-- The variable of the rational functions in one variable, as a unit. -/
def ratX : (RatFunc ℚ)ˣ :=
  Units.mk0 RatFunc.X RatFunc.X_ne_zero

/-- The specialisation `X₀ ↦ X`, `X₁ ↦ X^(-N)`. -/
def specialise (N : ℕ) : Coeff →ₐ[ℚ] RatFunc ℚ :=
  MvPolynomial.aeval ![(ratX : RatFunc ℚ), ((ratX ^ (-(N : ℤ)) : (RatFunc ℚ)ˣ) : RatFunc ℚ)]

/-- The variable has infinite order. -/
theorem ratX_zpow_ne_one {n : ℤ} (hn : n ≠ 0) : ratX ^ n ≠ 1 := by
  intro h
  have key : ∀ k : ℕ, 0 < k → ratX ^ (k : ℤ) ≠ 1 := by
    intro k hk hk1
    rw [zpow_natCast] at hk1
    have h1 : algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X ^ k) =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) 1 := by
      rw [map_pow, map_one, RatFunc.algebraMap_X]
      simpa [ratX] using congrArg Units.val hk1
    have h2 := congrArg Polynomial.natDegree (RatFunc.algebraMap_injective ℚ h1)
    simp at h2
    omega
  rcases lt_or_gt_of_ne hn with hlt | hlt
  · exact key n.natAbs (by omega) (by rw [show (n.natAbs : ℤ) = -n by omega, zpow_neg, h, inv_one])
  · exact key n.natAbs (by omega) (by rw [show (n.natAbs : ℤ) = n by omega, h])

/-- A non-zero polynomial survives all specialisations of high index. -/
theorem exists_forall_specialise_ne_zero {p : Coeff} (hp : p ≠ 0) :
    ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → specialise N p ≠ 0 := by
  classical
  set D := p.totalDegree
  refine ⟨D + 1, fun N hN h => hp ?_⟩
  set e : (Fin 2 →₀ ℕ) → ℕ := fun d => d 0 + N * (D - d 1)
  have hdeg : ∀ d ∈ p.support, d 0 + d 1 ≤ D := fun d hd =>
    (by simp [Finsupp.sum_fintype, Fin.sum_univ_two] :
      d 0 + d 1 = d.sum fun _ k => k).le.trans (MvPolynomial.le_totalDegree hd)
  have hinj : ∀ d ∈ p.support, ∀ d' ∈ p.support, e d = e d' → d = d' := by
    intro d hd d' hd' he
    have h0 := hdeg d hd
    have h0' := hdeg d' hd'
    have hq : D - d 1 = D - d' 1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have := Nat.mul_le_mul_left N hlt
        simp only [e, Nat.succ_eq_add_one, mul_add, mul_one] at he this
        omega
      · have := Nat.mul_le_mul_left N hlt
        simp only [e, Nat.succ_eq_add_one, mul_add, mul_one] at he this
        omega
    ext i
    fin_cases i
    · simp only [e, hq] at he
      simpa using he
    · simp
      omega
  have hq : ∑ d ∈ p.support, Polynomial.monomial (e d) (p.coeff d) = 0 := by
    apply RatFunc.algebraMap_injective ℚ
    rw [map_sum, map_zero]
    have h1 : ((ratX ^ ((N * D : ℕ) : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) * specialise N p = 0 := by
      rw [h, mul_zero]
    refine Eq.trans ?_ h1
    rw [specialise, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_X,
      mul_left_comm]
    congr 1
    · exact (IsScalarTower.algebraMap_apply ℚ (Polynomial ℚ) (RatFunc ℚ) _).symm
    · simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        coe_zpow_pow, e]
      conv_lhs => arg 1; change ((ratX : (RatFunc ℚ)ˣ) : RatFunc ℚ)
      rw [show ∀ k : ℕ, ((ratX : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ k =
        ((ratX ^ (k : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) from fun k => by simp]
      simp only [← Units.val_mul, ← Units.val_pow_eq_pow_val, zpow_natCast]
      simp only [← zpow_natCast, ← zpow_add]
      congr 2
      have := hdeg d hd
      push_cast [Nat.cast_sub (show d 1 ≤ D by omega)]
      ring
  refine MvPolynomial.ext _ _ fun d => ?_
  rw [MvPolynomial.coeff_zero]
  by_cases hd : d ∈ p.support
  · have hc := congrArg (fun P : Polynomial ℚ => P.coeff (e d)) hq
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single d] at hc
    · simpa using hc
    · exact fun d' hd' hne => if_neg fun he => hne (hinj d' hd' d hd he)
    · simp
  · exact MvPolynomial.notMem_support_iff.1 hd

variable {K : Type*} [Field K] [Algebra Coeff K]

/-- The element `a` of `ℚ(X₀, X₁)` has the value `b` at the specialisation: it is a fraction whose
denominator does not vanish there. -/
def Specialises (N : ℕ) (a : K) (b : RatFunc ℚ) : Prop :=
  ∃ p q : Coeff, specialise N q ≠ 0 ∧ a * algebraMap Coeff K q = algebraMap Coeff K p ∧
    b * specialise N q = specialise N p

variable {N : ℕ}

/-- Polynomials specialise to their values. -/
theorem specialises_algebraMap (p : Coeff) :
    Specialises N (algebraMap Coeff K p) (specialise N p) :=
  ⟨p, 1, by simp, by simp, by simp⟩

/-- Specialisation respects sums. -/
theorem Specialises.add {a a' : K} {b b' : RatFunc ℚ} (h : Specialises N a b)
    (h' : Specialises N a' b') : Specialises N (a + a') (b + b') := by
  obtain ⟨p, q, hq, ha, hb⟩ := h
  obtain ⟨p', q', hq', ha', hb'⟩ := h'
  refine ⟨p * q' + p' * q, q * q', by simp [hq, hq'], ?_, ?_⟩
  · simp only [map_mul, map_add, ← ha, ← ha']; ring
  · simp only [map_mul, map_add, ← hb, ← hb']; ring

/-- Specialisation respects products. -/
theorem Specialises.mul {a a' : K} {b b' : RatFunc ℚ} (h : Specialises N a b)
    (h' : Specialises N a' b') : Specialises N (a * a') (b * b') := by
  obtain ⟨p, q, hq, ha, hb⟩ := h
  obtain ⟨p', q', hq', ha', hb'⟩ := h'
  refine ⟨p * p', q * q', by simp [hq, hq'], ?_, ?_⟩
  · simp only [map_mul, ← ha, ← ha']; ring
  · simp only [map_mul, ← hb, ← hb']; ring

/-- Specialisation respects negatives. -/
theorem Specialises.neg {a : K} {b : RatFunc ℚ} (h : Specialises N a b) :
    Specialises N (-a) (-b) := by
  obtain ⟨p, q, hq, ha, hb⟩ := h
  exact ⟨-p, q, hq, by simp [← ha], by simp [← hb]⟩

/-- Specialisation respects differences. -/
theorem Specialises.sub {a a' : K} {b b' : RatFunc ℚ} (h : Specialises N a b)
    (h' : Specialises N a' b') : Specialises N (a - a') (b - b') := by
  simpa [sub_eq_add_neg] using h.add h'.neg

/-- The constants `0` and `1`. -/
theorem specialises_one : Specialises (K := K) N 1 1 := by
  simpa using specialises_algebraMap (K := K) (N := N) 1

/-- The constant `0`. -/
theorem specialises_zero : Specialises (K := K) N 0 0 := by
  simpa using specialises_algebraMap (K := K) (N := N) 0

/-- The natural numbers. -/
theorem specialises_natCast (m : ℕ) : Specialises (K := K) N m m := by
  simpa using specialises_algebraMap (K := K) (N := N) m

/-- Specialisation respects products of lists. -/
theorem Specialises.listProd {ι : Type*} (l : List ι) {f : ι → K} {g : ι → RatFunc ℚ}
    (h : ∀ i ∈ l, Specialises N (f i) (g i)) :
    Specialises N (l.map f).prod (l.map g).prod := by
  induction l with
  | nil => simpa using specialises_one
  | cons i l ih =>
    simpa using (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))

section FractionRing

variable [IsFractionRing Coeff K]

/-- An element with the value zero at a specialisation cannot be invisible. -/
theorem Specialises.eq_zero {b : RatFunc ℚ} (h : Specialises (K := K) N 0 b) : b = 0 := by
  obtain ⟨p, q, hq, ha, hb⟩ := h
  rw [zero_mul] at ha
  have hp : p = 0 := IsFractionRing.injective Coeff K (by rw [← ha, map_zero])
  rw [hp, map_zero, mul_eq_zero] at hb
  exact hb.resolve_right hq

/-- An element with a non-zero value is not zero. -/
theorem Specialises.ne_zero {a : K} {b : RatFunc ℚ} (h : Specialises N a b) (hb : b ≠ 0) :
    a ≠ 0 := fun ha => hb (Specialises.eq_zero (K := K) (ha ▸ h))

/-- Specialisation respects inverses. -/
theorem Specialises.inv {a : K} {b : RatFunc ℚ} (h : Specialises N a b) (hb : b ≠ 0) :
    Specialises N a⁻¹ b⁻¹ := by
  have ha0 := h.ne_zero hb
  obtain ⟨p, q, hq, ha, hb'⟩ := h
  refine ⟨q, p, by rw [← hb']; exact mul_ne_zero hb hq, ?_, ?_⟩
  · rw [← ha, inv_mul_cancel_left₀ ha0]
  · rw [← hb', inv_mul_cancel_left₀ hb]

/-- Specialisation respects powers of units. -/
theorem Specialises.zpow {a : Kˣ} {b : (RatFunc ℚ)ˣ} (h : Specialises N (a : K) b) (n : ℤ) :
    Specialises N ((a ^ n : Kˣ) : K) ((b ^ n : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
  induction n using Int.induction_on with
  | zero => simpa using specialises_one
  | succ k ih => simpa [zpow_add, zpow_one] using ih.mul h
  | pred k ih =>
    simpa [zpow_sub, zpow_one, div_eq_mul_inv] using ih.mul (h.inv b.ne_zero)

end FractionRing

variable [IsFractionRing Coeff K] (s v : Kˣ)
  (hs : (s : K) = algebraMap Coeff K (MvPolynomial.X 0))
  (hv : (v : K) = algebraMap Coeff K (MvPolynomial.X 1))

omit [IsFractionRing Coeff K] in
include hs in
/-- The value of `s`. -/
theorem specialises_s : Specialises N (s : K) (ratX : RatFunc ℚ) := by
  simpa [hs, specialise] using specialises_algebraMap (K := K) (N := N) (MvPolynomial.X 0)

omit [IsFractionRing Coeff K] in
include hv in
/-- The value of `v`. -/
theorem specialises_v :
    Specialises N (v : K) ((ratX ^ (-(N : ℤ)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
  simpa [hv, specialise] using specialises_algebraMap (K := K) (N := N) (MvPolynomial.X 1)

include hs in
/-- The values of the differences. -/
theorem specialises_qDiff (n : ℤ) : Specialises N (qDiff s n) (qDiff ratX n) :=
  ((specialises_s s hs).zpow n).sub ((specialises_s s hs).zpow (-n))

/-- The eigenvalue `(v^(-n) - v^n) / (s^n - s^(-n))` of the vacuum. -/
def vacuumEigen (n : ℤ) : K :=
  qDiff v (-n) / qDiff s n

include hs hv in
/-- The values of the vacuum eigenvalues. -/
theorem specialises_vacuumEigen {n : ℤ} (hn : n ≠ 0) :
    Specialises N (vacuumEigen s v n) (quantumCount ratX N n) := by
  have h1 := qDiff_ne_zero ratX (fun m hm => ratX_zpow_ne_one hm) hn
  have h2 : Specialises N (qDiff v (-n)) (qDiff ratX (n * N)) := by
    have := ((specialises_v (N := N) v hv).zpow (-n)).sub
      ((specialises_v (N := N) v hv).zpow (- -n))
    simpa only [qDiff, ← zpow_mul, neg_neg, mul_neg, neg_mul, mul_comm (N : ℤ)] using this
  rw [← qDiff_mul_quantumCount] at h2
  have h3 := h2.mul ((specialises_qDiff (N := N) s hs n).inv h1)
  rw [mul_comm (qDiff ratX n), mul_assoc, mul_inv_cancel₀ h1, mul_one] at h3
  rwa [vacuumEigen, div_eq_mul_inv]

variable {A : Type*} [Ring A] [Algebra K A] {C : Type*} [AddCommGroup C] [Module K C]
  (P : ℤ × ℤ → A) (ρ : A →ₐ[K] Module.End K C) (vac : C)

/-- A vector of the module and a polynomial in `N` variables correspond when they are the same
combination of the images of the vacuum under horizontal products. -/
inductive Rel (N : ℕ) : C → AddMonoidAlgebra (RatFunc ℚ) (Fin N → ℤ) → Prop
  | zero : Rel N 0 0
  | add {F G F' G'} : Rel N F F' → Rel N G G' → Rel N (F + G) (F' + G')
  | smul {a : K} {b : RatFunc ℚ} {F F'} : Specialises N a b → Rel N F F' → Rel N (a • F) (b • F')
  | base (l : List ℤ) : (∀ m ∈ l, m ≠ 0) →
      Rel N (ρ (l.map fun m => P (m, 0)).prod vac)
        (((l.map fun m => op ratX (m, 0)).prod : Module.End (RatFunc ℚ) _)
          (vacuum (RatFunc ℚ) N))

/-- The vector is preserved in the correspondence by the operator of `x`. -/
def IsClosed (N : ℕ) (x : ℤ × ℤ) : Prop :=
  ∀ F F', Rel P ρ vac N F F' → Rel P ρ vac N (ρ (P x) F) (op ratX x F')

omit [IsFractionRing Coeff K] in
/-- Differences of corresponding vectors correspond. -/
theorem Rel.sub {F G : C} {F' G' : AddMonoidAlgebra (RatFunc ℚ) (Fin N → ℤ)}
    (h : Rel P ρ vac N F F') (h' : Rel P ρ vac N G G') : Rel P ρ vac N (F - G) (F' - G') := by
  simpa [sub_eq_add_neg] using h.add (Rel.smul (specialises_one (K := K) (N := N)).neg h')

omit [IsFractionRing Coeff K] in
/-- Sums of corresponding vectors correspond. -/
theorem Rel.sum {ι : Type*} (t : Finset ι) {F : ι → C}
    {F' : ι → AddMonoidAlgebra (RatFunc ℚ) (Fin N → ℤ)}
    (h : ∀ i ∈ t, Rel P ρ vac N (F i) (F' i)) :
    Rel P ρ vac N (∑ i ∈ t, F i) (∑ i ∈ t, F' i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Rel.zero
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i t)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Scalars cancel from a correspondence. -/
theorem Rel.of_smul {a : K} {b : RatFunc ℚ} (hb : b ≠ 0) (hab : Specialises N a b) {F : C}
    {F' : AddMonoidAlgebra (RatFunc ℚ) (Fin N → ℤ)} (h : Rel P ρ vac N (a • F) (b • F')) :
    Rel P ρ vac N F F' := by
  simpa [smul_smul, inv_mul_cancel₀ (hab.ne_zero hb), inv_mul_cancel₀ hb] using
    Rel.smul (hab.inv hb) h

omit [IsFractionRing Coeff K] in
/-- The horizontal operators preserve the correspondence. -/
theorem isClosed_horizontal {m : ℤ} (hm : m ≠ 0) : IsClosed P ρ vac N (m, 0) := by
  intro F F' h
  induction h with
  | zero => simpa using Rel.zero
  | add _ _ ih ih' => simpa using ih.add ih'
  | smul ha _ ih => simpa using Rel.smul ha ih
  | base l hl =>
    simpa using Rel.base (P := P) (ρ := ρ) (vac := vac) (N := N) (m :: l)
      (by simpa [hm] using hl)

variable (hP : ∀ x y, P x * P y - P y * P x = qDiff s (det x y) • P (x + y))
  (hvert : ∀ n : ℤ, n ≠ 0 → ρ (P (0, n)) vac = vacuumEigen s v n • vac)
  (hnewton : ∀ u e : ℤ, (u = 1 ∨ u = -1) → (e = 1 ∨ e = -1) → ∀ m : ℕ, 0 < m →
    ((m : K) * (qDiff s (u * e) * ((v ^ (-(u * e)) : Kˣ) : K))) • ρ (P (u * m, e)) vac =
      qDiff s (u * e * m) • ρ (P (u * m, 0)) vac -
        ∑ k ∈ Finset.Ico 1 m,
          (qDiff s (u * e) * ((v ^ (-(u * e)) : Kˣ) : K) * qDiff s (u * e * k)) •
            ρ (P (u * k, 0)) (ρ (P (u * ((m - k : ℕ) : ℤ), e)) vac))

include hs hv hvert hnewton in
/-- The vectors one step off the axis send the vacuum to corresponding vectors. -/
theorem rel_offAxis_vacuum {e : ℤ} (he : e = 1 ∨ e = -1) (M : ℤ) :
    Rel P ρ vac N (ρ (P (M, e)) vac) (op ratX (M, e) (vacuum (RatFunc ℚ) N)) := by
  have h0 : Rel P ρ vac N vac (vacuum (RatFunc ℚ) N) := by
    simpa using Rel.base (P := P) (ρ := ρ) (vac := vac) (N := N) [] (by simp)
  rcases eq_or_ne M 0 with rfl | hM
  · rw [hvert e (by omega), op_vertical_vacuum]
    exact Rel.smul (specialises_vacuumEigen s v hs hv (by omega)) h0
  obtain ⟨u, m, hu, hm, rfl⟩ : ∃ (u : ℤ) (m : ℕ), (u = 1 ∨ u = -1) ∧ 0 < m ∧ M = u * m :=
    ⟨Int.sign M, M.natAbs, by rcases lt_or_gt_of_ne hM with h | h <;>
      simp [Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, h],
      Int.natAbs_pos.2 hM, (Int.sign_mul_natAbs M).symm⟩
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have hd : u * e ≠ 0 := mul_ne_zero (by omega) (by omega)
    have hκ : Specialises N (qDiff s (u * e) * ((v ^ (-(u * e)) : Kˣ) : K))
        (qDiff ratX (u * e) * ((ratX ^ (u * e * N) : (RatFunc ℚ)ˣ) : RatFunc ℚ)) := by
      have := (specialises_qDiff (N := N) s hs (u * e)).mul
        ((specialises_v (N := N) v hv).zpow (-(u * e)))
      rwa [← zpow_mul, show -(N : ℤ) * -(u * e) = u * e * N by ring] at this
    refine Rel.of_smul P ρ vac (mul_ne_zero (Nat.cast_ne_zero.2 hm.ne') (mul_ne_zero
      (qDiff_ne_zero ratX (fun _ h => ratX_zpow_ne_one h) hd) (Units.ne_zero _)))
      ((specialises_natCast m).mul hκ) ?_
    rw [hnewton u e hu he m hm, newton_vacuum ratX hu hm]
    refine (Rel.smul (specialises_qDiff s hs _) ?_).sub P ρ vac
      (Rel.sum P ρ vac _ fun k hk => Rel.smul (hκ.mul (specialises_qDiff s hs _)) ?_)
    · exact isClosed_horizontal P ρ vac (mul_ne_zero (by omega) (by omega)) _ _ h0
    · have hk' := Finset.mem_Ico.1 hk
      exact isClosed_horizontal P ρ vac (mul_ne_zero (by omega) (by omega)) _ _
        (ih (m - k) (by omega) (by omega) (mul_ne_zero (by omega) (by omega)))

include hs hv hP hvert hnewton in
/-- The vectors one step off the axis preserve the correspondence. -/
theorem isClosed_offAxis {e : ℤ} (he : e = 1 ∨ e = -1) (M : ℤ) :
    IsClosed P ρ vac N (M, e) := by
  suffices H : ∀ l : List ℤ, (∀ m ∈ l, m ≠ 0) → ∀ M : ℤ,
      Rel P ρ vac N (ρ (P (M, e)) (ρ (l.map fun m => P (m, 0)).prod vac))
        (op ratX (M, e) (((l.map fun m => op ratX (m, 0)).prod : Module.End (RatFunc ℚ) _)
          (vacuum (RatFunc ℚ) N))) by
    intro F F' h
    induction h with
    | zero => simpa using Rel.zero
    | add _ _ ih ih' => simpa using ih.add ih'
    | smul ha _ ih => simpa using Rel.smul ha ih
    | base l hl => exact H l hl M
  intro l
  induction l with
  | nil => intro _ M; simpa using rel_offAxis_vacuum s v hs hv P ρ vac hvert hnewton he M
  | cons m l ih =>
    intro hl M
    simp only [List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply]
    have hl' : ∀ m ∈ l, m ≠ 0 := fun x hx => hl x (by simp [hx])
    have h1 := isClosed_horizontal P ρ vac (hl m (by simp)) _ _ (ih hl' M)
    have h2 := Rel.smul (specialises_qDiff (N := N) s hs (det (M, e) (m, 0)))
      (ih hl' (M + m))
    have h3 := h2.add h1
    have eK : ∀ G : C, ρ (P (M, e)) (ρ (P (m, 0)) G) =
        qDiff s (det (M, e) (m, 0)) • ρ (P (M + m, e)) G + ρ (P (m, 0)) (ρ (P (M, e)) G) :=
      fun G => by
      have := LinearMap.congr_fun (congrArg ρ (hP (M, e) (m, 0))) G
      simp only [map_sub, map_mul, map_smul, LinearMap.sub_apply, Module.End.mul_apply,
        LinearMap.smul_apply, Prod.mk_add_mk, add_zero] at this
      rw [← this, sub_add_cancel]
    have eL : ∀ G : AddMonoidAlgebra (RatFunc ℚ) (Fin N → ℤ),
        op ratX (M, e) (op ratX (m, 0) G) =
        qDiff ratX (det (M, e) (m, 0)) • op ratX (M + m, e) G +
          op ratX (m, 0) (op ratX (M, e) G) :=
      fun G => by
      have := LinearMap.congr_fun (op_commutator ratX (M, e) (m, 0)) G
      simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, Prod.mk_add_mk,
        add_zero] at this
      rw [← this, sub_add_cancel]
    rw [eK, eL]
    exact h3

include hP hs in
/-- Closure passes to sums of vectors with non-zero determinant. -/
theorem IsClosed.add {x y : ℤ × ℤ} (hx : IsClosed P ρ vac N x) (hy : IsClosed P ρ vac N y)
    (h : det x y ≠ 0) : IsClosed P ρ vac N (x + y) := by
  intro F F' hF
  refine Rel.of_smul P ρ vac (qDiff_ne_zero ratX (fun _ h => ratX_zpow_ne_one h) h)
    (specialises_qDiff s hs (det x y)) ?_
  have e1 := LinearMap.congr_fun (congrArg ρ (hP x y)) F
  have e2 := LinearMap.congr_fun (op_commutator ratX x y) F'
  simp only [map_sub, map_mul, map_smul, LinearMap.sub_apply, Module.End.mul_apply,
    LinearMap.smul_apply] at e1 e2
  rw [← e1, ← e2]
  exact (hx _ _ (hy _ _ hF)).sub P ρ vac (hy _ _ (hx _ _ hF))

include hs hv hP hvert hnewton in
/-- **All operators preserve the correspondence.** -/
theorem isClosed_all {x : ℤ × ℤ} (hx : x ≠ 0) : IsClosed P ρ vac N x := by
  have key : ∀ (k : ℕ) (e : ℤ), (e = 1 ∨ e = -1) → ∀ M : ℤ, M ≠ 0 →
      IsClosed P ρ vac N (M, e * k) := by
    intro k e he
    induction k with
    | zero => intro M hM; simpa using isClosed_horizontal P ρ vac hM
    | succ k ih =>
      intro M hM
      have h := IsClosed.add s hs P ρ vac hP (ih M hM)
        (isClosed_offAxis s v hs hv P ρ vac hP hvert hnewton he 0)
        (by rcases he with rfl | rfl <;> simp [det, hM])
      simpa [mul_add] using h
  obtain ⟨M, n⟩ := x
  rcases eq_or_ne n 0 with rfl | hn
  · exact isClosed_horizontal P ρ vac fun hM => hx (by simp [hM])
  set e := Int.sign n
  have he : e = 1 ∨ e = -1 := by
    rcases lt_or_gt_of_ne hn with h | h <;>
      simp [e, Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, h]
  have hne : e * n.natAbs = n := Int.sign_mul_natAbs n
  rcases eq_or_ne M 0 with rfl | hM
  · obtain ⟨k, hk⟩ : ∃ k, n.natAbs = k + 1 := ⟨n.natAbs - 1, by omega⟩
    have h := IsClosed.add s hs P ρ vac hP
      (isClosed_offAxis s v hs hv P ρ vac hP hvert hnewton he 1)
      (key k e he (-1) (by omega))
      (by rcases he with h | h <;> simp [det, h] <;> omega)
    rw [hk] at hne
    simpa [← hne, mul_add, add_comm] using h
  · exact hne ▸ key n.natAbs e he M hM

include hs hv hP hvert hnewton in
/-- Products of operators preserve the correspondence. -/
theorem rel_prod (l : List (ℤ × ℤ)) (hl : (0 : ℤ × ℤ) ∉ l) {F : C}
    {F' : AddMonoidAlgebra (RatFunc ℚ) (Fin N → ℤ)} (h : Rel P ρ vac N F F') :
    Rel P ρ vac N (ρ (l.map P).prod F)
      (((l.map (op ratX)).prod : Module.End (RatFunc ℚ) _) F') := by
  induction l with
  | nil => simpa using h
  | cons x l ih =>
    simp only [List.mem_cons, not_or] at hl
    simpa using isClosed_all s v hs hv P ρ vac hP hvert hnewton (Ne.symm hl.1) _ _ (ih hl.2)

variable (ev : C →ₗ[K] K)
  (hev : ∀ l : List ℤ, (∀ m ∈ l, m ≠ 0) →
    ev (ρ (l.map fun m => P (m, 0)).prod vac) = (l.map (vacuumEigen s v)).prod)

include hs hv hev in
/-- Corresponding vectors have corresponding values. -/
theorem Rel.specialises {F : C} {F' : AddMonoidAlgebra (RatFunc ℚ) (Fin N → ℤ)}
    (h : Rel P ρ vac N F F') : Specialises N (ev F) (evaluation ratX F') := by
  induction h with
  | zero => simpa using specialises_zero
  | add _ _ ih ih' => simpa using ih.add ih'
  | smul ha _ ih => simpa using ha.mul ih
  | base l hl =>
    rw [hev l hl, evaluation_prod_vacuum ratX fun _ h => ratX_zpow_ne_one h]
    exact Specialises.listProd l fun m hm => specialises_vacuumEigen s v hs hv (hl m hm)

include hs hv hP hvert hnewton hev in
/-- **Ordered products are detected on the images of the vacuum.** -/
theorem eq_zero_of_relation (r : ℤ × ℤ → ℤ × ℤ → Prop) [Std.Antisymm r]
    (S : Finset (List (ℤ × ℤ))) (hr : ∀ l ∈ S, l.Pairwise r) (h0 : ∀ l ∈ S, (0 : ℤ × ℤ) ∉ l)
    (γ : List (ℤ × ℤ) → K)
    (h : ∀ w : List ℤ, (∀ m ∈ w, 0 < m) →
      ∑ l ∈ S, γ l • ρ (l.map P).prod (ρ (w.map fun m => P (m, 0)).prod vac) = 0) :
    ∀ l ∈ S, γ l = 0 := by
  classical
  obtain ⟨⟨D, hD⟩, hint⟩ :=
    IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors Coeff) (S.image γ)
  have hp : ∀ l : List (ℤ × ℤ), ∃ p : Coeff, l ∈ S →
      algebraMap Coeff K p = algebraMap Coeff K D * γ l := fun l => by
    by_cases hl : l ∈ S
    · obtain ⟨p, hp⟩ := hint (γ l) (Finset.mem_image_of_mem γ hl)
      exact ⟨p, fun _ => by simpa [Algebra.smul_def] using hp⟩
    · exact ⟨0, fun h => absurd h hl⟩
  choose p hp using hp
  intro l hl
  have hD0 : algebraMap Coeff K D ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hD
  suffices p l = 0 by
    have h1 := hp l hl
    rw [this, map_zero] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left hD0
  by_contra hpl
  obtain ⟨N₀, hN₀⟩ := exists_forall_specialise_ne_zero hpl
  set N := N₀ + S.sup List.length
  refine hN₀ N (Nat.le_add_right _ _) ?_
  refine eq_zero_of_kills ratX (N := N) (fun _ hn => ratX_zpow_ne_one hn) r S hr h0
    (fun l' hl' => (Finset.le_sup hl').trans (Nat.le_add_left _ _))
    (fun l' => specialise N (p l')) (fun w hw => ?_) l hl
  rw [← prod_op_axis ratX]
  set G := (((w.map fun m => op ratX (m, 0)).prod : Module.End (RatFunc ℚ) _))
    (vacuum (RatFunc ℚ) N)
  have hG : IsAlternating G := by
    refine isAlternating_vacuum.map fun σ => ?_
    rw [show w.map (fun m => op ratX (m, 0)) = (w.map fun m => ((m, 0) : ℤ × ℤ)).map (op ratX)
      by simp [List.map_map, Function.comp_def]]
    exact permute_prod_op ratX σ _
  refine eq_zero_of_vertical_words ratX (fun _ hn => ratX_zpow_ne_one hn) ?_ fun w' hw' => ?_
  · intro σ
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [map_smul, (hG.map fun σ => permute_prod_op ratX σ l') σ, smul_comm]
  set wV : List (ℤ × ℤ) := w'.map fun n => ((0 : ℤ), n)
  have hwV : (0 : ℤ × ℤ) ∉ wV := fun hz => by
    obtain ⟨n, hn, he⟩ := List.mem_map.1 hz
    have := hw' n hn
    simp [Prod.ext_iff] at he
    omega
  have hrel := rel_prod s v hs hv P ρ vac hP hvert hnewton wV hwV
    (Rel.sum P ρ vac S fun l' hl' => Rel.smul (specialises_algebraMap (N := N) (p l'))
      (rel_prod s v hs hv P ρ vac hP hvert hnewton l' (h0 l' hl')
        (Rel.base w fun m hm => (hw m hm).ne')))
  have hzero : ∑ l' ∈ S, algebraMap Coeff K (p l') •
      ρ (l'.map P).prod (ρ (w.map fun m => P (m, 0)).prod vac) = 0 := by
    rw [Finset.sum_congr rfl fun l' hl' => by rw [hp l' hl', mul_smul], ← Finset.smul_sum, h w hw,
      smul_zero]
  rw [hzero, map_zero] at hrel
  have hval := Rel.specialises s v hs hv P ρ vac ev hev hrel
  rw [map_zero] at hval
  simpa [wV, List.map_map, Function.comp_def] using Specialises.eq_zero hval

include hs hv hP hvert hnewton hev in
/-- **The ordered products act linearly independently.** -/
theorem linearIndependent_prod_of_vacuum (r : ℤ × ℤ → ℤ × ℤ → Prop) [Std.Antisymm r] :
    LinearIndependent K fun l : {l : List (ℤ × ℤ) // l.Pairwise r ∧ (0 : ℤ × ℤ) ∉ l} =>
      ρ (l.1.map P).prod := by
  classical
  rw [linearIndependent_iff']
  intro S γ hsum l hl
  have := eq_zero_of_relation s v hs hv P ρ vac hP hvert hnewton ev hev r (S.image Subtype.val)
    (fun m hm => by obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hm; exact x.2.1)
    (fun m hm => by obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hm; exact x.2.2)
    (fun m => if h : m.Pairwise r ∧ (0 : ℤ × ℤ) ∉ m then γ ⟨m, h⟩ else 0) (fun w _ => by
      rw [Finset.sum_image Subtype.val_injective.injOn,
        Finset.sum_congr rfl fun (x : {l : List (ℤ × ℤ) // l.Pairwise r ∧ (0 : ℤ × ℤ) ∉ l}) _ => by
          rw [dif_pos x.2]]
      simpa using LinearMap.congr_fun hsum (ρ (w.map fun m => P (m, 0)).prod vac))
    l.1 (Finset.mem_image_of_mem _ hl)
  simpa [l.2.1, l.2.2] using this

include hs hv hP hvert hnewton hev in
/-- **The horizontal products send the vacuum to independent vectors.** -/
theorem linearIndependent_vacuum :
    LinearIndependent K fun l : {l : List ℤ // l.Pairwise (· ≤ ·) ∧ (0 : ℤ) ∉ l} =>
      ρ (l.1.map fun m => P (m, 0)).prod vac := by
  classical
  rw [linearIndependent_iff']
  intro S γ hsum l hl
  have hcomm : ∀ a b : ℤ, P (a, 0) * P (b, 0) = P (b, 0) * P (a, 0) := fun a b => by
    simpa [det, qDiff, sub_eq_zero] using hP (a, 0) (b, 0)
  have hswap : ∀ a b : List ℤ, (a.map fun m => P (m, 0)).prod * (b.map fun m => P (m, 0)).prod =
      (b.map fun m => P (m, 0)).prod * (a.map fun m => P (m, 0)).prod := fun a b => by
    refine Commute.list_prod_left _ _ fun x hx => Commute.list_prod_right _ _ fun y hy => ?_
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨d, -, rfl⟩ := List.mem_map.1 hy
    exact hcomm c d
  have hinj : Function.Injective fun x : {l : List ℤ // l.Pairwise (· ≤ ·) ∧ (0 : ℤ) ∉ l} =>
      x.1.map fun m => ((m, 0) : ℤ × ℤ) := fun x y h =>
    Subtype.ext (List.map_injective_iff.2 (fun a b hab => (Prod.ext_iff.1 hab).1) h)
  let rh : ℤ × ℤ → ℤ × ℤ → Prop := fun x y => toLex x ≤ toLex y
  have : Std.Antisymm rh := ⟨fun x y h h' => toLex.injective (le_antisymm h h')⟩
  have := eq_zero_of_relation s v hs hv P ρ vac hP hvert hnewton ev hev rh
    (S.image fun x => x.1.map fun m => ((m, 0) : ℤ × ℤ))
    (fun m hm => by
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hm
      exact x.2.1.map _ fun a b hab => Prod.Lex.toLex_mono (Prod.mk_le_mk.2 ⟨hab, le_rfl⟩))
    (fun m hm h => by
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hm
      obtain ⟨a, ha, he⟩ := List.mem_map.1 h
      have hz : a = 0 := (Prod.ext_iff.1 he).1
      exact x.2.2 (hz ▸ ha))
    (fun m => if h : (m.map Prod.fst).Pairwise (· ≤ ·) ∧ (0 : ℤ) ∉ m.map Prod.fst then
      γ ⟨m.map Prod.fst, h⟩ else 0) (fun w _ => by
      rw [Finset.sum_image hinj.injOn]
      have e := congrArg (ρ (w.map fun m => P (m, 0)).prod) hsum
      simp only [map_sum, map_smul, map_zero, ← Module.End.mul_apply, ← map_mul, hswap w] at e
      refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) e
      have hx : (x.1.map fun m => ((m, 0) : ℤ × ℤ)).map Prod.fst = x.1 := by
        simp [Function.comp_def]
      rw [dif_pos (by rw [hx]; exact x.2)]
      simp only [hx, Subtype.coe_eta]
      simp [List.map_map, Function.comp_def])
    _ (Finset.mem_image_of_mem _ hl)
  simpa [List.map_map, Function.comp_def, l.2.1, l.2.2] using this

end EllipticHall.Difference
