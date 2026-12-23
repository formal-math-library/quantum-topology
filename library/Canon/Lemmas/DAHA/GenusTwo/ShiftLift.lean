/-
Difference operators on sequences of rational functions, and their gauge transformations.
-/
import Canon.Lemmas.DAHA.GenusTwo.Setting
import Canon.Lemmas.GenusTwoDAHA.Bracket
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# The lift of difference operators

A rational function gives the family of its shifts, indexed by the exponent vectors. On such
families a difference operator is a sum of multiplications followed by translations of the index,
and the automorphism that multiplies the shift of a variable by `u` times that variable is the
conjugation by a Gaussian family. Operators of this kind that agree on the shifts of all
symmetric polynomials are equal, since distinct shifts are independent characters.
-/

noncomputable section

namespace GenusTwoDAHA

variable {K : Type*} [Field K]

variable (K) in
/-- Families of rational functions indexed by exponent vectors. -/
abbrev ShiftSpace : Type _ := (Fin 3 → ℤ) → RatFun K

variable (u w : Kˣ)

/-- The family of shifts of a rational function, as an algebra homomorphism. -/
def shiftOrbit : RatFun K →ₐ[K] ShiftSpace K :=
  AlgHom.pi fun n => (qShift (u ^ 2) n).toAlgHom

/-- The lift of the multiplication by a rational function. -/
def liftMul : RatFun K →ₐ[K] Module.End K (ShiftSpace K) :=
  (Algebra.lmul K (ShiftSpace K)).comp (shiftOrbit u)

variable (K) in
/-- The lift of a shift: the translation of the index. -/
def liftShift (e : Fin 3 → ℤ) : Module.End K (ShiftSpace K) :=
  LinearMap.funLeft K (RatFun K) (· + e)

/-- The value of the lift of a multiplication. -/
theorem liftMul_apply (c : RatFun K) (f : ShiftSpace K) (n : Fin 3 → ℤ) :
    liftMul u c f n = qShift (u ^ 2) n c * f n :=
  rfl

/-- The value of the lift of a shift. -/
theorem liftShift_apply (e : Fin 3 → ℤ) (f : ShiftSpace K) (n : Fin 3 → ℤ) :
    liftShift K e f n = f (n + e) :=
  rfl

/-- The trivial shift lifts to the identity. -/
theorem liftShift_zero : liftShift K 0 = 1 :=
  LinearMap.ext fun f => funext fun n => by simp [liftShift_apply]

/-- Lifted shifts compose by addition. -/
theorem liftShift_mul (e f : Fin 3 → ℤ) : liftShift K e * liftShift K f = liftShift K (e + f) :=
  LinearMap.ext fun g => funext fun n => by
    simp [liftShift_apply, add_assoc]

/-- A lifted shift passes a multiplication by shifting it. -/
theorem liftShift_mul_liftMul (e : Fin 3 → ℤ) (c : RatFun K) :
    liftShift K e * liftMul u c = liftMul u (qShift (u ^ 2) e c) * liftShift K e := by
  refine LinearMap.ext fun f => funext fun n => ?_
  simp only [Module.End.mul_apply, liftShift_apply, liftMul_apply, ← AlgEquiv.trans_apply,
    qShift_trans]

/-- The lift of a difference operator given by its coefficients. -/
def liftSum : ((Fin 3 → ℤ) →₀ RatFun K) →ₗ[K] Module.End K (ShiftSpace K) :=
  Finsupp.lsum K fun e => (LinearMap.mulRight K (liftShift K e)).comp (liftMul u).toLinearMap

/-- The lift of a single term. -/
theorem liftSum_single (e : Fin 3 → ℤ) (c : RatFun K) :
    liftSum u (Finsupp.single e c) = liftMul u c * liftShift K e := by
  simp [liftSum]

/-- Products of lifted difference operators are lifted difference operators. -/
theorem liftSum_mul_mem (p q : (Fin 3 → ℤ) →₀ RatFun K) :
    liftSum u p * liftSum u q ∈ LinearMap.range (liftSum u) := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p p' hp hp' => rw [map_add, add_mul]; exact add_mem hp hp'
  | single e c =>
    induction q using Finsupp.induction_linear with
    | zero => simp
    | add q q' hq hq' => rw [map_add, mul_add]; exact add_mem hq hq'
    | single f d =>
      refine ⟨Finsupp.single (e + f) (c * qShift (u ^ 2) e d), ?_⟩
      rw [liftSum_single, liftSum_single, liftSum_single, map_mul, mul_assoc, mul_assoc,
        ← mul_assoc (liftShift K e), liftShift_mul_liftMul, mul_assoc, liftShift_mul]

/-- The lifted operator of a loop. -/
def liftedOperator : Loop → Module.End K (ShiftSpace K)
  | .B k => liftMul u (X k + (X k)⁻¹)
  | .A k => ∑ a ∈ ({1, -1} : Finset ℤ), ∑ b ∈ ({1, -1} : Finset ℤ),
      liftMul u (shiftCoefficient w k a b) *
        liftShift K (Pi.single (k + 1) a + Pi.single (k + 2) b)

/-- The lifted operator intertwines the knot operator. -/
theorem liftedOperator_shiftOrbit (l : Loop) (v : RatFun K) :
    liftedOperator u w l (shiftOrbit u v) = shiftOrbit u (knotOperator u w l v) := by
  cases l with
  | B k => simp [liftedOperator, knotOperator, liftMul]
  | A k =>
    have e : ∀ (c : RatFun K) (f : Fin 3 → ℤ),
        (liftMul u c * liftShift K f) (shiftOrbit u v) = shiftOrbit u (c * qShift (u ^ 2) f v) := by
      intro c f
      refine funext fun n => ?_
      simp [liftMul_apply, liftShift_apply, shiftOrbit, ← qShift_trans (u ^ 2) n f]
    simp only [liftedOperator, knotOperator_A_apply, LinearMap.coe_sum, Finset.sum_apply, e,
      map_sum]

/-- The lifted operators lie in the range of `liftSum`. -/
theorem liftedOperator_mem (l : Loop) : liftedOperator u w l ∈ LinearMap.range (liftSum u) := by
  cases l with
  | B k => exact ⟨Finsupp.single 0 (X k + (X k)⁻¹), by simp [liftSum_single, liftedOperator, liftShift_zero]⟩
  | A k => exact sum_mem fun a _ => sum_mem fun b _ => ⟨_, liftSum_single u _ _⟩

/-- The generated algebra consists of lifted difference operators. -/
theorem adjoin_lifted_le {d : Module.End K (ShiftSpace K)}
    (hd : d ∈ Algebra.adjoin K (Set.range (liftedOperator u w))) :
    d ∈ LinearMap.range (liftSum u) := by
  induction hd using Algebra.adjoin_induction with
  | mem d hd => obtain ⟨l, rfl⟩ := hd; exact liftedOperator_mem u w l
  | algebraMap r =>
    exact ⟨Finsupp.single 0 (algebraMap K _ r), by
      simp [liftSum_single, liftShift_zero]⟩
  | add a b _ _ ha hb => exact add_mem ha hb
  | mul a b _ _ ha hb =>
    obtain ⟨p, rfl⟩ := ha
    obtain ⟨q, rfl⟩ := hb
    exact liftSum_mul_mem u p q

/-- A power of the step is one only for the zero exponent. -/
theorem step_zpow_inj {U : K} (h : IsGeneric ((u : K) ^ 2) U) {m n : ℤ}
    (hmn : ((u : K) ^ 2) ^ m = ((u : K) ^ 2) ^ n) : m = n := by
  by_contra hne
  have key : ∀ d : ℤ, 0 < d → ((u : K) ^ 2) ^ d ≠ 1 := fun d hd hd1 =>
    h.bracket_ne_zero d 0 hd.le le_rfl (by omega) (by simp [qtBracket, hd1])
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact key (n - m) (sub_pos.mpr hlt)
      (by rw [zpow_sub₀ h.left_ne_zero, hmn, div_self (zpow_ne_zero _ h.left_ne_zero)])
  · exact key (m - n) (sub_pos.mpr hlt)
      (by rw [zpow_sub₀ h.left_ne_zero, hmn, div_self (zpow_ne_zero _ h.left_ne_zero)])

/-- A shift is determined by its values at the three symmetric variables. -/
theorem shift_injective {U : K} (h : IsGeneric ((u : K) ^ 2) U) {m n : Fin 3 → ℤ}
    (hmn : ∀ k, qShift (u ^ 2) m (symVar k : RatFun K) = qShift (u ^ 2) n (symVar k)) :
    m = n := by
  funext k
  refine step_zpow_inj u h ?_
  set a := ((u : K) ^ 2) ^ m k
  set b := ((u : K) ^ 2) ^ n k
  by_contra hab
  have hc : algebraMap K (RatFun K) (a - b) ≠ 0 := (map_ne_zero _).2 (sub_ne_zero.mpr hab)
  have ha : algebraMap K (RatFun K) a ≠ 0 :=
    (map_ne_zero _).2 (zpow_ne_zero _ h.left_ne_zero)
  have hb : algebraMap K (RatFun K) b ≠ 0 :=
    (map_ne_zero _).2 (zpow_ne_zero _ h.left_ne_zero)
  have hX := X_ne_zero (K := K) k
  have e := hmn k
  simp only [symVar, map_add, map_inv₀, qShift_X, Units.val_pow_eq_pow_val] at e
  have hsq : (X k : RatFun K) ^ 2 = algebraMap K _ (a * b)⁻¹ := by
    rw [map_inv₀, map_mul]
    rw [map_sub] at hc
    field_simp at e ⊢
    refine mul_left_cancel₀ hc ?_
    linear_combination e
  have := congrArg (qShift (u ^ 2) (Pi.single k 1)) hsq
  rw [map_pow, qShift_X, AlgEquiv.commutes, mul_pow, hsq, Pi.single_eq_same, zpow_one,
    ← map_pow, ← map_mul, Units.val_pow_eq_pow_val] at this
  have hne : (a * b)⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (zpow_ne_zero _ h.left_ne_zero) (zpow_ne_zero _ h.left_ne_zero))
  have := (mul_eq_right₀ hne).mp ((algebraMap K (RatFun K)).injective this)
  rw [← zpow_natCast] at this
  exact absurd (step_zpow_inj u h (m := 2) (n := 0) (by simpa using this)) (by decide)

/-- A lifted difference operator that kills the shifts of all symmetric variables' products is
zero. -/
theorem liftSum_eq_zero {U : K} (h : IsGeneric ((u : K) ^ 2) U) (S : Subalgebra K (RatFun K))
    (hS : ∀ k, symVar k ∈ S) {p : (Fin 3 → ℤ) →₀ RatFun K}
    (hp : ∀ v ∈ S, liftSum u p (shiftOrbit u v) = 0) : p = 0 := by
  let χ : (Fin 3 → ℤ) → (S →* RatFun K) := fun e =>
    ((qShift (u ^ 2) e).toAlgHom.comp S.val).toRingHom.toMonoidHom
  have hχ : Function.Injective χ := fun m n hmn =>
    shift_injective u h fun k => DFunLike.congr_fun hmn (⟨symVar k, hS k⟩ : S)
  have li := (linearIndependent_monoidHom S (RatFun K)).comp χ hχ
  rw [linearIndependent_iff'] at li
  refine Finsupp.ext fun e => ?_
  by_contra hne
  refine hne (li p.support (fun e => p e) (funext fun v => ?_) e (Finsupp.mem_support_iff.mpr hne))
  have := congrFun (hp v v.2) 0
  simp only [liftSum, Finsupp.lsum_apply, Finsupp.sum, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulRight_apply,
    Module.End.mul_apply, liftMul_apply, liftShift_apply, zero_add, Pi.zero_apply] at this
  have e0 : ∀ c : RatFun K, qShift (u ^ 2) 0 c = c := fun c => by
    rw [show qShift (u ^ 2) (0 : Fin 3 → ℤ) = AlgEquiv.refl from
      ratFun_algEquiv_ext fun i => by simp [qShift_X]]
    rfl
  simp only [e0, shiftOrbit, AlgHom.pi_apply] at this
  simpa [χ] using this

/-- The Gaussian family of the `k`-th exponent. -/
def gaugeFamily (k : Fin 3) (n : Fin 3 → ℤ) : RatFun K :=
  algebraMap K _ ((u : K) ^ (n k * n k)) * X k ^ n k

/-- The Gaussian family does not vanish. -/
theorem gaugeFamily_ne_zero (k : Fin 3) (n : Fin 3 → ℤ) : gaugeFamily u k n ≠ 0 :=
  mul_ne_zero ((map_ne_zero _).2 (zpow_ne_zero _ u.ne_zero)) (zpow_ne_zero _ (X_ne_zero k))

/-- The multiplication by the Gaussian family. -/
def gaugeEquiv (k : Fin 3) : ShiftSpace K ≃ₗ[K] ShiftSpace K where
  toFun f n := gaugeFamily u k n * f n
  map_add' f g := funext fun n => mul_add _ _ _
  map_smul' r f := funext fun n => by simp
  invFun f n := (gaugeFamily u k n)⁻¹ * f n
  left_inv f := funext fun n => inv_mul_cancel_left₀ (gaugeFamily_ne_zero u k n) _
  right_inv f := funext fun n => mul_inv_cancel_left₀ (gaugeFamily_ne_zero u k n) _

/-- The conjugation by the inverse of the Gaussian family. -/
def gaugeConj (k : Fin 3) :
    Module.End K (ShiftSpace K) ≃ₐ[K] Module.End K (ShiftSpace K) :=
  (gaugeEquiv u k).symm.conjAlgEquiv K

/-- The conjugation fixes the multiplications. -/
theorem gaugeConj_liftMul (k : Fin 3) (c : RatFun K) :
    gaugeConj u k (liftMul u c) = liftMul u c := by
  refine LinearMap.ext fun f => funext fun n => ?_
  have := gaugeFamily_ne_zero u k n
  show (gaugeFamily u k n)⁻¹ * (qShift (u ^ 2) n c * (gaugeFamily u k n * f n)) = _
  rw [liftMul_apply]
  field_simp

/-- The conjugation multiplies a shift by a Gaussian monomial. -/
theorem gaugeConj_liftShift (k : Fin 3) (e : Fin 3 → ℤ) :
    gaugeConj u k (liftShift K e) = liftMul u (gaugeFamily u k e) * liftShift K e := by
  refine LinearMap.ext fun f => funext fun n => ?_
  show (gaugeFamily u k n)⁻¹ * (gaugeFamily u k (n + e) * f (n + e)) = _
  simp only [Module.End.mul_apply, liftMul_apply, liftShift_apply, gaugeFamily, map_mul,
    map_zpow₀, AlgEquiv.commutes, qShift_X, Units.val_pow_eq_pow_val, Pi.add_apply]
  have hX := X_ne_zero (K := K) k
  have hu : algebraMap K (RatFun K) (u : K) ≠ 0 := (map_ne_zero _).2 u.ne_zero
  rw [show (n k + e k) * (n k + e k) = n k * n k + (2 * (n k * e k) + e k * e k) by ring,
    zpow_add₀ hu, zpow_add₀ hu, zpow_add₀ hX, mul_zpow, ← zpow_mul, map_pow, ← zpow_natCast,
    ← zpow_mul]
  have := zpow_ne_zero (n k * n k) hu
  have := zpow_ne_zero (n k) hX
  field_simp
  ring_nf

/-- The conjugation of a lifted B operator. -/
theorem gaugeConj_lifted_B (k i : Fin 3) :
    gaugeConj u k (liftedOperator u w (.B i)) = liftedOperator u w (.B i) :=
  gaugeConj_liftMul u k _

/-- The conjugation of the lifted operator of the A loop disjoint from the B loop. -/
theorem gaugeConj_lifted_A_self (k : Fin 3) :
    gaugeConj u k (liftedOperator u w (.A k)) = liftedOperator u w (.A k) := by
  simp only [liftedOperator, map_sum, map_mul, gaugeConj_liftMul, gaugeConj_liftShift]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [show gaugeFamily u k (Pi.single (k + 1) a + Pi.single (k + 2) b) = 1 by
    simp [gaugeFamily], map_one, one_mul]

/-- The Gaussian monomial of a step is the q-commutator with the symmetric variable. -/
theorem gaugeFamily_step {U : K} (h : IsGeneric ((u : K) ^ 2) U) {k : Fin 3} {e : Fin 3 → ℤ}
    (he : e k = 1 ∨ e k = -1) :
    gaugeFamily u k e = algebraMap K (RatFun K) ((u : K) ^ 2 - (u : K)⁻¹ ^ 2)⁻¹ *
      (algebraMap K _ (u : K) * qShift (u ^ 2) e (X k + (X k)⁻¹) -
        algebraMap K _ (u : K)⁻¹ * (X k + (X k)⁻¹)) := by
  have hX := X_ne_zero (K := K) k
  have hu : algebraMap K (RatFun K) (u : K) ≠ 0 := (map_ne_zero _).2 u.ne_zero
  have hz : (u : K) ^ 2 - (u : K)⁻¹ ^ 2 ≠ 0 := by
    simpa [qtBracket, inv_pow] using h.bracket_ne_zero 1 0 zero_le_one le_rfl (by omega)
  have hz' := (map_ne_zero (algebraMap K (RatFun K))).2 hz
  rw [map_inv₀, eq_inv_mul_iff_mul_eq₀ hz']
  rcases he with he | he <;>
    simp only [gaugeFamily, he, map_add, map_sub, map_inv₀, map_pow, qShift_X,
      Units.val_pow_eq_pow_val, zpow_one, zpow_neg_one, mul_one, mul_neg, neg_neg] <;>
    field_simp <;> ring

/-- The conjugation of the lifted operator of an A loop crossing the B loop. -/
theorem gaugeConj_lifted_A {U : K} (h : IsGeneric ((u : K) ^ 2) U) {i k : Fin 3} (hik : k ≠ i) :
    gaugeConj u k (liftedOperator u w (.A i)) =
      qBracket (u : K) (liftedOperator u w (.A i)) (liftedOperator u w (.B k)) := by
  simp only [liftedOperator, map_sum, map_mul, gaugeConj_liftMul, gaugeConj_liftShift]
  simp only [qBracket, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  have he : (Pi.single (i + 1) a + Pi.single (i + 2) b : Fin 3 → ℤ) k = 1 ∨
      (Pi.single (i + 1) a + Pi.single (i + 2) b : Fin 3 → ℤ) k = -1 := by
    obtain rfl | rfl : k = i + 1 ∨ k = i + 2 := by revert hik; fin_cases i <;> fin_cases k <;> simp
    · rw [(shiftExponent_other i a b).1]; simpa using ha
    · rw [(shiftExponent_other i a b).2]; simpa using hb
  have alg : ∀ (r : K) (c : RatFun K) (d : Module.End K (ShiftSpace K)),
      r • (liftMul u c * d) = liftMul u (algebraMap K _ r * c) * d := fun r c d => by
    rw [map_mul, AlgHom.commutes, mul_assoc, Algebra.smul_def]
  rw [mul_assoc (liftMul u (shiftCoefficient w i a b)) _ (liftMul u _), liftShift_mul_liftMul,
    ← mul_assoc, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← map_mul]
  simp only [alg, ← sub_mul, ← map_sub]
  rw [gaugeFamily_step u h he]
  congr 2
  ring

end GenusTwoDAHA
