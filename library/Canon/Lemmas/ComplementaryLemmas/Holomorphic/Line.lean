import Canon.AlgebraicGeometry.DModule.HolomorphicOperators
import Canon.Lemmas.ComplementaryLemmas.Holomorphic.Sections
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Differential operators on the complex line

The differential operators on an open subset of the complex line are, near every point, the finite
sums of the `a_i (d/dz)^i` with holomorphic `a_i`. An operator that commutes with the coordinate `z`
is the multiplication by a function, since a function that vanishes at `p` is divisible by `z - p`.
The commutators with the coordinate give the general case.

## Main results

* `ComplementaryLemmas.Holomorphic.Line.partialOp`: the operator `d/dz`.
* `ComplementaryLemmas.Holomorphic.Line.HasOrderLE.exists_eq_sum`: the normal form.
* `ComplementaryLemmas.Holomorphic.Line.eq_of_sum_eq_sum`: its coefficients are unique.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace DerivedGeometry
open scoped Manifold ContDiff

namespace ComplementaryLemmas.Holomorphic.Line

variable {U V W : Opens ℂ}

/-- The derivative. -/
def derivative (V : Opens ℂ) : Derivation ℂ (Fn V) (Fn V) where
  toFun f := ofDiff V (deriv (extend f)) ((differentiableOn_extend f).deriv V.isOpen)
  map_add' f g := ContMDiffMap.ext fun x => by
    have h := (extend_eventuallyEq (f := f + g) (F := extend f + extend g)
      (fun y => by simp) x).deriv_eq
    simp [h, deriv_add (differentiableAt_extend f x) (differentiableAt_extend g x)]
  map_smul' c f := ContMDiffMap.ext fun x => by
    have h := (extend_eventuallyEq (f := c • f) (F := c • extend f) (fun y => by simp) x).deriv_eq
    simp [h, deriv_const_smul _ (differentiableAt_extend f x)]
  map_one_eq_zero' := ContMDiffMap.ext fun x => by
    have h := (extend_eventuallyEq (f := (1 : Fn V)) (F := fun _ => 1)
      (fun y => by simp) x).deriv_eq
    simp [h]
  leibniz' f g := ContMDiffMap.ext fun x => by
    have h := (extend_eventuallyEq (f := f * g) (F := extend f * extend g)
      (fun y => by simp) x).deriv_eq
    simp [h, deriv_mul (differentiableAt_extend f x) (differentiableAt_extend g x)]
    ring

theorem derivative_apply (f : Fn V) (x : V) : derivative V f x = deriv (extend f) x := rfl

theorem derivative_ofDiff (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F V) (x : V) :
    derivative V (ofDiff V F hF) x = deriv F x :=
  (extend_eventuallyEq (fun _ => rfl) x).deriv_eq

theorem restrict_derivative (h : W ≤ V) (f : Fn V) :
    restrictFunctions 𝓘(ℂ) h (derivative V f) =
      derivative W (restrictFunctions 𝓘(ℂ) h f) :=
  ContMDiffMap.ext fun x => by
    rw [restrictFunctions_apply, derivative_apply, derivative_apply]
    refine (extend_eventuallyEq (fun y => ?_) x).deriv_eq.symm
    rw [restrictFunctions_apply, ← extend_apply]

/-- The algebra of differential operators on an open subset of the complex line. -/
def Op (U : Opens ℂ) : Type := operatorsOn 𝓘(ℂ) U

instance : Ring (Op U) := inferInstanceAs (Ring (operatorsOn 𝓘(ℂ) U))

instance : Algebra ℂ (Op U) := inferInstanceAs (Algebra ℂ (operatorsOn 𝓘(ℂ) U))

/-- The action of an operator on the functions on a smaller open subset. -/
def Op.app (Q : Op U) (h : V ≤ U) : Fn V →ₗ[ℂ] Fn V := Q.1 ⟨V, h⟩

theorem Op.ext {P Q : Op U} (h : ∀ (V) (h : V ≤ U) (f : Fn V), P.app h f = Q.app h f) : P = Q :=
  Subtype.ext (funext fun V => LinearMap.ext (h V.1 V.2))

theorem Op.mul_app (P Q : Op U) (h : V ≤ U) (f : Fn V) : (P * Q).app h f = P.app h (Q.app h f) :=
  rfl

theorem Op.restrict_app (Q : Op U) (h : V ≤ U) (h' : W ≤ V) (f : Fn V) :
    restrictFunctions 𝓘(ℂ) h' (Q.app h f) = Q.app (h'.trans h) (restrictFunctions 𝓘(ℂ) h' f) :=
  Q.2.1 ⟨V, h⟩ ⟨W, h'.trans h⟩ h' f

/-- Differentiation as an operator. -/
def partialOp (U : Opens ℂ) : Op U :=
  ⟨fun V => (derivative V.1 : Fn V.1 →ₗ[ℂ] Fn V.1), fun _ _ h f => restrict_derivative h f,
    fun _ _ => ⟨⊤, trivial, 1, fun V _ => (derivative V.1).isDifferentialOperatorLE_one⟩⟩

theorem partialOp_app (h : V ≤ U) (g : Fn V) : (partialOp U).app h g = derivative V g :=
  rfl

/-- Multiplication by a function as an operator. -/
def mulOp (U : Opens ℂ) : Fn U →ₐ[ℂ] Op U :=
  AlgHom.codRestrict
    (AlgHom.pi fun V : {V : Opens ℂ // V ≤ U} =>
      (Algebra.lmul ℂ (Fn V.1)).comp (restrictFunctions 𝓘(ℂ) V.2))
    (operatorsOn 𝓘(ℂ) U) fun _ => ⟨fun _ _ h g => map_mul (restrictFunctions 𝓘(ℂ) h) _ g,
      fun _ _ => ⟨⊤, trivial, 0, fun _ _ => IsDifferentialOperatorLE.lsmul _⟩⟩

theorem mulOp_app (f : Fn U) (h : V ≤ U) (g : Fn V) :
    (mulOp U f).app h g = restrictFunctions 𝓘(ℂ) h f * g :=
  rfl

theorem partialOp_mul_mulOp (f : Fn U) :
    partialOp U * mulOp U f = mulOp U f * partialOp U + mulOp U (derivative U f) :=
  Op.ext fun V h g => by
    change derivative V (restrictFunctions 𝓘(ℂ) h f * g) =
      restrictFunctions 𝓘(ℂ) h f * derivative V g +
        restrictFunctions 𝓘(ℂ) h (derivative U f) * g
    rw [restrict_derivative, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm g]

/-- The coordinate. -/
def coord (U : Opens ℂ) : Fn U := ofDiff U id differentiableOn_id

theorem derivative_coord : derivative U (coord U) = 1 :=
  ContMDiffMap.ext fun x => (derivative_ofDiff id differentiableOn_id x).trans (deriv_id _)

theorem partialOp_mul_coord (U : Opens ℂ) :
    partialOp U * mulOp U (coord U) = mulOp U (coord U) * partialOp U + 1 := by
  rw [partialOp_mul_mulOp, derivative_coord, map_one]

/-- The operators that commute with the coordinate are the functions. -/
theorem eq_mulOp_of_commute {Q : Op U} (hQ : Q * mulOp U (coord U) = mulOp U (coord U) * Q) :
    Q = mulOp U (Q.app le_rfl 1) := by
  refine Op.ext fun V h f => ContMDiffMap.ext fun p => ?_
  have hz (g : Fn V) : Q.app h (coord V * g) = coord V * Q.app h g :=
    congrArg (fun P : Op U => P.app h g) hQ
  let g : Fn V := ofDiff V (dslope (extend f) p)
    ((Complex.differentiableOn_dslope (V.isOpen.mem_nhds p.2)).2 (differentiableOn_extend f))
  have hf : f = (f p) • (1 : Fn V) + (coord V * g - (p : ℂ) • g) :=
    ContMDiffMap.ext fun x => by
      have h := sub_smul_dslope (extend f) (p : ℂ) (x : ℂ)
      rw [extend_apply, extend_apply, smul_eq_mul, sub_mul] at h
      change f x = f p * 1 + ((x : ℂ) * dslope (extend f) p x - (p : ℂ) * dslope (extend f) p x)
      rw [h]
      ring
  have h1 : Q.app h 1 = restrictFunctions 𝓘(ℂ) h (Q.app le_rfl 1) :=
    (Q.restrict_app le_rfl h 1).symm
  have h2 : Q.app h f = (f p) • Q.app h 1 + (coord V * Q.app h g - (p : ℂ) • Q.app h g) := by
    conv_lhs => rw [hf]
    rw [map_add, map_sub, map_smul, map_smul, hz]
  rw [h2, mulOp_app, ← h1]
  change f p * Q.app h 1 p + ((p : ℂ) * Q.app h g p - (p : ℂ) * Q.app h g p) = Q.app h 1 p * f p
  ring

/-- The operator has order at most `n`. -/
def HasOrderLE (n : ℕ) (Q : Op U) : Prop :=
  ∀ (V) (h : V ≤ U), IsDifferentialOperatorLE (Fn V) n (Q.app h)

section Algebra

variable {A D : Type*} [CommRing A] [Algebra ℂ A] [Ring D] [Algebra ℂ D] (m : A →ₐ[ℂ] D) {d : D}
  {z : A}

theorem pow_mul_of_commutator (hd : d * m z = m z * d + 1) (i : ℕ) :
    d ^ (i + 1) * m z = m z * d ^ (i + 1) + ((i + 1 : ℕ) : ℂ) • d ^ i := by
  induction i with
  | zero => simpa using hd
  | succ i ih =>
    rw [pow_succ', mul_assoc, ih, mul_add, ← mul_assoc, hd, add_mul, mul_smul_comm, ← pow_succ',
      one_mul, mul_assoc, ← pow_succ', add_assoc]
    push_cast
    module

theorem exists_sum_of_commutator (hd : d * m z = m z * d + 1)
    (hc : ∀ Q, Q * m z = m z * Q → ∃ a, Q = m a) {n : ℕ} {Q : D} {b : ℕ → A}
    (hb : Q * m z - m z * Q = ∑ i ∈ Finset.range n, m (b i) * d ^ i) :
    ∃ a : ℕ → A, Q = ∑ i ∈ Finset.range (n + 1), m (a i) * d ^ i := by
  let c (i : ℕ) : A := ((i + 1 : ℕ) : ℂ)⁻¹ • b i
  let R := ∑ i ∈ Finset.range n, m (c i) * d ^ (i + 1)
  have hR : R * m z - m z * R = Q * m z - m z * Q := by
    rw [hb, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : ((i + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 i.succ_ne_zero
    rw [mul_assoc, pow_mul_of_commutator m hd, mul_add, ← mul_assoc, ← map_mul, mul_comm (c i),
      map_mul, mul_assoc, add_sub_cancel_left, mul_smul_comm, map_smul, smul_mul_assoc,
      smul_smul, mul_inv_cancel₀ h2, one_smul]
  obtain ⟨a, ha⟩ := hc (Q - R) (by rw [sub_mul, mul_sub, sub_eq_sub_iff_sub_eq_sub, hR])
  refine ⟨fun i => Nat.casesOn i a c, ?_⟩
  rw [Finset.sum_range_succ', pow_zero, mul_one]
  exact sub_eq_iff_eq_add'.1 ha

/-- The coefficients of an operator are determined by it. -/
theorem eq_zero_of_sum_eq_zero (hm : Function.Injective m) (hd : d * m z = m z * d + 1) {n : ℕ}
    {a : ℕ → A} (h : ∑ i ∈ Finset.range n, m (a i) * d ^ i = 0) : ∀ i < n, a i = 0 := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    have h1 : ∑ i ∈ Finset.range n, m (((i + 1 : ℕ) : ℂ) • a (i + 1)) * d ^ i = 0 := by
      have h2 : (∑ i ∈ Finset.range (n + 1), m (a i) * d ^ i) * m z -
          m z * ∑ i ∈ Finset.range (n + 1), m (a i) * d ^ i = 0 := by
        rw [h, zero_mul, mul_zero, sub_zero]
      rw [← h2, Finset.sum_range_succ', add_mul, mul_add, add_sub_add_comm, pow_zero, mul_one,
        ← map_mul, ← map_mul, mul_comm z, sub_self, add_zero, Finset.sum_mul, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc, pow_mul_of_commutator m hd, mul_add, ← mul_assoc, ← map_mul,
        mul_comm (a (i + 1)), map_mul, mul_assoc, add_sub_cancel_left, mul_smul_comm, map_smul,
        smul_mul_assoc]
    have h3 : ∀ i < n, a (i + 1) = 0 := fun i hi => by
      have h4 : ((i + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 i.succ_ne_zero
      have h5 := congrArg (((i + 1 : ℕ) : ℂ)⁻¹ • ·) (ih h1 i hi)
      simpa only [smul_smul, inv_mul_cancel₀ h4, one_smul, smul_zero] using h5
    rw [Finset.sum_range_succ', Finset.sum_eq_zero, zero_add, pow_zero, mul_one] at h
    · rintro (- | i) hi
      · exact hm (h.trans (map_zero m).symm)
      · exact h3 i (Nat.lt_of_succ_lt_succ hi)
    · intro i hi
      rw [h3 i (Finset.mem_range.1 hi), map_zero, zero_mul]

/-- A product with an operator of order one, and its highest coefficient. -/
theorem exists_mul_sum_eq {δ : A → A} (hδ : ∀ f, d * m f = m f * d + m (δ f)) (a b : A) (n : ℕ)
    (q : ℕ → A) : ∃ r : ℕ → A, r (n + 1) = a * q n ∧
      (m a * d + m b) * ∑ i ∈ Finset.range (n + 1), m (q i) * d ^ i =
        ∑ i ∈ Finset.range (n + 2), m (r i) * d ^ i := by
  have key (i : ℕ) : (m a * d + m b) * (m (q i) * d ^ i) =
      m (a * q i) * d ^ (i + 1) + m (a * δ (q i) + b * q i) * d ^ i := by
    rw [add_mul, mul_assoc (m a), ← mul_assoc d, hδ, add_mul, mul_assoc (m (q i)), ← pow_succ',
      mul_add, map_add, map_mul, map_mul, map_mul, add_mul]
    noncomm_ring
  induction n with
  | zero =>
    refine ⟨fun i => if i = 1 then a * q 0 else a * δ (q 0) + b * q 0, if_pos rfl, ?_⟩
    simpa [Finset.sum_range_succ, add_comm] using key 0
  | succ n ih =>
    obtain ⟨r, -, hr⟩ := ih
    refine ⟨fun i => if i = n + 2 then a * q (n + 1) else
      if i = n + 1 then r (n + 1) + (a * δ (q (n + 1)) + b * q (n + 1)) else r i, if_pos rfl, ?_⟩
    have h : ∑ i ∈ Finset.range (n + 1), m (if i = n + 2 then a * q (n + 1) else
        if i = n + 1 then r (n + 1) + (a * δ (q (n + 1)) + b * q (n + 1)) else r i) * d ^ i =
        ∑ i ∈ Finset.range (n + 1), m (r i) * d ^ i :=
      Finset.sum_congr rfl fun i hi => by
        have := Finset.mem_range.1 hi
        rw [if_neg (by omega), if_neg (by omega)]
    rw [Finset.sum_range_succ _ (n + 1), mul_add, hr, key, Finset.sum_range_succ _ (n + 1),
      Finset.sum_range_succ _ (n + 2), Finset.sum_range_succ _ (n + 1)]
    simp only [h, if_true, show n + 1 ≠ n + 2 by omega, if_false, map_add m (r _),
      add_mul (m (r _))]
    abel

/-- An operator of order one whose symbol is no zero divisor is no left zero divisor. -/
theorem eq_zero_of_mul_sum_eq_zero (hm : Function.Injective m) (hd : d * m z = m z * d + 1)
    {δ : A → A} (hδ : ∀ f, d * m f = m f * d + m (δ f)) {a b : A} (ha : ∀ f, a * f = 0 → f = 0)
    {n : ℕ} {q : ℕ → A} (h : (m a * d + m b) * ∑ i ∈ Finset.range n, m (q i) * d ^ i = 0) :
    ∑ i ∈ Finset.range n, m (q i) * d ^ i = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨r, hr, hr'⟩ := exists_mul_sum_eq m hδ a b n q
    have h1 : q n = 0 :=
      ha _ (hr.symm.trans
        (eq_zero_of_sum_eq_zero m hm hd (hr'.symm.trans h) _ (Nat.lt_succ_self _)))
    rw [Finset.sum_range_succ, h1, map_zero, zero_mul, add_zero] at h ⊢
    exact ih h

end Algebra

/-- **The normal form of an operator.** -/
theorem HasOrderLE.exists_eq_sum {n : ℕ} {Q : Op U} (hQ : HasOrderLE n Q) :
    ∃ a : ℕ → Fn U, Q = ∑ i ∈ Finset.range (n + 1), mulOp U (a i) * partialOp U ^ i := by
  induction n generalizing Q with
  | zero =>
    refine ⟨fun _ => Q.app le_rfl 1, ?_⟩
    rw [Finset.sum_range_one, pow_zero, mul_one]
    exact eq_mulOp_of_commute (Op.ext fun V h f => hQ V h (coord V) f)
  | succ n ih =>
    have h1 : HasOrderLE n (Q * mulOp U (coord U) - mulOp U (coord U) * Q) := fun V h =>
      hQ V h (coord V)
    obtain ⟨b, hb⟩ := ih h1
    exact exists_sum_of_commutator (mulOp U) (partialOp_mul_coord U)
      (fun Q hQ => ⟨_, eq_mulOp_of_commute hQ⟩) hb

theorem mulOp_injective (U : Opens ℂ) : Function.Injective (mulOp U) := fun f g h => by
  have h1 := congrArg (fun P : Op U => P.app le_rfl 1) h
  exact ContMDiffMap.ext fun y => by
    have h2 := congrArg (fun F : Fn U => F y) h1
    change f y * 1 = g y * 1 at h2
    rwa [mul_one, mul_one] at h2

/-- **The coefficients of the normal form are unique.** -/
theorem eq_of_sum_eq_sum {n : ℕ} {a b : ℕ → Fn U}
    (h : ∑ i ∈ Finset.range n, mulOp U (a i) * partialOp U ^ i =
      ∑ i ∈ Finset.range n, mulOp U (b i) * partialOp U ^ i) : ∀ i < n, a i = b i := by
  have h1 : ∑ i ∈ Finset.range n, mulOp U ((a - b) i) * partialOp U ^ i = 0 := by
    rw [← sub_eq_zero.2 h, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.sub_apply, map_sub, sub_mul]
  exact fun i hi => sub_eq_zero.1
    (eq_zero_of_sum_eq_zero (mulOp U) (mulOp_injective U) (partialOp_mul_coord U) h1 i hi)

theorem hasOrderLE_partialOp (U : Opens ℂ) : HasOrderLE 1 (partialOp U) := fun V _ =>
  (derivative V).isDifferentialOperatorLE_one

theorem hasOrderLE_mulOp (f : Fn U) (n : ℕ) : HasOrderLE n (mulOp U f) := fun V _ =>
  (IsDifferentialOperatorLE.lsmul (M := Fn V) _).mono n.zero_le

end ComplementaryLemmas.Holomorphic.Line
