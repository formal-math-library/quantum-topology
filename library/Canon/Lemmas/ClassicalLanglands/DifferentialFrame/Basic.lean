import Canon.RingTheory.DifferentialFrame
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.NoncommRing

/-!
# Order and symbols over a differential frame

For a ring `D` with a differential frame over `R` this file sets up the normal form
`R[ξ₁, …, ξₙ] ≃+ D`, the order filtration in the form `orderLT d` (order `< d`), principal symbols,
and the rules for products and for commutators with functions.
-/

noncomputable section

open MvPolynomial

universe u v

namespace DifferentialFrame

variable {R : Type u} {D : Type v} [CommRing R] [Ring D] {n : ℕ}
variable (Φ : DifferentialFrame R D n)

/-- The normal form as an additive equivalence. -/
def nf : MvPolynomial (Fin n) R ≃+ D :=
  AddEquiv.ofBijective (normalFormHom Φ.coeff Φ.op Φ.op_commute) Φ.normalForm_bijective

/-- The monomial operator with exponent `α`. -/
def opMonomial (α : Fin n →₀ ℕ) : D :=
  monomialHom Φ.op Φ.op_commute (Multiplicative.ofAdd α)

@[simp]
theorem nf_monomial (α : Fin n →₀ ℕ) (c : R) :
    Φ.nf (monomial α c) = Φ.coeff c * Φ.opMonomial α :=
  AddMonoidAlgebra.liftNC_single _ _ _ _

theorem opMonomial_zero : Φ.opMonomial 0 = 1 :=
  map_one (monomialHom Φ.op Φ.op_commute)

theorem opMonomial_add (α β : Fin n →₀ ℕ) :
    Φ.opMonomial (α + β) = Φ.opMonomial α * Φ.opMonomial β :=
  map_mul (monomialHom Φ.op Φ.op_commute) (Multiplicative.ofAdd α) (Multiplicative.ofAdd β)

theorem opMonomial_single (i : Fin n) : Φ.opMonomial (Finsupp.single i 1) = Φ.op i := by
  show evalCommuting Φ.op Φ.op_commute (monomial (Finsupp.single i 1) 1) = Φ.op i
  simp [evalCommuting, ← X_pow_eq_monomial]

@[simp]
theorem nf_C (c : R) : Φ.nf (C c) = Φ.coeff c := by
  rw [← monomial_zero', nf_monomial, opMonomial_zero, mul_one]

@[simp]
theorem nf_one : Φ.nf 1 = 1 := by
  rw [← C_1, nf_C, map_one]

@[simp]
theorem nf_X (i : Fin n) : Φ.nf (X i) = Φ.op i := by
  rw [X, nf_monomial, opMonomial_single, map_one, one_mul]

theorem nf_C_mul (c : R) (s : MvPolynomial (Fin n) R) :
    Φ.nf (C c * s) = Φ.coeff c * Φ.nf s := by
  induction s using MvPolynomial.induction_on' with
  | monomial α d => rw [C_mul_monomial, nf_monomial, nf_monomial, map_mul, mul_assoc]
  | add p q hp hq => rw [mul_add, map_add, map_add, hp, hq, mul_add]

theorem nf_mul_monomial_one (s : MvPolynomial (Fin n) R) (β : Fin n →₀ ℕ) :
    Φ.nf (s * monomial β 1) = Φ.nf s * Φ.opMonomial β := by
  induction s using MvPolynomial.induction_on' with
  | monomial α d =>
    rw [monomial_mul, mul_one, nf_monomial, nf_monomial, opMonomial_add, mul_assoc]
  | add p q hp hq => rw [add_mul, map_add, map_add, hp, hq, add_mul]

theorem nf_mul_X (s : MvPolynomial (Fin n) R) (i : Fin n) :
    Φ.nf (s * X i) = Φ.nf s * Φ.op i := by
  rw [X, nf_mul_monomial_one, opMonomial_single]

theorem coeff_injective : Function.Injective Φ.coeff := fun a b h =>
  C_injective (Fin n) R <| Φ.nf.injective <| by rw [nf_C, nf_C, h]

/-! ### The order filtration -/

variable (R n) in
/-- Polynomials all of whose monomials have degree `< d`. -/
def polyLT (d : ℕ) : Submodule R (MvPolynomial (Fin n) R) :=
  restrictSupport R {α | α.degree < d}

theorem mem_polyLT {d : ℕ} {s : MvPolynomial (Fin n) R} :
    s ∈ polyLT R n d ↔ ∀ α, MvPolynomial.coeff α s ≠ 0 → α.degree < d := by
  rw [polyLT, mem_restrictSupport_iff]
  simp [Set.subset_def]

theorem polyLT_zero : polyLT R n 0 = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun s hs => MvPolynomial.ext _ _ fun α => ?_
  rw [coeff_zero]
  exact by_contra fun h => Nat.not_lt_zero _ (mem_polyLT.1 hs α h)

theorem polyLT_mono {a b : ℕ} (h : a ≤ b) : polyLT R n a ≤ polyLT R n b :=
  fun _ hs => mem_polyLT.2 fun α hα => (mem_polyLT.1 hs α hα).trans_le h

theorem monomial_mem_polyLT {d : ℕ} {α : Fin n →₀ ℕ} (c : R) (h : α.degree < d) :
    monomial α c ∈ polyLT R n d := by
  classical
  refine mem_polyLT.2 fun β hβ => ?_
  rw [coeff_monomial] at hβ
  rw [← (ite_ne_right_iff.1 hβ).1]
  exact h

/-- Induction over the monomials of degree `< d`. -/
theorem polyLT_induction {d : ℕ} {P : MvPolynomial (Fin n) R → Prop}
    (zero : P 0) (add : ∀ p q, P p → P q → P (p + q))
    (mono : ∀ α c, Finsupp.degree α < d → P (monomial α c))
    {s : MvPolynomial (Fin n) R} (hs : s ∈ polyLT R n d) : P s := by
  rw [s.as_sum]
  exact Finset.sum_induction _ P add zero fun α hα =>
    mono α _ (mem_polyLT.1 hs α (mem_support_iff.1 hα))

theorem isHomogeneous_mem_polyLT {a : ℕ} {s : MvPolynomial (Fin n) R} (hs : s.IsHomogeneous a) :
    s ∈ polyLT R n (a + 1) :=
  mem_polyLT.2 fun α hα => by
    by_contra h
    exact hα (hs.coeff_eq_zero (by omega))

theorem mem_polyLT_totalDegree (s : MvPolynomial (Fin n) R) :
    s ∈ polyLT R n (s.totalDegree + 1) :=
  mem_polyLT.2 fun _ hα =>
    Nat.lt_succ_of_le (le_totalDegree (mem_support_iff.2 hα))

theorem mul_mem_polyLT {a b : ℕ} {s t : MvPolynomial (Fin n) R} (hs : s ∈ polyLT R n (a + 1))
    (ht : t ∈ polyLT R n b) : s * t ∈ polyLT R n (a + b) := by
  refine polyLT_induction (P := fun t => s * t ∈ polyLT R n (a + b))
    (by rw [mul_zero]; exact zero_mem _) (fun p q hp hq => by rw [mul_add]; exact add_mem hp hq)
    (fun β d hβ => ?_) ht
  refine polyLT_induction (P := fun s => s * monomial β d ∈ polyLT R n (a + b))
    (by rw [zero_mul]; exact zero_mem _) (fun p q hp hq => by rw [add_mul]; exact add_mem hp hq)
    (fun α c hα => ?_) hs
  rw [monomial_mul]
  refine monomial_mem_polyLT _ ?_
  rw [map_add]
  omega

theorem mul_X_mem_polyLT {d : ℕ} {s : MvPolynomial (Fin n) R} (hs : s ∈ polyLT R n d) (i : Fin n) :
    s * X i ∈ polyLT R n (d + 1) := by
  rw [mul_comm, add_comm d 1]
  exact mul_mem_polyLT (isHomogeneous_mem_polyLT (isHomogeneous_X R i)) hs

/-- Operators of order `< d`. -/
def orderLT (d : ℕ) : AddSubgroup D :=
  (polyLT R n d).toAddSubgroup.map Φ.nf.toAddMonoidHom

theorem mem_orderLT {d : ℕ} {P : D} : P ∈ Φ.orderLT d ↔ Φ.nf.symm P ∈ polyLT R n d := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    simpa using hs
  · intro h
    exact ⟨_, h, Φ.nf.apply_symm_apply P⟩

theorem nf_mem_orderLT {d : ℕ} {s : MvPolynomial (Fin n) R} (hs : s ∈ polyLT R n d) :
    Φ.nf s ∈ Φ.orderLT d :=
  ⟨s, hs, rfl⟩

theorem orderLT_zero : Φ.orderLT 0 = ⊥ := by
  rw [orderLT, polyLT_zero, Submodule.bot_toAddSubgroup, AddSubgroup.map_bot]

theorem orderLT_mono {a b : ℕ} (h : a ≤ b) : Φ.orderLT a ≤ Φ.orderLT b :=
  fun _ hP => Φ.mem_orderLT.2 (polyLT_mono h (Φ.mem_orderLT.1 hP))

theorem exists_mem_orderLT (P : D) : ∃ d, P ∈ Φ.orderLT (d + 1) :=
  ⟨_, Φ.mem_orderLT.2 (mem_polyLT_totalDegree _)⟩

theorem coeff_mem_orderLT (f : R) : Φ.coeff f ∈ Φ.orderLT 1 := by
  rw [← Φ.nf_C]
  exact Φ.nf_mem_orderLT (isHomogeneous_mem_polyLT (isHomogeneous_C _ f))

theorem one_mem_orderLT : (1 : D) ∈ Φ.orderLT 1 := by
  simpa using Φ.coeff_mem_orderLT 1

theorem op_mem_orderLT (i : Fin n) : Φ.op i ∈ Φ.orderLT 2 := by
  rw [← Φ.nf_X]
  exact Φ.nf_mem_orderLT (isHomogeneous_mem_polyLT (isHomogeneous_X R i))

theorem mul_op_mem_orderLT {d : ℕ} {P : D} (hP : P ∈ Φ.orderLT d) (i : Fin n) :
    P * Φ.op i ∈ Φ.orderLT (d + 1) := by
  obtain ⟨s, hs, rfl⟩ := hP
  show Φ.nf s * Φ.op i ∈ _
  rw [← Φ.nf_mul_X]
  exact Φ.nf_mem_orderLT (mul_X_mem_polyLT hs i)

theorem coeff_mul_mem_orderLT {d : ℕ} {P : D} (hP : P ∈ Φ.orderLT d) (c : R) :
    Φ.coeff c * P ∈ Φ.orderLT d := by
  obtain ⟨s, hs, rfl⟩ := hP
  show Φ.coeff c * Φ.nf s ∈ _
  rw [← Φ.nf_C_mul, C_mul']
  exact Φ.nf_mem_orderLT (Submodule.smul_mem _ c hs)

/-- The derivation of the symbols induced by the commutator with `f`: the sum of the `∂ᵢ f`
times the partial derivatives in the `ξᵢ`. -/
def hamiltonian (f : R) : Derivation R (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R) :=
  mkDerivation R fun i => C (Φ.der i f)

theorem hamiltonian_apply (f : R) (s : MvPolynomial (Fin n) R) :
    Φ.hamiltonian f s = ∑ i, C (Φ.der i f) * pderiv i s := by
  classical
  induction s using MvPolynomial.induction_on with
  | C a => simp [hamiltonian]
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p j hp =>
    rw [Derivation.leibniz, hp, hamiltonian, mkDerivation_X, smul_eq_mul, smul_eq_mul,
      Finset.mul_sum]
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      Pi.single_apply]
    congr 1
    · rw [Finset.sum_eq_single j] <;> simp +contextual [eq_comm, mul_comm]
    · exact Finset.sum_congr rfl fun i _ => by ring

theorem hamiltonian_mul_X (f : R) (s : MvPolynomial (Fin n) R) (i : Fin n) :
    Φ.hamiltonian f (s * X i) = C (Φ.der i f) * s + Φ.hamiltonian f s * X i := by
  rw [Derivation.leibniz, hamiltonian, mkDerivation_X, smul_eq_mul, smul_eq_mul]
  ring

theorem pderiv_mem_polyLT {d : ℕ} {s : MvPolynomial (Fin n) R} (hs : s ∈ polyLT R n (d + 1))
    (i : Fin n) : pderiv i s ∈ polyLT R n d := by
  refine polyLT_induction (P := fun s => pderiv i s ∈ polyLT R n d)
    (by rw [map_zero]; exact zero_mem _) (fun p q hp hq => by rw [map_add]; exact add_mem hp hq)
    (fun α c hα => ?_) hs
  rw [pderiv_monomial]
  by_cases h0 : α i = 0
  · simp [h0]
  · refine monomial_mem_polyLT _ ?_
    have hle : Finsupp.single i 1 ≤ α := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h0)
    have h := congrArg (Finsupp.degree (R := ℕ)) (tsub_add_cancel_of_le hle)
    rw [map_add, Finsupp.degree_single] at h
    omega

theorem hamiltonian_mem_polyLT {d : ℕ} {s : MvPolynomial (Fin n) R}
    (hs : s ∈ polyLT R n (d + 1)) (f : R) : Φ.hamiltonian f s ∈ polyLT R n d := by
  rw [Φ.hamiltonian_apply]
  exact Submodule.sum_mem _ fun i _ => by
    rw [C_mul']; exact Submodule.smul_mem _ _ (pderiv_mem_polyLT hs i)

/-- An exponent of positive degree has a positive entry. -/
theorem exists_eq_add_single {α : Fin n →₀ ℕ} (h : α ≠ 0) :
    ∃ β i, α = β + Finsupp.single i 1 := by
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 h
  exact ⟨_, i, (tsub_add_cancel_of_le
    (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))).symm⟩

/-- The commutator of an operator of order `≤ d` with a function has order `≤ d - 1` and symbol
given by `hamiltonian`. -/
theorem commutator_coeff_sub_mem (d : ℕ) : ∀ (f : R) {s : MvPolynomial (Fin n) R},
    s ∈ polyLT R n (d + 1) →
      Φ.nf s * Φ.coeff f - Φ.coeff f * Φ.nf s - Φ.nf (Φ.hamiltonian f s) ∈
        Φ.orderLT (d - 1) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro f s hs
  refine polyLT_induction (P := fun s => Φ.nf s * Φ.coeff f - Φ.coeff f * Φ.nf s -
    Φ.nf (Φ.hamiltonian f s) ∈ Φ.orderLT (d - 1)) (by simp) ?_ (fun α c hα => ?_) hs
  · intro p q hp hq
    convert add_mem hp hq using 1
    simp only [map_add, add_mul, mul_add]
    abel
  by_cases h0 : α = 0
  · subst h0
    rw [show (monomial (0 : Fin n →₀ ℕ) c) = C c from rfl, nf_C, ← map_mul, ← map_mul,
      mul_comm c f, sub_self, hamiltonian, derivation_C, map_zero, sub_zero]
    exact zero_mem _
  obtain ⟨β, i, rfl⟩ := exists_eq_add_single h0
  rw [map_add, Finsupp.degree_single] at hα
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have hs' : monomial β c ∈ polyLT R n (e + 1) := monomial_mem_polyLT _ (by omega)
  have hmem : monomial (β + Finsupp.single i 1) c = monomial β c * X i := by
    rw [X, monomial_mul, mul_one]
  set P := Φ.nf (monomial β c) with hP
  have h1 := ih e (by omega) (Φ.der i f) hs'
  have h2 := ih e (by omega) f hs'
  have key : P * Φ.op i * Φ.coeff f - Φ.coeff f * (P * Φ.op i) -
      (Φ.coeff (Φ.der i f) * P + Φ.nf (Φ.hamiltonian f (monomial β c)) * Φ.op i) =
      (P * Φ.coeff (Φ.der i f) - Φ.coeff (Φ.der i f) * P) +
        (P * Φ.coeff f - Φ.coeff f * P - Φ.nf (Φ.hamiltonian f (monomial β c))) * Φ.op i := by
    rw [mul_assoc P (Φ.op i), Φ.op_coeff]
    noncomm_ring
  rw [hmem, Φ.nf_mul_X, hamiltonian_mul_X, map_add, Φ.nf_C_mul, Φ.nf_mul_X, key,
    Nat.add_sub_cancel]
  refine add_mem ?_ ?_
  · rw [← sub_add_cancel (_ - _) (Φ.nf (Φ.hamiltonian (Φ.der i f) (monomial β c)))]
    exact add_mem (Φ.orderLT_mono (Nat.sub_le e 1) h1)
      (Φ.nf_mem_orderLT (Φ.hamiltonian_mem_polyLT hs' _))
  · rcases Nat.eq_zero_or_pos e with he | he
    · subst he
      rw [Nat.zero_sub, orderLT_zero, AddSubgroup.mem_bot] at h2
      rw [h2, zero_mul]
      exact zero_mem _
    · have := Φ.mul_op_mem_orderLT h2 i
      rwa [Nat.sub_add_cancel he] at this

theorem commutator_coeff_mem {d : ℕ} {P : D} (hP : P ∈ Φ.orderLT (d + 1)) (f : R) :
    P * Φ.coeff f - Φ.coeff f * P ∈ Φ.orderLT d := by
  obtain ⟨s, hs, rfl⟩ := hP
  rw [← sub_add_cancel (_ - _) (Φ.nf (Φ.hamiltonian f s))]
  exact add_mem (Φ.orderLT_mono (Nat.sub_le d 1) (Φ.commutator_coeff_sub_mem d f hs))
    (Φ.nf_mem_orderLT (Φ.hamiltonian_mem_polyLT hs f))

/-! ### Products and symbols -/

theorem mul_opMonomial_mem {d : ℕ} {P : D} (hP : P ∈ Φ.orderLT d) (β : Fin n →₀ ℕ) :
    P * Φ.opMonomial β ∈ Φ.orderLT (d + β.degree) := by
  obtain ⟨s, hs, rfl⟩ := hP
  show Φ.nf s * _ ∈ _
  rw [← Φ.nf_mul_monomial_one, mul_comm, add_comm d]
  exact Φ.nf_mem_orderLT (mul_mem_polyLT (monomial_mem_polyLT _ (Nat.lt_succ_self _)) hs)

/-- The product of normal forms is the normal form of the product up to lower order. -/
theorem nf_mul_sub_mem {a b : ℕ} {s t : MvPolynomial (Fin n) R} (hs : s ∈ polyLT R n (a + 1))
    (ht : t ∈ polyLT R n (b + 1)) : Φ.nf s * Φ.nf t - Φ.nf (s * t) ∈ Φ.orderLT (a + b) := by
  refine polyLT_induction (P := fun t => Φ.nf s * Φ.nf t - Φ.nf (s * t) ∈ Φ.orderLT (a + b))
    (by simp) ?_ (fun β g hβ => ?_) ht
  · intro p q hp hq
    convert add_mem hp hq using 1
    simp only [mul_add, map_add]
    abel
  have h : Φ.nf s * Φ.nf (monomial β g) - Φ.nf (s * monomial β g) =
      (Φ.nf s * Φ.coeff g - Φ.coeff g * Φ.nf s) * Φ.opMonomial β := by
    rw [show s * monomial β g = C g * s * monomial β 1 by
        rw [mul_comm (C g) s, mul_assoc, C_mul_monomial, mul_one],
      nf_mul_monomial_one, nf_C_mul, nf_monomial, sub_mul, mul_assoc (Φ.coeff g) _ _, mul_assoc]
  rw [h]
  exact Φ.orderLT_mono (by omega)
    (Φ.mul_opMonomial_mem (Φ.commutator_coeff_mem (Φ.nf_mem_orderLT hs) g) β)

theorem mul_mem_orderLT {a b : ℕ} {P Q : D} (hP : P ∈ Φ.orderLT (a + 1))
    (hQ : Q ∈ Φ.orderLT b) : P * Q ∈ Φ.orderLT (a + b) := by
  rcases b with _ | b
  · rw [orderLT_zero, AddSubgroup.mem_bot] at hQ
    rw [hQ, mul_zero]
    exact zero_mem _
  obtain ⟨s, hs, rfl⟩ := hP
  obtain ⟨t, ht, rfl⟩ := hQ
  show Φ.nf s * Φ.nf t ∈ _
  rw [← sub_add_cancel (Φ.nf s * Φ.nf t) (Φ.nf (s * t))]
  exact add_mem (Φ.orderLT_mono (by omega) (Φ.nf_mul_sub_mem hs ht))
    (Φ.nf_mem_orderLT (mul_mem_polyLT (a := a) (b := b + 1) hs ht))

/-- The principal symbol in degree `a`. -/
def symbol (a : ℕ) : D →+ MvPolynomial (Fin n) R :=
  (homogeneousComponent a).toAddMonoidHom.comp Φ.nf.symm.toAddMonoidHom

theorem symbol_apply (a : ℕ) (P : D) :
    Φ.symbol a P = homogeneousComponent a (Φ.nf.symm P) := rfl

theorem symbol_isHomogeneous (a : ℕ) (P : D) : (Φ.symbol a P).IsHomogeneous a :=
  homogeneousComponent_isHomogeneous _ _

theorem symbol_eq_zero {a : ℕ} {P : D} (hP : P ∈ Φ.orderLT a) : Φ.symbol a P = 0 := by
  refine MvPolynomial.ext _ _ fun α => ?_
  rw [symbol_apply, coeff_homogeneousComponent, coeff_zero]
  split_ifs with h
  · by_contra hne
    exact absurd (mem_polyLT.1 (Φ.mem_orderLT.1 hP) α hne) (by omega)
  · rfl

theorem symbol_nf {a : ℕ} {s : MvPolynomial (Fin n) R} (hs : s.IsHomogeneous a) :
    Φ.symbol a (Φ.nf s) = s := by
  rw [symbol_apply, AddEquiv.symm_apply_apply, homogeneousComponent_eq_self hs]

theorem sub_nf_symbol_mem {a : ℕ} {P : D} (hP : P ∈ Φ.orderLT (a + 1)) :
    P - Φ.nf (Φ.symbol a P) ∈ Φ.orderLT a := by
  rw [mem_orderLT, map_sub, AddEquiv.symm_apply_apply, mem_polyLT]
  intro α hα
  rw [coeff_sub, symbol_apply, coeff_homogeneousComponent] at hα
  split_ifs at hα with h
  · exact absurd (sub_self _) hα
  · rw [sub_zero] at hα
    have := mem_polyLT.1 (Φ.mem_orderLT.1 hP) α hα
    omega

theorem mem_orderLT_of_symbol_eq_zero {a : ℕ} {P : D} (hP : P ∈ Φ.orderLT (a + 1))
    (h : Φ.symbol a P = 0) : P ∈ Φ.orderLT a := by
  simpa [h] using Φ.sub_nf_symbol_mem hP

theorem nf_symbol_mem_orderLT (a : ℕ) (P : D) : Φ.nf (Φ.symbol a P) ∈ Φ.orderLT (a + 1) :=
  Φ.nf_mem_orderLT (isHomogeneous_mem_polyLT (Φ.symbol_isHomogeneous a P))

theorem symbol_mul {a b : ℕ} {P Q : D} (hP : P ∈ Φ.orderLT (a + 1))
    (hQ : Q ∈ Φ.orderLT (b + 1)) :
    Φ.symbol (a + b) (P * Q) = Φ.symbol a P * Φ.symbol b Q := by
  set s := Φ.symbol a P with hs
  set t := Φ.symbol b Q with ht
  have hdecomp : P * Q - Φ.nf (s * t) =
      (Φ.nf s * Φ.nf t - Φ.nf (s * t)) + Φ.nf s * (Q - Φ.nf t) + (P - Φ.nf s) * Q := by
    noncomm_ring
  have hmem : P * Q - Φ.nf (s * t) ∈ Φ.orderLT (a + b) := by
    rw [hdecomp]
    refine add_mem (add_mem (Φ.nf_mul_sub_mem
      (isHomogeneous_mem_polyLT (Φ.symbol_isHomogeneous a P))
      (isHomogeneous_mem_polyLT (Φ.symbol_isHomogeneous b Q)))
      (Φ.mul_mem_orderLT (Φ.nf_symbol_mem_orderLT a P) (Φ.sub_nf_symbol_mem hQ))) ?_
    rcases a with _ | a
    · have h := Φ.sub_nf_symbol_mem hP
      rw [orderLT_zero, AddSubgroup.mem_bot] at h
      rw [hs, h, zero_mul]
      exact zero_mem _
    · rw [show a + 1 + b = a + (b + 1) by omega]
      exact Φ.mul_mem_orderLT (Φ.sub_nf_symbol_mem hP) hQ
  have h := Φ.symbol_eq_zero hmem
  rwa [map_sub, Φ.symbol_nf ((Φ.symbol_isHomogeneous a P).mul (Φ.symbol_isHomogeneous b Q)),
    sub_eq_zero] at h

theorem commutator_mem_orderLT {a b : ℕ} {P Q : D} (hP : P ∈ Φ.orderLT (a + 1))
    (hQ : Q ∈ Φ.orderLT (b + 1)) : P * Q - Q * P ∈ Φ.orderLT (a + b) := by
  refine Φ.mem_orderLT_of_symbol_eq_zero ?_ ?_
  · refine sub_mem ?_ ?_
    · rw [add_assoc]; exact Φ.mul_mem_orderLT hP hQ
    · rw [show a + b + 1 = b + (a + 1) by omega]; exact Φ.mul_mem_orderLT hQ hP
  · rw [map_sub, Φ.symbol_mul hP hQ, add_comm a b, Φ.symbol_mul hQ hP, mul_comm, sub_self]

/-- A partial derivative lowers the degree of a form by one. -/
theorem isHomogeneous_pderiv {a : ℕ} {s : MvPolynomial (Fin n) R} (hs : s.IsHomogeneous (a + 1))
    (i : Fin n) : (pderiv i s).IsHomogeneous a := by
  rw [s.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun α hα => ?_
  rw [pderiv_monomial]
  by_cases h0 : α i = 0
  · simp [h0, isHomogeneous_zero]
  · refine isHomogeneous_monomial _ ?_
    have hle : Finsupp.single i 1 ≤ α := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h0)
    have h := congrArg (Finsupp.degree (R := ℕ)) (tsub_add_cancel_of_le hle)
    rw [map_add, Finsupp.degree_single] at h
    have hα' : α.degree = a + 1 := by
      by_contra hne
      exact mem_support_iff.1 hα (hs.coeff_eq_zero hne)
    omega

theorem symbol_commutator_coeff {a : ℕ} {P : D} (hP : P ∈ Φ.orderLT (a + 2)) (f : R) :
    Φ.symbol a (P * Φ.coeff f - Φ.coeff f * P) = Φ.hamiltonian f (Φ.symbol (a + 1) P) := by
  set s := Φ.symbol (a + 1) P with hs
  have hs' : s ∈ polyLT R n (a + 2) :=
    isHomogeneous_mem_polyLT (Φ.symbol_isHomogeneous (a + 1) P)
  have h1 := Φ.commutator_coeff_mem (Φ.sub_nf_symbol_mem hP) f
  have h2 := Φ.commutator_coeff_sub_mem (a + 1) f hs'
  rw [Nat.add_sub_cancel] at h2
  have h3 := Φ.symbol_eq_zero (add_mem h1 h2)
  have hhom : (Φ.hamiltonian f s).IsHomogeneous a := by
    rw [Φ.hamiltonian_apply]
    exact IsHomogeneous.sum _ _ _ fun i _ =>
      (isHomogeneous_pderiv (Φ.symbol_isHomogeneous (a + 1) P) i).C_mul _
  have e : (P - Φ.nf s) * Φ.coeff f - Φ.coeff f * (P - Φ.nf s) +
      (Φ.nf s * Φ.coeff f - Φ.coeff f * Φ.nf s - Φ.nf (Φ.hamiltonian f s)) =
      P * Φ.coeff f - Φ.coeff f * P - Φ.nf (Φ.hamiltonian f s) := by
    noncomm_ring
  rwa [e, map_sub, Φ.symbol_nf hhom, sub_eq_zero] at h3

end DifferentialFrame
