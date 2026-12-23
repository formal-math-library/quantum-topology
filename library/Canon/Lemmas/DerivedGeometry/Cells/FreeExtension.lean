import Canon.DerivedGeometry.DG.DegreeZeroCycles
import Canon.Lemmas.DerivedGeometry.AnimatedDG.OrderedMonomial
import Canon.Lemmas.DerivedGeometry.Cells.Exponent

/-!
# Free extensions of a commutative dg algebra

For a commutative dg algebra `B` and generators of natural degrees, the graded commutative algebra
of `B` with the generators freely adjoined: the combinations of ordered monomials with
coefficients in `B`, an odd generator occurring at most once. With the differential of the
coefficients it is a commutative dg algebra, in which the generators are cycles.

* `DerivedGeometry.FreeExtension`: the underlying algebra.
* `DerivedGeometry.freeExtension`: the commutative dg algebra.
* `DerivedGeometry.FreeExtension.induction_on`: induction over the generators.
-/

universe u

open CategoryTheory DirectSum

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The combinations of allowed monomials with coefficients in `B`. -/
def FreeExtension (B : CommDGAlgCat.{u} k) {ι : Type u} (n : ι → ℕ) : Type u :=
  FreeExtension.Exponent n →₀ B.obj.carrier

namespace FreeExtension

variable {B : CommDGAlgCat.{u} k} {ι : Type u} {n : ι → ℕ}

noncomputable instance : AddCommGroup (FreeExtension B n) :=
  inferInstanceAs (AddCommGroup (Exponent n →₀ B.obj.carrier))

noncomputable instance : Module k (FreeExtension B n) :=
  inferInstanceAs (Module k (Exponent n →₀ B.obj.carrier))

variable (B n) in
/-- The term `a x^e`, zero when the exponent is not allowed. -/
noncomputable def monomial (e : ι →₀ ℕ) : B.obj.carrier →ₗ[k] FreeExtension B n := by
  classical
  exact if h : IsAllowed n e then Finsupp.lsingle (⟨e, h⟩ : Exponent n) else 0

theorem monomial_coe (e : Exponent n) (a : B.obj.carrier) :
    monomial B n e.1 a = Finsupp.single e a := by
  classical
  rw [monomial]
  simp [e.2]
  rfl

theorem monomial_of_not_isAllowed {e : ι →₀ ℕ} (h : ¬IsAllowed n e) (a : B.obj.carrier) :
    monomial B n e a = 0 := by
  classical
  rw [monomial]
  simp [h]

/-- The coefficient of an allowed monomial. -/
noncomputable def coeff (e : Exponent n) : FreeExtension B n →ₗ[k] B.obj.carrier :=
  Finsupp.lapply e

@[ext] theorem ext {p q : FreeExtension B n} (h : ∀ e, coeff e p = coeff e q) : p = q :=
  Finsupp.ext h

theorem coeff_monomial_self (e : Exponent n) (a : B.obj.carrier) :
    coeff e (monomial B n e.1 a) = a := by
  rw [monomial_coe]
  exact Finsupp.single_eq_same

theorem coeff_monomial_of_ne {e : Exponent n} {f : ι →₀ ℕ} (h : f ≠ e.1) (a : B.obj.carrier) :
    coeff e (monomial B n f a) = 0 := by
  by_cases hf : IsAllowed n f
  · rw [monomial_coe ⟨f, hf⟩]
    exact Finsupp.single_eq_of_ne fun h' => h (congrArg Subtype.val h').symm
  · rw [monomial_of_not_isAllowed hf, map_zero]

/-- A predicate closed under sums that holds on homogeneous terms holds everywhere. -/
theorem induction_homogeneous {C : FreeExtension B n → Prop} (zero : C 0)
    (add : ∀ p q, C p → C q → C (p + q))
    (mono : ∀ (e : ι →₀ ℕ) (i : ℤ) (a : B.obj.carrier), a ∈ B.obj.deg i → C (monomial B n e a))
    (p : FreeExtension B n) : C p := by
  change Exponent n →₀ B.obj.carrier at p
  induction p using Finsupp.induction_linear with
  | zero => exact zero
  | add p q hp hq => exact add p q hp hq
  | single e a =>
    rw [← monomial_coe e a]
    induction a using DirectSum.Decomposition.inductionOn B.obj.deg with
    | zero => rw [map_zero]; exact zero
    | add a a' ha ha' => rw [map_add]; exact add _ _ ha ha'
    | @homogeneous i a => exact mono e.1 i a.1 a.2

/-- Linear maps out of the extension agree when they agree on homogeneous terms. -/
theorem lhom_ext {M : Type*} [AddCommGroup M] [Module k M]
    {f g : FreeExtension B n →ₗ[k] M}
    (h : ∀ (e : ι →₀ ℕ) (i : ℤ) (a : B.obj.carrier), a ∈ B.obj.deg i →
      f (monomial B n e a) = g (monomial B n e a)) : f = g :=
  LinearMap.ext fun p => induction_homogeneous (C := fun p => f p = g p) (by simp)
    (fun p q hp hq => by rw [map_add, hp, hq, map_add]) h p

/-- The iterated sign of the degree on a homogeneous element. -/
theorem degreeSign_pow_apply (p : ℕ) {i : ℤ} {a : B.obj.carrier} (ha : a ∈ B.obj.deg i) :
    (CommDGAlgCat.degreeSign B ^ p) a = (((p : ℤ) * i).negOnePow : ℤ) • a := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_zsmul, CommDGAlgCat.degreeSign_apply ha, smul_smul,
      ← Units.val_mul, ← Int.negOnePow_add]
    push_cast
    rw [add_mul, one_mul]

variable (B n) in
/-- The elements of a given degree. -/
noncomputable def deg (N : ℤ) : Submodule k (FreeExtension B n) where
  carrier := {p | ∀ e : Exponent n, coeff e p ∈ B.obj.deg (N - weight n e.1)}
  zero_mem' e := by simp
  add_mem' {p q} hp hq e := by simpa using add_mem (hp e) (hq e)
  smul_mem' c p hp e := by simpa using Submodule.smul_mem _ c (hp e)

theorem mem_deg {N : ℤ} {p : FreeExtension B n} :
    p ∈ deg B n N ↔ ∀ e : Exponent n, coeff e p ∈ B.obj.deg (N - weight n e.1) :=
  Iff.rfl

theorem monomial_mem_deg {i N : ℤ} {a : B.obj.carrier} (ha : a ∈ B.obj.deg i) {e : ι →₀ ℕ}
    (h : i + weight n e = N) : monomial B n e a ∈ deg B n N := fun f => by
  by_cases hf : e = f.1
  · subst hf
    rw [coeff_monomial_self, ← h, add_sub_cancel_right]
    exact ha
  · rw [coeff_monomial_of_ne hf]
    exact zero_mem _

/-- An element of a given degree is a sum of terms of that degree. -/
theorem deg_induction {N : ℤ} {C : FreeExtension B n → Prop} {p : FreeExtension B n}
    (hp : p ∈ deg B n N) (zero : C 0) (add : ∀ p q, C p → C q → C (p + q))
    (mono : ∀ (e : ι →₀ ℕ) (a : B.obj.carrier), a ∈ B.obj.deg (N - weight n e) →
      C (monomial B n e a)) : C p := by
  have h : (p : Exponent n →₀ B.obj.carrier).sum Finsupp.single = p :=
    Finsupp.sum_single (p : Exponent n →₀ B.obj.carrier)
  rw [← h]
  refine Finset.sum_induction _ C add zero fun e _ => ?_
  have := mono e.1 _ (hp e)
  rw [monomial_coe] at this
  exact this

variable (B n) in
/-- A term on a homogeneous piece. -/
noncomputable def piece (e : ι →₀ ℕ) (i : ℤ) :
    B.obj.deg i →ₗ[k] deg B n (i + weight n e) where
  toFun a := ⟨monomial B n e a.1, monomial_mem_deg a.2 rfl⟩
  map_add' a b := Subtype.ext (map_add _ a.1 b.1)
  map_smul' c a := Subtype.ext (map_smul _ c a.1)

variable (B n) in
/-- The splitting of an element into homogeneous parts. -/
noncomputable def split : FreeExtension B n →ₗ[k] ⨁ N, deg B n N :=
  Finsupp.lsum k fun e : Exponent n =>
    (DirectSum.toModule k ℤ _ fun i =>
      (lof k ℤ (fun N => deg B n N) (i + weight n e.1)).comp (piece B n e.1 i)) ∘ₗ
      (decomposeLinearEquiv B.obj.deg).toLinearMap

theorem split_monomial {i N : ℤ} {a : B.obj.carrier} (ha : a ∈ B.obj.deg i) {e : ι →₀ ℕ}
    (h : i + weight n e = N) :
    split B n (monomial B n e a) =
      lof k ℤ (fun N => deg B n N) N ⟨monomial B n e a, monomial_mem_deg ha h⟩ := by
  subst h
  by_cases he : IsAllowed n e
  · have hs : split B n (monomial B n e a) =
        (DirectSum.toModule k ℤ _ fun i =>
          (lof k ℤ (fun N => deg B n N) (i + weight n e)).comp (piece B n e i))
          (decomposeLinearEquiv B.obj.deg a) := by
      rw [monomial_coe ⟨e, he⟩]
      exact Finsupp.lsum_single _ _ _ _
    rw [hs, decomposeLinearEquiv_apply_coe B.obj.deg i ⟨a, ha⟩, DirectSum.toModule_lof]
    rfl
  · simp only [monomial_of_not_isAllowed he, map_zero]
    exact (map_zero (lof k ℤ (fun N => deg B n N) _)).symm

variable (B n) in
/-- The differential of the coefficients. -/
noncomputable def coeffD : FreeExtension B n →ₗ[k] FreeExtension B n :=
  Finsupp.mapRange.linearMap B.obj.d

theorem coeffD_monomial (e : ι →₀ ℕ) (a : B.obj.carrier) :
    coeffD B n (monomial B n e a) = monomial B n e (B.obj.d a) := by
  by_cases he : IsAllowed n e
  · rw [monomial_coe ⟨e, he⟩, monomial_coe ⟨e, he⟩]
    exact Finsupp.mapRange_single (hf := map_zero B.obj.d)
  · simp [monomial_of_not_isAllowed he]

variable [LinearOrder ι]

variable (B n) in
/-- The product of the terms in two exponents. -/
noncomputable def mulTerm (e f : ι →₀ ℕ) :
    B.obj.carrier →ₗ[k] B.obj.carrier →ₗ[k] FreeExtension B n :=
  ((crossing n e f : ℤ).negOnePow : ℤ) •
    ((LinearMap.mul k B.obj.carrier).compl₂ (CommDGAlgCat.degreeSign B ^ weight n e)).compr₂
      (monomial B n (e + f))

variable (B n) in
/-- The product. -/
noncomputable def mulHom :
    FreeExtension B n →ₗ[k] FreeExtension B n →ₗ[k] FreeExtension B n :=
  Finsupp.lsum k fun e : Exponent n =>
    LinearMap.flip (Finsupp.lsum k fun f : Exponent n => (mulTerm B n e.1 f.1).flip)

noncomputable instance : Mul (FreeExtension B n) :=
  ⟨fun p q => mulHom B n p q⟩

noncomputable instance : One (FreeExtension B n) :=
  ⟨monomial B n 0 1⟩

omit [LinearOrder ι] in
theorem one_def : (1 : FreeExtension B n) = monomial B n 0 1 := rfl

theorem mul_def (p q : FreeExtension B n) : p * q = mulHom B n p q := rfl

/-- The product of two terms. -/
theorem monomial_mul_monomial (e f : ι →₀ ℕ) (a b : B.obj.carrier) :
    monomial B n e a * monomial B n f b = ((crossing n e f : ℤ).negOnePow : ℤ) •
      monomial B n (e + f) (a * (CommDGAlgCat.degreeSign B ^ weight n e) b) := by
  rw [mul_def]
  by_cases he : IsAllowed n e
  · by_cases hf : IsAllowed n f
    · rw [monomial_coe ⟨e, he⟩, monomial_coe ⟨f, hf⟩]
      simp only [mulHom]
      erw [Finsupp.lsum_single]
      erw [LinearMap.flip_apply, Finsupp.lsum_single]
      rfl
    · rw [monomial_of_not_isAllowed hf, monomial_of_not_isAllowed fun h => hf h.of_add_right,
        map_zero, smul_zero]
  · rw [monomial_of_not_isAllowed he, monomial_of_not_isAllowed fun h => he h.of_add_left,
      map_zero, LinearMap.zero_apply, smul_zero]

/-- The product of a term with a homogeneous term. -/
theorem monomial_mul_monomial_of_mem (e f : ι →₀ ℕ) (a : B.obj.carrier) {j : ℤ}
    {b : B.obj.carrier} (hb : b ∈ B.obj.deg j) :
    monomial B n e a * monomial B n f b =
      (((crossing n e f : ℤ) + weight n e * j).negOnePow : ℤ) •
        monomial B n (e + f) (a * b) := by
  rw [monomial_mul_monomial, degreeSign_pow_apply _ hb, mul_smul_comm, map_zsmul, smul_smul,
    ← Units.val_mul, ← Int.negOnePow_add]

noncomputable instance : NonUnitalNonAssocRing (FreeExtension B n) where
  left_distrib p q r := map_add (mulHom B n p) q r
  right_distrib p q r := LinearMap.map_add₂ (mulHom B n) p q r
  zero_mul p := LinearMap.map_zero₂ (mulHom B n) p
  mul_zero p := map_zero (mulHom B n p)

theorem smul_mul' (c : k) (p q : FreeExtension B n) : c • p * q = c • (p * q) :=
  LinearMap.map_smul₂ (mulHom B n) c p q

theorem mul_smul' (c : k) (p q : FreeExtension B n) : p * c • q = c • (p * q) :=
  map_smul (mulHom B n p) c q

theorem zsmul_mul' (c : ℤ) (p q : FreeExtension B n) : c • p * q = c • (p * q) :=
  map_zsmul (LinearMap.flip (mulHom B n) q) c p

theorem mul_zsmul' (c : ℤ) (p q : FreeExtension B n) : p * c • q = c • (p * q) :=
  map_zsmul (mulHom B n p) c q

protected theorem mul_assoc' (p q r : FreeExtension B n) : p * q * r = p * (q * r) := by
  induction p using induction_homogeneous with
  | zero => simp
  | add p p' hp hp' => rw [add_mul, add_mul, hp, hp', add_mul]
  | mono e i a ha =>
    induction q using induction_homogeneous with
    | zero => simp
    | add q q' hq hq' => rw [mul_add, add_mul, hq, hq', add_mul, mul_add]
    | mono f j b hb =>
      induction r using induction_homogeneous with
      | zero => simp
      | add r r' hr hr' => rw [mul_add, hr, hr', mul_add, mul_add]
      | mono g l c hc =>
        rw [monomial_mul_monomial_of_mem e f a hb, zsmul_mul',
          monomial_mul_monomial_of_mem (e + f) g (a * b) hc, smul_smul,
          monomial_mul_monomial_of_mem f g b hc, mul_zsmul',
          monomial_mul_monomial_of_mem e (f + g) a (SetLike.mul_mem_graded hb hc), smul_smul,
          add_assoc, mul_assoc, ← Units.val_mul, ← Units.val_mul, ← Int.negOnePow_add,
          ← Int.negOnePow_add, crossing_add_left, crossing_add_right, weight_add]
        push_cast
        ring_nf

protected theorem one_mul' (p : FreeExtension B n) : 1 * p = p := by
  induction p using induction_homogeneous with
  | zero => simp
  | add p q hp hq => rw [mul_add, hp, hq]
  | mono e i a ha => simp [one_def, monomial_mul_monomial_of_mem 0 e 1 ha]

protected theorem mul_one' (p : FreeExtension B n) : p * 1 = p := by
  induction p using induction_homogeneous with
  | zero => simp
  | add p q hp hq => rw [add_mul, hp, hq]
  | mono e i a ha =>
    simp [one_def, monomial_mul_monomial_of_mem e 0 a (SetLike.one_mem_graded B.obj.deg)]

noncomputable instance : Ring (FreeExtension B n) where
  mul_assoc := FreeExtension.mul_assoc'
  one_mul := FreeExtension.one_mul'
  mul_one := FreeExtension.mul_one'

noncomputable instance : Algebra k (FreeExtension B n) :=
  Algebra.ofModule smul_mul' fun c p q => mul_smul' c p q

noncomputable instance gradedMonoid : SetLike.GradedMonoid (deg B n) where
  one_mem := monomial_mem_deg (SetLike.one_mem_graded B.obj.deg) (by simp)
  mul_mem M N p q hp hq := by
    refine deg_induction (C := fun p => p * q ∈ deg B n (M + N)) hp (by simp)
      (fun p p' h h' => by rw [add_mul]; exact add_mem h h') fun e a ha => ?_
    refine deg_induction (C := fun q => monomial B n e a * q ∈ deg B n (M + N)) hq (by simp)
      (fun q q' h h' => by rw [mul_add]; exact add_mem h h') fun f b hb => ?_
    rw [monomial_mul_monomial_of_mem e f a hb]
    refine zsmul_mem (monomial_mem_deg (SetLike.mul_mem_graded ha hb) ?_) _
    rw [weight_add]
    push_cast
    ring

noncomputable instance gradedAlgebra : GradedAlgebra (deg B n) :=
  { gradedMonoid (B := B) (n := n) with
    decompose' := split B n
    left_inv := fun p => by
      induction p using induction_homogeneous with
      | zero => rw [map_zero, map_zero]
      | add p q hp hq => rw [map_add, map_add, hp, hq]
      | mono e i a ha =>
        rw [split_monomial ha rfl, lof_eq_of, DirectSum.coeAddMonoidHom_of]
    right_inv := fun x => by
      induction x using DirectSum.induction_on with
      | zero => rw [map_zero, map_zero]
      | add x y hx hy => rw [map_add, map_add, hx, hy]
      | of N x =>
        rw [DirectSum.coeAddMonoidHom_of]
        obtain ⟨p, hp⟩ := x
        suffices ∃ h : p ∈ deg B n N,
            split B n p = lof k ℤ (fun N => deg B n N) N ⟨p, h⟩ from this.2.trans
              (by rw [lof_eq_of])
        refine deg_induction (C := fun p => ∃ h : p ∈ deg B n N,
          split B n p = lof k ℤ (fun N => deg B n N) N ⟨p, h⟩) hp ⟨zero_mem _, ?_⟩ ?_
          fun e a ha => ⟨monomial_mem_deg ha (sub_add_cancel _ _),
            split_monomial ha (sub_add_cancel _ _)⟩
        · rw [map_zero]
          exact (map_zero (lof k ℤ (fun N => deg B n N) N)).symm
        · rintro p q ⟨hp, ep⟩ ⟨hq, eq⟩
          exact ⟨add_mem hp hq, by rw [map_add, ep, eq, ← map_add]; rfl⟩ }

theorem coeffD_mul {N : ℤ} {p : FreeExtension B n} (q : FreeExtension B n)
    (hp : p ∈ deg B n N) :
    coeffD B n (p * q) = coeffD B n p * q + (N.negOnePow : ℤ) • (p * coeffD B n q) := by
  refine deg_induction (C := fun p => coeffD B n (p * q) =
    coeffD B n p * q + (N.negOnePow : ℤ) • (p * coeffD B n q)) hp (by simp) (fun p p' h h' => ?_)
    fun e a ha => ?_
  · rw [add_mul, map_add, h, h', map_add, add_mul, add_mul, smul_add]
    abel
  induction q using induction_homogeneous with
  | zero => simp
  | add q q' h h' =>
    rw [mul_add, map_add, h, h', map_add, mul_add, mul_add, smul_add]
    abel
  | mono f j b hb =>
    rw [monomial_mul_monomial_of_mem e f a hb, map_zsmul, coeffD_monomial, coeffD_monomial,
      coeffD_monomial, monomial_mul_monomial_of_mem e f _ hb,
      monomial_mul_monomial_of_mem e f a (B.obj.d_mem hb), B.obj.d_mul b ha, map_add, map_zsmul,
      smul_add, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul, ← Int.negOnePow_add,
      ← Int.negOnePow_add]
    congr 3
    rw [Int.negOnePow_eq_iff]
    exact ⟨0, by ring⟩

end FreeExtension

open FreeExtension in
/-- The free extension of `B` on generators that are cycles. -/
noncomputable def freeExtension (B : CommDGAlgCat.{u} k) {ι : Type u} [LinearOrder ι]
    (n : ι → ℕ) : CommDGAlgCat.{u} k where
  obj :=
    { carrier := FreeExtension B n
      deg := FreeExtension.deg B n
      d := coeffD B n
      d_mem := fun {N p} hp => by
        refine deg_induction (C := fun p => coeffD B n p ∈ FreeExtension.deg B n (N - 1)) hp
          (by simp) (fun p q h h' => by rw [map_add]; exact add_mem h h') fun e a ha => ?_
        rw [coeffD_monomial]
        exact monomial_mem_deg (B.obj.d_mem ha) (by ring)
      d_d := fun p => by
        induction p using induction_homogeneous with
        | zero => simp
        | add p q hp hq => simp [hp, hq]
        | mono e i a ha => rw [coeffD_monomial, coeffD_monomial, B.obj.d_d, map_zero]
      d_mul := coeffD_mul }
  property := fun {M N p q} hp hq => by
    refine deg_induction (C := fun p => p * q = ((M * N).negOnePow : ℤ) • (q * p)) hp (by simp)
      (fun p p' h h' => by rw [add_mul, mul_add, h, h', smul_add]) fun e a ha => ?_
    refine deg_induction
      (C := fun q => monomial B n e a * q = ((M * N).negOnePow : ℤ) • (q * monomial B n e a))
      hq (by simp) (fun q q' h h' => by rw [add_mul, mul_add, h, h', smul_add]) fun f b hb => ?_
    rw [monomial_mul_monomial_of_mem e f a hb, monomial_mul_monomial_of_mem f e b ha, add_comm f e,
      B.property ha hb, map_zsmul, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul,
      ← Int.negOnePow_add, ← Int.negOnePow_add]
    by_cases h : IsAllowed n (e + f)
    · congr 2
      rw [Int.negOnePow_eq_iff]
      obtain ⟨r, hr⟩ := even_crossing_add h
      refine ⟨(weight n e : ℤ) * (N - weight n f) - (crossing n f e : ℤ) -
        (M * N) + (M - weight n e) * (N - weight n f) + r, ?_⟩
      push_cast at hr
      linear_combination hr
    · rw [monomial_of_not_isAllowed h, smul_zero, smul_zero]

namespace FreeExtension

variable (B : CommDGAlgCat.{u} k) {ι : Type u} [LinearOrder ι] (n : ι → ℕ)

/-- The inclusion of the coefficients. -/
noncomputable def incl : B ⟶ freeExtension B n :=
  ObjectProperty.homMk
    { toAlgHom := AlgHom.ofLinearMap (monomial B n 0) rfl fun a b => by
        refine Eq.trans ?_ (monomial_mul_monomial 0 0 a b).symm
        simp
        rfl
      map_mem := fun {i a} ha => monomial_mem_deg ha (by simp)
      map_d := fun a => (coeffD_monomial 0 a).symm }

/-- A generator. -/
noncomputable def gen (i : ι) : FreeExtension B n :=
  monomial B n (Finsupp.single i 1) 1

variable {B n}

theorem incl_apply (a : B.obj.carrier) : (incl B n).hom.toAlgHom a = monomial B n 0 a := rfl

omit [LinearOrder ι] in
theorem gen_mem (i : ι) : gen B n i ∈ deg B n (n i : ℤ) :=
  monomial_mem_deg (SetLike.one_mem_graded B.obj.deg) (by simp)

theorem coeffD_gen (i : ι) : coeffD B n (gen B n i) = 0 := by
  rw [gen, coeffD_monomial, DGAlgCat.d_unit, map_zero]

/-- A term is the coefficient times the monomial. -/
theorem monomial_eq_mul (e : ι →₀ ℕ) (a : B.obj.carrier) :
    monomial B n e a = monomial B n 0 a * monomial B n e 1 := by
  rw [monomial_mul_monomial]
  simp

/-- The ordered monomial in the generators. -/
theorem orderedMonomial_gen (e : ι →₀ ℕ) :
    orderedMonomial (gen B n) e = monomial B n e 1 := by
  classical
  have hpow : ∀ (i : ι) (r : ℕ),
      gen B n i ^ r = monomial B n (Finsupp.single i r) 1 := by
    intro i r
    induction r with
    | zero => rw [pow_zero, Finsupp.single_zero]; rfl
    | succ r ih =>
      rw [pow_succ, ih, gen, monomial_mul_monomial_of_mem _ _ _ (SetLike.one_mem_graded B.obj.deg),
        crossing_eq_zero fun a ha b hb => le_of_eq ?_, ← Finsupp.single_add, mul_one]
      · simp
      · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset ha),
          Finset.mem_singleton.1 (Finsupp.support_single_subset hb)]
  suffices h : ∀ (s : Finset ι), ∀ e : ι →₀ ℕ, e.support = s →
      orderedMonomial (gen B n) e = monomial B n e 1 from h _ e rfl
  intro s
  induction s using Finset.induction_on_max with
  | empty =>
    intro e he
    rw [Finsupp.support_eq_empty.1 he]
    simp [orderedMonomial, one_def]
  | insert i s hlt ih =>
    intro e he
    have hi : i ∉ s := fun h => lt_irrefl i (hlt i h)
    have hsupp : (e.erase i).support = s := by
      rw [Finsupp.support_erase, he, Finset.erase_insert hi]
    have hsort : (insert i s).sort (· ≤ ·) = s.sort (· ≤ ·) ++ [i] := by
      refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (Finset.pairwise_sort _ _) ?_ ?_
      · refine List.pairwise_append.2 ⟨Finset.pairwise_sort _ _, List.pairwise_singleton _ _,
          fun a ha b hb => ?_⟩
        rw [List.mem_singleton.1 hb]
        exact (hlt a ((Finset.mem_sort _).1 ha)).le
      · refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) ?_).2 fun a => ?_
        · exact List.nodup_append.2 ⟨Finset.sort_nodup _ _, List.nodup_singleton i,
            fun a ha b hb => (List.mem_singleton.1 hb) ▸ (hlt a ((Finset.mem_sort _).1 ha)).ne⟩
        · simp [or_comm]
    have hsplit : orderedMonomial (gen B n) e =
        orderedMonomial (gen B n) (e.erase i) * gen B n i ^ e i := by
      rw [orderedMonomial, orderedMonomial, hsupp, he, hsort, List.map_append, List.prod_append,
        List.map_singleton, List.prod_singleton]
      refine congrArg (fun l => List.prod l * gen B n i ^ e i) (List.map_congr_left fun a ha => ?_)
      rw [Finsupp.erase_ne (hlt a ((Finset.mem_sort _).1 ha)).ne]
    rw [hsplit, ih _ hsupp, hpow, monomial_mul_monomial_of_mem _ _ _
      (SetLike.one_mem_graded B.obj.deg), crossing_eq_zero fun a ha b hb => ?_,
      Finsupp.erase_add_single, mul_one]
    · simp
    · rw [hsupp] at ha
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hb)]
      exact (hlt a ha).le

/-- A predicate that holds on the coefficients and is stable under sums and under multiplication
by coefficients and by generators holds everywhere. -/
theorem induction_on {C : FreeExtension B n → Prop} (one : C 1)
    (add : ∀ p q, C p → C q → C (p + q))
    (coeff_mul : ∀ a p, C p → C (monomial B n 0 a * p))
    (gen_mul : ∀ i p, C p → C (gen B n i * p)) (p : FreeExtension B n) : C p := by
  have zero : C 0 := by simpa using coeff_mul 0 1 one
  have mono : ∀ e, C (monomial B n e 1) := by
    intro e
    induction e using Finsupp.induction with
    | zero => exact one
    | single_add i r e _ hr0 ih =>
      clear zero hr0
      induction r with
      | zero => rwa [Finsupp.single_zero, zero_add]
      | succ r hr =>
        have h := coeff_mul ((((crossing n (Finsupp.single i 1) (Finsupp.single i r + e) : ℤ)
          ).negOnePow : ℤ) • (1 : B.obj.carrier)) _ (gen_mul i _ hr)
        rw [gen, monomial_mul_monomial_of_mem _ _ _ (SetLike.one_mem_graded B.obj.deg), map_zsmul,
          zsmul_mul', mul_zsmul', smul_smul, ← Units.val_mul, mul_zero, add_zero,
          Int.units_mul_self, Units.val_one, one_smul, mul_one, ← monomial_eq_mul, ← add_assoc,
          ← Finsupp.single_add, add_comm 1 r] at h
        exact h
  induction p using induction_homogeneous with
  | zero => exact zero
  | add p q hp hq => exact add p q hp hq
  | mono e i a _ => rw [monomial_eq_mul]; exact coeff_mul a _ (mono e)

/-- Algebra maps out of a free extension agree when they agree on coefficients and generators. -/
theorem algHom_ext {A : Type*} [Ring A] [Algebra k A] {f g : FreeExtension B n →ₐ[k] A}
    (hB : ∀ a, f (monomial B n 0 a) = g (monomial B n 0 a))
    (hgen : ∀ i, f (gen B n i) = g (gen B n i)) : f = g :=
  AlgHom.ext fun p => induction_on (C := fun p => f p = g p) (by simp)
    (fun p q hp hq => by rw [map_add, hp, hq, map_add])
    (fun a p hp => by rw [map_mul, hB, hp, map_mul])
    (fun i p hp => by rw [map_mul, hgen, hp, map_mul]) p

end FreeExtension

end DerivedGeometry
