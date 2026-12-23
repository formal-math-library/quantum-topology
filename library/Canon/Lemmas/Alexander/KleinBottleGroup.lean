import Canon.Lemmas.Alexander.Split
import Canon.RingTheory.ModuleOrder
import Canon.Lemmas.RingTheory.ModuleOrder
import Mathlib.Data.ZMod.Basic

/-!
# The group of the Klein bottle

The group `⟨a, b | a² = b²⟩` of the Klein bottle is `ℤ ⋊ ℤ` for the module `ℤ[T;T⁻¹] / (1 + T)`.
Its Alexander module for the projection has order `1 + T`.

## Main definitions and results

* `Alexander.KleinBottle.Gp`: the group, with its generators `genA`, `genB`.
* `Alexander.KleinBottle.lift`: two elements with equal squares define a homomorphism on it.
* `Alexander.KleinBottle.parity`: the homomorphism to `ℤ/2` that vanishes on `a` and not on `b`.
* `Alexander.KleinBottle.isOrder_module`: the order of its Alexander module is `1 + T`.
* `Alexander.KleinBottle.finite_of_surjective`: a commutative quotient in which an element off
  the kernel of the projection dies is finite.
-/

noncomputable section

namespace Alexander.KleinBottle

open LaurentPolynomial SemidirectProduct Multiplicative

/-- The module `ℤ[T;T⁻¹] / (1 + T)`: the integers with `T` acting as `-1`. -/
abbrev Coeff : Type := ℤ[T;T⁻¹] ⧸ Ideal.span {(1 + T 1 : ℤ[T;T⁻¹])}

/-- The group of the Klein bottle, as `ℤ ⋊ ℤ`. -/
abbrev Gp : Type := Multiplicative Coeff ⋊[monomialAut Coeff] Multiplicative ℤ

/-- The generator `a`, which maps to `1`. -/
def genA : Gp := inr (ofAdd 1)

/-- The generator of the fibre. -/
def fibre : Gp := inl (ofAdd (1 : Coeff))

/-- The generator `b = (1, 1)`. -/
def genB : Gp := fibre * genA

/-- In the module `T` is `-1`. -/
theorem mk_T_one : Ideal.Quotient.mk (Ideal.span {(1 + T 1 : ℤ[T;T⁻¹])}) (T 1) = -1 := by
  rw [eq_neg_iff_add_eq_zero, add_comm, ← map_one (Ideal.Quotient.mk _), ← map_add,
    Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton_self _

/-- The value of a Laurent polynomial at `-1`. -/
def evalNegOne : ℤ[T;T⁻¹] →+* ℤ := eval₂ (RingHom.id ℤ) (-1)

/-- Two ring homomorphisms on Laurent polynomials over `ℤ` that agree at `T` are equal. -/
theorem ringHom_ext_T {R : Type*} [Ring R] {f g : ℤ[T;T⁻¹] →+* R} (h : f (T 1) = g (T 1)) :
    f = g := by
  have hinv : f (T (-1)) = g (T (-1)) := by
    have e1 : f (T (-1)) * f (T 1) = 1 := by rw [← map_mul, ← T_add]; simp
    have e2 : g (T 1) * g (T (-1)) = 1 := by rw [← map_mul, ← T_add]; simp
    calc f (T (-1)) = f (T (-1)) * (g (T 1) * g (T (-1))) := by rw [e2, mul_one]
      _ = g (T (-1)) := by rw [← mul_assoc, ← h, e1, one_mul]
  refine AddMonoidAlgebra.ringHom_ext (fun b => ?_) fun n => ?_
  · exact DFunLike.congr_fun (RingHom.ext_int (f.comp C) (g.comp C)) b
  · change f (T n) = g (T n)
    induction n with
    | zero => simp
    | succ i ih => rw [T_add, map_mul, map_mul, ih, h]
    | pred i ih =>
      rw [show (-(i : ℤ) - 1) = -(i : ℤ) + (-1) by ring, T_add, map_mul, map_mul, ih, hinv]

/-- Every element of the module is the class of an integer. -/
theorem mk_eq_intCast (p : ℤ[T;T⁻¹]) :
    Ideal.Quotient.mk (Ideal.span {(1 + T 1 : ℤ[T;T⁻¹])}) p = (evalNegOne p : Coeff) := by
  refine DFunLike.congr_fun (ringHom_ext_T (f := Ideal.Quotient.mk _)
    (g := (Int.castRingHom Coeff).comp evalNegOne) ?_) p
  simp [mk_T_one, evalNegOne]

/-- The variable acts as `-1`. -/
theorem T_one_smul (x : Coeff) : (T 1 : ℤ[T;T⁻¹]) • x = -x := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← neg_one_mul (Ideal.Quotient.mk _ p), ← mk_T_one, ← map_mul]
  rfl

/-- Conjugation by `a` inverts the fibre. -/
theorem genA_mul_inl (x : Coeff) :
    genA * inl (ofAdd x) * genA⁻¹ = (inl (ofAdd x))⁻¹ := by
  rw [genA, ← map_inv inr, ← inl_aut, monomialAut_apply, toAdd_ofAdd, toAdd_ofAdd, T_one_smul,
    ofAdd_neg, map_inv]

/-- The square of `b` is the square of `a`. -/
theorem genB_sq : genB * genB = genA * genA := by
  have h := genA_mul_inl 1
  calc genB * genB = fibre * (genA * fibre * genA⁻¹) * (genA * genA) := by
        simp only [genB, mul_assoc, inv_mul_cancel_left]
    _ = genA * genA := by rw [fibre, h, mul_inv_cancel, one_mul]

/-- The square of `a` is central. -/
theorem commute_genA_sq (g : Gp) : Commute (genA * genA) g := by
  have h0 : ∀ x : Coeff, genA * inl (ofAdd x) = inl (ofAdd (-x)) * genA := fun x => by
    rw [← mul_inv_eq_iff_eq_mul, genA_mul_inl, ofAdd_neg, map_inv]
  have h1 : ∀ x : Coeff, Commute (genA * genA) (inl (ofAdd x)) := fun x => by
    rw [Commute, SemiconjBy, mul_assoc, h0, ← mul_assoc, h0, neg_neg, mul_assoc]
  rw [← inl_left_mul_inr_right g]
  refine (h1 g.left.toAdd).mul_right ?_
  have h2 : ∀ n : Multiplicative ℤ, Commute (inr (ofAdd (1 : ℤ)) : Gp) (inr n) := fun n =>
    (Commute.all (ofAdd (1 : ℤ)) n).map inr
  exact (h2 _).mul_left (h2 _)

/-- The class of an integer as a power of the fibre. -/
theorem inl_eq_fibre_zpow (x : Coeff) : ∃ n : ℤ, inl (ofAdd x) = fibre ^ n := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨evalNegOne p, ?_⟩
  rw [fibre, ← map_zpow, ← ofAdd_zsmul, zsmul_one, mk_eq_intCast]

/-- Every element is a power of the fibre times a power of `a`. -/
theorem exists_eq_fibre_zpow_mul (g : Gp) : ∃ i j : ℤ, g = fibre ^ i * genA ^ j := by
  obtain ⟨i, hi⟩ := inl_eq_fibre_zpow g.left.toAdd
  refine ⟨i, g.right.toAdd, ?_⟩
  rw [← hi, genA, ← map_zpow, ← ofAdd_zsmul, zsmul_one, ofAdd_toAdd]
  exact (inl_left_mul_inr_right g).symm

/-- The integer of an element of the module. -/
def coeffInt : Coeff →+* ℤ :=
  Ideal.Quotient.lift _ evalNegOne fun p hp => by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hp
    simp [evalNegOne]

variable {G : Type*} [Group G]

/-- The homomorphism given by two elements with equal squares. -/
def lift (A B : G) (h : B * B = A * A) : Gp →* G :=
  SemidirectProduct.lift
    ((zpowersHom G (B * A⁻¹)).comp (AddMonoidHom.toMultiplicative coeffInt.toAddMonoidHom))
    (zpowersHom G A) fun g => by
      have key : A * (B * A⁻¹) * A⁻¹ = (B * A⁻¹)⁻¹ := by
        calc A * (B * A⁻¹) * A⁻¹ = A * B⁻¹ * ((B * B) * (A * A)⁻¹) := by group
          _ = A * B⁻¹ := by rw [h, mul_inv_cancel, mul_one]
          _ = (B * A⁻¹)⁻¹ := by group
      have hconj : ∀ n : ℤ, A * (B * A⁻¹) ^ n * A⁻¹ = (B * A⁻¹) ^ (-n) := fun n => by
        rw [← conj_zpow, key, inv_zpow, zpow_neg]
      refine MonoidHom.ext fun x => ?_
      obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective x
      obtain ⟨n, rfl⟩ := Multiplicative.ofAdd.surjective g
      show (B * A⁻¹) ^ coeffInt ((T n : ℤ[T;T⁻¹]) • x) =
        A ^ n * (B * A⁻¹) ^ coeffInt x * (A ^ n)⁻¹
      have hx : ∀ y : Coeff, coeffInt ((T 1 : ℤ[T;T⁻¹]) • y) = -coeffInt y := fun y => by
        rw [T_one_smul, map_neg]
      induction n generalizing x with
      | zero => simp
      | succ i ih =>
        rw [T_add, mul_smul, ih, hx, ← hconj, zpow_add_one]
        group
      | pred i ih =>
        have hx' : coeffInt ((T (-1) : ℤ[T;T⁻¹]) • x) = -coeffInt x := by
          have e := hx ((T (-1) : ℤ[T;T⁻¹]) • x)
          rw [← mul_smul, ← T_add, add_neg_cancel, T_zero, one_smul] at e
          rw [e, neg_neg]
        have hk := hconj (-coeffInt x)
        rw [neg_neg] at hk
        rw [sub_eq_add_neg, T_add, mul_smul, ih, hx', ← sub_eq_add_neg, zpow_sub_one, ← hk]
        group

/-- The values of the homomorphism on the generators. -/
theorem lift_gen {A B : G} (h : B * B = A * A) :
    lift A B h genA = A ∧ lift A B h genB = B := by
  have hA : lift A B h genA = A := by simp [lift, genA]
  refine ⟨hA, ?_⟩
  rw [genB, map_mul, hA]
  simp [lift, fibre]

/-- The value of a Laurent polynomial at `1`, modulo two. -/
def evalOneModTwo : ℤ[T;T⁻¹] →+* ZMod 2 := eval₂ (Int.castRingHom (ZMod 2)) 1

/-- The class modulo two of an element of the module. -/
def coeffModTwo : Coeff →+* ZMod 2 :=
  Ideal.Quotient.lift _ evalOneModTwo fun p hp => by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hp
    simp [evalOneModTwo]
    exact mul_eq_zero_of_right _ rfl

/-- The parity of the fibre coordinate. -/
def parity : Gp →* Multiplicative (ZMod 2) :=
  SemidirectProduct.lift (AddMonoidHom.toMultiplicative coeffModTwo.toAddMonoidHom) 1 fun g => by
    refine MonoidHom.ext fun x => ?_
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective x.toAdd
    have h : coeffModTwo ((T g.toAdd : ℤ[T;T⁻¹]) • x.toAdd) = coeffModTwo x.toAdd := by
      rw [← hp]
      show evalOneModTwo (T g.toAdd * p) = evalOneModTwo p
      rw [map_mul, evalOneModTwo, eval₂_T]
      simp
    simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
      monomialAut_apply, MonoidHom.one_apply, map_one, MulAut.one_apply]
    exact congrArg ofAdd h

/-- The parity of the generators. -/
theorem parity_gen : parity genA = 1 ∧ parity genB = ofAdd 1 := by
  have h : parity genA = 1 := by simp [parity, genA]
  refine ⟨h, ?_⟩
  rw [genB, map_mul, h, mul_one]
  simp [parity, fibre]

/-- The projection of the generators. -/
theorem rightHom_gen : rightHom genA = ofAdd 1 ∧ rightHom genB = ofAdd 1 := by
  simp [genA, genB, fibre]

/-- The order of the Alexander module of the Klein bottle is `1 + T`. -/
theorem isOrder_module :
    _root_.Module.IsOrderB ℤ[T;T⁻¹]
      (Alexander.Module (rightHom : Gp →* Multiplicative ℤ) rightHom_surjective) (1 + T 1) :=
  (_root_.Module.isOrder_quotient_span_singleton _).map_linearEquiv (Module.ofSplitModule _).symm

/-- A homomorphism to a commutative group kills the squares of the fibre. -/
theorem map_fibre_sq {A : Type*} [CommGroup A] (f : Gp →* A) : f fibre ^ 2 = 1 := by
  have h := congrArg f (genA_mul_inl 1)
  rw [map_mul, map_mul, map_inv, map_inv, mul_inv_cancel_comm] at h
  rw [sq]
  nth_rw 2 [show f fibre = (f fibre)⁻¹ from h]
  exact mul_inv_cancel _

/-- An element of degree zero has square in the commutator subgroup. -/
theorem map_sq_eq_one {A : Type*} [CommGroup A] (f : Gp →* A) {g : Gp} (hg : rightHom g = 1) :
    f g ^ 2 = 1 := by
  obtain ⟨i, j, rfl⟩ := exists_eq_fibre_zpow_mul g
  obtain rfl : j = 0 := by
    have h : rightHom fibre = (1 : Multiplicative ℤ) := rightHom_inl _
    rw [map_mul, map_zpow, map_zpow, h, one_zpow, one_mul, rightHom_gen.1, ← ofAdd_zsmul,
      zsmul_one] at hg
    simpa using hg
  rw [zpow_zero, mul_one, map_zpow, ← zpow_natCast, ← zpow_mul, mul_comm i, zpow_mul, zpow_natCast,
    map_fibre_sq, one_zpow]

/-- A commutative group onto which the Klein bottle group maps so that an element of non-zero
degree dies is finite. -/
theorem finite_of_surjective {A : Type*} [CommGroup A] (f : Gp →* A) (hf : Function.Surjective f)
    {g : Gp} (hg : rightHom g ≠ 1) (h1 : f g = 1) : Finite A := by
  obtain ⟨i, j, rfl⟩ := exists_eq_fibre_zpow_mul g
  have hj : j ≠ 0 := by
    rintro rfl
    exact hg (by rw [zpow_zero, mul_one, map_zpow, fibre, rightHom_inl, one_zpow])
  have h2 : f genA ^ (j * 2) = 1 := by
    rw [map_mul, map_zpow, map_zpow] at h1
    have := congrArg (· ^ (2 : ℤ)) h1
    simp only [mul_zpow, one_zpow, ← zpow_mul] at this
    rwa [mul_comm i, zpow_mul, zpow_ofNat, map_fibre_sq, one_zpow, one_mul] at this
  have := ((isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, map_fibre_sq f⟩).finite_zpowers).to_subtype
  have := ((isOfFinOrder_iff_zpow_eq_one.2 ⟨j * 2, by omega, h2⟩).finite_zpowers).to_subtype
  refine Finite.of_surjective (fun x : Subgroup.zpowers (f fibre) × Subgroup.zpowers (f genA) =>
    (x.1 : A) * x.2) fun y => ?_
  obtain ⟨y, rfl⟩ := hf y
  obtain ⟨i, j, rfl⟩ := exists_eq_fibre_zpow_mul y
  exact ⟨(⟨_, i, rfl⟩, ⟨_, j, rfl⟩), by simp⟩

end Alexander.KleinBottle
