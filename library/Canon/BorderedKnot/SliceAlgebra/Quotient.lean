/-
The algebra of a slice as a quotient, by generators and relations.
-/
import Canon.AlgebraicTopology.Quasicategory.DGAlgebra
import Canon.BorderedKnot.SliceAlgebra
import Canon.Lemmas.ComparisonTheorems.SliceAlgebra.CentralDerivation
import Canon.Lemmas.ComparisonTheorems.SliceAlgebra.Labels
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Rat.Floor
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The algebra of a slice as a quotient

The algebra `B(m, k, S)` of Ozsváth and Szabó is built in three steps.  The algebra `B_0(m, k)` has
one copy of `F[U_1, …, U_m]` for each ordered pair of states.  The algebra `B(m, k)` is its quotient
by the two-sided ideal of three kinds of relations.  Last, one central generator `C_j` with
`C_j ^ 2 = 0` and `dC_j = U_j` is adjoined for each `j` in `S`.

`BorderedKnot.SliceAlgebra` is the same algebra with the pure elements for a basis.

## Main definitions

* `ComparisonTheorems.SliceAlgebra.PairAlgebra`: the algebra `B_0(m, k)`.
* `ComparisonTheorems.SliceAlgebra.ReducedAlgebra`: the algebra `B(m, k)`.
* `ComparisonTheorems.SliceAlgebra.ExtendedAlgebra`: the differential graded algebra `B(m, k, S)`.
-/

namespace ComparisonTheorems.SliceAlgebra

open BorderedKnot MvPolynomial

variable {m k : ℕ} {S : Finset ℕ}

/-! ### The product of `B_0(m, k)` -/

/-- The polynomial ring `F[U_1, …, U_m]` over the field with two elements. -/
abbrev VarRing (m : ℕ) : Type :=
  MvPolynomial (Finset.Icc 1 m) (ZMod 2)

/-- The weight `v^x_i` of a state: the number of its elements that are at least `i`. -/
def weight (x : IdemState m k) (i : ℕ) : ℕ :=
  (x.1.filter (i ≤ ·)).card

/-- The minimal relative weight `w^{x,y}_i` of two states: half the distance of their weights. -/
def relativeWeight (x y : IdemState m k) (i : ℕ) : ℚ :=
  |(weight x i : ℚ) - weight y i| / 2

/-- The exponents `w^{x,y}_i + w^{y,z}_i - w^{x,z}_i` of the monomial `g^{x,y,z}`.

See more: ozsvath-szabo-kauffman-states-bordered p.29 -/
noncomputable def productExponent (x y z : IdemState m k) : Finset.Icc 1 m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i =>
    ⌊relativeWeight x y i + relativeWeight y z i - relativeWeight x z i⌋₊

/-- The exponents of `g^{x,y,z}` are natural numbers, so nothing is rounded. -/
theorem productExponent_apply (x y z : IdemState m k) (i : Finset.Icc 1 m) :
    (productExponent x y z i : ℚ) =
      relativeWeight x y i + relativeWeight y z i - relativeWeight x z i := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ,
      relativeWeight x y i + relativeWeight y z i - relativeWeight x z i = n := by
    obtain ⟨a, ha⟩ : ∃ a : ℤ, a = (weight x i : ℤ) - weight y i := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : ℤ, b = (weight y i : ℤ) - weight z i := ⟨_, rfl⟩
    have h : (((|a| + |b| - |a + b|) / 2).toNat : ℤ) * 2 = |a| + |b| - |a + b| := by
      rcases abs_cases a with h1 | h1 <;> rcases abs_cases b with h2 | h2 <;>
        rcases abs_cases (a + b) with h3 | h3 <;> omega
    refine ⟨((|a| + |b| - |a + b|) / 2).toNat, ?_⟩
    have h2 : ((((|a| + |b| - |a + b|) / 2).toNat : ℕ) : ℚ) * 2 =
        |(a : ℚ)| + |(b : ℚ)| - |(a : ℚ) + b| := by exact_mod_cast h
    have e1 : (a : ℚ) = (weight x i : ℚ) - weight y i := by rw [ha]; push_cast; ring
    have e2 : (b : ℚ) = (weight y i : ℚ) - weight z i := by rw [hb]; push_cast; ring
    rw [e1, e2, sub_add_sub_cancel] at h2
    unfold relativeWeight
    linarith
  simp only [productExponent, Finsupp.equivFunOnFinite_symm_apply_apply, hn, Nat.floor_natCast]

/-- The relative weight of a state to itself is zero. -/
theorem relativeWeight_self (x : IdemState m k) (i : ℕ) : relativeWeight x x i = 0 := by
  simp [relativeWeight]

/-- The monomial `g^{x,x,z}` is `1`. -/
theorem productExponent_left (x z : IdemState m k) : productExponent x x z = 0 := by
  ext i
  simp [productExponent, relativeWeight_self]

/-- The monomial `g^{x,z,z}` is `1`. -/
theorem productExponent_right (x z : IdemState m k) : productExponent x z z = 0 := by
  ext i
  simp [productExponent, relativeWeight_self]

/-- The cocycle rule for the monomials `g^{x,y,z}`, on which associativity rests. -/
theorem productExponent_add (x y z u : IdemState m k) :
    productExponent x y z + productExponent x z u =
      productExponent y z u + productExponent x y u := by
  ext i
  have : ((productExponent x y z i + productExponent x z u i : ℕ) : ℚ) =
      (productExponent y z u i + productExponent x y u i : ℕ) := by
    push_cast
    simp only [productExponent_apply]
    ring
  exact_mod_cast this

/-- The direct sum of one copy of `F[U_1, …, U_m]` for each ordered pair of states. -/
def PairSum (m k : ℕ) : Type :=
  IdemState m k → IdemState m k → VarRing m

namespace PairSum

noncomputable instance : AddCommGroup (PairSum m k) :=
  inferInstanceAs (AddCommGroup (IdemState m k → IdemState m k → VarRing m))

/-- The part of a product at `(x, z)` is the sum over `y` of the products of the parts at `(x, y)`
and `(y, z)` with `g^{x,y,z}`. -/
noncomputable instance : Mul (PairSum m k) where
  mul a b := fun x z => ∑ y, a x y * b y z * monomial (productExponent x y z) 1

noncomputable instance : One (PairSum m k) where
  one := fun x y => if x = y then 1 else 0

/-- Elements with equal parts are equal. -/
theorem ext {a b : PairSum m k} (h : ∀ x y, a x y = b x y) : a = b :=
  funext fun x => funext (h x)

/-- The parts of zero. -/
theorem zero_apply (x y : IdemState m k) : (0 : PairSum m k) x y = 0 := rfl

/-- The parts of a sum. -/
theorem add_apply (a b : PairSum m k) (x y : IdemState m k) : (a + b) x y = a x y + b x y := rfl

/-- The parts of a product. -/
theorem mul_apply (a b : PairSum m k) (x z : IdemState m k) :
    (a * b) x z = ∑ y, a x y * b y z * monomial (productExponent x y z) 1 := rfl

/-- The parts of the unit. -/
theorem one_apply (x y : IdemState m k) : (1 : PairSum m k) x y = if x = y then 1 else 0 := rfl

/-- The product is additive in its second factor. -/
protected theorem mul_add (a b c : PairSum m k) : a * (b + c) = a * b + a * c := ext fun x z => by
  simp only [mul_apply, add_apply, _root_.mul_add, _root_.add_mul, Finset.sum_add_distrib]

/-- The product is additive in its first factor. -/
protected theorem add_mul (a b c : PairSum m k) : (a + b) * c = a * c + b * c := ext fun x z => by
  simp only [mul_apply, add_apply, _root_.add_mul, Finset.sum_add_distrib]

/-- A product with first factor zero is zero. -/
protected theorem zero_mul (a : PairSum m k) : 0 * a = 0 := ext fun x z => by
  simp [mul_apply, zero_apply]

/-- A product with second factor zero is zero. -/
protected theorem mul_zero (a : PairSum m k) : a * 0 = 0 := ext fun x z => by
  simp [mul_apply, zero_apply]

/-- The product is associative. -/
protected theorem mul_assoc (a b c : PairSum m k) : a * b * c = a * (b * c) := ext fun x u => by
  simp only [mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  have h : (monomial (productExponent x y z) 1 * monomial (productExponent x z u) 1 : VarRing m) =
      monomial (productExponent y z u) 1 * monomial (productExponent x y u) 1 := by
    rw [monomial_mul, monomial_mul, productExponent_add]
  linear_combination (a x y * b y z * c z u) * h

/-- The unit is neutral on the left. -/
protected theorem one_mul (a : PairSum m k) : 1 * a = a := ext fun x z => by
  simp [mul_apply, one_apply, productExponent_left]

/-- The unit is neutral on the right. -/
protected theorem mul_one (a : PairSum m k) : a * 1 = a := ext fun x z => by
  simp [mul_apply, one_apply, productExponent_right]

noncomputable instance : Ring (PairSum m k) :=
  { (inferInstance : AddCommGroup (PairSum m k)), (inferInstance : Mul (PairSum m k)),
    (inferInstance : One (PairSum m k)) with
    left_distrib := PairSum.mul_add
    right_distrib := PairSum.add_mul
    zero_mul := PairSum.zero_mul
    mul_zero := PairSum.mul_zero
    mul_assoc := PairSum.mul_assoc
    one_mul := PairSum.one_mul
    mul_one := PairSum.mul_one }

noncomputable instance : Module (VarRing m) (PairSum m k) :=
  inferInstanceAs (Module (VarRing m) (IdemState m k → IdemState m k → VarRing m))

/-- The parts of a multiple by a polynomial. -/
theorem smul_apply (p : VarRing m) (a : PairSum m k) (x y : IdemState m k) :
    (p • a) x y = p * a x y := rfl

/-- A polynomial can be moved out of the first factor. -/
protected theorem smul_mul_assoc (p : VarRing m) (a b : PairSum m k) : p • a * b = p • (a * b) :=
  ext fun x z => by simp only [mul_apply, smul_apply, Finset.mul_sum, _root_.mul_assoc]

/-- A polynomial can be moved out of the second factor. -/
protected theorem mul_smul_comm (p : VarRing m) (a b : PairSum m k) : a * p • b = p • (a * b) :=
  ext fun x z => by
    simp only [mul_apply, smul_apply, Finset.mul_sum, _root_.mul_assoc, mul_left_comm p]

noncomputable instance : Algebra (VarRing m) (PairSum m k) :=
  Algebra.ofModule PairSum.smul_mul_assoc PairSum.mul_smul_comm

noncomputable instance : Algebra (ZMod 2) (PairSum m k) :=
  Algebra.compHom (PairSum m k) (algebraMap (ZMod 2) (VarRing m))

/-- The algebra `B_0(m, k)` has characteristic two. -/
theorem two_eq_zero : (2 : PairSum m k) = 0 := by
  have h : algebraMap (ZMod 2) (PairSum m k) 2 = 0 := by
    rw [show (2 : ZMod 2) = 0 from rfl, map_zero]
  rwa [map_ofNat] at h

/-- The parts of a finite sum. -/
theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → PairSum m k) (x y : IdemState m k) :
    (∑ i ∈ s, f i) x y = ∑ i ∈ s, f i x y := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons i s hi ih => rw [Finset.sum_cons, Finset.sum_cons, add_apply, ih]

/-! ### The grading of `B_0(m, k)` -/

/-- The polynomial `p` in the copy of `F[U_1, …, U_m]` at `(x, y)`. -/
noncomputable def single (x y : IdemState m k) (p : VarRing m) : PairSum m k :=
  fun x' y' => if x' = x ∧ y' = y then p else 0

/-- The parts of an element with one part. -/
theorem single_apply (x y x' y' : IdemState m k) (p : VarRing m) :
    single x y p x' y' = if x' = x ∧ y' = y then p else 0 := rfl

/-- An element with one part is additive in this part. -/
theorem single_add (x y : IdemState m k) (p q : VarRing m) :
    single x y (p + q) = single x y p + single x y q := ext fun x' y' => by
  rw [add_apply]
  simp only [single_apply]
  split_ifs <;> simp

/-- An element with one part is linear in this part. -/
theorem single_smul (x y : IdemState m k) (p q : VarRing m) :
    single x y (p • q) = p • single x y q := ext fun x' y' => by
  rw [smul_apply]
  simp only [single_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Every element is the sum of its parts. -/
theorem eq_sum_single (a : PairSum m k) : a = ∑ x, ∑ y, single x y (a x y) := by
  refine ext fun x' y' => ?_
  simp only [sum_apply, single_apply, ite_and]
  simp

/-- `a` is homogeneous of weight `w`: each monomial `U^t` in its part at `(x, y)` satisfies
`w^{x,y} + t = w`. -/
def IsHomogeneous (w : Finset.Icc 1 m → AddSubgroup.zmultiples (1 / 2 : ℚ)) (a : PairSum m k) :
    Prop :=
  ∀ x y, ∀ t ∈ (a x y).support, ∀ i, (w i : ℚ) = relativeWeight x y i + t i

variable {w w' : Finset.Icc 1 m → AddSubgroup.zmultiples (1 / 2 : ℚ)} {a b : PairSum m k}

/-- Zero is homogeneous of every weight. -/
theorem IsHomogeneous.zero : IsHomogeneous w (0 : PairSum m k) := fun x y t ht => by
  simp [zero_apply] at ht

/-- Sums of homogeneous elements of the same weight are homogeneous. -/
theorem IsHomogeneous.add (ha : IsHomogeneous w a) (hb : IsHomogeneous w b) :
    IsHomogeneous w (a + b) := fun x y t ht => by
  classical
  rcases Finset.mem_union.1 (support_add ht) with h | h
  exacts [ha x y t h, hb x y t h]

/-- The negative of a homogeneous element is homogeneous. -/
theorem IsHomogeneous.neg (ha : IsHomogeneous w a) : IsHomogeneous w (-a) := fun x y t ht =>
  ha x y t (by
    rw [mem_support_iff] at ht ⊢
    exact fun h => ht ((coeff_neg ..).trans (by rw [h, neg_zero])))

/-- The unit is homogeneous of weight zero. -/
theorem IsHomogeneous.one : IsHomogeneous 0 (1 : PairSum m k) := fun x y t ht i => by
  rw [one_apply] at ht
  split_ifs at ht with h
  · subst h
    have : t = 0 := by simpa [support_one] using ht
    simp [this, relativeWeight_self]
  · simp at ht

/-- The weight of a product is the sum of the weights. -/
theorem IsHomogeneous.mul (ha : IsHomogeneous w a) (hb : IsHomogeneous w' b) :
    IsHomogeneous (w + w') (a * b) := fun x z t ht i => by
  classical
  rw [mul_apply] at ht
  obtain ⟨y, -, hy⟩ := Finset.mem_biUnion.1 (support_sum ht)
  obtain ⟨t1, h1, t2, h2, rfl⟩ := Finset.mem_add.1 (support_mul _ _ hy)
  obtain ⟨t3, h3, t4, h4, rfl⟩ := Finset.mem_add.1 (support_mul _ _ h1)
  obtain rfl : t2 = productExponent x y z := by simpa using support_monomial_subset h2
  push_cast [Pi.add_apply, Finsupp.add_apply]
  rw [ha x y t3 h3 i, hb y z t4 h4 i, productExponent_apply x y z i]
  ring

/-- The homogeneous elements of weight `w`. -/
def weightPart (m k : ℕ) (w : Finset.Icc 1 m → AddSubgroup.zmultiples (1 / 2 : ℚ)) :
    AddSubgroup (PairSum m k) where
  carrier := {a | IsHomogeneous w a}
  zero_mem' := IsHomogeneous.zero
  add_mem' := IsHomogeneous.add
  neg_mem' := IsHomogeneous.neg

instance : SetLike.GradedMonoid (weightPart m k) where
  one_mem := IsHomogeneous.one
  mul_mem _ _ _ _ := IsHomogeneous.mul

/-- The monomial `c U^t` at `(x, y)` is homogeneous of weight `w^{x,y} + t`. -/
theorem isHomogeneous_single {x y : IdemState m k} {t : Finset.Icc 1 m →₀ ℕ}
    (h : ∀ i, (w i : ℚ) = relativeWeight x y i + t i) (c : ZMod 2) :
    IsHomogeneous w (single x y (monomial t c)) := fun x' y' u hu i => by
  rw [single_apply] at hu
  split_ifs at hu with h'
  · obtain rfl : u = t := by simpa using support_monomial_subset hu
    rw [h, h'.1, h'.2]
  · simp at hu

/-- The weights `w^{x,y} + t` lie in `½ℤ`. -/
theorem exists_weight (x y : IdemState m k) (t : Finset.Icc 1 m →₀ ℕ) :
    ∃ w : Finset.Icc 1 m → AddSubgroup.zmultiples (1 / 2 : ℚ),
      ∀ i, (w i : ℚ) = relativeWeight x y i + t i := by
  refine ⟨fun i => ⟨relativeWeight x y i + t i, ?_⟩, fun i => rfl⟩
  refine AddSubgroup.mem_zmultiples_iff.2 ⟨|(weight x i : ℤ) - weight y i| + 2 * t i, ?_⟩
  simp only [relativeWeight, zsmul_eq_mul]
  push_cast
  ring

/-- Every element is the sum of its homogeneous parts, in one way. -/
theorem isInternal_weightPart (m k : ℕ) : DirectSum.IsInternal (weightPart m k) := by
  classical
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun f hf => DFinsupp.ext fun w => Subtype.ext ?_
    refine ext fun x y => MvPolynomial.ext _ _ fun t => ?_
    let c : PairSum m k →+ ZMod 2 :=
      { toFun a := coeff t (a x y)
        map_zero' := by simp [zero_apply]
        map_add' a b := by simp [add_apply] }
    have h0 : ∀ w', c (f w') ≠ 0 → ∀ i, (w' i : ℚ) = relativeWeight x y i + t i := fun w' h =>
      (f w').2 x y t (mem_support_iff.2 h)
    by_contra h
    have h1 := congrArg c hf
    rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum, map_sum, map_zero,
      Finset.sum_eq_single w (fun w' _ hw' => by_contra fun h2 => hw' (funext fun i =>
        Subtype.ext ((h0 w' h2 i).trans (h0 w h i).symm))) (fun h2 => by
          rw [DFinsupp.notMem_support_iff.1 h2]; exact map_zero c)] at h1
    exact h h1
  · refine AddMonoidHom.range_eq_top.1 (top_le_iff.1 fun a _ => ?_)
    rw [eq_sum_single a]
    refine sum_mem fun x _ => sum_mem fun y _ => ?_
    induction a x y using MvPolynomial.induction_on' with
    | monomial t c =>
      obtain ⟨w, hw⟩ := exists_weight x y t
      exact ⟨DirectSum.of (fun w => weightPart m k w) w ⟨_, isHomogeneous_single hw c⟩, by simp⟩
    | add p q hp hq =>
      rw [single_add]
      exact add_mem hp hq

noncomputable instance : GradedRing (weightPart m k) where
  __ := (isInternal_weightPart m k).chooseDecomposition

end PairSum

/-- The type of algebras over `R` with a grading by `ι`. -/
abbrev AlgebraWithGrading (R ι : Type) [CommRing R] [AddMonoid ι] [DecidableEq ι] : Type 1 :=
  (A : AlgCat.{0} R) × (𝒜 : ι → AddSubgroup A) × GradedRing 𝒜

/-- The algebra `B_0(m, k)` over `F[U_1, …, U_m]`: the direct sum of one copy of `F[U_1, …, U_m]`
for each ordered pair of states, graded by weights in `(½ℤ)^m`.

See more: ozsvath-szabo-kauffman-states-bordered p.29 -/
noncomputable abbrev PairAlgebra (m k : ℕ) :
    AlgebraWithGrading (VarRing m) (Finset.Icc 1 m → AddSubgroup.zmultiples (1 / 2 : ℚ)) :=
  ⟨.of _ (PairSum m k), PairSum.weightPart m k, inferInstance⟩

/-- The identification `φ^{x,y}` of `F[U_1, …, U_m]` with the part of `B_0(m, k)` at `(x, y)`. -/
noncomputable def phi (x y : IdemState m k) : VarRing m →ₗ[VarRing m] PairSum m k where
  toFun := PairSum.single x y
  map_add' := PairSum.single_add x y
  map_smul' := PairSum.single_smul x y

/-! ### The relations -/

/-- The right shift `R_j`, which moves an element `j - 1` of a state to the free place `j`. -/
noncomputable def rightShift (j : Finset.Icc 1 m) : PairSum m k :=
  ∑ x : IdemState m k, ∑ y : IdemState m k,
    if (j : ℕ) - 1 ∈ x.1 ∧ (j : ℕ) ∉ x.1 ∧ y.1 = insert (j : ℕ) (x.1.erase (j - 1)) then
      phi x y 1
    else 0

/-- The left shift `L_j`, which moves an element `j` of a state to the free place `j - 1`. -/
noncomputable def leftShift (j : Finset.Icc 1 m) : PairSum m k :=
  ∑ x : IdemState m k, ∑ y : IdemState m k,
    if (j : ℕ) - 1 ∈ x.1 ∧ (j : ℕ) ∉ x.1 ∧ y.1 = insert (j : ℕ) (x.1.erase (j - 1)) then
      phi y x 1
    else 0

/-- The element `U_j` of `B_0(m, k)`. -/
noncomputable def varU (j : Finset.Icc 1 m) : PairSum m k :=
  ∑ x : IdemState m k, phi x x (X j)

/-- The two-sided ideal `J` of `B_0(m, k)` generated by the products `L_{i+1} L_i` and
`R_i R_{i+1}`, and by `I_x U_j` for the states `x` that contain neither `j - 1` nor `j`. -/
noncomputable def relationIdeal (m k : ℕ) : TwoSidedIdeal (PairAlgebra m k).1 :=
  TwoSidedIdeal.span
    ({a | ∃ i j : Finset.Icc 1 m, (j : ℕ) = i + 1 ∧
        (a = leftShift j * leftShift i ∨ a = rightShift i * rightShift j)} ∪
      {a | ∃ (x : IdemState m k) (j : Finset.Icc 1 m),
        (j : ℕ) - 1 ∉ x.1 ∧ (j : ℕ) ∉ x.1 ∧ a = phi x x 1 * varU j})

/-- The algebra `B(m, k)`, the quotient of `B_0(m, k)` by the ideal `J`.

See more: ozsvath-szabo-kauffman-states-bordered p.31 -/
abbrev ReducedAlgebra (m k : ℕ) : Type :=
  (relationIdeal m k).ringCon.Quotient

/-- The class in `B(m, k)` of an element of `B_0(m, k)`. -/
noncomputable abbrev toReduced : (PairAlgebra m k).1 →+* ReducedAlgebra m k :=
  (relationIdeal m k).ringCon.mk'

/-- The element `U_j` is the image of the variable `U_j`. -/
theorem varU_eq_algebraMap (j : Finset.Icc 1 m) :
    (varU j : PairSum m k) = algebraMap (VarRing m) (PairSum m k) (X j) := by
  rw [Algebra.algebraMap_eq_smul_one]
  refine PairSum.ext fun x y => ?_
  rw [varU, PairSum.sum_apply, PairSum.smul_apply, PairSum.one_apply]
  change ∑ z, (if x = z ∧ y = z then (X j : VarRing m) else 0) = _
  by_cases h : x = y
  · subst h; simp
  · rw [Finset.sum_eq_zero fun z _ => if_neg fun h' => h (h'.1.trans h'.2.symm)]
    simp [h]

/-- With `j` in the place of `j - 1` a state has one element more from `j` on. -/
theorem relativeWeight_shift {x y : IdemState m k} {j : Finset.Icc 1 m}
    (h : (j : ℕ) - 1 ∈ x.1 ∧ (j : ℕ) ∉ x.1 ∧ y.1 = insert (j : ℕ) (x.1.erase (j - 1)))
    (i : Finset.Icc 1 m) : relativeWeight x y i = (if i = j then 1 / 2 else 0) ∧
      relativeWeight y x i = if i = j then 1 / 2 else 0 := by
  have hj := Finset.mem_Icc.1 j.2
  have h1 := Finset.add_sum_erase x.1 (fun a => if (i : ℕ) ≤ a then 1 else 0) h.1
  have h2 : weight y i = weight x i + if i = j then 1 else 0 := by
    rw [weight, weight, h.2.2, Finset.card_filter, Finset.card_filter,
      Finset.sum_insert (by simp [h.2.1]), ← h1]
    simp only [Subtype.ext_iff]
    split_ifs <;> omega
  rw [relativeWeight, relativeWeight, h2]
  split_ifs <;> simp

/-- The shifts are homogeneous. -/
theorem exists_weight_shift (j : Finset.Icc 1 m) : ∃ w,
    rightShift j ∈ PairSum.weightPart m k w ∧ leftShift j ∈ PairSum.weightPart m k w := by
  let w : Finset.Icc 1 m → AddSubgroup.zmultiples (1 / 2 : ℚ) :=
    Pi.single j ⟨1 / 2, AddSubgroup.mem_zmultiples _⟩
  have hw : ∀ i, (w i : ℚ) = if i = j then 1 / 2 else 0 := fun i => by
    simp only [w, Pi.single_apply]
    split_ifs <;> rfl
  refine ⟨w, sum_mem fun x _ => sum_mem fun y _ => ?_, sum_mem fun x _ => sum_mem fun y _ => ?_⟩ <;>
    split_ifs with h
  · exact PairSum.isHomogeneous_single (fun i => by simp [hw, relativeWeight_shift h]) 1
  · exact zero_mem _
  · exact PairSum.isHomogeneous_single (fun i => by simp [hw, relativeWeight_shift h]) 1
  · exact zero_mem _

/-- The variable `U_j` has weight one at `j` and zero elsewhere. -/
theorem exists_weight_varU (j : Finset.Icc 1 m) :
    ∃ w, (∀ i, (w i : ℚ) = if i = j then 1 else 0) ∧ varU j ∈ PairSum.weightPart m k w := by
  let w : Finset.Icc 1 m → AddSubgroup.zmultiples (1 / 2 : ℚ) :=
    Pi.single j ⟨1, AddSubgroup.mem_zmultiples_iff.2 ⟨2, by norm_num⟩⟩
  have hw : ∀ i, (w i : ℚ) = if i = j then 1 else 0 := fun i => by
    simp only [w, Pi.single_apply]
    split_ifs <;> rfl
  exact ⟨w, hw, sum_mem fun x _ => PairSum.isHomogeneous_single (t := Finsupp.single j 1)
    (fun i => by simp [hw, relativeWeight_self, Finsupp.single_apply, eq_comm]) 1⟩

/-- The algebra `B(m, k)` has characteristic two. -/
theorem ReducedAlgebra.two_eq_zero : (2 : ReducedAlgebra m k) = 0 :=
  (map_ofNat toReduced 2).symm.trans (by
    rw [show (OfNat.ofNat 2 : PairSum m k) = 0 from PairSum.two_eq_zero, map_zero])

/-! ### The exterior generators -/

/-- The indices of the generators `C_j`. -/
abbrev GenIndex (m : ℕ) (S : Finset ℕ) : Type :=
  {j : Finset.Icc 1 m // (j : ℕ) ∈ S}

/-- The algebra `B(m, k)[C_j]` of polynomials over `B(m, k)` in central variables `C_j`. -/
abbrev PolynomialAlgebra (m k : ℕ) (S : Finset ℕ) : Type :=
  AddMonoidAlgebra (ReducedAlgebra m k) (GenIndex m S →₀ ℕ)

/-- The variable `C_j` of `B(m, k)[C_j]`. -/
noncomputable def varC (j : GenIndex m S) : PolynomialAlgebra m k S :=
  AddMonoidAlgebra.single (Finsupp.single j 1) 1

/-- The two-sided ideal of `B(m, k)[C_j]` that is generated by the squares of the `C_j`. -/
noncomputable def squareIdeal (m k : ℕ) (S : Finset ℕ) : TwoSidedIdeal (PolynomialAlgebra m k S) :=
  TwoSidedIdeal.span (Set.range fun j => varC j ^ 2)

/-- The algebra `B(m, k)[C_j]` modulo the squares of the `C_j`. -/
def ExteriorExtension (m k : ℕ) (S : Finset ℕ) : Type :=
  (squareIdeal m k S).ringCon.Quotient

noncomputable instance : Ring (ExteriorExtension m k S) :=
  inferInstanceAs (Ring (squareIdeal m k S).ringCon.Quotient)

noncomputable instance : Algebra (ZMod 2) (ExteriorExtension m k S) :=
  inferInstanceAs (Algebra (ZMod 2) (squareIdeal m k S).ringCon.Quotient)

/-- The class of a polynomial in the `C_j`. -/
noncomputable def toExterior : PolynomialAlgebra m k S →+* ExteriorExtension m k S :=
  (squareIdeal m k S).ringCon.mk'

/-- The derivation of `B(m, k)[C_j]` that vanishes on `B(m, k)` and sends `C_j` to `U_j`. -/
noncomputable def polynomialDifferential (m k : ℕ) (S : Finset ℕ) :
    PolynomialAlgebra m k S →+ PolynomialAlgebra m k S :=
  centralDerivation fun j => toReduced (varU j.1)

/-- The elements `U_j` of `B(m, k)` are central. -/
theorem toReduced_varU_mul (j : GenIndex m S) (r : ReducedAlgebra m k) :
    toReduced (varU j.1) * r = r * toReduced (varU j.1) := by
  induction r using Quotient.inductionOn with
  | h a =>
    exact congrArg toReduced (by rw [varU_eq_algebraMap]; exact Algebra.commutes _ _)

/-- The derivation respects congruence modulo the squares of the `C_j`. -/
theorem toExterior_polynomialDifferential {a b : PolynomialAlgebra m k S}
    (h : (squareIdeal m k S).ringCon a b) :
    toExterior (polynomialDifferential m k S a) = toExterior (polynomialDifferential m k S b) := by
  have h1 := centralDerivation_mem ReducedAlgebra.two_eq_zero _ toReduced_varU_mul
    ((TwoSidedIdeal.rel_iff _ _ _).1 h)
  rw [map_sub] at h1
  exact (squareIdeal m k S).ringCon.eq.2 ((TwoSidedIdeal.rel_iff _ _ _).2 h1)

/-- The map that the derivation of `B(m, k)[C_j]` induces modulo the squares of the `C_j`. -/
noncomputable def exteriorDifferential (m k : ℕ) (S : Finset ℕ) :
    ExteriorExtension m k S →+ ExteriorExtension m k S :=
  (squareIdeal m k S).ringCon.toAddCon.lift
    ((toExterior (S := S)).toAddMonoidHom.comp (polynomialDifferential m k S))
    fun _ _ => toExterior_polynomialDifferential

/-- The differential of `B(m, k, S)` has square zero. -/
theorem exteriorDifferential_self (a : ExteriorExtension m k S) :
    exteriorDifferential m k S (exteriorDifferential m k S a) = 0 := by
  induction a using Quotient.inductionOn with
  | h a =>
    exact congrArg toExterior (centralDerivation_centralDerivation ReducedAlgebra.two_eq_zero _
      toReduced_varU_mul a)

/-- The Leibniz rule of `B(m, k, S)`. -/
theorem exteriorDifferential_mul (a b : ExteriorExtension m k S) :
    exteriorDifferential m k S (a * b) =
      exteriorDifferential m k S a * b + a * exteriorDifferential m k S b := by
  induction a using Quotient.inductionOn with
  | h a =>
    induction b using Quotient.inductionOn with
    | h b => exact congrArg toExterior (centralDerivation_mul _ toReduced_varU_mul a b)

/-! ### The Maslov grading -/

/-- The Maslov degree of the product of an element of weight `w` and the monomial `C^e`: the number
of the `C_j` minus twice the weight at `S`. -/
noncomputable def maslovDegree (m : ℕ) (S : Finset ℕ) :
    (Finset.Icc 1 m → AddSubgroup.zmultiples (1 / 2 : ℚ)) × (GenIndex m S →₀ ℕ) →+ ℚ where
  toFun q := q.2.degree - 2 * ∑ j : GenIndex m S, ((q.1 j.1 : ℚ) + q.2 j)
  map_zero' := by simp
  map_add' p q := by
    simp only [Prod.snd_add, Prod.fst_add, map_add, Pi.add_apply, Finsupp.add_apply,
      AddSubgroup.coe_add, Nat.cast_add, Finset.sum_add_distrib]
    ring

/-- The formula for the Maslov degree. -/
theorem maslovDegree_apply (w : Finset.Icc 1 m → AddSubgroup.zmultiples (1 / 2 : ℚ))
    (e : GenIndex m S →₀ ℕ) : maslovDegree m S (w, e) =
      e.degree - 2 * ∑ j : GenIndex m S, ((w j.1 : ℚ) + e j) := rfl

/-- Maslov degrees are integers. -/
theorem exists_eq_maslovDegree (w : Finset.Icc 1 m → AddSubgroup.zmultiples (1 / 2 : ℚ))
    (e : GenIndex m S →₀ ℕ) : ∃ n : ℤ, maslovDegree m S (w, e) = n := by
  choose z hz using fun i => AddSubgroup.mem_zmultiples_iff.1 (w i).2
  refine ⟨e.degree - ∑ j : GenIndex m S, (z j.1 + 2 * e j), ?_⟩
  rw [maslovDegree_apply, Finset.mul_sum]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hz, zsmul_eq_mul]
  ring

/-- The part of Maslov degree `n`: the sums of products of a homogeneous element of `B(m, k)` and a
monomial in the `C_j` that have this degree. -/
noncomputable def maslovPart (m k : ℕ) (S : Finset ℕ) (n : ℤ) :
    Submodule (ZMod 2) (ExteriorExtension m k S) :=
  Submodule.span (ZMod 2) {a | ∃ w e, ∃ b ∈ (PairAlgebra m k).2.1 w, maslovDegree m S (w, e) = n ∧
    a = toExterior (AddMonoidAlgebra.single e (toReduced b))}

instance : SetLike.GradedMonoid (maslovPart m k S) where
  one_mem := Submodule.subset_span ⟨0, 0, 1, PairSum.IsHomogeneous.one, by
    rw [← Prod.zero_eq_mk, map_zero, Int.cast_zero], by rw [map_one]; exact (map_one _).symm⟩
  mul_mem i j a b ha hb := by
    have h := Submodule.mul_mem_mul ha hb
    rw [maslovPart, maslovPart, Submodule.span_mul_span] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨_, ⟨w, e, a, ha, hi, rfl⟩, _, ⟨w', f, b, hb, hj, rfl⟩, rfl⟩
    exact ⟨w + w', e + f, a * b, ha.mul hb, by rw [← Prod.mk_add_mk, map_add, hi, hj, Int.cast_add],
      by simp only [← map_mul, AddMonoidAlgebra.single_mul_single]⟩

/-- The products of homogeneous elements of `B(m, k)` with monomials in the `C_j` keep their Maslov
degrees in `B(m, k, S)`. -/
theorem exists_maslovLabel (m k : ℕ) (S : Finset ℕ) :
    ∃ D : ExteriorExtension m k S →+ AddMonoidAlgebra (ExteriorExtension m k S) ℚ,
      ∀ w e, ∀ b ∈ (PairAlgebra m k).2.1 w,
        D (toExterior (AddMonoidAlgebra.single e (toReduced b))) =
          AddMonoidAlgebra.single (maslovDegree m S (w, e))
            (toExterior (AddMonoidAlgebra.single e (toReduced b))) := by
  let g : ReducedAlgebra m k →+* ExteriorExtension m k S :=
    toExterior.comp AddMonoidAlgebra.singleZeroRingHom
  let c := gradedLabelHom (PairSum.weightPart m k)
    ((maslovDegree m S).comp (AddMonoidHom.inl _ _)) (g.comp toReduced)
  have hc : ∀ w, ∀ b ∈ PairSum.weightPart m k w,
      c b = AddMonoidAlgebra.single (maslovDegree m S (w, 0)) (g (toReduced b)) :=
    fun w b hb => gradedLabelHom_of_mem _ _ hb
  let c' := RingCon.lift (relationIdeal m k).ringCon c (span_ringCon_le_ker c fun a ha => by
    have h0 : toReduced a = 0 := mk'_eq_zero_of_mem (TwoSidedIdeal.subset_span ha)
    obtain ⟨w, hw⟩ : ∃ w, a ∈ PairSum.weightPart m k w := by
      rcases ha with ⟨i, j, -, h⟩ | ⟨x, j, -, -, rfl⟩
      · obtain ⟨w, hw⟩ := exists_weight_shift (k := k) i
        obtain ⟨w', hw'⟩ := exists_weight_shift (k := k) j
        rcases h with rfl | rfl
        exacts [⟨_, hw'.2.mul hw.2⟩, ⟨_, hw.1.mul hw'.1⟩]
      · obtain ⟨w, -, hw⟩ := exists_weight_varU (k := k) j
        exact ⟨_, (PairSum.isHomogeneous_single (w := 0)
          (fun i => by simp [relativeWeight_self]) 1).mul hw⟩
    rw [hc w a hw, h0, map_zero, AddMonoidAlgebra.single_zero])
  let p := labelHom ((maslovDegree m S).comp (AddMonoidHom.inr _ _)) c' toExterior fun e q => by
    obtain ⟨q, rfl⟩ := RingCon.mk'_surjective (squareIdeal m k S).ringCon q
    refine Commute.map (f := toExterior) ?_
    induction q using AddMonoidAlgebra.induction_linear with
    | zero => exact Commute.zero_left _
    | add a b ha hb => exact ha.add_left hb
    | single f r =>
      rw [Commute, SemiconjBy, AddMonoidAlgebra.single_mul_single,
        AddMonoidAlgebra.single_mul_single, add_comm, mul_one, one_mul]
  have hp := span_ringCon_le_ker (s := Set.range fun j => varC j ^ 2) p (by
    rintro _ ⟨j, rfl⟩
    have h0 : toExterior (varC j ^ 2) = (0 : ExteriorExtension m k S) :=
      mk'_eq_zero_of_mem (TwoSidedIdeal.subset_span ⟨j, rfl⟩)
    simp only [varC, AddMonoidAlgebra.single_pow, one_pow] at h0 ⊢
    rw [labelHom_single, h0, AddMonoidAlgebra.single_zero, mul_zero])
  refine ⟨(RingCon.lift _ p hp).toAddMonoidHom, fun w e b hb => ?_⟩
  have h1 : c' (toReduced b) = c b := RingCon.lift_mk' _ _
  refine (RingCon.lift_mk' (c := (squareIdeal m k S).ringCon) hp _).trans ?_
  rw [labelHom_single, h1, hc w b hb, AddMonoidAlgebra.single_mul_single]
  congr 1
  · exact (map_add (maslovDegree m S) (w, 0) (0, e)).symm.trans (by simp)
  · exact (map_mul toExterior _ _).symm.trans (by
      change toExterior (AddMonoidAlgebra.single 0 _ * _) = _
      rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one])

/-- Every element is the sum of its homogeneous parts, in one way. -/
theorem isInternal_maslovPart (m k : ℕ) (S : Finset ℕ) :
    DirectSum.IsInternal (maslovPart m k S) := by
  obtain ⟨D, hD⟩ := exists_maslovLabel m k S
  refine isInternal_of_label D ⟨Int.cast, Int.cast_injective⟩ (fun n a ha => ?_)
    (Submodule.eq_top_iff'.2 fun a => ?_)
  · change D a = AddMonoidAlgebra.single (n : ℚ) a
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨w, e, b, hb, h, rfl⟩ := ha
      rw [hD w e b hb, h]
    | zero => rw [map_zero, AddMonoidAlgebra.single_zero]
    | add a b _ _ ha hb => rw [map_add, ha, hb, AddMonoidAlgebra.single_add]
    | smul c a _ ha => rw [ZMod.map_smul, ha, AddMonoidAlgebra.smul_single]
  · obtain ⟨a, rfl⟩ := RingCon.mk'_surjective (squareIdeal m k S).ringCon a
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | single e b =>
      obtain ⟨b, rfl⟩ := RingCon.mk'_surjective (relationIdeal m k).ringCon b
      induction b using DirectSum.Decomposition.inductionOn (PairSum.weightPart m k) with
      | zero => rw [map_zero, AddMonoidAlgebra.single_zero, map_zero]; exact Submodule.zero_mem _
      | add a b ha hb =>
        rw [map_add, AddMonoidAlgebra.single_add, map_add]
        exact Submodule.add_mem _ ha hb
      | homogeneous b =>
        rename_i w
        obtain ⟨n, hn⟩ := exists_eq_maslovDegree w e
        exact Submodule.mem_iSup_of_mem n (Submodule.subset_span ⟨w, e, b, b.2, hn, rfl⟩)

noncomputable instance : GradedAlgebra (maslovPart m k S) where
  __ := (isInternal_maslovPart m k S).chooseDecomposition

/-- With `U_j` in the place of `C_j` the Maslov degree is one less. -/
theorem maslovDegree_replace {w w' : Finset.Icc 1 m → AddSubgroup.zmultiples (1 / 2 : ℚ)}
    {e : GenIndex m S →₀ ℕ} {j : GenIndex m S} (hj : e j ≠ 0)
    (hw : ∀ i, (w' i : ℚ) = if i = j.1 then 1 else 0) :
    maslovDegree m S (w' + w, e - Finsupp.single j 1) = maslovDegree m S (w, e) - 1 := by
  obtain ⟨f, rfl⟩ := exists_add_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hj))
  rw [add_tsub_cancel_left, maslovDegree_apply, maslovDegree_apply]
  simp only [Pi.add_apply, AddSubgroup.coe_add, hw, map_add, Finsupp.degree_single,
    Finsupp.add_apply, Nat.cast_add, Finset.sum_add_distrib, Finsupp.single_apply, Subtype.val_inj]
  simp
  ring

/-- The differential lowers the Maslov degree by one. -/
theorem exteriorDifferential_mem {n : ℤ} {a : ExteriorExtension m k S}
    (ha : a ∈ maslovPart m k S n) :
    exteriorDifferential m k S a ∈ maslovPart m k S (n - 1) := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨w, e, b, hb, hn, rfl⟩ := ha
    change toExterior (polynomialDifferential m k S _) ∈ _
    rw [polynomialDifferential, centralDerivation_single, map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases hj : e j = 0
    · rw [hj, Nat.cast_zero, zero_mul, zero_mul, AddMonoidAlgebra.single_zero, map_zero]
      exact Submodule.zero_mem _
    · obtain ⟨w', hw, h⟩ := exists_weight_varU (k := k) j.1
      refine Submodule.subset_span ⟨w' + w, e - Finsupp.single j 1, e j • (varU j.1 * b),
        nsmul_mem (h.mul hb) _, ?_, ?_⟩
      · rw [maslovDegree_replace hj hw, hn, Int.cast_sub, Int.cast_one]
      · rw [map_nsmul, map_mul, nsmul_eq_mul, mul_assoc]
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [ZMod.map_smul]; exact Submodule.smul_mem _ _ ha

/-- The differential graded algebra `B(m, k, S)`: to `B(m, k)`, with differential zero, a central
element `C_j` is adjoined for each `j ∈ S`, with `C_j ^ 2 = 0` and `dC_j = U_j`.  The grading is the
Maslov grading: the number of the `C_j` minus twice the weight at `S`.

See more: ozsvath-szabo-kauffman-states-bordered p.33
Convention: only the elements of `S` between `1` and `m` carry a generator `C_j`. -/
noncomputable abbrev ExtendedAlgebra (m k : ℕ) (S : Finset ℕ) : DGAlgCat (ZMod 2) where
  carrier := ExteriorExtension m k S
  deg := maslovPart m k S
  d := (exteriorDifferential m k S).toZModLinearMap 2
  d_mem := exteriorDifferential_mem
  d_d := exteriorDifferential_self
  d_mul {n a} b _ := by
    have h : ∀ c : ExteriorExtension m k S, (n.negOnePow : ℤ) • c = c := fun c => by
      rcases Int.units_eq_one_or n.negOnePow with h | h <;> rw [h]
      · simp
      · simpa using ZModModule.neg_eq_self c
    rw [h]
    exact exteriorDifferential_mul a b

/-- The element `φ^{x,y}(U^e) ∏_{j ∈ T} C_j` of `B(m, k, S)`.

See more: ozsvath-szabo-kauffman-states-bordered p.33
Convention: the elements of `T` that carry no generator `C_j` are left out of the product. -/
noncomputable def monomialElement (x y : IdemState m k) (e : Finset.Icc 1 m →₀ ℕ) (T : Finset ℕ) :
    (ExtendedAlgebra m k S).carrier :=
  toExterior (AddMonoidAlgebra.single
    (Finsupp.equivFunOnFinite.symm fun j => if (j.1 : ℕ) ∈ T then 1 else 0)
    (toReduced (phi x y (monomial e 1))))

end ComparisonTheorems.SliceAlgebra
