import Canon.AlgebraicTopology.CupProduct
import Canon.Lemmas.AlgebraicTopology.CochainCup
import Canon.Lemmas.AlgebraicTopology.CochainCupComm
import Canon.Lemmas.SingularCohomology.Basic
import Canon.Lemmas.SingularCohomology.Zero
import Mathlib.Algebra.GradedMonoid

/-!
# The cup product as a graded multiplication

The laws of the cup product of singular cohomology classes, in the form in which a graded ring
needs them: as equalities of homogeneous elements of `GradedMonoid`, which compare a class of
degree `(p + q) + r` with a class of degree `p + (q + r)`, or a class of degree `0 + q` with a
class of degree `q`.

## Main statements

* `AlgebraicTopology.constantCocycle`: the constant singular `0`-cocycle.
* `AlgebraicTopology.gradedMonoid_mk_cupProductB_assoc`: associativity of the cup product.
* `AlgebraicTopology.cupProductB_constantCocycle_right`,
  `AlgebraicTopology.gradedMonoid_mk_cupProductB_constantCocycle_left`: the class of a constant
  cocycle is a unit.
* `AlgebraicTopology.cupProductB_mk_constantCocycle`: the cup product of the classes of two
  constant cocycles.
* `AlgebraicTopology.mk_constantCocycle_injective`: on a non-empty space the class of a constant
  cocycle determines its value.
* `AlgebraicTopology.gradedMonoid_mk_cupProductB_comm`: the cup product is commutative up to the
  sign `(-1) ^ (p q)`.
-/

universe u v v' v'' w

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

variable {R : Type w} [CommRing R] {X : Type u} [TopologicalSpace X]
  {A : Type v} [AddCommGroup A] [Module R A]
  {B : Type v'} [AddCommGroup B] [Module R B]
  {C : Type v''} [AddCommGroup C] [Module R C]

/-! ### Constant cocycles of degree zero -/

/-- A constant singular cochain of degree `0` is a cocycle. -/
theorem const_mem_singularCocycles_zero (a : A) :
    (fun _ => a : singularCochain X A 0) ∈ singularCocyclesB R X A 0 := by
  rw [mem_singularCocycles]
  funext σ
  rw [singularCoboundary_apply, Fin.sum_univ_two]
  simp

variable (R X) in
/-- The constant singular `0`-cocycle with the value `a`: the cochain that takes every singular
`0`-simplex, that is, every point of the space, to `a`. -/
def constantCocycle (a : A) : singularCocyclesB R X A 0 :=
  ⟨fun _ => a, const_mem_singularCocycles_zero a⟩

@[simp]
theorem constantCocycle_apply (a : A) (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌) :
    (constantCocycle R X a : singularCochain X A 0) σ = a :=
  rfl

/-! ### The laws of the cup product on homogeneous elements -/

/-- Two cocycles of degrees that are equal, with the same values, have the same class, as
homogeneous elements. -/
theorem singularCohomologyB.gradedMonoid_mk_eq {n n' : ℕ} (h : n = n')
    (χ : singularCocyclesB R X A n) (ψ : singularCocyclesB R X A n')
    (hχ : ∀ s, (χ : singularCochain X A n) s =
      (ψ : singularCochain X A n') (cast (congrArg (fun k =>
        (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌) h) s)) :
    GradedMonoid.mk (A := fun k => singularCohomologyB R X A k) n (Submodule.Quotient.mk χ) =
      GradedMonoid.mk n' (Submodule.Quotient.mk ψ) := by
  subst h
  have : χ = ψ := Subtype.ext (funext fun s => hχ s)
  rw [this]

/-- The cup product of the classes of two cocycles is the class of their product. -/
theorem cupProductB_mk_mk (m : A →ₗ[R] B →ₗ[R] C) {p q : ℕ} (φ : singularCocyclesB R X A p)
    (ψ : singularCocyclesB R X B q) :
    cupProductB m (Submodule.Quotient.mk φ : singularCohomologyB R X A p)
        (Submodule.Quotient.mk ψ : singularCohomologyB R X B q) =
      Submodule.Quotient.mk
        ⟨cochainCup m p q φ.1 ψ.1, cochainCup_mem_singularCocycles m φ.2 ψ.2⟩ :=
  rfl

section Associativity

variable {D : Type*} [AddCommGroup D] [Module R D]
  {AB : Type*} [AddCommGroup AB] [Module R AB] {BC : Type*} [AddCommGroup BC] [Module R BC]

/-- Associativity of the cup product in singular cohomology, for pairings of the coefficient
modules that are associative together: `(x ∪ y) ∪ z` and `x ∪ (y ∪ z)` are the same homogeneous
element. -/
theorem gradedMonoid_mk_cupProductB_assoc (m₁ : A →ₗ[R] B →ₗ[R] AB) (m₂ : AB →ₗ[R] C →ₗ[R] D)
    (m₃ : B →ₗ[R] C →ₗ[R] BC) (m₄ : A →ₗ[R] BC →ₗ[R] D)
    (hm : ∀ a b c, m₂ (m₁ a b) c = m₄ a (m₃ b c)) {p q r : ℕ}
    (x : singularCohomologyB R X A p) (y : singularCohomologyB R X B q)
    (z : singularCohomologyB R X C r) :
    GradedMonoid.mk (A := fun k => singularCohomologyB R X D k) (p + q + r)
        (cupProductB m₂ (cupProductB m₁ x y) z) =
      GradedMonoid.mk (p + (q + r)) (cupProductB m₄ x (cupProductB m₃ y z)) := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq x
  obtain ⟨ψ, rfl⟩ := singularCohomologyB.exists_mk_eq y
  obtain ⟨χ, rfl⟩ := singularCohomologyB.exists_mk_eq z
  exact singularCohomologyB.gradedMonoid_mk_eq (Nat.add_assoc p q r) _ _ fun s =>
    cochainCup_assoc m₁ m₂ m₃ m₄ hm p q r φ.1 ψ.1 χ.1 s

end Associativity

/-- The class of a constant cocycle is a unit on the right: if `m a b = a` for all `a`, then
`x ∪ [b] = x`. -/
theorem cupProductB_constantCocycle_right (m : A →ₗ[R] B →ₗ[R] A) (b : B) (hm : ∀ a, m a b = a)
    {p : ℕ} (x : singularCohomologyB R X A p) :
    cupProductB m x
      (Submodule.Quotient.mk (constantCocycle R X b) : singularCohomologyB R X B 0) = x := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq x
  rw [cupProductB_mk_mk]
  congr 1
  refine Subtype.ext (funext fun s => ?_)
  show cochainCup m p 0 φ.1 (fun _ => b) s = _
  rw [cochainCup_const_right, hm]

/-- The class of a constant cocycle is a unit on the left: if `m a b = b` for all `b`, then
`[a] ∪ y` and `y` are the same homogeneous element. -/
theorem gradedMonoid_mk_cupProductB_constantCocycle_left (m : A →ₗ[R] B →ₗ[R] B) (a : A)
    (hm : ∀ b, m a b = b) {q : ℕ} (y : singularCohomologyB R X B q) :
    GradedMonoid.mk (A := fun k => singularCohomologyB R X B k) (0 + q)
        (cupProductB m
          (Submodule.Quotient.mk (constantCocycle R X a) : singularCohomologyB R X A 0) y) =
      GradedMonoid.mk q y := by
  obtain ⟨ψ, rfl⟩ := singularCohomologyB.exists_mk_eq y
  refine singularCohomologyB.gradedMonoid_mk_eq (Nat.zero_add q) _ ψ fun s => ?_
  show cochainCup m 0 q (fun _ => a) ψ.1 s = _
  rw [cochainCup_const_left, hm]

/-- The cup product of the classes of two constant cocycles is the class of the constant cocycle
with the paired value. -/
theorem cupProductB_mk_constantCocycle (m : A →ₗ[R] B →ₗ[R] C) (a : A) (b : B) :
    cupProductB m
        (Submodule.Quotient.mk (constantCocycle R X a) : singularCohomologyB R X A 0)
        (Submodule.Quotient.mk (constantCocycle R X b) : singularCohomologyB R X B 0) =
      (Submodule.Quotient.mk (constantCocycle R X (m a b)) : singularCohomologyB R X C 0) := by
  rw [cupProductB_mk_mk]
  exact congrArg Submodule.Quotient.mk
    (Subtype.ext (funext fun s => cochainCup_const_right m 0 (fun _ => a) b s))

/-- On a non-empty space, constant cocycles with different values have different classes. -/
theorem mk_constantCocycle_injective [Nonempty X] :
    Function.Injective fun a : A =>
      (Submodule.Quotient.mk (constantCocycle R X a) : singularCohomologyB R X A 0) := by
  intro a b h
  obtain ⟨x⟩ := ‹Nonempty X›
  have h' := congrFun (congrArg (singularCohomologyZeroEquiv R X A) h) (ZerothHomotopy.mk x)
  rwa [singularCohomologyZeroEquiv_mk, singularCohomologyZeroEquiv_mk] at h'

/-- The cup product in singular cohomology is commutative up to sign: for classes `x`, `y` of
degrees `p`, `q`, the homogeneous elements `x ∪ y` and `(-1) ^ (p q) • y ∪ x` agree, the second
product being taken for the pairing of the coefficients with its arguments swapped. -/
theorem gradedMonoid_mk_cupProductB_comm (m : A →ₗ[R] B →ₗ[R] C) {p q : ℕ}
    (x : singularCohomologyB R X A p) (y : singularCohomologyB R X B q) :
    GradedMonoid.mk (A := fun k => singularCohomologyB R X C k) (p + q) (cupProductB m x y) =
      GradedMonoid.mk (q + p) ((-1 : ℤ) ^ (p * q) • cupProductB m.flip y x) := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq x
  obtain ⟨ψ, rfl⟩ := singularCohomologyB.exists_mk_eq y
  have hcoc : (-1 : ℤ) ^ (p * q) • cochainCupAux m.flip q p (p + q) ψ.1 φ.1 ∈
      singularCocyclesB R X C (p + q) := by
    have h := cochainCupAux_sub_mem_singularCoboundaries m φ.2 ψ.2
    have h' := Submodule.sub_mem _ (cochainCup_mem_singularCocycles m φ.2 ψ.2)
      (singularCoboundaries_le_singularCocycles _ h)
    rwa [cochainCup_eq_cochainCupAux, sub_sub_cancel] at h'
  have h1 : cupProductB m (Submodule.Quotient.mk φ : singularCohomologyB R X A p)
      (Submodule.Quotient.mk ψ : singularCohomologyB R X B q) =
      Submodule.Quotient.mk ⟨_, hcoc⟩ := by
    rw [cupProductB_mk_mk, singularCohomologyB.mk_eq_mk_iff]
    exact cochainCupAux_sub_mem_singularCoboundaries m φ.2 ψ.2
  rw [h1, cupProductB_mk_mk, ← singularCohomologyB.mk_zsmul]
  refine singularCohomologyB.gradedMonoid_mk_eq (Nat.add_comm p q) _ _ fun s => ?_
  have key : ∀ (n : ℕ) (h : p + q = n) (t : (TopCat.toSSet.obj (TopCat.of X)) _⦋p + q⦌),
      cochainCupAux m.flip q p (p + q) ψ.1 φ.1 t =
        cochainCupAux m.flip q p n ψ.1 φ.1
          (cast (congrArg (fun k => (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌) h) t) := by
    intro n h t
    subst h
    rfl
  show (-1 : ℤ) ^ (p * q) • cochainCupAux m.flip q p (p + q) ψ.1 φ.1 s =
    (-1 : ℤ) ^ (p * q) • cochainCupAux m.flip q p (q + p) ψ.1 φ.1 _
  rw [key (q + p) (Nat.add_comm p q) s]

end AlgebraicTopology
