import Canon.AlgebraicTopology.SingularHomology.CupProduct
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Mul

universe u

noncomputable section

namespace CupProductSanity

open AlgebraicTopology DirectSum CategoryTheory Opposite Simplicial

variable (R : Type u) [CommRing R] (A : Type u) [Ring A] [Algebra R A] (X : TopCat.{u})

/-- The identity of the graded singular cohomology `⨁ i, singularCohomology R A X i` is
the class of the constant `0`-cocycle `1`, placed in degree `0`. -/
theorem t1_one_eq :
    (1 : DirectSum ℕ fun i => singularCohomology R A X i) =
        DirectSum.of (fun n => singularCohomology R A X n) 0
      (Submodule.Quotient.mk ⟨fun _ => (1 : A), one_mem_singularCocycles R A X⟩) :=
  rfl

/-- The product of two homogeneous elements is their cup product, in degree `k + l`. -/
theorem t2_of_mul_of (k l : ℕ) (a : singularCohomology R A X k)
    (b : singularCohomology R A X l) :
    (DirectSum.of (fun n => singularCohomology R A X n) k a *
      DirectSum.of (fun n => singularCohomology R A X n) l b :
        DirectSum ℕ fun i => singularCohomology R A X i) =
      DirectSum.of (fun n => singularCohomology R A X n) (k + l)
        (singularCohomology.cupProduct R A X k l a b) :=
  DirectSum.of_mul_of a b

/-- The cup product of the classes of two cocycles is the class of their cochain product. -/
theorem t3_cupProduct_mk (k l : ℕ) (z : singularCocycles R A X k)
    (w : singularCocycles R A X l) :
    singularCohomology.cupProduct R A X k l (Submodule.Quotient.mk z) (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk ⟨singularCupProduct X z.1 w.1,
        singularCupProduct_mem_cocycles R X z.2 w.2⟩ :=
  rfl

/-- The printed consequence: a cocycle times a coboundary has class zero. -/
theorem t3_cupProduct_coboundary (k m : ℕ) (z : singularCocycles R A X k)
    (w : singularCocycles R A X (m + 1))
    (hw : w.1 ∈ singularCoboundaries R A X (m + 1)) :
    singularCohomology.cupProduct R A X k (m + 1) (Submodule.Quotient.mk z)
      (Submodule.Quotient.mk w) = 0 := by
  have h : (Submodule.Quotient.mk w : singularCohomology R A X (m + 1)) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 hw
  rw [h, map_zero]

/-- Associativity of the cup product on classes, up to `(i + j) + k = i + (j + k)`. -/
theorem t4_assoc {i j k : ℕ} (x : singularCohomology R A X i) (y : singularCohomology R A X j)
    (w : singularCohomology R A X k) :
    GradedMonoid.mk (A := fun n => singularCohomology R A X n) (i + j + k)
      (singularCohomology.cupProduct R A X (i + j) k
        (singularCohomology.cupProduct R A X i j x y) w) =
      GradedMonoid.mk (i + (j + k)) (singularCohomology.cupProduct R A X i (j + k) x
        (singularCohomology.cupProduct R A X j k y w)) :=
  singularCohomology.cupProduct_assoc R A X x y w

/-- The cup product is additive in its first variable. -/
theorem t4_add_left {k l : ℕ} (a a' : singularCohomology R A X k)
    (b : singularCohomology R A X l) :
    singularCohomology.cupProduct R A X k l (a + a') b =
      singularCohomology.cupProduct R A X k l a b +
        singularCohomology.cupProduct R A X k l a' b := by
  rw [map_add, LinearMap.add_apply]

/-- The cup product is additive in its second variable. -/
theorem t4_add_right {k l : ℕ} (a : singularCohomology R A X k)
    (b b' : singularCohomology R A X l) :
    singularCohomology.cupProduct R A X k l a (b + b') =
      singularCohomology.cupProduct R A X k l a b +
        singularCohomology.cupProduct R A X k l a b' :=
  map_add _ b b'

/-- The class of the constant cocycle `1` is a left identity, up to `0 + k = k`. -/
theorem t4_one_left {k : ℕ} (x : singularCohomology R A X k) :
    GradedMonoid.mk (A := fun n => singularCohomology R A X n) (0 + k)
      (singularCohomology.cupProduct R A X 0 k
        (Submodule.Quotient.mk ⟨fun _ => 1, one_mem_singularCocycles R A X⟩) x) =
      GradedMonoid.mk k x :=
  singularCohomology.one_cupProduct R A X x

/-- the class of the constant cocycle `1` is a right identity, up to `k + 0 = k`. -/
theorem t4_one_right {k : ℕ} (x : singularCohomology R A X k) :
    GradedMonoid.mk (A := fun n => singularCohomology R A X n) (k + 0)
      (singularCohomology.cupProduct R A X k 0 x
        (Submodule.Quotient.mk ⟨fun _ => 1, one_mem_singularCocycles R A X⟩)) =
      GradedMonoid.mk k x :=
  singularCohomology.cupProduct_one R A X x

/-- `(Σᵢ αᵢ)(Σⱼ βⱼ) = Σᵢⱼ αᵢ βⱼ` for finitely supported families of homogeneous classes. -/
theorem t5_sum_mul_sum (s t : Finset ℕ) (α : ∀ i, singularCohomology R A X i)
    (β : ∀ j, singularCohomology R A X j) :
    ((∑ i ∈ s, DirectSum.of (fun n => singularCohomology R A X n) i (α i)) *
      ∑ j ∈ t, DirectSum.of (fun n => singularCohomology R A X n) j (β j) :
        DirectSum ℕ fun i => singularCohomology R A X i) =
      ∑ i ∈ s, ∑ j ∈ t, DirectSum.of (fun n => singularCohomology R A X n) (i + j)
        (singularCohomology.cupProduct R A X i j (α i) (β j)) := by
  rw [Finset.sum_mul_sum]
  simp only [DirectSum.of_mul_of]
  rfl

/-- For `X` empty there are no singular simplices, so `H*(X; A)` is a subsingleton. -/
theorem t7_subsingleton_of_isEmpty [IsEmpty X] : Subsingleton
    (DirectSum ℕ fun i => singularCohomology R A X i) := by
  have hF : ∀ n : ℕ, IsEmpty ((TopCat.toSSet.obj X) _⦋n⦌) := fun n =>
    ⟨fun σ => IsEmpty.false (TopCat.toSSetObj₀Equiv
      ((TopCat.toSSet.obj X).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op σ))⟩
  have hH : ∀ n : ℕ, Subsingleton (singularCohomology R A X n) := fun n =>
    ⟨fun x y => Submodule.Quotient.induction_on _ x fun z =>
      Submodule.Quotient.induction_on _ y fun w =>
        congrArg _ (Subtype.ext (funext fun σ => ((hF n).false σ).elim))⟩
  exact ⟨fun x y => DFinsupp.ext fun i => (hH i).elim _ _⟩

/-- For `X` non-empty and `A` nontrivial, the identity of `H*(X; A)` is not zero. -/
theorem t8_one_ne_zero [Nonempty X] [Nontrivial A] :
    (1 : DirectSum ℕ fun i => singularCohomology R A X i) ≠ 0 := by
  intro h
  have h0 := congrArg (fun f : DirectSum ℕ fun i => singularCohomology R A X i => f 0) h
  simp only [t1_one_eq, DirectSum.of_eq_same, DirectSum.zero_apply] at h0
  have h1 := (Submodule.Quotient.mk_eq_zero
    ((singularCoboundaries R A X 0).comap (singularCocycles R A X 0).subtype)).1 h0
  have h2 : (fun _ => (1 : A)) = 0 := (Submodule.mem_bot R).1 h1
  obtain ⟨x⟩ := ‹Nonempty X›
  exact one_ne_zero (congrFun h2 (TopCat.toSSetObj₀Equiv.symm x))

section Instances

variable (X : TopCat.{0}) (n : ℕ)

example : Ring (DirectSum ℕ fun i => singularCohomology ℤ ℤ X i) := inferInstance
example : Algebra ℤ (DirectSum ℕ fun i => singularCohomology ℤ ℤ X i) := inferInstance
example : Ring (DirectSum ℕ fun i => singularCohomology (ZMod n) (ZMod n) X i) := inferInstance
example : Algebra (ZMod n)
    (DirectSum ℕ fun i => singularCohomology (ZMod n) (ZMod n) X i) := inferInstance
example : Ring
    (DirectSum ℕ fun i => singularCohomology ℤ (Matrix (Fin 2) (Fin 2) ℚ) X i) := inferInstance
example : Algebra ℤ
    (DirectSum ℕ fun i => singularCohomology ℤ (Matrix (Fin 2) (Fin 2) ℚ) X i) := inferInstance

end Instances

end CupProductSanity


namespace CupProductSanity

open AlgebraicTopology

variable (R : Type u) [CommRing R] (A : Type u) [Ring A] [Algebra R A] (X : TopCat.{u})

/-- `H*(X; A)` is a ring for every unital algebra `A` over a commutative ring `R`, at every
universe. -/
example : Ring (DirectSum ℕ fun i => singularCohomology R A X i) := inferInstance

/-- `H*(X; A)` is an `R`-algebra for every unital algebra `A` over a commutative ring `R`, at every
universe. -/
example : Algebra R (DirectSum ℕ fun i => singularCohomology R A X i) := inferInstance

end CupProductSanity
