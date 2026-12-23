import Canon.CategoryTheory.Monoidal.HigherAlgebra.TwoAlgebra
import Canon.Lemmas.ComplementaryLemmas.TwoAlgebra.GroupFunctions
import Canon.Lemmas.ComplementaryLemmas.TwoAlgebra.ModuleProduct
import Canon.Lemmas.ComplementaryLemmas.TwoAlgebra.Scaled
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Matrix.Basis

/-!
# Tests for 2-algebras

The examples of the source are commutative algebras, with algebras over two of them as morphisms, and
the functions on a finite group. The tests say which associators and unitors are allowed.
-/

namespace ComplementaryLemmas.TwoAlgebraSanity

open CategoryTheory Bicategory Morita Morita.Alg2 ComplementaryLemmas.TwoAlgebraCells
  ComplementaryLemmas.TwoAlgebraLaws ComplementaryLemmas.TwoAlgebra
open scoped TensorProduct

/-- A commutative algebra as a 2-algebra, by its multiplication and its unit. -/
abbrev ofComm (k A : Type) [CommRing k] [CommRing A] [Algebra k A] : TwoAlgebra k where
  A := of k A
  mul := mulCell k A
  unit := oneCell k A
  assoc := leftAssoc (AlgHom.id k A) commute_id
  leftUnit := leftOne (AlgHom.id k A) commute_id
  rightUnit := rightOne (AlgHom.id k A) commute_id
  pentagon := pentagon_commProduct k A
  triangle := triangle_commProduct k A

/-- The group algebra of the group of two elements is a 2-algebra: a real example, in which the
algebra is not the ground field. -/
theorem exists_groupAlgebra :
    ∃ T : TwoAlgebra ℚ, T.A = of ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) :=
  ⟨ofComm ℚ _, rfl⟩

/-- The product of two left modules `V` and `W` over a 2-algebra. -/
abbrev tensorModule {k : Type} [CommRing k] (T : TwoAlgebra k)
    (V W : T.A ⟶ (bimodules k).tensorUnit.unit) : T.A ⟶ (bimodules k).tensorUnit.unit :=
  T.mul ≫ (bimodules k).tensorHom V W ≫ (bimodules k).tensorUnit.lApp _

/-- The product of two left modules over a commutative algebra `A` is their tensor product over
`A`. -/
theorem nonempty_tensorModule_iso (k A V W : Type) [CommRing k] [CommRing A] [Algebra k A]
    [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V] [AddCommGroup W] [Module k W]
    [Module A W] [IsScalarTower k A W] [Module kᵐᵒᵖ V] [IsScalarTower k kᵐᵒᵖ V]
    [SMulCommClass A kᵐᵒᵖ V] [Module kᵐᵒᵖ W] [IsScalarTower k kᵐᵒᵖ W] [SMulCommClass A kᵐᵒᵖ W] :
    Nonempty (tensorModule (ofComm k A) (ofBimodule k A k V) (ofBimodule k A k W) ≅
      ofBimodule k A k (V ⊗[A] W)) :=
  ⟨moduleProductIso k A V W⟩

/-- Of the multiples of the associator and the unitors of a commutative algebra only those are
allowed in which the associator is not changed and the two unitors have the same factor. -/
theorem exists_rescale_iff (k A : Type) [CommRing k] [CommRing A] [Algebra k A] [FaithfulSMul k A]
    (c l r : kˣ) :
    (∃ T : TwoAlgebra k, (⟨T.A, T.mul, T.unit, T.assoc, T.leftUnit, T.rightUnit⟩ : Product k) =
      (commProduct k A).rescale c l r) ↔ c = 1 ∧ l = r := by
  have key : c = 1 ∧ l = r ↔ c = 1 ∧ l = c * r := and_congr_right fun h => by rw [h, one_mul]
  rw [key, ← pentagon_commProduct_rescale_iff k A c l r,
    ← triangle_commProduct_rescale_iff k A c l r]
  constructor
  · rintro ⟨T, h⟩
    rw [← h]
    exact ⟨T.pentagon, T.triangle⟩
  · exact fun h => ⟨⟨_, _, _, _, _, _, h.1, h.2⟩, rfl⟩

/-- The identity morphism of a 2-algebra `A`: the algebra `A`, on which `A` acts from both sides by
its own multiplication. -/
theorem exists_id {k : Type} [CommRing k] (A : TwoAlgebra k) :
    ∃ F : A.Hom A, (⟨F.N, F.left, F.right⟩ : Σ' N : Alg2.{0} k,
      (_ : N ⟶ (tensorAssociator k).tensorObj A.A N) ×'
        (N ⟶ (tensorAssociator k).tensorObj N A.A)) = ⟨A.A, A.mul, A.mul⟩ :=
  ⟨⟨A.A, A.mul, A.mul, A.assoc, A.assoc, A.assoc, A.leftUnit, A.rightUnit, A.pentagon, A.pentagon,
    A.pentagon, A.pentagon, A.triangle, A.triangle⟩, rfl⟩

/-- An algebra `N` over two commutative algebras `A` and `B`, which need not be commutative, is a
morphism from `A` to `B`. Its associators and unitors may be changed by scalars only so that the
associator between the two actions stays the same and each unitor follows its associator. -/
theorem exists_hom_rescale_iff (k A B N : Type) [CommRing k] [CommRing A] [Algebra k A] [CommRing B]
    [Algebra k B] [Ring N] [Algebra k N] [FaithfulSMul k N] (f : B →ₐ[k] N)
    (hf : ∀ b n, Commute (f b) n) (g : A →ₐ[k] N) (hg : ∀ a n, Commute (g a) n)
    (a m b l r : kˣ) :
    (∃ F : (ofComm k A).Hom (ofComm k B), (⟨F.N, F.left, F.right, F.left_assoc, F.middle_assoc,
        F.right_assoc, F.left_unit, F.right_unit⟩ : Actions (commProduct k A) (commProduct k B)) =
      (commActions f hf g hg).rescale a m b l r) ↔ m = 1 ∧ l = a ∧ b * r = 1 := by
  rw [← pentagon_middle_left_rescale_iff f hf g hg a m b l r,
    ← triangle_left_rescale_iff f hf g hg a m b l r,
    ← triangle_right_rescale_iff f hf g hg a m b l r]
  constructor
  · rintro ⟨F, h⟩
    rw [← h]
    exact ⟨F.pentagon_middle_left, F.triangle_left, F.triangle_right⟩
  · rintro ⟨h, hl, hr⟩
    exact ⟨⟨_, _, _, _, _, _, _, _, pentagon_left_rescale f hf g hg a m b l r, h,
      (pentagon_middle_right_rescale_iff f hf g hg a m b l r).2
        ((pentagon_middle_left_rescale_iff f hf g hg a m b l r).1 h),
      pentagon_right_rescale f hf g hg a m b l r, hl, hr⟩, rfl⟩

/-- The matrices of size two are a morphism between two group algebras, though they are not
commutative. -/
theorem exists_hom_matrix :
    ∃ F : (ofComm ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))).Hom (ofComm ℚ ℚ),
      F.N = of ℚ (Matrix (Fin 2) (Fin 2) ℚ) := by
  obtain ⟨F, h⟩ := (exists_hom_rescale_iff ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) ℚ
    (Matrix (Fin 2) (Fin 2) ℚ) (Algebra.ofId ℚ _) (fun b n => Algebra.commutes b n)
    ((Algebra.ofId ℚ _).comp (MonoidAlgebra.lift ℚ ℚ (Multiplicative (ZMod 2)) 1))
    (fun a n => Algebra.commutes (MonoidAlgebra.lift ℚ ℚ (Multiplicative (ZMod 2)) 1 a) n)
    1 1 1 1 1).2 ⟨rfl, rfl, one_mul 1⟩
  exact ⟨F, congrArg (fun X : Actions _ _ => X.N) h⟩

section Group

variable (k G : Type) [CommRing k] [Group G] [Fintype G] [DecidableEq G]

/-- The functions on a finite group `G`, whose modules are the `G`-graded modules with their tensor
product. A function of three elements of `G` is the associator, two functions are the unitors. -/
abbrev groupProduct (p : G → G → G → kˣ) (l r : G → kˣ) : Product k where
  A := functions k G
  mul := groupMul k G
  unit := groupUnit k G
  assoc := groupAssoc k p
  leftUnit := groupLeftUnit k l
  rightUnit := groupRightUnit k r

/-- The functions on a finite group are a 2-algebra when the associator is a cocycle and the unitors
agree with it. -/
theorem exists_groupProduct_iff (p : G → G → G → kˣ) (l r : G → kˣ) :
    (∃ T : TwoAlgebra k, (⟨T.A, T.mul, T.unit, T.assoc, T.leftUnit, T.rightUnit⟩ : Product k) =
      groupProduct k G p l r) ↔
      (∀ g h x y, p h x y * (p g (h * x) y * p g h x) = p g h (x * y) * p (g * h) x y) ∧
        ∀ g x, l x = p g 1 x * r g := by
  rw [← pentagon_groupAssoc_iff, ← triangle_groupAssoc_iff]
  constructor
  · rintro ⟨T, h⟩
    have h' : Pentagon (pentagonator k) (groupProduct k G p l r).assoc
        (groupProduct k G p l r).assoc (groupProduct k G p l r).assoc
        (groupProduct k G p l r).assoc (groupProduct k G p l r).assoc ∧
      Triangle (twoUnitors k) (groupProduct k G p l r).assoc (groupProduct k G p l r).leftUnit
        (groupProduct k G p l r).rightUnit := by
      rw [← h]
      exact ⟨T.pentagon, T.triangle⟩
    exact h'
  · exact fun h => ⟨⟨_, _, _, _, _, _, h.1, h.2⟩, rfl⟩

/-- The functions on a finite group as a 2-algebra, with the trivial associator. -/
abbrev ofGroup : TwoAlgebra k where
  A := functions k G
  mul := groupMul k G
  unit := groupUnit k G
  assoc := groupAssoc k 1
  leftUnit := groupLeftUnit k 1
  rightUnit := groupRightUnit k 1
  pentagon := (pentagon_groupAssoc_iff k 1 1 1 1 1).2 fun _ _ _ _ => by
    simp only [Pi.one_apply, mul_one]
  triangle := (triangle_groupAssoc_iff k 1 1 1).2 fun _ _ => (one_mul _).symm

/-- The functions on `G` with two actions of the functions on `G`, both by the product of graded
modules. Functions on `G` are the associators and the unitors. -/
abbrev groupActions (a m b : G → G → G → kˣ) (l r : G → kˣ) :
    Actions (groupProduct k G 1 1 1) (groupProduct k G 1 1 1) where
  N := functions k G
  left := groupMul k G
  right := groupMul k G
  left_assoc := groupAssoc k a
  middle_assoc := groupAssoc k m
  right_assoc := groupAssoc k b
  left_unit := groupLeftUnit k l
  right_unit := groupRightUnit k r

/-- Each of the four pentagon equations and of the two triangle equations of a morphism is an
equation between the associators and unitors. -/
theorem exists_groupActions_iff (a m b : G → G → G → kˣ) (l r : G → kˣ) :
    (∃ F : (ofGroup k G).Hom (ofGroup k G), (⟨F.N, F.left, F.right, F.left_assoc, F.middle_assoc,
        F.right_assoc, F.left_unit, F.right_unit⟩ : Actions (groupProduct k G 1 1 1)
          (groupProduct k G 1 1 1)) = groupActions k G a m b l r) ↔
      (∀ g h x y, a h x y * a g (h * x) y = a g h (x * y) * a (g * h) x y) ∧
      (∀ g h x y, m h x y * (m g (h * x) y * a g h x) = a g h (x * y) * m (g * h) x y) ∧
      (∀ g h x y, b h x y * (m g (h * x) y * m g h x) = m g h (x * y) * b (g * h) x y) ∧
      (∀ g h x y, b g (h * x) y * b g h x = b g h (x * y) * b (g * h) x y) ∧
      (∀ g x, l x = a g 1 x) ∧ ∀ g x, b g 1 x * r g = 1 := by
  have h₁ := pentagon_groupAssoc_iff k 1 a a a a
  have h₂ := pentagon_groupAssoc_iff k a m m m a
  have h₃ := pentagon_groupAssoc_iff k m b b m m
  have h₄ := pentagon_groupAssoc_iff k b 1 b b b
  have h₅ := triangle_groupAssoc_iff k a l 1
  have h₆ := triangle_groupAssoc_iff k b 1 r
  simp only [Pi.one_apply, mul_one, one_mul, @eq_comm _ (1 : kˣ)] at h₁ h₄ h₅ h₆
  rw [← h₁, ← h₂, ← h₃, ← h₄, ← h₅, ← h₆]
  constructor
  · rintro ⟨F, h⟩
    have h' : (fun X : Actions (groupProduct k G 1 1 1) (groupProduct k G 1 1 1) =>
        Pentagon (pentagonator k) (groupAssoc k 1) X.left_assoc X.left_assoc X.left_assoc
          X.left_assoc ∧
        Pentagon (pentagonator k) X.left_assoc X.middle_assoc X.middle_assoc X.middle_assoc
          X.left_assoc ∧
        Pentagon (pentagonator k) X.middle_assoc X.right_assoc X.right_assoc X.middle_assoc
          X.middle_assoc ∧
        Pentagon (pentagonator k) X.right_assoc (groupAssoc k 1) X.right_assoc X.right_assoc
          X.right_assoc ∧
        Triangle (twoUnitors k) X.left_assoc X.left_unit (groupRightUnit k 1) ∧
        Triangle (twoUnitors k) X.right_assoc (groupLeftUnit k 1) X.right_unit)
        (groupActions k G a m b l r) := by
      rw [← h]
      exact ⟨F.pentagon_left, F.pentagon_middle_left, F.pentagon_middle_right, F.pentagon_right,
        F.triangle_left, F.triangle_right⟩
    exact h'
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
    exact ⟨⟨_, _, _, _, _, _, _, _, h₁, h₂, h₃, h₄, h₅, h₆⟩, rfl⟩

end Group

end ComplementaryLemmas.TwoAlgebraSanity
