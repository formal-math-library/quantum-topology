import Canon.Algebra.Module.GradedModule.TensorHom
import Canon.Algebra.Module.GradedModule.Basic
import Canon.Algebra.Homology.TensorProduct
import Mathlib.Algebra.Category.ModuleCat.Products

open scoped TensorProduct DirectSum

namespace GradedModule

section Index

variable (R : Type*) [CommRing R]

theorem nonempty_dual_neg_equiv {ι : Type*} [AddCommGroup ι] (A : ι → Type*)
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)] (n : ι) :
    Nonempty (Dual R A (-n) ≃ₗ[R] Module.Dual R (A n)) := by
  let _ : Unique {i : ι // i + -n = 0} :=
    ⟨⟨⟨n, add_neg_cancel n⟩⟩, fun x => Subtype.ext (add_neg_eq_zero.mp x.2)⟩
  exact ⟨LinearEquiv.piUnique R fun p : {i : ι // i + -n = 0} => Module.Dual R (A p.1)⟩

end Index

section Int

variable (R : Type*) [CommRing R] (A B C D : ℤ → Type*) [∀ i, AddCommGroup (A i)]
  [∀ i, Module R (A i)] [∀ i, AddCommGroup (B i)] [∀ i, Module R (B i)] [∀ i, AddCommGroup (C i)]
  [∀ i, Module R (C i)] [∀ i, AddCommGroup (D i)] [∀ i, Module R (D i)]

theorem nonempty_tensor_equiv_of_concentrated (i j : ℤ) (hA : ∀ k, k ≠ i → Subsingleton (A k)) :
    Nonempty (Tensor R A B (i + j) ≃ₗ[R] A i ⊗[R] B j) := by
  refine ⟨LinearEquiv.ofLinearMap
    (DirectSum.component R _ (fun p : {ij : ℤ × ℤ // ij.1 + ij.2 = i + j} => A p.1.1 ⊗[R] B p.1.2)
      ⟨(i, j), rfl⟩)
    (DirectSum.lof R _ (fun p : {ij : ℤ × ℤ // ij.1 + ij.2 = i + j} => A p.1.1 ⊗[R] B p.1.2)
      ⟨(i, j), rfl⟩) ?_ ?_⟩
  · refine TensorProduct.ext' fun a b => ?_
    simp
  · ext ⟨⟨k, l⟩, hkl⟩ : 1
    refine TensorProduct.ext' fun a b => ?_
    dsimp only at hkl
    by_cases hk : k = i
    · subst hk
      obtain rfl : l = j := by omega
      simp [DirectSum.component.lof_self]
    · have := hA k hk
      rw [Subsingleton.elim a 0]
      simp

theorem nonempty_tensor_zero_equiv (hA : ∀ k, k ≠ 0 → Subsingleton (A k)) :
    Nonempty (Tensor R A B 0 ≃ₗ[R] A 0 ⊗[R] B 0) :=
  nonempty_tensor_equiv_of_concentrated R A B 0 0 hA

theorem nonempty_dual_zero_equiv (e : A 0 ≃ₗ[R] R) : Nonempty (Dual R A 0 ≃ₗ[R] R) := by
  obtain ⟨d⟩ := nonempty_dual_neg_equiv R A 0
  exact ⟨d ≪≫ₗ e.symm.dualMap ≪≫ₗ LinearMap.ringLmapEquivSelf R R R⟩

theorem toDoubleDual_apply (n : ℤ) (a : A n) (f : Dual R A (-n)) :
    toDoubleDual R A n a ⟨-n, neg_add_cancel n⟩ f = n.negOnePow • f ⟨n, add_neg_cancel n⟩ a := by
  simp [toDoubleDual, Int.negOnePow_neg, Int.negOnePow_mul_self]

theorem toDoubleDual_apply_one (a : A 1) (f : Dual R A (-1)) :
    toDoubleDual R A 1 a ⟨-1, rfl⟩ f = -f ⟨1, rfl⟩ a := by
  rw [toDoubleDual_apply, Int.negOnePow_one, Units.neg_smul, one_smul]

theorem toDoubleDual_apply_zero (a : A 0) (f : Dual R A 0) :
    toDoubleDual R A 0 a ⟨0, rfl⟩ f = Module.Dual.eval R (A 0) a (f ⟨0, rfl⟩) := by
  simp [toDoubleDual]

end Int

section Bigraded

variable (R : Type*) [CommRing R] (A B : ℤ × ℤ → Type*) [∀ i, AddCommGroup (A i)]
  [∀ i, Module R (A i)] [∀ i, AddCommGroup (B i)] [∀ i, Module R (B i)]

theorem nonempty_bigraded_dual_equiv :
    Nonempty (Dual R A (-1, -2) ≃ₗ[R] Module.Dual R (A (1, 2))) :=
  nonempty_dual_neg_equiv R A (1, 2)

end Bigraded

section Monoidal

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.GradedObject

universe u

variable (R : Type u) [CommRing R]

theorem nonempty_monoidalCategory_gradedModuleCat :
    Nonempty (MonoidalCategory (GradedModuleCat.{u, u} R)) :=
  ⟨inferInstance⟩

example : Prop :=
  ∀ X Y Z : GradedModuleCat.{u, u} R,
    (α_ X Y Z).hom ≫ (Monoidal.koszulBraiding X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
      ((Monoidal.koszulBraiding X Y).hom ▷ Z) ≫ (α_ Y X Z).hom ≫
        (Y ◁ (Monoidal.koszulBraiding X Z).hom)

end Monoidal

end GradedModule
