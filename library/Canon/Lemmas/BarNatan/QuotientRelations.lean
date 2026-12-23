/-
Equality up to sign in a preadditive category and the relation `T` on cobordisms.
-/
import Canon.BarNatan.Projectivization
import Canon.BarNatan.TorusRelation

/-!
# Equality up to sign and the relation `T`

* `BarNatan.Projectivization.map_eq_map_iff`: two morphisms of a preadditive category `C` have the
  same class in `C/±` exactly when they are equal up to sign.
* `BarNatan.forall_torusRel_iff`: an additive map identifies the combinations of cobordisms that are
  related by `T` exactly when one more torus doubles its values.
-/

open CategoryTheory

namespace BarNatan

/-- Two morphisms have the same class in `C/±` exactly when they are equal or opposite. -/
theorem Projectivization.map_eq_map_iff {C : Type*} [Category* C] [Preadditive C] {X Y : C}
    {f g : X ⟶ Y} : (functor C).map f = (functor C).map g ↔ f = g ∨ f = -g :=
  have : Congruence (signRel C) :=
    { equivalence :=
        { refl _ := .inl rfl
          symm := by rintro f g (rfl | rfl) <;> simp [signRel]
          trans := by rintro f g h (rfl | rfl) (rfl | rfl) <;> simp [signRel] }
      comp_left := by rintro _ _ _ f g g' (rfl | rfl) <;> simp [signRel]
      comp_right := by rintro _ _ _ f f' g (rfl | rfl) <;> simp [signRel] }
  Quotient.functor_map_eq_iff (signRel C) f g

/-- An additive map on the combinations of cobordisms takes the same value on any two that are
related by `T` exactly when one more closed torus doubles its value on every cobordism. -/
theorem forall_torusRel_iff {k : ℕ} {O O' : Smoothing k} {A : Type*} [AddCommGroup A]
    (φ : (Cob3.freeOf O ⟶ Cob3.freeOf O') →+ A) :
    (∀ f g, torusRel f g → φ f = φ g) ↔
      ∀ C : Cobordism O O', φ (Cob3.freeMk (C.addClosed 1)) = 2 • φ (Cob3.freeMk C) := by
  refine ⟨fun h C => ?_, fun h f g hfg => ?_⟩
  · rw [two_nsmul, ← map_add]
    exact h _ _ (AddSubgroup.subset_closure ⟨C, rfl⟩)
  · rw [← sub_eq_zero, ← map_sub, ← AddMonoidHom.mem_ker]
    refine (AddSubgroup.closure_le _).2 ?_ hfg
    rintro _ ⟨C, rfl⟩
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, map_add, h, two_nsmul, sub_self]

end BarNatan
