import Canon.FiniteTypeFoundations.JacobiCategory.Composition
import Canon.Lemmas.FiniteTypeFoundations.JacobiCategory.Recolour
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.EqToHom

/-!
# The category of top-substantial Jacobi diagrams

The natural numbers, with the top-substantial series from `g` to `f` as morphisms, composition by
gluing in all ways and tensor product by juxtaposition, form a strict monoidal category: the
category `ᵗˢA` of Cheptea, Habiro and Massuyeau. The category structure is that of
`Canon.FiniteTypeFoundations.JacobiCategory.Composition`; here the tensor product is added.

## Main definitions

* `TsACat.monoidalCategory`: the strict monoidal structure on `TsACat k`.
-/

noncomputable section

namespace FiniteTypeFoundations

open CategoryTheory MonoidalCategory

universe u

variable {k : Type u} [CommRing k] [Algebra ℚ k]

namespace TsA

/-- The identity of `0` is the empty diagram. -/
theorem id_zero_val : (TsA.id k 0).1 = (1 : JacobiSeries k (Fin 0 ⊕ Fin 0)) := by
  refine GradedCompletion.ext fun d => ?_
  rw [GradedCompletion.component_one, TsA.id]
  refine (GradedCompletion.component_apply d _).trans ?_
  unfold GradedCompletion.exp
  simp only [PowerSeries.coeff_mk]
  rw [Finset.sum_eq_single 0]
  · simp [PowerSeries.coeff_one]
  · intro n _ hn
    simp [GradedCompletion.ofHomogeneous, hn]
  · simp

/-- The tensor product is associative up to renumbering the colours along an equality. -/
theorem recolour_tensor_tensor {g₁ f₁ g₂ f₂ g₃ f₃ : ℕ} (x : TsA k g₁ f₁) (y : TsA k g₂ f₂)
    (z : TsA k g₃ f₃) :
    JacobiSeries.recolour k
        (Sum.map (Fin.cast (Nat.add_assoc g₁ g₂ g₃)) (Fin.cast (Nat.add_assoc f₁ f₂ f₃)))
        (tensor (tensor x y) z).1 = (tensor x (tensor y z)).1 := by
  simp only [tensor, map_mul, JacobiSeries.recolour_recolour_apply, mul_assoc]
  congr 1
  · refine congrArg (fun u => JacobiSeries.recolour k u _) (funext fun i => ?_)
    rcases i with i | i <;> simp [Fin.ext_iff]
  congr 1 <;>
  · refine congrArg (fun u => JacobiSeries.recolour k u _) (funext fun i => ?_)
    rcases i with i | i <;> simp [Fin.ext_iff, Nat.add_assoc]

/-- The empty identity is a unit on the left, up to renumbering. -/
theorem recolour_id_zero_tensor {g f : ℕ} (x : TsA k g f) :
    JacobiSeries.recolour k (Sum.map (Fin.cast (Nat.zero_add g)) (Fin.cast (Nat.zero_add f)))
        (tensor (TsA.id k 0) x).1 = x.1 := by
  simp only [tensor, id_zero_val, map_mul, map_one, one_mul,
    JacobiSeries.recolour_recolour_apply]
  refine (congrArg (fun u => JacobiSeries.recolour k u x.1) (funext fun i => ?_)).trans
    (JacobiSeries.recolour_id_apply _)
  rcases i with i | i <;> simp [Fin.ext_iff]

/-- The empty identity is a unit on the right, up to renumbering. -/
theorem recolour_tensor_id_zero {g f : ℕ} (x : TsA k g f) :
    JacobiSeries.recolour k (Sum.map (Fin.cast (Nat.add_zero g)) (Fin.cast (Nat.add_zero f)))
        (tensor x (TsA.id k 0)).1 = x.1 := by
  simp only [tensor, id_zero_val, map_mul, map_one, mul_one,
    JacobiSeries.recolour_recolour_apply]
  refine (congrArg (fun u => JacobiSeries.recolour k u x.1) (funext fun i => ?_)).trans
    (JacobiSeries.recolour_id_apply _)
  rcases i with i | i <;> simp [Fin.ext_iff]

end TsA

namespace TsACat

/-- The operations of `monoidalCategory`. They are an instance only in this file: elsewhere the
operations are those of the monoidal category, so that they come with its laws. -/
abbrev monoidalStruct : MonoidalCategoryStruct (TsAObj k) where
  tensorObj a b := TsAObj.of (a.genus + b.genus)
  whiskerLeft a _ _ y := TsA.tensor (TsA.id k a.genus) y
  whiskerRight x b := TsA.tensor x (TsA.id k b.genus)
  tensorHom x y := TsA.tensor x y
  tensorUnit := TsAObj.of 0
  associator a b c := eqToIso (TsAObj.ext (Nat.add_assoc a.genus b.genus c.genus))
  leftUnitor a := eqToIso (TsAObj.ext (Nat.zero_add a.genus))
  rightUnitor a := eqToIso (TsAObj.ext (Nat.add_zero a.genus))

attribute [local instance] monoidalStruct

/-- Morphisms whose series differ by renumbering the colours make a commuting square with the
identifications of their ends. -/
theorem comp_eqToHom_eq {a a' b b' : TsAObj k} (ha : a = a') (hb : b = b') (x : a ⟶ b)
    (y : a' ⟶ b')
    (h : JacobiSeries.recolour k (Sum.map (Fin.cast (congrArg TsAObj.genus ha))
      (Fin.cast (congrArg TsAObj.genus hb))) (Subtype.val x) = Subtype.val y) :
    x ≫ eqToHom hb = eqToHom ha ≫ y := by
  subst ha hb
  rw [eqToHom_refl, Category.comp_id, eqToHom_refl, Category.id_comp]
  refine Subtype.ext (Eq.trans ?_ h)
  have hid : (Sum.map (Fin.cast (congrArg TsAObj.genus (Eq.refl a)))
      (Fin.cast (congrArg TsAObj.genus (Eq.refl b)))) = id := funext fun i => by rcases i with i | i <;> rfl
  rw [hid, JacobiSeries.recolour_id_apply]

theorem id_eq (a : TsAObj k) : 𝟙 a = TsA.id k a.genus := rfl

/-- An identification of objects tensored on the left with an identity is an identification. -/
theorem id_tensor_eqToHom (a : TsAObj k) {b c : TsAObj k} (h : b = c) :
    eqToHom (congrArg (fun z => a ⊗ z) h) = 𝟙 a ⊗ₘ eqToHom h := by
  subst h
  exact (TsA.id_tensor_id a.genus b.genus).symm

/-- An identification of objects tensored on the right with an identity is an identification. -/
theorem eqToHom_tensor_id {a b : TsAObj k} (h : a = b) (c : TsAObj k) :
    eqToHom (congrArg (fun z => z ⊗ c) h) = eqToHom h ⊗ₘ 𝟙 c := by
  subst h
  exact (TsA.id_tensor_id a.genus c.genus).symm

/-- The strict monoidal structure of `ᵗˢA`: the tensor product is the sum on objects and the
disjoint union, after the colours of the second factor are shifted, on morphisms; the unit is `0`,
and the associator and the unitors are the identity maps along the equalities of natural numbers.

See more: chm-functorial-lmo-invariant p.21 -/
abbrev monoidalCategory : MonoidalCategory (TsACat k) :=
  MonoidalCategory.ofTensorHom (C := TsAObj k)
    (id_tensorHom_id := fun a b => TsA.id_tensor_id a.genus b.genus)
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => TsA.tensor_comp g₁ g₂ f₁ f₂)
    (associator_naturality := fun {a₁ b₁ c₁ a₂ b₂ c₂} f₁ f₂ f₃ =>
      comp_eqToHom_eq (TsAObj.ext (Nat.add_assoc _ _ _)) (TsAObj.ext (Nat.add_assoc _ _ _)) _ _
        (TsA.recolour_tensor_tensor f₁ f₂ f₃))
    (leftUnitor_naturality := fun f =>
      comp_eqToHom_eq (TsAObj.ext (Nat.zero_add _)) (TsAObj.ext (Nat.zero_add _)) _ _
        (TsA.recolour_id_zero_tensor f))
    (rightUnitor_naturality := fun f =>
      comp_eqToHom_eq (TsAObj.ext (Nat.add_zero _)) (TsAObj.ext (Nat.add_zero _)) _ _
        (TsA.recolour_tensor_id_zero f))
    (pentagon := fun a b c d => by
      simp only [← id_tensor_eqToHom, ← eqToHom_tensor_id, MonoidalCategoryStruct.associator,
        eqToIso.hom, eqToHom_trans])
    (triangle := fun a b => by
      simp only [← id_tensor_eqToHom, ← eqToHom_tensor_id, MonoidalCategoryStruct.associator,
        MonoidalCategoryStruct.leftUnitor, MonoidalCategoryStruct.rightUnitor,
        eqToIso.hom, eqToHom_trans])

instance instMonoidal : MonoidalCategory (TsACat k) :=
  monoidalCategory

end TsACat

end FiniteTypeFoundations

end
