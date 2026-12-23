/-
The split Grothendieck groups of the two parts of the library.
-/
import Canon.Lemmas.KTheory.SplitK0
import Canon.Other.Proofs.Category.SplitGrothendieckGroup

/-!
# The split Grothendieck groups of the two parts of the library

For a preadditive category with finite biproducts the two constructions of the split
Grothendieck group agree, the class of an object going to its class.

## Main definitions

* `KTheory.SplitK0.equivOther`: the isomorphism.
-/

universe v u

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace KTheory.SplitK0

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable (C : Type u) [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]

/-- The split Grothendieck group of this library as that of the other one. -/
def equivOther : SplitK0 C ≃+ Canon.SplitK0 C :=
  AddMonoidHom.toAddEquiv
    (lift Canon.SplitK0.of fun X Y Z ⟨e⟩ =>
      (Canon.SplitK0.of_eq_of_iso e).trans (Canon.SplitK0.of_biprod Y Z))
    (Canon.SplitK0.lift of (fun _ _ e => of_iso e) fun _ _ b hb => of_eq_add_of_isBilimit b hb)
    (hom_ext fun X => by simp)
    (Canon.SplitK0.hom_ext fun X => by simp)

variable {C}

/-- The class of an object goes to its class. -/
@[simp]
theorem equivOther_of (X : C) : equivOther C (of X) = Canon.SplitK0.of X := by
  simp [equivOther]

/-- The class of an object comes from its class. -/
@[simp]
theorem equivOther_symm_of (X : C) : (equivOther C).symm (Canon.SplitK0.of X) = of X :=
  (AddEquiv.symm_apply_eq _).2 (equivOther_of X).symm

variable {D : Type*} [Category D] [Preadditive D] [HasFiniteBiproducts D]

/-- The isomorphism is natural in additive functors. -/
theorem equivOther_map (F : C ⥤ D) [F.Additive] (x : SplitK0 C) :
    equivOther D (map F x) = Canon.SplitK0.map F (equivOther C x) :=
  DFunLike.congr_fun (f := (equivOther D).toAddMonoidHom.comp (map F))
    (g := (Canon.SplitK0.map F).comp (equivOther C).toAddMonoidHom)
    (hom_ext fun X => by simp) x

end KTheory.SplitK0
