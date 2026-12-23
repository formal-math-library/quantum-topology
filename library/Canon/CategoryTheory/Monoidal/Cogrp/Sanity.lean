import Canon.CategoryTheory.Monoidal.Cogrp
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products
import Mathlib.CategoryTheory.Limits.Types.Coproducts

universe v u

namespace CategoryTheory

open MonoidalCategory CartesianMonoidalCategory Opposite Limits MonObj

section General

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory Cᵒᵖ]

/-- Test (Hazewinkel §36.1; Lurie HA §1.4.1): a cogroup object `X` makes `Hom(X, Y)` a group whose
product is `μ ≫ (f ⊔ g)`, whose unit is `ε ≫ (I ⟶ Y)` and whose inverse is `ι ≫ f`.
Catalogue: ht-def-cogroup-object. -/
theorem CogrpObj.exists_group_hom (X Y : C) [CogrpObj X] :
    ∃ _ : Group (X ⟶ Y), ∀ f g : X ⟶ Y,
      f * g = (lift f.op g.op ≫ μ[op X]).unop ∧
      (1 : X ⟶ Y) = (toUnit (op Y) ≫ η[op X]).unop ∧
      f⁻¹ = (f.op ≫ GrpObj.inv (X := op X)).unop :=
  ⟨(opEquiv (op Y) (op X)).symm.group, fun _ _ => ⟨rfl, rfl, rfl⟩⟩

/-- Characterisation: if `X` is a cocommutative cogroup object, the products `μ ≫ (f ⊔ g)` and
`μ ≫ (g ⊔ f)` agree, so every group `Hom(X, Y)` is abelian.
Catalogue: ht-def-cogroup-object. -/
theorem IsCocommCogrpObj.comul_comm [BraidedCategory Cᵒᵖ] {X Y : C} [CogrpObj X]
    (hX : IsCocommCogrpObj X) (f g : X ⟶ Y) :
    lift f.op g.op ≫ μ[op X] = lift g.op f.op ≫ μ[op X] := by
  let _ := Hom.commGroup (X := op Y) (G := op X)
  exact mul_comm f.op g.op

/-- Characterisation, converse: a cogroup object all of whose groups `Hom(X, Y)` are abelian is
cocommutative (test with the two coproduct inclusions `X ⟶ X ⊔ X`).
Catalogue: ht-def-cogroup-object. -/
theorem isCocommCogrpObj_of_comul_comm [BraidedCategory Cᵒᵖ] (X : C) [CogrpObj X]
    (h : ∀ (Y : C) (f g : X ⟶ Y), lift f.op g.op ≫ μ[op X] = lift g.op f.op ≫ μ[op X]) :
    IsCocommCogrpObj X := by
  refine ⟨?_⟩
  have := h (unop (op X ⊗ op X)) (fst (op X) (op X)).unop (snd (op X) (op X)).unop
  simp only [Quiver.Hom.op_unop, lift_fst_snd, lift_snd_fst, Category.id_comp] at this
  exact this.symm

/-- Characterisation: a morphism of cogroup objects commutes with the coinverses,
`f ∘ ι_X = ι_Y ∘ f` (Hazewinkel's third compatibility, derived from the other two).
Catalogue: ht-def-cogroup-object. -/
theorem IsCogrpHom.coinv_comp {X Y : C} [CogrpObj X] [CogrpObj Y] (f : X ⟶ Y)
    (hf : IsCogrpHom f) :
    (GrpObj.inv (X := op X)).unop ≫ f = f ≫ (GrpObj.inv (X := op Y)).unop :=
  congrArg Quiver.Hom.unop (GrpObj.inv_hom f.op).symm

/-- Characterisation: precomposition with a morphism of cogroup objects `f : X ⟶ Y` is a group
homomorphism `Hom(Y, Z) ⟶ Hom(X, Z)`: `f ≫ (g * h) = (f ≫ g) * (f ≫ h)`.
Catalogue: ht-def-cogroup-object. -/
theorem IsCogrpHom.comp_mul {X Y Z : C} [CogrpObj X] [CogrpObj Y] (f : X ⟶ Y)
    (hf : IsCogrpHom f) (g h : Y ⟶ Z) :
    lift (f ≫ g).op (f ≫ h).op ≫ μ[op X] = (lift g.op h.op ≫ μ[op Y]) ≫ f.op := by
  rw [Category.assoc, IsMonHom.mul_hom, ← Category.assoc, lift_map]
  rfl

/-- The cogroup structure carried by the underlying object of an object of `Cogrp C`. -/
@[instance_reducible, local instance]
def CogrpSanity.cogrpObjOfCogrp (A : Cogrp C) : CogrpObj A.unop.X.unop :=
  A.unop.grp

/-- Agreement: every object `A` of `Cogrp C` is a cogroup object of `C`, so `Hom(A, Y)` is a group
for every `Y`.
Catalogue: ht-def-cogroup-object. -/
theorem Cogrp.nonempty_group_hom (A : Cogrp C) (Y : C) :
    Nonempty (Group (A.unop.X.unop ⟶ Y)) :=
  ⟨(opEquiv (op Y) A.unop.X).symm.group⟩

/-- Agreement: the morphisms `A ⟶ B` of `Cogrp C` are exactly the morphisms
`A.unop.X.unop ⟶ B.unop.X.unop` of `C` (same direction) that are morphisms of cogroup objects.
Catalogue: ht-def-cogroup-object. -/
theorem Cogrp.isCogrpHom_iff {A B : Cogrp C} (f : A.unop.X.unop ⟶ B.unop.X.unop) :
    IsCogrpHom f ↔ ∃ g : A ⟶ B, g.unop.hom.hom.unop = f := by
  constructor
  · intro hf
    exact ⟨(Grp.homMk (A := B.unop) (B := A.unop) f.op).op, rfl⟩
  · rintro ⟨g, rfl⟩
    exact inferInstanceAs (IsMonHom g.unop.hom.hom)

end General

section Types

/-- The finite sums of `Type u` (disjoint unions, `PEmpty`) as a Cartesian structure on the
opposite category. -/
@[instance_reducible, local instance]
noncomputable def CogrpSanity.typeOpCartesian :
    CartesianMonoidalCategory (Type u)ᵒᵖ :=
  .ofHasFiniteProducts

/-- Degenerate case: a type carries a cogroup object structure (for disjoint union) iff it is empty;
the counit `X ⟶ ∅` forces emptiness, and the empty type is the initial, trivial cogroup.
Catalogue: ht-def-cogroup-object. -/
theorem cogrpObj_type_iff_isEmpty (X : Type u) : Nonempty (CogrpObj X) ↔ IsEmpty X := by
  constructor
  · rintro ⟨h⟩
    have : IsEmpty (unop (𝟙_ (Type u)ᵒᵖ)) :=
      (Types.initial_iff_empty _).1 ⟨isTerminalTensorUnit.unop⟩
    exact Function.isEmpty (η[op X].unop : X → unop (𝟙_ (Type u)ᵒᵖ))
  · intro h
    have hX : IsInitial X := ((Types.initial_iff_empty X).2 h).some
    exact ⟨GrpObj.ofIso (hX.op.uniqueUpToIso isTerminalTensorUnit).symm⟩

end Types

end CategoryTheory
