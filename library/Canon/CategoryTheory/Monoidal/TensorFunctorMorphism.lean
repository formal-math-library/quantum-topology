import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Morphisms of tensor functors

A morphism of tensor functors is a natural transformation between monoidal functors that is
compatible with the tensor structure maps and with the unit maps. Mathlib has this condition,
for lax monoidal functors, as the class `NatTrans.IsMonoidal`;
`CategoryTheory.NatTrans.IsTensorFunctorMorphism` is that class under the name used for tensor
functors.
-/

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.NatTrans

open MonoidalCategory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- A natural transformation `h : G ⟶ H` between lax monoidal functors `G H : C ⥤ D`, with
structure maps `μ G X Y : G X ⊗ G Y ⟶ G (X ⊗ Y)` and `ε G : 𝟙_ D ⟶ G (𝟙_ C)` and likewise for
`H`, is a morphism of tensor functors (a monoidal natural transformation) when
`μ G X Y ≫ h (X ⊗ Y) = (h X ⊗ h Y) ≫ μ H X Y` for all objects `X`, `Y` of `C` and
`ε G ≫ h (𝟙_ C) = ε H`. This is Mathlib's class `NatTrans.IsMonoidal`. Tensor functors, that is
strong monoidal functors, are the lax monoidal functors whose structure maps are isomorphisms.

See more: kitaev-anyons p.101
See more: kitaev-anyons p.102
See more: egno-tensor-categories p.48 -/
abbrev IsTensorFunctorMorphism {G H : C ⥤ D} [G.LaxMonoidal] [H.LaxMonoidal] (h : G ⟶ H) : Prop :=
  NatTrans.IsMonoidal h

end CategoryTheory.NatTrans
