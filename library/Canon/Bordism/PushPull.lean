/-
Push-pull field theories: from measures on the fields of closed manifolds and bordisms, the
Hilbert spaces of square-integrable functions of the fields and the linear maps of the bordisms.
-/
import Canon.Bordism.FieldFibreProduct
import Canon.Bordism.Unoriented.Category
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Push-pull field theories

Let `F` be a system of fields: every closed manifold and every bordism carries the category of
its fields, whose morphisms are the symmetries of the fields, and a field on a bordism `X` from
`Y₀` to `Y₁` restricts to its two ends, which gives the maps `s` to the fields on `Y₀` and `t` to
the fields on `Y₁`.  Suppose that a measure `μ` is given on the fields of every closed manifold
and of every bordism.  The theory made from the measures gives to a closed manifold `Y` the
Hilbert space `H_Y` of the square-integrable functions on the fields on `Y`, and to the bordism
`X` the linear map `Z_X = t_* ∘ s^*` from `H_{Y₀}` to `H_{Y₁}`: a function `f` of the fields on
`Y₀` is pulled back along `s` to a function of the fields on `X`, which is pushed forward along
`t` by integration.  In a formula, `Z_X` is the linear map with
`⟪g, Z_X f⟫ = ∫ conj (g (t Φ)) * f (s Φ) ∂μ_X` for all square-integrable `f` and `g`.

Fields have symmetries, and a function of the fields takes the same value on two fields joined
by a symmetry.  So functions and measures live on the set of isomorphism classes of the fields;
a weight of a field, such as the inverse of the number of its symmetries, is part of the
measure.

Fields form a stack and are local: the symmetries are invertible, and the fields on a glued
bordism are the fibre product, of groupoids, of the fields on its two pieces.  The measures are
compatible with gluing when the linear maps which they define are a functor on the bordism category:
the map of a bordism depends only on its class, the maps compose at every gluing, and the map of a
cylinder is the identity.

## Main definitions

* `Unoriented.BordismB.FieldClass F A`: the isomorphism classes of the fields on `A`, and
  `Unoriented.BordismB.FieldClass.restrict F f`: their restriction along a map `f`.
* `Unoriented.BordismB.IsPushPullFamily F μ Z`: each linear map `Z X` is `t_* ∘ s^*`.
* `Unoriented.BordismB.IsPushPull F μ Z`: the fields are local stacks, the measures are compatible
  with gluing and the functor `Z` on the bordism category is their push-pull theory.
-/

universe v u

open CategoryTheory MeasureTheory Opposite

open scoped ComplexConjugate InnerProductSpace

noncomputable section

namespace Unoriented

namespace BordismB

variable {m : ℕ}

/-- The isomorphism classes of the fields of the system `F` on a closed manifold or a bordism
`A`: the set on which the functions of the fields and the measures on the fields live. -/
def FieldClass (F : (Restriction m)ᵒᵖ ⥤ Cat.{v, u}) (A : Restriction m) : Type u :=
  Quotient (isIsomorphicSetoid (F.obj (op A)))

/-- The restriction of isomorphism classes of fields along a map `f` from `A` to `B`: the class
of a field on `B` goes to the class of its restriction to `A`. -/
def FieldClass.restrict (F : (Restriction m)ᵒᵖ ⥤ Cat.{v, u}) {A B : Restriction m} (f : A ⟶ B) :
    FieldClass F B → FieldClass F A :=
  Quotient.map (restrictFields F f).obj fun _ _ ⟨e⟩ => ⟨(restrictFields F f).mapIso e⟩

/-- The linear maps `Z X`, one for every bordism `X` from `Y₀` to `Y₁`, are the push-pulls
`t_* ∘ s^*` along the correspondence of fields on `X`: for all square-integrable functions `f` of
the fields on `Y₀` and `g` of the fields on `Y₁`, the function `Φ ↦ conj (g (t Φ)) * f (s Φ)` of
the fields on `X` is integrable for `μ X`, and its integral is the inner product of `g` and
`Z X f`.

The identity is asked of functions and not of their classes in `L²`, so there are such linear
maps only if the integrals do not depend on the functions chosen in the two classes. -/
def IsPushPullFamily (F : (Restriction m)ᵒᵖ ⥤ Cat.{v, u})
    [∀ A : Restriction m, MeasurableSpace (FieldClass F A)]
    (μ : ∀ A : Restriction m, Measure (FieldClass F A))
    (Z : ∀ ⦃Y₀ Y₁ : ClosedManifold m⦄, BordismB Y₀ Y₁ →
      (Lp ℂ 2 (μ Y₀.toRestriction) →ₗ[ℂ] Lp ℂ 2 (μ Y₁.toRestriction))) : Prop :=
  ∀ ⦃Y₀ Y₁ : ClosedManifold m⦄ (X : BordismB Y₀ Y₁) (f : FieldClass F Y₀.toRestriction → ℂ)
    (g : FieldClass F Y₁.toRestriction → ℂ) (hf : MemLp f 2 (μ Y₀.toRestriction))
    (hg : MemLp g 2 (μ Y₁.toRestriction)),
    Integrable (fun Φ => conj (g (FieldClass.restrict F X.outEndHom Φ)) *
      f (FieldClass.restrict F X.inEndHom Φ)) (μ X.toRestriction) ∧
    ⟪hg.toLp g, Z X (hf.toLp f)⟫_ℂ =
      ∫ Φ, conj (g (FieldClass.restrict F X.outEndHom Φ)) *
        f (FieldClass.restrict F X.inEndHom Φ) ∂μ X.toRestriction

/-- **The push-pull quantum field theory of measures on fields.**  Let `F` give to every closed
manifold and every bordism the category of its fields and let `μ` give a measure on each.  The
state space of a closed manifold `Y` is the Hilbert space `L²(F_Y, μ_Y)`.  The linear maps `Z`, one
for every morphism of the bordism category, are the push-pull theory of `μ` when

* the fields are stacks: their symmetries are invertible, and the fields on every glued bordism are
  the fibre product of the fields on the two pieces;
* the linear map of the class of a bordism `X` is `t_* ∘ s^*`, with `t_*` integration against the
  measures;
* the state spaces and the maps `Z` are a quantum field theory, that is, a functor on the bordism
  category: the map of a cylinder is the identity, and the map of a gluing is the composite of the
  maps of the two pieces.

The last condition is the compatibility of the measures with gluing.  The source leaves its sense
open; here it is a condition on the measures, because they determine the maps.  Nothing is asked
about disjoint unions.  A stack of fields is a functor to groupoids on closed manifolds and bordisms
with descent at gluings.  The bordisms are smooth manifolds without a metric, and theories in which
a cylinder acts through its length are not covered.

See more: standard textbooks
Convention: functions and measures live on isomorphism classes of fields, which have descent at gluings only; how the measures are compatible with gluing, left open by the source, is that their maps are a functor on the bordism category; there is no metric, so a cylinder acts by the identity. -/
structure IsPushPull (F : (Restriction m)ᵒᵖ ⥤ Cat.{v, u})
    [∀ A : Restriction m, MeasurableSpace (FieldClass F A)]
    (μ : ∀ A : Restriction m, Measure (FieldClass F A))
    (Z : ∀ ⦃Y₀ Y₁ : ClosedManifold m⦄, (Y₀ ⟶ Y₁) →
      (Lp ℂ 2 (μ Y₀.toRestriction) →ₗ[ℂ] Lp ℂ 2 (μ Y₁.toRestriction))) : Prop where
  /-- The symmetries of the fields are invertible. -/
  isGroupoid : ∀ A : Restriction m, IsGroupoid (F.obj (op A))
  /-- The fields are local: those on a glued bordism are the fibre product of those on the
  pieces. -/
  isFibreProductOfFields : ∀ ⦃Y₀ Y₁ Y₂ : ClosedManifold m⦄ (X : BordismB Y₀ Y₁)
    (X' : BordismB Y₁ Y₂), IsFibreProductOfFields F X X'
  /-- The linear map of the class of a bordism is the push-pull `t_* ∘ s^*`. -/
  isPushPullFamily : IsPushPullFamily F μ fun _ _ X => Z (Hom.mk X)
  /-- The linear map of the cylinder is the identity. -/
  map_id : ∀ Y : ClosedManifold m, Z (𝟙 Y) = LinearMap.id
  /-- The linear map of a gluing is the composite of the linear maps of the pieces. -/
  map_comp : ∀ ⦃Y₀ Y₁ Y₂ : ClosedManifold m⦄ (f : Y₀ ⟶ Y₁) (g : Y₁ ⟶ Y₂),
    Z (f ≫ g) = Z g ∘ₗ Z f

end BordismB

end Unoriented
