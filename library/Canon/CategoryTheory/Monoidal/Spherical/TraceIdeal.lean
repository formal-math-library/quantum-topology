import Canon.CategoryTheory.Monoidal.Graphical.Pivotal
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.ObjectProperty.Retract

namespace CategoryTheory

open MonoidalCategory PivotalCategory

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace ObjectProperty

/-- A *left ideal* of a monoidal category: a class `I` of objects closed under retraction (a
retract `U` of `X ∈ I` is in `I`; Mathlib's `IsStableUnderRetracts`) and under left
multiplication: `Y ⊗ X ∈ I` for all `X ∈ I` and `Y ∈ C`.
See more: Geer, Patureau-Mirand, Virelizier, Traces on ideals in pivotal categories, §2.1,
pdf p. 6.
Catalogue: qt-def-ideal-of-a-monoidal-category. -/
class IsLeftIdeal (I : ObjectProperty C) : Prop extends I.IsStableUnderRetracts where
  /-- Closure under left multiplication: `Y ⊗ X ∈ I` for `X ∈ I`. -/
  tensor_left_mem {X : C} (Y : C) : I X → I (Y ⊗ X)

/-- A *right ideal* of a monoidal category: a class `I` of objects closed under retraction and
under right multiplication: `X ⊗ Y ∈ I` for all `X ∈ I` and `Y ∈ C`.
See more: Geer, Patureau-Mirand, Virelizier, Traces on ideals in pivotal categories, §2.1,
pdf p. 6.
Catalogue: qt-def-ideal-of-a-monoidal-category. -/
class IsRightIdeal (I : ObjectProperty C) : Prop extends I.IsStableUnderRetracts where
  /-- Closure under right multiplication: `X ⊗ Y ∈ I` for `X ∈ I`. -/
  tensor_right_mem {X : C} (Y : C) : I X → I (X ⊗ Y)

/-- An *ideal* (two-sided) of a monoidal category: a class of objects that is both a left and a
right ideal.
See more: Geer, Patureau-Mirand, Virelizier, Traces on ideals in pivotal categories, §2.1,
pdf p. 6.
Catalogue: qt-def-ideal-of-a-monoidal-category. -/
class IsIdeal (I : ObjectProperty C) : Prop extends I.IsLeftIdeal, I.IsRightIdeal

end ObjectProperty

open ObjectProperty

variable [LeftRigidCategory C] [PivotalCategory C]

namespace PivotalCategory

/-- The left partial trace with respect to `X` of a morphism `f : X ⊗ Y ⟶ X ⊗ Z`, the morphism
`tr_l^X(f) = (ev_X ⊗ id_Z)(id_{X*} ⊗ f)(coev~_X ⊗ id_Y) : Y ⟶ Z`, with `X* = ᘁX`,
`coev~_X = η_ (ᘁX) X` and `ev_X = ᘁX ◁ i_X ≫ ε_ (ᘁᘁX) (ᘁX)`.
See more: Geer, Patureau-Mirand, Virelizier, Traces on ideals in pivotal categories, §1.4,
pdf p. 5.
Catalogue: qt-def-left-and-right-partial-trace-in-a-pivotal-category. -/
def leftPartialTrace (X : C) {Y Z : C} (f : X ⊗ Y ⟶ X ⊗ Z) : Y ⟶ Z :=
  (λ_ Y).inv ≫ η_ (ᘁX) X ▷ Y ≫ (α_ (ᘁX) X Y).hom ≫ (ᘁX) ◁ f ≫ (α_ (ᘁX) X Z).inv ≫
    ((ᘁX) ◁ (pivot X).hom ≫ ε_ (ᘁ(ᘁX)) (ᘁX)) ▷ Z ≫ (λ_ Z).hom

/-- The right partial trace with respect to `X` of a morphism `g : Y ⊗ X ⟶ Z ⊗ X`, the morphism
`tr_r^X(g) = (id_Z ⊗ ev~_X)(g ⊗ id_{X*})(id_Y ⊗ coev_X) : Y ⟶ Z`, with `X* = ᘁX`,
`ev~_X = ε_ (ᘁX) X` and `coev_X = η_ (ᘁᘁX) (ᘁX) ≫ i_X⁻¹ ▷ ᘁX`.
See more: Geer, Patureau-Mirand, Virelizier, Traces on ideals in pivotal categories, §1.4,
pdf p. 5.
Catalogue: qt-def-left-and-right-partial-trace-in-a-pivotal-category. -/
def rightPartialTrace (X : C) {Y Z : C} (g : Y ⊗ X ⟶ Z ⊗ X) : Y ⟶ Z :=
  (ρ_ Y).inv ≫ Y ◁ (η_ (ᘁ(ᘁX)) (ᘁX) ≫ (pivot X).inv ▷ (ᘁX)) ≫ (α_ Y X (ᘁX)).inv ≫
    g ▷ (ᘁX) ≫ (α_ Z X (ᘁX)).hom ≫ Z ◁ ε_ (ᘁX) X ≫ (ρ_ Z).hom

section Linear

variable (k : Type w) [CommRing k] [Preadditive C] [Linear k C]

/-- A *left trace* on a left ideal `I` of a pivotal `k`-category: a family of `k`-linear forms
`t_X : End(X) → k`, `X ∈ I`, with `t_{Y ⊗ X}(f) = t_X(tr^Y_l(f))` for `f ∈ End(Y ⊗ X)`, `X ∈ I`,
`Y ∈ C`, and `t_V(gh) = t_U(hg)` (here `t_V(h ≫ g) = t_U(g ≫ h)`) for `g : U → V`, `h : V → U`,
`U, V ∈ I`.
See more: Geer, Patureau-Mirand, Virelizier, Traces on ideals in pivotal categories, §2.2,
conditions (2), pdf p. 7.
Catalogue: qt-def-left-trace-on-a-left-ideal-in-a-pivotal-category. -/
structure LeftTraceOnIdeal (I : ObjectProperty C) [I.IsLeftIdeal] where
  /-- The `k`-linear forms `t_X : End(X) → k`, `X ∈ I`. -/
  trace (X : C) : I X → (X ⟶ X) →ₗ[k] k
  /-- `t_{Y ⊗ X}(f) = t_X(tr^Y_l(f))`. -/
  trace_tensor_left {X : C} (hX : I X) (Y : C) (f : Y ⊗ X ⟶ Y ⊗ X) :
    trace (Y ⊗ X) (IsLeftIdeal.tensor_left_mem Y hX) f = trace X hX (leftPartialTrace Y f)
  /-- `t_V(gh) = t_U(hg)`. -/
  trace_comp_comm {U V : C} (hU : I U) (hV : I V) (g : U ⟶ V) (h : V ⟶ U) :
    trace V hV (h ≫ g) = trace U hU (g ≫ h)

/-- A *right trace* on a right ideal `I` of a pivotal `k`-category: a family of `k`-linear
forms `t_X : End(X) → k`, `X ∈ I`, with `t_{X ⊗ Z}(f) = t_X(tr^Z_r(f))` for
`f ∈ End(X ⊗ Z)`, `X ∈ I`, `Z ∈ C`, and `t_V(gh) = t_U(hg)` for `g : U → V`, `h : V → U`,
`U, V ∈ I`.
See more: Geer, Patureau-Mirand, Virelizier, Traces on ideals in pivotal categories, §2.2,
conditions (3), pdf p. 7.
Catalogue: qt-def-right-trace-on-a-right-ideal-in-a-pivotal-category. -/
structure RightTraceOnIdeal (I : ObjectProperty C) [I.IsRightIdeal] where
  /-- The `k`-linear forms `t_X : End(X) → k`, `X ∈ I`. -/
  trace (X : C) : I X → (X ⟶ X) →ₗ[k] k
  /-- `t_{X ⊗ Z}(f) = t_X(tr^Z_r(f))`. -/
  trace_tensor_right {X : C} (hX : I X) (Z : C) (f : X ⊗ Z ⟶ X ⊗ Z) :
    trace (X ⊗ Z) (IsRightIdeal.tensor_right_mem Z hX) f = trace X hX (rightPartialTrace Z f)
  /-- `t_V(gh) = t_U(hg)`. -/
  trace_comp_comm {U V : C} (hU : I U) (hV : I V) (g : U ⟶ V) (h : V ⟶ U) :
    trace V hV (h ≫ g) = trace U hU (g ≫ h)

/-- A *trace on an ideal* `I` of a pivotal `k`-category: a family of `k`-linear forms
`t_X : End(X) → k`, `X ∈ I`, which is both a left trace and a right trace on `I`.
See more: Geer, Patureau-Mirand, Virelizier, Traces on ideals in pivotal categories, §2.2,
pdf p. 7.
Catalogue: qt-def-trace-on-an-ideal-in-a-pivotal-category. -/
structure TraceOnIdeal (I : ObjectProperty C) [I.IsIdeal] extends
    LeftTraceOnIdeal k I, RightTraceOnIdeal k I

end Linear

end PivotalCategory

end CategoryTheory
