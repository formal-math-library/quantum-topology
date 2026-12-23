import Canon.CategoryTheory.Monoidal.Basic
import Canon.CategoryTheory.Monoidal.Graphical.Signature
import Mathlib.CategoryTheory.MorphismProperty.Basic

namespace CategoryTheory

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe v₁ v₂ u₁ u₂

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]

/-- A *right trace* on a monoidal category: operations `Tr^X_R : (A ⊗ X ⟶ B ⊗ X) → (A ⟶ B)`
satisfying tightening (naturality in `A`, `B`), sliding (dinaturality in `X`), vanishing
(`Tr^I f = f`, `Tr^{X ⊗ Y} = Tr^X ∘ Tr^Y`) and strength (`Tr^X (g ⊗ f) = g ⊗ Tr^X f`). A (planar)
right traced category is a monoidal category with a right trace. The equations are in
Selinger's strict notation; the fields carry the unitors and associators of `C`.
Not claimed: there is no braiding and no yanking or superposing axiom, so this is not the traced
monoidal category of Joyal, Street and Verity; nor that a right trace on `C` exists or is unique.
See more: Selinger, A survey of graphical languages for monoidal categories, §5.1, Definition,
unnumbered (p. 33).
Catalogue: qt-def-traced-monoidal-category. -/
structure RightTrace where
  /-- The right trace `Tr^X_R`. -/
  trace (X : C) {A B : C} (f : A ⊗ X ⟶ B ⊗ X) : A ⟶ B
  /-- Tightening: `Tr^X((g ⊗ id) ∘ f ∘ (h ⊗ id)) = g ∘ Tr^X f ∘ h`. -/
  tightening (X : C) {A' A B B' : C} (h : A' ⟶ A) (f : A ⊗ X ⟶ B ⊗ X) (g : B ⟶ B') :
    trace X (h ▷ X ≫ f ≫ g ▷ X) = h ≫ trace X f ≫ g
  /-- Sliding: `Tr^Y(f ∘ (id ⊗ g)) = Tr^X((id ⊗ g) ∘ f)` for `f : A ⊗ X → B ⊗ Y`, `g : Y → X`. -/
  sliding {X Y A B : C} (f : A ⊗ X ⟶ B ⊗ Y) (g : Y ⟶ X) :
    trace Y (A ◁ g ≫ f) = trace X (f ≫ B ◁ g)
  /-- Vanishing at the unit: `Tr^I f = f`. -/
  vanishing_unit {A B : C} (f : A ⊗ 𝟙_ C ⟶ B ⊗ 𝟙_ C) :
    trace (𝟙_ C) f = (ρ_ A).inv ≫ f ≫ (ρ_ B).hom
  /-- Vanishing at a tensor product: `Tr^{X ⊗ Y} f = Tr^X (Tr^Y f)`. -/
  vanishing_tensor (X Y : C) {A B : C} (f : A ⊗ (X ⊗ Y) ⟶ B ⊗ (X ⊗ Y)) :
    trace (X ⊗ Y) f = trace X (trace Y ((α_ A X Y).hom ≫ f ≫ (α_ B X Y).inv))
  /-- Strength: `Tr^X (g ⊗ f) = g ⊗ Tr^X f`. -/
  strength (X : C) {A B A' B' : C} (g : A' ⟶ B') (f : A ⊗ X ⟶ B ⊗ X) :
    trace X ((α_ A' A X).hom ≫ (g ⊗ₘ f) ≫ (α_ B' B X).inv) = g ⊗ₘ trace X f

/-- A *left trace* on a monoidal category: operations `Tr^X_L : (X ⊗ A ⟶ X ⊗ B) → (A ⟶ B)`
satisfying the mirror images of the right-trace axioms (the loop closes on the left).
Selinger says only ⸢satisfying symmetric axioms⸣ and prints none; the reading taken is the
right-trace axioms with the tensor product reversed, so that `Tr^{X ⊗ Y}_L f = Tr^Y_L (Tr^X_L f)`.
Not claimed: any relation to a right trace on `C` (that is `PlanarTrace`); that a left trace on
`C` exists or is unique.
See more: Selinger, A survey of graphical languages for monoidal categories, p. 34, prose,
unnumbered definition (equation 5.2).
Catalogue: qt-def-left-trace-traced-monoidal-category. -/
structure LeftTrace where
  /-- The left trace `Tr^X_L`. -/
  trace (X : C) {A B : C} (f : X ⊗ A ⟶ X ⊗ B) : A ⟶ B
  /-- Tightening: `Tr^X((id ⊗ g) ∘ f ∘ (id ⊗ h)) = g ∘ Tr^X f ∘ h`. -/
  tightening (X : C) {A' A B B' : C} (h : A' ⟶ A) (f : X ⊗ A ⟶ X ⊗ B) (g : B ⟶ B') :
    trace X (X ◁ h ≫ f ≫ X ◁ g) = h ≫ trace X f ≫ g
  /-- Sliding: `Tr^Y(f ∘ (g ⊗ id)) = Tr^X((g ⊗ id) ∘ f)` for `f : X ⊗ A → Y ⊗ B`, `g : Y → X`. -/
  sliding {X Y A B : C} (f : X ⊗ A ⟶ Y ⊗ B) (g : Y ⟶ X) :
    trace Y (g ▷ A ≫ f) = trace X (f ≫ g ▷ B)
  /-- Vanishing at the unit: `Tr^I f = f`. -/
  vanishing_unit {A B : C} (f : 𝟙_ C ⊗ A ⟶ 𝟙_ C ⊗ B) :
    trace (𝟙_ C) f = (λ_ A).inv ≫ f ≫ (λ_ B).hom
  /-- Vanishing at a tensor product: `Tr^{X ⊗ Y} f = Tr^Y (Tr^X f)` (the outer wire `X` first). -/
  vanishing_tensor (X Y : C) {A B : C} (f : (X ⊗ Y) ⊗ A ⟶ (X ⊗ Y) ⊗ B) :
    trace (X ⊗ Y) f = trace Y (trace X ((α_ X Y A).inv ≫ f ≫ (α_ X Y B).hom))
  /-- Strength: `Tr^X (f ⊗ g) = Tr^X f ⊗ g`. -/
  strength (X : C) {A B A' B' : C} (f : X ⊗ A ⟶ X ⊗ B) (g : A' ⟶ B') :
    trace X ((α_ X A A').inv ≫ (f ⊗ₘ g) ≫ (α_ X B B').hom) = trace X f ⊗ₘ g

/-- A *planar traced category* structure: a right trace and a left trace satisfying interchange
`Tr^X_R (Tr^Y_L f) = Tr^Y_L (Tr^X_R f)` and left and right pivoting
`Tr^B_R (id_B ⊗ f) = Tr^A_L (f ⊗ id_A)` for `f : I → A ⊗ B`, resp. `f : A ⊗ B → I`.
Not claimed: that either trace determines the other; that a pivotal category is planar traced
(Remark 5.5); coherence (Conjecture 5.3).
See more: Selinger, A survey of graphical languages for monoidal categories, §5.2, Definition,
unnumbered (p. 34).
Catalogue: qt-def-planar-traced-category. -/
structure PlanarTrace where
  /-- The right trace. -/
  right : RightTrace C
  /-- The left trace. -/
  left : LeftTrace C
  /-- Interchange, for `f : Y ⊗ A ⊗ X → Y ⊗ B ⊗ X`. -/
  interchange {X Y A B : C} (f : Y ⊗ (A ⊗ X) ⟶ Y ⊗ (B ⊗ X)) :
    right.trace X (left.trace Y f) =
      left.trace Y (right.trace X ((α_ Y A X).hom ≫ f ≫ (α_ Y B X).inv))
  /-- Left pivoting, for `f : I → A ⊗ B`; both sides are morphisms `I → B ⊗ A`. -/
  left_pivoting {A B : C} (f : 𝟙_ C ⟶ A ⊗ B) :
    right.trace B ((λ_ B).hom ≫ (ρ_ B).inv ≫ B ◁ f ≫ (α_ B A B).inv) =
      left.trace A ((ρ_ A).hom ≫ (λ_ A).inv ≫ f ▷ A ≫ (α_ A B A).hom)
  /-- Right pivoting, for `f : A ⊗ B → I`; both sides are morphisms `B ⊗ A → I`. -/
  right_pivoting {A B : C} (f : A ⊗ B ⟶ 𝟙_ C) :
    right.trace B ((α_ B A B).hom ≫ B ◁ f ≫ (ρ_ B).hom ≫ (λ_ B).inv) =
      left.trace A ((α_ A B A).inv ≫ f ▷ A ≫ (λ_ A).hom ≫ (ρ_ A).inv)

/-- A *spacial traced category* structure: a planar traced structure on a spacial monoidal
category (axiom 3.2, scalars slide along wires) satisfying the spherical axiom (5.3)
`Tr^A_L f = Tr^A_R f` for every `f : A → A`.
Not claimed: the field `spacial` is a proof of the class `IsSpacial C` and is not an instance;
the structure does not extend `SphericalTrace` of `Traced.Braided`, whose field `spherical` it
repeats; the graphical language and its coherence (Conjecture 5.6) are not part of the
definition.
See more: Selinger, A survey of graphical languages for monoidal categories, §5.4, Definition,
unnumbered (p. 36).
Catalogue: qt-def-spacial-traced-category. -/
structure SpacialTrace extends PlanarTrace C where
  /-- The spacial axiom (3.2). -/
  spacial : IsSpacial C
  /-- The spherical axiom (5.3): left and right traces of an endomorphism agree. -/
  spherical {A : C} (f : A ⟶ A) :
    left.trace A ((ρ_ A).hom ≫ f ≫ (ρ_ A).inv) = right.trace A ((λ_ A).hom ≫ f ≫ (λ_ A).inv)

variable {C} {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- A (strong) monoidal functor `F` *preserves right traces*, from a right trace `T` on `C` to a
right trace `T'` on `D`, if `F (Tr^X_R f) = Tr^{F X}_R ((φ²)⁻¹ ∘ F f ∘ φ²)`, `φ²` the
tensorator `μ`, `(φ²)⁻¹ = δ`.
Not claimed: the predicate depends on the given `F.Monoidal` structure and on both traces; it
is not defined for lax or oplax monoidal functors and says nothing about left traces.
See more: Selinger, A survey of graphical languages for monoidal categories, p. 34, prose,
unnumbered definition.
Catalogue: qt-def-trace-preserving-functor. -/
def Functor.PreservesRightTrace (F : C ⥤ D) [F.Monoidal] (T : RightTrace C) (T' : RightTrace D) :
    Prop :=
  ∀ (X : C) {A B : C} (f : A ⊗ X ⟶ B ⊗ X),
    F.map (T.trace X f) = T'.trace (F.obj X) (μ F A X ≫ F.map f ≫ δ F B X)

/-- A (strong) monoidal functor `F` *preserves left traces*, from a left trace `T` on `C` to a
left trace `T'` on `D`, if `F (Tr^X_L f) = Tr^{F X}_L ((φ²)⁻¹ ∘ F f ∘ φ²)`, `φ²` the
tensorator `μ`, `(φ²)⁻¹ = δ`.
Not claimed: the predicate depends on the given `F.Monoidal` structure and on both traces; it
is not defined for lax or oplax monoidal functors and says nothing about right traces.
See more: Selinger, A survey of graphical languages for monoidal categories, p. 34, prose,
unnumbered definition.
Catalogue: qt-def-trace-preserving-functor. -/
def Functor.PreservesLeftTrace (F : C ⥤ D) [F.Monoidal] (T : LeftTrace C) (T' : LeftTrace D) :
    Prop :=
  ∀ (X : C) {A B : C} (f : X ⊗ A ⟶ X ⊗ B),
    F.map (T.trace X f) = T'.trace (F.obj X) (μ F X A ≫ F.map f ≫ δ F X B)

/-- A right trace is *uniform* for a class `S` of ⸢strict⸣ morphisms if for all
`f : A ⊗ X → B ⊗ X`, `g : A ⊗ Y → B ⊗ Y` and strict `h : X → Y`,
`(id_B ⊗ h) ∘ f = g ∘ (id_A ⊗ h)` implies `Tr^X f = Tr^Y g`. Selinger remarks that uniformity
is not an equational property.
Wider than the source: §6.5 is set among the symmetric traced categories of §6; here `T` is any
right trace on any monoidal category.
Not claimed: any closure property of `S` (the source asks none).
See more: Selinger, A survey of graphical languages for monoidal categories, §6.5, unnumbered
(p. 47).
Catalogue: qt-def-uniformity-principle-for-trace. -/
def RightTrace.IsUniform (T : RightTrace C) (S : MorphismProperty C) : Prop :=
  ∀ {A B X Y : C} (f : A ⊗ X ⟶ B ⊗ X) (g : A ⊗ Y ⟶ B ⊗ Y) (h : X ⟶ Y),
    S h → f ≫ B ◁ h = A ◁ h ≫ g → T.trace X f = T.trace Y g

end CategoryTheory
