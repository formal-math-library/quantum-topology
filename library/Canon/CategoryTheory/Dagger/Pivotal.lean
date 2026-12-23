import Canon.CategoryTheory.Dagger.Monoidal
import Canon.CategoryTheory.Monoidal.Graphical.Pivotal
import Canon.CategoryTheory.Monoidal.Traced.Basic

namespace CategoryTheory

open MonoidalCategory PivotalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The canonical morphism `i_A : A → A**` of a right autonomous dagger monoidal category (7.1):
`A ≅ I ⊗ A → A** ⊗ A* ⊗ A → A** ⊗ I ≅ A**`, built from the unit `η_{A*} : I → A** ⊗ A*` of `A*`
and the adjoint `η_A† : A* ⊗ A → I` of the unit of `A`.

See more: Selinger, A survey of graphical languages for monoidal categories, §7.3, equation (7.1)
(p. 51).
Catalogue: qt-con-canonical-isomorphism-ia-in-a-dagger-right-autonomous-catego. -/
def daggerPivot [DaggerCategory C] [LeftRigidCategory C] (A : C) : A ⟶ ᘁ(ᘁA) :=
  (λ_ A).inv ≫ η_ (ᘁ(ᘁA)) (ᘁA) ▷ A ≫ (α_ _ _ A).hom ≫ (ᘁ(ᘁA)) ◁ (η_ (ᘁA) A)† ≫ (ρ_ _).hom

/-- The *twist* `θ_A = b_A ∘ i_A : A → A** → A` of a braided pivotal category (4.8), with
`b_A = (ε_{A*} ⊗ id_A) ∘ (id_{A*} ⊗ c_{A,A**}) ∘ (η_A ⊗ id_{A**}) : A** → A` (§4.5).

See more: Selinger, A survey of graphical languages for monoidal categories, §7.4, unnumbered
definition (p. 54).
Catalogue: qt-def-dagger-tortile-category. -/
def PivotalCategory.braidedTwist [LeftRigidCategory C] [PivotalCategory C] [BraidedCategory C]
    (A : C) : A ⟶ A :=
  (pivot A).hom ≫ (λ_ _).inv ≫ η_ (ᘁA) A ▷ (ᘁ(ᘁA)) ≫ (α_ _ _ _).hom ≫
    (ᘁA) ◁ (β_ A (ᘁ(ᘁA))).hom ≫ (α_ _ _ _).inv ≫ ε_ (ᘁ(ᘁA)) (ᘁA) ▷ A ≫ (λ_ A).hom

variable (C) [DaggerCategory C]

/-- A *dagger pivotal category*: a pivotal, dagger monoidal category whose pivotal structure
`i_A : A → A**` satisfies `η_A† = ε_{A*} ∘ (id_{A*} ⊗ i_A)` (Lemma 7.6(c)). Equivalently, a right
autonomous dagger monoidal category whose duality isomorphisms `(A ⊗ B)* ≅ B* ⊗ A*` and `I* ≅ I`
are unitary and in which `f*† = f†*`.

See more: Selinger, A survey of graphical languages for monoidal categories, §7.3, unnumbered
definition (p. 53).
Catalogue: qt-def-dagger-pivotal-category. -/
class IsDaggerPivotal [LeftRigidCategory C] [PivotalCategory C] : Prop
    extends IsDaggerMonoidal C where
  /-- Lemma 7.6(c): `η_A† = ε_{A*} ∘ (id_{A*} ⊗ i_A)`. -/
  dagger_coevaluation : ∀ A : C, (η_ (ᘁA) A)† = (ᘁA) ◁ (pivot A).hom ≫ ε_ (ᘁ(ᘁA)) (ᘁA)

/-- A *dagger braided pivotal category*: a dagger pivotal category with a unitary braiding
`c_{A,B} : A ⊗ B → B ⊗ A`.

See more: Selinger, A survey of graphical languages for monoidal categories, §7.4, unnumbered
definition (p. 54).
Catalogue: qt-def-dagger-braided-pivotal-category. -/
class IsDaggerBraidedPivotal [LeftRigidCategory C] [PivotalCategory C] [BraidedCategory C] : Prop
    extends IsDaggerPivotal C, IsDaggerBraided C

/-- A *dagger spacial pivotal category*: a dagger pivotal category that is spacial as a pivotal
category, i.e. it satisfies the spacial condition for pivotal categories (cf. §3.2 and
equation (4.6) of the source).

See more: Selinger, A survey of graphical languages for monoidal categories, §7.4, unnumbered
definition (p. 54).
Catalogue: qt-def-dagger-spacial-pivotal-category. -/
class IsDaggerSpacialPivotal [LeftRigidCategory C] [PivotalCategory C] : Prop
    extends IsDaggerPivotal C, IsSpacialPivotal C

/-- A *dagger spherical category*: a dagger pivotal category that is spherical as a pivotal
category. For every `f : A → A` the loop closed on the left, `ε_{A*} ∘ (id ⊗ i_A f) ∘ η_A`, equals
the loop closed on the right, `ε_A ∘ (f i_A⁻¹ ⊗ id) ∘ η_{A*}` (4.6).

See more: Selinger, A survey of graphical languages for monoidal categories, §7.4, unnumbered
definition (p. 54).
Catalogue: qt-def-dagger-spherical-category. -/
class IsDaggerSpherical [LeftRigidCategory C] [PivotalCategory C] : Prop
    extends IsDaggerPivotal C where
  /-- The spherical axiom (4.6). -/
  spherical {A : C} (f : A ⟶ A) :
    η_ (ᘁA) A ≫ (ᘁA) ◁ (f ≫ (pivot A).hom) ≫ ε_ (ᘁ(ᘁA)) (ᘁA) =
      η_ (ᘁ(ᘁA)) (ᘁA) ≫ ((pivot A).inv ≫ f) ▷ (ᘁA) ≫ ε_ (ᘁA) A

/-- A *dagger tortile category*: a dagger braided pivotal category whose canonical twist
`θ_A = b_A ∘ i_A` (Lemma 4.20) is unitary.

See more: Selinger, A survey of graphical languages for monoidal categories, §7.4, unnumbered
definition (p. 54).
Catalogue: qt-def-dagger-tortile-category. -/
class IsDaggerTortile [LeftRigidCategory C] [PivotalCategory C] [BraidedCategory C] : Prop
    extends IsDaggerBraidedPivotal C where
  /-- The twist `θ_A` is unitary. -/
  isUnitary_braidedTwist : ∀ A : C, IsUnitary (braidedTwist A)

/-- A *dagger compact closed category*: a dagger tortile category whose twist is trivial,
`θ_A = id_A` for every object `A`.

See more: Selinger, A survey of graphical languages for monoidal categories, §7.4, unnumbered
definition (p. 55).
Catalogue: qt-def-dagger-compact-closed-category. -/
class IsDaggerCompactClosed [LeftRigidCategory C] [PivotalCategory C] [BraidedCategory C] : Prop
    extends IsDaggerTortile C where
  /-- The twist is trivial. -/
  braidedTwist_eq_id : ∀ A : C, braidedTwist A = 𝟙 A

variable {C}

/-- A right trace on a dagger monoidal category is a *dagger trace* if `(Tr^X f)† = Tr^X (f†)` for
every `f : A ⊗ X → B ⊗ X` (7.4).

See more: Selinger, A survey of graphical languages for monoidal categories, §7.5, equation (7.4),
unnumbered (p. 55).
Catalogue: qt-def-dagger-trace. -/
def RightTrace.IsDagger (T : RightTrace C) : Prop :=
  ∀ (X : C) {A B : C} (f : A ⊗ X ⟶ B ⊗ X), (T.trace X f)† = T.trace X f†

/-- A left trace on a dagger monoidal category is a *dagger trace* if `(Tr^X f)† = Tr^X (f†)` for
every `f : X ⊗ A → X ⊗ B` (7.4).

See more: Selinger, A survey of graphical languages for monoidal categories, §7.5, equation (7.4),
unnumbered (p. 55).
Catalogue: qt-def-dagger-trace. -/
def LeftTrace.IsDagger (T : LeftTrace C) : Prop :=
  ∀ (X : C) {A B : C} (f : X ⊗ A ⟶ X ⊗ B), (T.trace X f)† = T.trace X f†

end CategoryTheory
