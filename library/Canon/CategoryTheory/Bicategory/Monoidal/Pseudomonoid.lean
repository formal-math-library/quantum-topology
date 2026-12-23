/-
Pseudomonoids and balanced pseudomonoids in a symmetric monoidal bicategory.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomomorphism

/-!
# Pseudomonoids in a monoidal bicategory

A pseudomonoid is a monoid up to coherent invertible 2-cells: an object `A` with a multiplication
`m : A ⊗ A → A` and a unit `u : I → A`, an associator and two unitors, subject to the pentagon
and the triangle equation.  A monoidal category is a pseudomonoid in the bicategory of
categories with the cartesian product.  In a symmetric monoidal bicategory a pseudomonoid can be
braided and carry a twist: the result is a balanced pseudomonoid, the structure that the
balanced presentation of Bartlett, Douglas, Schommer-Pries and Vicary presents.

## Main definitions

* `CategoryTheory.Bicategory.Pseudomonoid C`: a pseudomonoid in the monoidal bicategory `C`.
* `CategoryTheory.Bicategory.BalancedPseudomonoid M`: a pseudomonoid in the symmetric monoidal
  bicategory `M` with a braiding and a twist, subject to the two hexagon equations, the balance
  equation and the unit equation of the twist.

## Implementation notes

Composition is written in diagrammatic order.  The structural equivalences of the monoidal
bicategory are written where they are needed: the associator of a pseudomonoid runs from
`(m ⊗ 1) ≫ m` to `a ≫ (1 ⊗ m) ≫ m`, and the unitors run from `(u ⊗ 1) ≫ m` and `(1 ⊗ u) ≫ m`
to the unit constraints `l` and `r` of the object `A`.  Each equation is a separate
proposition on the cells, so that it can be stated for cells that are not yet bundled.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

namespace TensorAssociator

variable (S : TensorAssociator B)

/-- Tensoring with an identity 1-cell on the right respects composition: the invertible 2-cell
`(x ≫ y) ⊗ 1 ≅ (x ⊗ 1) ≫ (y ⊗ 1)`, made of `1 ≅ 1 ≫ 1` and the tensorator. -/
def tensorCompRight {X X' X'' : B} (x : X ⟶ X') (y : X' ⟶ X'') (Z : B) :
    S.tensorHom (x ≫ y) (𝟙 Z) ≅ S.tensorHom x (𝟙 Z) ≫ S.tensorHom y (𝟙 Z) :=
  S.tensorHomIso (Iso.refl (x ≫ y)) (λ_ (𝟙 Z)).symm ≪≫
    (tensorator S.tensor x y (𝟙 Z) (𝟙 Z)).symm

/-- Tensoring with an identity 1-cell on the left respects composition: the invertible 2-cell
`1 ⊗ (x ≫ y) ≅ (1 ⊗ x) ≫ (1 ⊗ y)`, made of `1 ≅ 1 ≫ 1` and the tensorator. -/
def tensorCompLeft (Z : B) {X X' X'' : B} (x : X ⟶ X') (y : X' ⟶ X'') :
    S.tensorHom (𝟙 Z) (x ≫ y) ≅ S.tensorHom (𝟙 Z) x ≫ S.tensorHom (𝟙 Z) y :=
  S.tensorHomIso (λ_ (𝟙 Z)).symm (Iso.refl (x ≫ y)) ≪≫
    (tensorator S.tensor (𝟙 Z) (𝟙 Z) x y).symm

/-- The 2-cell `e ⊗ 1` for an invertible 2-cell `e` from a composite of two 1-cells to a
composite of three, as a 2-cell between the composites of the factors tensored with `1`. -/
def tensorRightIso₂₃ {a b c b' c' : B} {x₁ : a ⟶ b} {x₂ : b ⟶ c} {y₁ : a ⟶ b'} {y₂ : b' ⟶ c'}
    {y₃ : c' ⟶ c} (e : x₁ ≫ x₂ ≅ y₁ ≫ y₂ ≫ y₃) (Z : B) :
    S.tensorHom x₁ (𝟙 Z) ≫ S.tensorHom x₂ (𝟙 Z) ≅
      S.tensorHom y₁ (𝟙 Z) ≫ S.tensorHom y₂ (𝟙 Z) ≫ S.tensorHom y₃ (𝟙 Z) :=
  (S.tensorCompRight x₁ x₂ Z).symm ≪≫ S.tensorHomIso e (Iso.refl (𝟙 Z)) ≪≫
    S.tensorCompRight y₁ (y₂ ≫ y₃) Z ≪≫ whiskerLeftIso _ (S.tensorCompRight y₂ y₃ Z)

/-- The 2-cell `1 ⊗ e` for an invertible 2-cell `e` from a composite of two 1-cells to a
composite of three, as a 2-cell between the composites of `1` tensored with the factors. -/
def tensorLeftIso₂₃ (Z : B) {a b c b' c' : B} {x₁ : a ⟶ b} {x₂ : b ⟶ c} {y₁ : a ⟶ b'}
    {y₂ : b' ⟶ c'} {y₃ : c' ⟶ c} (e : x₁ ≫ x₂ ≅ y₁ ≫ y₂ ≫ y₃) :
    S.tensorHom (𝟙 Z) x₁ ≫ S.tensorHom (𝟙 Z) x₂ ≅
      S.tensorHom (𝟙 Z) y₁ ≫ S.tensorHom (𝟙 Z) y₂ ≫ S.tensorHom (𝟙 Z) y₃ :=
  (S.tensorCompLeft Z x₁ x₂).symm ≪≫ S.tensorHomIso (Iso.refl (𝟙 Z)) e ≪≫
    S.tensorCompLeft Z y₁ (y₂ ≫ y₃) ≪≫ whiskerLeftIso _ (S.tensorCompLeft Z y₂ y₃)

/-- The interchanger of two 1-cells out of tensor products, the invertible 2-cell
`(f ⊗ (1 ⊗ 1)) ≫ (1 ⊗ g) ≅ ((1 ⊗ 1) ⊗ g) ≫ (f ⊗ 1)` which exchanges the order in which `f` and
`g` are applied; the identity of a tensor product is written as a tensor product of
identities. -/
def tensorInterchange₂ {X X' X'' Y Y' Y'' : B} (f : S.tensorObj X X' ⟶ X'')
    (g : S.tensorObj Y Y' ⟶ Y'') :
    S.tensorHom f (S.tensorHom (𝟙 Y) (𝟙 Y')) ≫ S.tensorHom (𝟙 X'') g ≅
      S.tensorHom (S.tensorHom (𝟙 X) (𝟙 X')) g ≫ S.tensorHom f (𝟙 Y'') :=
  whiskerRightIso (S.tensorHomIso (Iso.refl f) (S.tensorIdIso Y Y')) _ ≪≫
    S.tensorInterchange f g ≪≫
    whiskerRightIso (S.tensorHomIso (S.tensorIdIso X X').symm (Iso.refl g)) _

end TensorAssociator

section Laws

variable {S : TensorAssociator B} {A : B}

/-- The pentagon equation for a multiplication `m : A ⊗ A → A` with an associator
`α : (m ⊗ 1) ≫ m ≅ a ≫ (1 ⊗ m) ≫ m`: the two 2-cells from `((m ⊗ 1) ⊗ 1) ≫ (m ⊗ 1) ≫ m` to
`a ≫ a ≫ (1 ⊗ (1 ⊗ m)) ≫ (1 ⊗ m) ≫ m` agree.  The first applies `α ⊗ 1`, `α`, a naturality
square of the associativity equivalence `a`, `1 ⊗ α` and the pentagonator of the monoidal
bicategory; the second applies `α`, a naturality square of `a`, the interchanger of `m` with
`m`, `α` again and a naturality square of `a`. -/
def Pseudomonoid.PentagonLaw (π : Pentagonator S) (m : S.tensorObj A A ⟶ A)
    (α : S.tensorHom m (𝟙 A) ≫ m ≅ S.assocApp A A A ≫ S.tensorHom (𝟙 A) m ≫ m) : Prop :=
  𝟙 (S.tensorHom (S.tensorHom m (𝟙 A)) (𝟙 A) ≫ S.tensorHom m (𝟙 A) ≫ m) ⊗≫
      (S.tensorRightIso₂₃ α A).hom ▷ m ⊗≫
      (S.tensorHom (S.assocApp A A A) (𝟙 A) ≫ S.tensorHom (S.tensorHom (𝟙 A) m) (𝟙 A)) ◁ α.hom ⊗≫
      S.tensorHom (S.assocApp A A A) (𝟙 A) ◁ (S.assocNat (𝟙 A) m (𝟙 A)).hom ▷
        (S.tensorHom (𝟙 A) m ≫ m) ⊗≫
      (S.tensorHom (S.assocApp A A A) (𝟙 A) ≫ S.assocApp A (S.tensorObj A A) A) ◁
        (S.tensorLeftIso₂₃ A α).hom ▷ m ⊗≫
      (π.app A A A A).hom ▷ (S.tensorHom (𝟙 A) (S.tensorHom (𝟙 A) m) ≫ S.tensorHom (𝟙 A) m ≫ m) ⊗≫
      𝟙 (S.assocApp (S.tensorObj A A) A A ≫ S.assocApp A A (S.tensorObj A A) ≫
        S.tensorHom (𝟙 A) (S.tensorHom (𝟙 A) m) ≫ S.tensorHom (𝟙 A) m ≫ m) =
    S.tensorHom (S.tensorHom m (𝟙 A)) (𝟙 A) ◁ α.hom ⊗≫
      (S.assocNat m (𝟙 A) (𝟙 A)).hom ▷ (S.tensorHom (𝟙 A) m ≫ m) ⊗≫
      S.assocApp (S.tensorObj A A) A A ◁ (S.tensorInterchange₂ m m).hom ▷ m ⊗≫
      (S.assocApp (S.tensorObj A A) A A ≫ S.tensorHom (S.tensorHom (𝟙 A) (𝟙 A)) m) ◁ α.hom ⊗≫
      S.assocApp (S.tensorObj A A) A A ◁ (S.assocNat (𝟙 A) (𝟙 A) m).hom ▷
        (S.tensorHom (𝟙 A) m ≫ m) ⊗≫
      𝟙 (S.assocApp (S.tensorObj A A) A A ≫ S.assocApp A A (S.tensorObj A A) ≫
        S.tensorHom (𝟙 A) (S.tensorHom (𝟙 A) m) ≫ S.tensorHom (𝟙 A) m ≫ m)

/-- The triangle equation for a multiplication `m`, a unit `u`, an associator `α` and unitors
`l : (u ⊗ 1) ≫ m ≅ l_A`, `r : (1 ⊗ u) ≫ m ≅ r_A`: the two 2-cells from
`((1 ⊗ u) ⊗ 1) ≫ (m ⊗ 1) ≫ m` to `(r_A ⊗ 1) ≫ m` agree.  The first applies `α`, a naturality
square of the associativity equivalence, `1 ⊗ l` and the middle 2-unitor of the monoidal
bicategory; the second applies `r ⊗ 1`. -/
def Pseudomonoid.TriangleLaw {U : TensorUnit S} (ν : TwoUnitors U) (m : S.tensorObj A A ⟶ A)
    (u : U.unit ⟶ A)
    (α : S.tensorHom m (𝟙 A) ≫ m ≅ S.assocApp A A A ≫ S.tensorHom (𝟙 A) m ≫ m)
    (l : S.tensorHom u (𝟙 A) ≫ m ≅ U.lApp A) (r : S.tensorHom (𝟙 A) u ≫ m ≅ U.rApp A) : Prop :=
  S.tensorHom (S.tensorHom (𝟙 A) u) (𝟙 A) ◁ α.hom ⊗≫
      (S.assocNat (𝟙 A) u (𝟙 A)).hom ▷ (S.tensorHom (𝟙 A) m ≫ m) ⊗≫
      S.assocApp A U.unit A ◁
        ((S.tensorCompLeft A (S.tensorHom u (𝟙 A)) m).symm ≪≫
          S.tensorHomIso (Iso.refl (𝟙 A)) l).hom ▷ m ⊗≫
      (ν.middleApp A A).hom ▷ m =
    𝟙 (S.tensorHom (S.tensorHom (𝟙 A) u) (𝟙 A) ≫ S.tensorHom m (𝟙 A) ≫ m) ⊗≫
      ((S.tensorCompRight (S.tensorHom (𝟙 A) u) m A).symm ≪≫
        S.tensorHomIso r (Iso.refl (𝟙 A))).hom ▷ m

/-- The associator of a multiplication read through the inverse associativity equivalence
`a⁻¹`: the invertible 2-cell `(1 ⊗ m) ≫ m ≅ a⁻¹ ≫ (m ⊗ 1) ≫ m` made of the counit
`a⁻¹ ≫ a ≅ 1` and the inverse of `α`. -/
def Pseudomonoid.assocInv (m : S.tensorObj A A ⟶ A)
    (α : S.tensorHom m (𝟙 A) ≫ m ≅ S.assocApp A A A ≫ S.tensorHom (𝟙 A) m ≫ m) :
    S.tensorHom (𝟙 A) m ≫ m ≅ S.assocInvApp A A A ≫ S.tensorHom m (𝟙 A) ≫ m :=
  (λ_ _).symm ≪≫ whiskerRightIso (S.assocCounitIso A A A).symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ α.symm

variable {β : Braiding S}

/-- The hexagon equation for braiding one factor past the product of the other two, for a
multiplication `m` with associator `α` and a braiding `c : m ≅ b ≫ m`: the two 2-cells from
`(m ⊗ 1) ≫ m` to `a ≫ b ≫ a ≫ (1 ⊗ m) ≫ m`, where the middle `b` is the braiding of `A` with
`A ⊗ A`, agree.  The first applies `α`, then `c`, a naturality square of the braiding `b` of the
monoidal bicategory, and `α` again; the second applies `c ⊗ 1`, `α`, `1 ⊗ c` and the inverse of
the hexagonator `R`, which identifies `(b ⊗ 1) ≫ a ≫ (1 ⊗ b)` with `a ≫ b ≫ a`. -/
def BalancedPseudomonoid.HexagonLaw (H : Hexagonators β) (m : S.tensorObj A A ⟶ A)
    (α : S.tensorHom m (𝟙 A) ≫ m ≅ S.assocApp A A A ≫ S.tensorHom (𝟙 A) m ≫ m)
    (c : m ≅ β.bApp A A ≫ m) : Prop :=
  α.hom ⊗≫ (S.assocApp A A A ≫ S.tensorHom (𝟙 A) m) ◁ c.hom ⊗≫
      S.assocApp A A A ◁ (β.bNat (𝟙 A) m).hom ▷ m ⊗≫
      (S.assocApp A A A ≫ β.bApp A (S.tensorObj A A)) ◁ α.hom ⊗≫
      𝟙 (S.assocApp A A A ≫ β.bApp A (S.tensorObj A A) ≫ S.assocApp A A A ≫
        S.tensorHom (𝟙 A) m ≫ m) =
    (S.tensorHomIso c (Iso.refl (𝟙 A)) ≪≫ S.tensorCompRight (β.bApp A A) m A).hom ▷ m ⊗≫
      S.tensorHom (β.bApp A A) (𝟙 A) ◁ α.hom ⊗≫
      (S.tensorHom (β.bApp A A) (𝟙 A) ≫ S.assocApp A A A) ◁
        (S.tensorHomIso (Iso.refl (𝟙 A)) c ≪≫ S.tensorCompLeft A (β.bApp A A) m).hom ▷ m ⊗≫
      (H.hexR A A A).inv ▷ (S.tensorHom (𝟙 A) m ≫ m) ⊗≫
      𝟙 (S.assocApp A A A ≫ β.bApp A (S.tensorObj A A) ≫ S.assocApp A A A ≫
        S.tensorHom (𝟙 A) m ≫ m)

/-- The hexagon equation for braiding the product of two factors past the third, for a
multiplication `m` with associator `α` and a braiding `c : m ≅ b ≫ m`: the two 2-cells from
`(1 ⊗ m) ≫ m` to `a⁻¹ ≫ b ≫ a⁻¹ ≫ (m ⊗ 1) ≫ m`, where the middle `b` is the braiding of `A ⊗ A`
with `A`, agree.  The first applies the inverse associator, then `c`, a naturality square of the
braiding `b` of the monoidal bicategory, and the inverse associator again; the second applies
`1 ⊗ c`, the inverse associator, `c ⊗ 1` and the inverse of the hexagonator `S`, which
identifies `(1 ⊗ b) ≫ a⁻¹ ≫ (b ⊗ 1)` with `a⁻¹ ≫ b ≫ a⁻¹`. -/
def BalancedPseudomonoid.HexagonLaw' (H : Hexagonators β) (m : S.tensorObj A A ⟶ A)
    (α : S.tensorHom m (𝟙 A) ≫ m ≅ S.assocApp A A A ≫ S.tensorHom (𝟙 A) m ≫ m)
    (c : m ≅ β.bApp A A ≫ m) : Prop :=
  (Pseudomonoid.assocInv m α).hom ⊗≫
      (S.assocInvApp A A A ≫ S.tensorHom m (𝟙 A)) ◁ c.hom ⊗≫
      S.assocInvApp A A A ◁ (β.bNat m (𝟙 A)).hom ▷ m ⊗≫
      (S.assocInvApp A A A ≫ β.bApp (S.tensorObj A A) A) ◁ (Pseudomonoid.assocInv m α).hom ⊗≫
      𝟙 (S.assocInvApp A A A ≫ β.bApp (S.tensorObj A A) A ≫ S.assocInvApp A A A ≫
        S.tensorHom m (𝟙 A) ≫ m) =
    (S.tensorHomIso (Iso.refl (𝟙 A)) c ≪≫ S.tensorCompLeft A (β.bApp A A) m).hom ▷ m ⊗≫
      S.tensorHom (𝟙 A) (β.bApp A A) ◁ (Pseudomonoid.assocInv m α).hom ⊗≫
      (S.tensorHom (𝟙 A) (β.bApp A A) ≫ S.assocInvApp A A A) ◁
        (S.tensorHomIso c (Iso.refl (𝟙 A)) ≪≫ S.tensorCompRight (β.bApp A A) m A).hom ▷ m ⊗≫
      (H.hexS A A A).inv ▷ (S.tensorHom m (𝟙 A) ≫ m) ⊗≫
      𝟙 (S.assocInvApp A A A ≫ β.bApp (S.tensorObj A A) A ≫ S.assocInvApp A A A ≫
        S.tensorHom m (𝟙 A) ≫ m)

/-- The double braiding `c²` of a braiding `c : m ≅ b ≫ m` in a sylleptic monoidal bicategory:
the invertible 2-cell from `m` to `m` which applies `c`, then `c` again after the first `b`,
and cancels `b ≫ b` by the full twist of the syllepsis. -/
def BalancedPseudomonoid.doubleBraid (σ : Syllepsis β) (m : S.tensorObj A A ⟶ A)
    (c : m ≅ β.bApp A A ≫ m) : m ≅ m :=
  c ≪≫ whiskerLeftIso (β.bApp A A) c ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (σ.fullTwistIso A A) m ≪≫ λ_ m

/-- The balance equation for a braiding `c : m ≅ b ≫ m` and a twist `θ : 1_A ≅ 1_A`: the twist
whiskered by `m`, as a 2-cell from `m` to `m`, is `θ ⊗ θ` whiskered by `m` followed by the
double braiding. -/
def BalancedPseudomonoid.BalanceLaw (σ : Syllepsis β) (m : S.tensorObj A A ⟶ A)
    (c : m ≅ β.bApp A A ≫ m) (θ : 𝟙 A ≅ 𝟙 A) : Prop :=
  (ρ_ m).inv ≫ m ◁ θ.hom ≫ (ρ_ m).hom =
    ((λ_ m).symm ≪≫ whiskerRightIso (S.tensorIdIso A A).symm m).hom ≫
      (S.tensorHomIso θ θ).hom ▷ m ≫
      ((λ_ m).symm ≪≫ whiskerRightIso (S.tensorIdIso A A).symm m).inv ≫
      (BalancedPseudomonoid.doubleBraid σ m c).hom

/-- The unit equation for a twist `θ : 1_A ≅ 1_A` and a unit `u : I → A`: the twist whiskered by
the unit is the identity 2-cell of `u ≫ 1_A`. -/
def BalancedPseudomonoid.TwistUnitLaw {I : B} (u : I ⟶ A) (θ : 𝟙 A ≅ 𝟙 A) : Prop :=
  u ◁ θ.hom = 𝟙 (u ≫ 𝟙 A)

end Laws

/-- A *pseudomonoid* in the monoidal bicategory `C`: an object `A` with a multiplication
`m : A ⊗ A → A`, a unit `u : I → A` and invertible 2-cells, the associator
`α : (m ⊗ 1) ≫ m ≅ a ≫ (1 ⊗ m) ≫ m` and the unitors `(u ⊗ 1) ≫ m ≅ l` and `(1 ⊗ u) ≫ m ≅ r`,
where `a`, `l`, `r` are the associativity and unit equivalences of `C` at `A`; they satisfy the
pentagon equation and the triangle equation.

See more: standard textbooks
See more: bdsv-modular-categories-bordism p.15
Convention: composition in diagrammatic order; the unitors end at the unit constraints `l : I ⊗ A → A` and `r : A ⊗ I → A` of `C` rather than at the identity of `A`; the inverses are those of the isomorphisms. -/
structure Pseudomonoid (C : MonoidalBicategory B) where
  /-- The underlying object `A`. -/
  carrier : B
  /-- The multiplication `m : A ⊗ A → A`. -/
  mul : C.tensorObj carrier carrier ⟶ carrier
  /-- The unit `u : I → A`. -/
  one : C.tensorUnit.unit ⟶ carrier
  /-- The associator `α`, from `(m ⊗ 1) ≫ m` to `a ≫ (1 ⊗ m) ≫ m`. -/
  assoc : C.tensorHom mul (𝟙 carrier) ≫ mul ≅
    C.assocApp carrier carrier carrier ≫ C.tensorHom (𝟙 carrier) mul ≫ mul
  /-- The left unitor `λ`, from `(u ⊗ 1) ≫ m` to the left unit constraint of `A`. -/
  leftUnit : C.tensorHom one (𝟙 carrier) ≫ mul ≅ C.tensorUnit.lApp carrier
  /-- The right unitor `ρ`, from `(1 ⊗ u) ≫ m` to the right unit constraint of `A`. -/
  rightUnit : C.tensorHom (𝟙 carrier) one ≫ mul ≅ C.tensorUnit.rApp carrier
  /-- The pentagon equation. -/
  pentagon : Pseudomonoid.PentagonLaw C.pentagonator mul assoc
  /-- The triangle equation. -/
  triangle : Pseudomonoid.TriangleLaw C.twoUnitors mul one assoc leftUnit rightUnit

/-- A *balanced pseudomonoid* in the symmetric monoidal bicategory `M`, a braided monoidal
object with a compatible twist: a pseudomonoid `(A, m, u, α, λ, ρ)` with two more invertible
2-cells, the braiding `β : m ≅ b ≫ m`, where `b` is the symmetry of `M` on `A ⊗ A`, and the
twist `θ : 1_A ≅ 1_A`, which satisfy both hexagon equations, the balance equation (`θ`
whiskered by `m` is `θ ⊗ θ` whiskered by `m` followed by the double braiding) and the unit
equation (`θ` whiskered by `u` is the identity).  These are the generators and the relations of
the balanced presentation: a balanced pseudomonoid in `M` is a representation of that
presentation in `M`.

See more: standard textbooks
See more: bdsv-modular-categories-bordism p.16
Convention: both hexagon equations are imposed; the double braiding cancels `b ≫ b` by the syllepsis of `M`; the inverses are those of the isomorphisms. -/
structure BalancedPseudomonoid (M : SymMonBicat.{w, v, u}) extends Pseudomonoid M.monoidal where
  /-- The braiding `β`, from `m` to `b ≫ m`. -/
  braid : mul ≅ M.symmetric.braiding.bApp carrier carrier ≫ mul
  /-- The twist `θ`, an invertible 2-cell on the identity of `A`. -/
  twist : 𝟙 carrier ≅ 𝟙 carrier
  /-- The hexagon equation for one factor braided past the product of the other two. -/
  hexagon : BalancedPseudomonoid.HexagonLaw M.symmetric.hexagonators mul assoc braid
  /-- The hexagon equation for the product of two factors braided past the third. -/
  hexagon' : BalancedPseudomonoid.HexagonLaw' M.symmetric.hexagonators mul assoc braid
  /-- The balance equation. -/
  balance : BalancedPseudomonoid.BalanceLaw M.symmetric.syllepsis mul braid twist
  /-- The unit equation: the twist whiskered by the unit is the identity. -/
  twist_one : BalancedPseudomonoid.TwistUnitLaw one twist

end CategoryTheory.Bicategory
