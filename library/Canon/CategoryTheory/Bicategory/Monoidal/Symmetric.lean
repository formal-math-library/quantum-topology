import Mathlib.Data.Fintype.Powerset
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric.UnitLaws

/-!
# Braided, sylleptic and symmetric monoidal bicategories

The structures in this file live on a monoidal bicategory with tensor product and associator `S`,
pentagonator `π`, unit `U` and 2-unitors `ν`.

* `BraidedMonoidalBicategory`: a braiding `b` with hexagonators `R`, `S`, subject to the laws (SM3),
  (SM4) of the shuffle polytopes and the law (SM5) of the Breen polytope.
* `SyllepticMonoidalBicategory`: in addition a syllepsis, an isomorphism from `b` to the inverse
  braiding `b•`, subject to (SM6).
* `SymmetricMonoidalBicategory`: a sylleptic one in which both isomorphisms from `b` to `b•` that
  the syllepsis gives are equal, which is (SM7).

The laws have the names and the pasting diagrams of Appendix C of Schommer-Pries' thesis. The
inverse of an adjoint equivalence `x` is written `x•`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

/-- The vertices of the `(n, k)`-shuffle polytope. A shuffle of a list of `n` objects into a list of
`k` objects is given by the set of the `k` positions that the second list takes. -/
def ShufflePolytope (n k : ℕ) : Type := {s : Finset (Fin (n + k)) // s.card = k}

namespace ShufflePolytope

variable {n k : ℕ}

instance : Fintype (ShufflePolytope n k) :=
  inferInstanceAs (Fintype {s : Finset (Fin (n + k)) // s.card = k})

instance : DecidableEq (ShufflePolytope n k) :=
  inferInstanceAs (DecidableEq {s : Finset (Fin (n + k)) // s.card = k})

/-- There is an edge from `s` to `t` if `t` arises from `s` by one braiding: a block of objects of
the first list moves past the block of objects of the second list that stands right behind it. -/
def Edge (s t : ShufflePolytope n k) : Prop :=
  ∃ i j l : Fin (n + k + 1), i < j ∧ j < l ∧
    (∀ p : Fin (n + k), (i.val ≤ p.val ∧ p.val < j.val → p ∉ s.1) ∧
      (j.val ≤ p.val ∧ p.val < l.val → p ∈ s.1)) ∧
    ∀ p : Fin (n + k), p ∈ t.1 ↔ (i.val ≤ p.val ∧ p.val < i.val + (l.val - j.val)) ∨
      (¬(i.val ≤ p.val ∧ p.val < l.val) ∧ p ∈ s.1)

instance : DecidableRel (Edge (n := n) (k := k)) := fun s t => by unfold Edge; infer_instance

instance : Quiver (ShufflePolytope n k) := ⟨fun s t => PLift (Edge s t)⟩

end ShufflePolytope

namespace CategoryTheory.Bicategory

variable {M : Type u} [Bicategory.{w, v} M]

/-- The product of two adjunctions, in the product of their bicategories. -/
def Adjunction.prod {N : Type*} [Bicategory N] {a b : M} {a' b' : N} {f : a ⟶ b} {g : b ⟶ a}
    {f' : a' ⟶ b'} {g' : b' ⟶ a'} (adj : f ⊣ g) (adj' : f' ⊣ g') :
    (show (a, a') ⟶ (b, b') from f ×ₘ f') ⊣ (show (b, b') ⟶ (a, a') from g ×ₘ g') where
  unit := adj.unit ×ₘ adj'.unit
  counit := adj.counit ×ₘ adj'.counit
  left_triangle := Prod.ext adj.left_triangle adj'.left_triangle
  right_triangle := Prod.ext adj.right_triangle adj'.right_triangle

/-- The adjunction between the components at `x` of an adjoint equivalence of pseudofunctors. -/
def Equivalence.appAdjunction {B : Type*} [Bicategory B] {F G : B ⥤ᵖ M} (e : F ≌ G) (x : B) :
    e.hom.app x ⊣ e.inv.app x where
  unit := e.unit.hom.as.app x
  counit := e.counit.hom.as.app x
  left_triangle := congrArg (fun m => m.as.app x) e.left_triangle_hom
  right_triangle := congrArg (fun m => m.as.app x) e.right_triangle_hom

namespace TensorAssociator

variable (S : TensorAssociator M)

/-- The chosen inverse `a•` of the associator, at the objects `X`, `Y`, `Z`. -/
def assocInvApp (X Y Z : M) :
    S.tensorObj X (S.tensorObj Y Z) ⟶ S.tensorObj (S.tensorObj X Y) Z :=
  S.associator.inv.app ((X, Y), Z)

/-- The naturality square of `a•` at the 1-cells `f`, `g`, `h`. -/
def assocInvNat {X Y Z X' Y' Z' : M} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    S.tensorHom f (S.tensorHom g h) ≫ S.assocInvApp X' Y' Z' ≅
      S.assocInvApp X Y Z ≫ S.tensorHom (S.tensorHom f g) h :=
  S.associator.inv.naturality ((f ×ₘ g) ×ₘ h)

/-- The unit `1 ≅ a ≫ a•` of the adjoint equivalence `a ⊣ a•`, at the objects `X`, `Y`, `Z`. -/
def assocUnitIso (X Y Z : M) :
    𝟙 (S.tensorObj (S.tensorObj X Y) Z) ≅ S.assocApp X Y Z ≫ S.assocInvApp X Y Z where
  hom := S.associator.unit.hom.as.app ((X, Y), Z)
  inv := S.associator.unit.inv.as.app ((X, Y), Z)
  hom_inv_id := congrArg (fun m => m.as.app ((X, Y), Z)) S.associator.unit.hom_inv_id
  inv_hom_id := congrArg (fun m => m.as.app ((X, Y), Z)) S.associator.unit.inv_hom_id

/-- The counit `a• ≫ a ≅ 1` of the adjoint equivalence `a ⊣ a•`, at the objects `X`, `Y`, `Z`. -/
def assocCounitIso (X Y Z : M) :
    S.assocInvApp X Y Z ≫ S.assocApp X Y Z ≅ 𝟙 (S.tensorObj X (S.tensorObj Y Z)) where
  hom := S.associator.counit.hom.as.app ((X, Y), Z)
  inv := S.associator.counit.inv.as.app ((X, Y), Z)
  hom_inv_id := congrArg (fun m => m.as.app ((X, Y), Z)) S.associator.counit.hom_inv_id
  inv_hom_id := congrArg (fun m => m.as.app ((X, Y), Z)) S.associator.counit.inv_hom_id

/-- The adjunction `a ⊣ a•` between the associator and its chosen inverse. -/
def assocAdjunction (X Y Z : M) : S.assocApp X Y Z ⊣ S.assocInvApp X Y Z :=
  S.associator.appAdjunction ((X, Y), Z)

/-- The reversed adjunction `a• ⊣ a`: its unit is the inverse of the counit of `a ⊣ a•`, and its
counit is the inverse of the unit. -/
def assocInvAdjunction (X Y Z : M) : S.assocInvApp X Y Z ⊣ S.assocApp X Y Z where
  unit := (S.assocCounitIso X Y Z).inv
  counit := (S.assocUnitIso X Y Z).inv
  left_triangle := by
    rw [← rightZigzagIso_inv]
    exact Iso.inv_ext (by
      rw [rightZigzagIso_hom,
        show rightZigzag (S.assocUnitIso X Y Z).hom (S.assocCounitIso X Y Z).hom = _ from
          (S.assocAdjunction X Y Z).right_triangle]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id])
  right_triangle := by
    rw [← leftZigzagIso_inv]
    exact Iso.inv_ext (by
      rw [leftZigzagIso_hom,
        show leftZigzag (S.assocUnitIso X Y Z).hom (S.assocCounitIso X Y Z).hom = _ from
          (S.assocAdjunction X Y Z).left_triangle]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id])

/-- The tensor product of two adjunctions. -/
def tensorAdjunction {X X' Y Y' : M} {f : X ⟶ X'} {g : X' ⟶ X} {f' : Y ⟶ Y'} {g' : Y' ⟶ Y}
    (adj : f ⊣ g) (adj' : f' ⊣ g') : S.tensorHom f f' ⊣ S.tensorHom g g' :=
  S.tensor.mapAdjunction (adj.prod adj')

/-- The isomorphism `1 ≅ (X ⊗ f) ≫ (X ⊗ g)` that `e : 1 ≅ f ≫ g` induces. -/
def whiskerTensorLeft (X : M) {Y Y' : M} {f : Y ⟶ Y'} {g : Y' ⟶ Y} (e : 𝟙 Y ≅ f ≫ g) :
    𝟙 (S.tensorObj X Y) ≅ S.tensorHom (𝟙 X) f ≫ S.tensorHom (𝟙 X) g :=
  (S.tensorIdIso X Y).symm ≪≫ S.tensorHomIso (λ_ (𝟙 X)).symm e ≪≫
    (tensorator S.tensor (𝟙 X) (𝟙 X) f g).symm

/-- The isomorphism `1 ≅ (f ⊗ Z) ≫ (g ⊗ Z)` that `e : 1 ≅ f ≫ g` induces. -/
def whiskerTensorRight {Y Y' : M} {f : Y ⟶ Y'} {g : Y' ⟶ Y} (e : 𝟙 Y ≅ f ≫ g) (Z : M) :
    𝟙 (S.tensorObj Y Z) ≅ S.tensorHom f (𝟙 Z) ≫ S.tensorHom g (𝟙 Z) :=
  (S.tensorIdIso Y Z).symm ≪≫ S.tensorHomIso e (λ_ (𝟙 Z)).symm ≪≫
    (tensorator S.tensor f g (𝟙 Z) (𝟙 Z)).symm

/-- The face `e ⊗ Z`, for an isomorphism `e` between two composites of three 1-cells. -/
def tensorRightIso3 {a b c d b' c' : M} {x₁ : a ⟶ b} {x₂ : b ⟶ c} {x₃ : c ⟶ d}
    {y₁ : a ⟶ b'} {y₂ : b' ⟶ c'} {y₃ : c' ⟶ d} (e : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂ ≫ y₃) (Z : M) :
    S.tensorHom x₁ (𝟙 Z) ≫ S.tensorHom x₂ (𝟙 Z) ≫ S.tensorHom x₃ (𝟙 Z) ≅
      S.tensorHom y₁ (𝟙 Z) ≫ S.tensorHom y₂ (𝟙 Z) ≫ S.tensorHom y₃ (𝟙 Z) :=
  whiskerLeftIso _ (tensorator S.tensor x₂ x₃ (𝟙 Z) (𝟙 Z)) ≪≫ tensorator S.tensor x₁ _ (𝟙 Z) _ ≪≫
    S.tensorHomIso e (Iso.refl _) ≪≫ (tensorator S.tensor y₁ _ (𝟙 Z) _).symm ≪≫
    whiskerLeftIso _ (tensorator S.tensor y₂ y₃ (𝟙 Z) (𝟙 Z)).symm

/-- The face `X ⊗ e`, for an isomorphism `e` between two composites of three 1-cells. -/
def tensorLeftIso3 (X : M) {a b c d b' c' : M} {x₁ : a ⟶ b} {x₂ : b ⟶ c} {x₃ : c ⟶ d}
    {y₁ : a ⟶ b'} {y₂ : b' ⟶ c'} {y₃ : c' ⟶ d} (e : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂ ≫ y₃) :
    S.tensorHom (𝟙 X) x₁ ≫ S.tensorHom (𝟙 X) x₂ ≫ S.tensorHom (𝟙 X) x₃ ≅
      S.tensorHom (𝟙 X) y₁ ≫ S.tensorHom (𝟙 X) y₂ ≫ S.tensorHom (𝟙 X) y₃ :=
  whiskerLeftIso _ (tensorator S.tensor (𝟙 X) (𝟙 X) x₂ x₃) ≪≫ tensorator S.tensor (𝟙 X) _ x₁ _ ≪≫
    S.tensorHomIso (Iso.refl _) e ≪≫ (tensorator S.tensor (𝟙 X) _ y₁ _).symm ≪≫
    whiskerLeftIso _ (tensorator S.tensor (𝟙 X) (𝟙 X) y₂ y₃).symm

/-- Two 1-cells in different factors commute: `f` before `g` is isomorphic to `g` before `f`. -/
def tensorInterchange {X X' Y Y' : M} (f : X ⟶ X') (g : Y ⟶ Y') :
    S.tensorHom f (𝟙 Y) ≫ S.tensorHom (𝟙 X') g ≅ S.tensorHom (𝟙 X) g ≫ S.tensorHom f (𝟙 Y') :=
  tensorator S.tensor f (𝟙 X') (𝟙 Y) g ≪≫
    S.tensorHomIso (ρ_ f ≪≫ (λ_ f).symm) (λ_ g ≪≫ (ρ_ g).symm) ≪≫
    (tensorator S.tensor (𝟙 X) f g (𝟙 Y')).symm

end TensorAssociator

namespace Pentagonator

variable {S : TensorAssociator M} (π : Pentagonator S)

open TensorAssociator in
/-- The pentagonator `π•` of the inverse associators: the conjugate of `π` under the adjunctions
`a ⊣ a•`. -/
def conjApp (A B C D : M) :
    (S.tensorHom (𝟙 A) (S.assocInvApp B C D) ≫ S.assocInvApp A (S.tensorObj B C) D) ≫
        S.tensorHom (S.assocInvApp A B C) (𝟙 D) ≅
      S.assocInvApp A B (S.tensorObj C D) ≫ S.assocInvApp (S.tensorObj A B) C D :=
  (conjugateIsoEquiv
    ((S.assocAdjunction (S.tensorObj A B) C D).comp (S.assocAdjunction A B (S.tensorObj C D)))
    ((S.tensorAdjunction (S.assocAdjunction A B C) (Adjunction.id D)).comp
      ((S.assocAdjunction A (S.tensorObj B C) D).comp
        (S.tensorAdjunction (Adjunction.id A) (S.assocAdjunction B C D))))
    (π.app A B C D)).symm

open TensorAssociator in
/-- The mate `π₁` of `π⁻¹`, in which `a_{A,B,C} ⊗ D` and `a_{A,B,C⊗D}` have changed sides. -/
def leftMate (A B C D : M) :
    S.tensorHom (S.assocInvApp A B C) (𝟙 D) ≫ S.assocApp (S.tensorObj A B) C D ⟶ S.assocApp A
      (S.tensorObj B C) D ≫ S.tensorHom (𝟙 A) (S.assocApp B C D) ≫ S.assocInvApp A B (S.tensorObj C
      D) :=
  𝟙 _ ⊗≫ (S.tensorHom (S.assocInvApp A B C) (𝟙 D) ≫ S.assocApp (S.tensorObj A B) C D) ◁
    (S.assocUnitIso A B (S.tensorObj C D)).hom ⊗≫ (S.tensorHom (S.assocInvApp A B C) (𝟙 D) ◁ (π.app
    A B C D).inv) ▷ S.assocInvApp A B (S.tensorObj C D) ⊗≫ (S.whiskerTensorRight (S.assocCounitIso A
    B C).symm D).inv ▷ (S.assocApp A (S.tensorObj B C) D ≫ S.tensorHom (𝟙 A) (S.assocApp B C D) ≫
    S.assocInvApp A B (S.tensorObj C D)) ⊗≫ 𝟙 _

open TensorAssociator in
/-- The mate `π₂` of `π⁻¹`, in which `a_{C⊗D,A,B}` and `C ⊗ a_{D,A,B}` have changed sides. -/
def rightMate (C D A B : M) :
    S.assocApp C D (S.tensorObj A B) ≫ S.tensorHom (𝟙 C) (S.assocInvApp D A B) ⟶ S.assocInvApp
      (S.tensorObj C D) A B ≫ S.tensorHom (S.assocApp C D A) (𝟙 B) ≫ S.assocApp C (S.tensorObj D A)
      B :=
  𝟙 _ ⊗≫ (S.assocCounitIso (S.tensorObj C D) A B).inv ▷ (S.assocApp C D (S.tensorObj A B) ≫
    S.tensorHom (𝟙 C) (S.assocInvApp D A B)) ⊗≫ (S.assocInvApp (S.tensorObj C D) A B ◁ (π.app C D A
    B).inv) ▷ S.tensorHom (𝟙 C) (S.assocInvApp D A B) ⊗≫ (S.assocInvApp (S.tensorObj C D) A B ≫
    S.tensorHom (S.assocApp C D A) (𝟙 B) ≫ S.assocApp C (S.tensorObj D A) B) ◁ (S.whiskerTensorLeft
    C (S.assocUnitIso D A B)).inv ⊗≫ 𝟙 _

end Pentagonator

variable (S : TensorAssociator M) in
/-- A *braiding*: an adjoint equivalence `b` between the tensor product and the tensor product of
the exchanged factors, as pseudofunctors on `M × M`. At the objects `A`, `B` it is an adjoint
equivalence `b : A ⊗ B ⟶ B ⊗ A`, natural in both jointly. -/
abbrev Braiding :=
  Bicategory.Equivalence S.tensor ((Prod.swap M M).toPseudofunctor.comp S.tensor)

namespace Braiding

variable {S : TensorAssociator M} (β : Braiding S)

/-- The braiding `b : A ⊗ B ⟶ B ⊗ A`. -/
def bApp (A B : M) : S.tensorObj A B ⟶ S.tensorObj B A := β.hom.app (A, B)

/-- The naturality square of the braiding at the 1-cells `f` and `g`. -/
def bNat {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B') :
    S.tensorHom f g ≫ β.bApp A' B' ≅ β.bApp A B ≫ S.tensorHom g f := β.hom.naturality (f ×ₘ g)

/-- The chosen inverse `b• : B ⊗ A ⟶ A ⊗ B` of the braiding of `A` and `B`. -/
def bInvApp (A B : M) : S.tensorObj B A ⟶ S.tensorObj A B := β.inv.app (A, B)

/-- The naturality square of `b•` at the 1-cells `f` and `g`. -/
def bInvNat {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B') :
    S.tensorHom g f ≫ β.bInvApp A' B' ≅ β.bInvApp A B ≫ S.tensorHom f g :=
  β.inv.naturality (f ×ₘ g)

/-- The counit `b• ≫ b ≅ 1` of the adjoint equivalence `b ⊣ b•`. -/
def bCounitIso (A B : M) : β.bInvApp A B ≫ β.bApp A B ≅ 𝟙 (S.tensorObj B A) where
  hom := β.counit.hom.as.app (A, B)
  inv := β.counit.inv.as.app (A, B)
  hom_inv_id := congrArg (fun m => m.as.app (A, B)) β.counit.hom_inv_id
  inv_hom_id := congrArg (fun m => m.as.app (A, B)) β.counit.inv_hom_id

/-- The adjunction `b ⊣ b•` between the braiding of `A` and `B` and its chosen inverse. -/
def bAdjunction (A B : M) : β.bApp A B ⊣ β.bInvApp A B := Equivalence.appAdjunction β (A, B)

end Braiding

open TensorAssociator in
/-- The *hexagonators* of a braiding: the invertible modifications `R`, for one object that moves
past two, and `S`, for two objects that move past one. -/
structure Hexagonators {S : TensorAssociator M} (β : Braiding S) where
  /-- The hexagonator `R`, from `a ≫ b_{A,B⊗C} ≫ a` to `(b_{A,B} ⊗ C) ≫ a ≫ (B ⊗ b_{A,C})`. -/
  hexR (A B C : M) : S.assocApp A B C ≫ β.bApp A (S.tensorObj B C) ≫ S.assocApp B C A ≅
    S.tensorHom (β.bApp A B) (𝟙 C) ≫ S.assocApp B A C ≫ S.tensorHom (𝟙 B) (β.bApp A C)
  hexR_naturality {A B C A' B' C' : M} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') :
    S.tensorHom (S.tensorHom f g) h ◁ (hexR A' B' C').hom ≫
        (pasteNat (S.tensorNat (β.bNat f g) (idNat h))
          (pasteNat (S.assocNat g f h) (S.tensorNat (idNat g) (β.bNat f h)))).hom =
      (pasteNat (S.assocNat f g h)
          (pasteNat (β.bNat f (S.tensorHom g h)) (S.assocNat g h f))).hom ≫
        (hexR A B C).hom ▷ S.tensorHom g (S.tensorHom h f)
  /-- The hexagonator `S`, from `a• ≫ b_{A⊗B,C} ≫ a•` to `(A ⊗ b_{B,C}) ≫ a• ≫ (b_{A,C} ⊗ B)`. -/
  hexS (A B C : M) :
    S.assocInvApp A B C ≫ β.bApp (S.tensorObj A B) C ≫ S.assocInvApp C A B ≅
      S.tensorHom (𝟙 A) (β.bApp B C) ≫ S.assocInvApp A C B ≫ S.tensorHom (β.bApp A C) (𝟙 B)
  hexS_naturality {A B C A' B' C' : M} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') :
    S.tensorHom f (S.tensorHom g h) ◁ (hexS A' B' C').hom ≫
        (pasteNat (S.tensorNat (idNat f) (β.bNat g h))
          (pasteNat (S.assocInvNat f h g) (S.tensorNat (β.bNat f h) (idNat g)))).hom =
      (pasteNat (S.assocInvNat f g h)
          (pasteNat (β.bNat (S.tensorHom f g) h) (S.assocInvNat h f g))).hom ≫
        (hexS A B C).hom ▷ S.tensorHom (S.tensorHom h f) g

namespace Hexagonators

variable {S : TensorAssociator M} {β : Braiding S} (H : Hexagonators β) (π : Pentagonator S)

open TensorAssociator

/-- The conjugate `R•` of the hexagonator `R`, between composites of the inverse braidings. -/
def hexRConj (A B C : M) :
    (S.tensorHom (𝟙 B) (β.bInvApp A C) ≫ S.assocInvApp B A C) ≫
        S.tensorHom (β.bInvApp A B) (𝟙 C) ≅
      (S.assocInvApp B C A ≫ β.bInvApp A (S.tensorObj B C)) ≫ S.assocInvApp A B C :=
  conjugateIsoEquiv
    ((S.tensorAdjunction (β.bAdjunction A B) (Adjunction.id C)).comp
      ((S.assocAdjunction B A C).comp
        (S.tensorAdjunction (Adjunction.id B) (β.bAdjunction A C))))
    ((S.assocAdjunction A B C).comp
      ((β.bAdjunction A (S.tensorObj B C)).comp (S.assocAdjunction B C A)))
    (H.hexR A B C)

/-- The conjugate `S•` of the hexagonator `S`, between composites of the inverse braidings. -/
def hexSConj (A B C : M) :
    (S.tensorHom (β.bInvApp A C) (𝟙 B) ≫ S.assocApp A C B) ≫
        S.tensorHom (𝟙 A) (β.bInvApp B C) ≅
      (S.assocApp C A B ≫ β.bInvApp (S.tensorObj A B) C) ≫ S.assocApp A B C :=
  conjugateIsoEquiv
    ((S.tensorAdjunction (Adjunction.id A) (β.bAdjunction B C)).comp
      ((S.assocInvAdjunction A C B).comp
        (S.tensorAdjunction (β.bAdjunction A C) (Adjunction.id B))))
    ((S.assocInvAdjunction A B C).comp
      ((β.bAdjunction (S.tensorObj A B) C).comp (S.assocInvAdjunction C A B)))
    (H.hexS A B C)

/-- The pasting diagram (SM3.i.a): one object `A` moves past `B`, `C`, `D`. -/
def shuffleOneThreeA (A B C D : M) :
    S.tensorHom (S.assocApp A B C) (𝟙 D) ≫ S.assocApp A (S.tensorObj B C) D ≫ β.bApp A (S.tensorObj
      (S.tensorObj B C) D) ≫ S.assocApp (S.tensorObj B C) D A ≫ S.assocApp B C (S.tensorObj D A) ⟶
      S.tensorHom (S.tensorHom (β.bApp A B) (𝟙 C)) (𝟙 D) ≫ S.tensorHom (S.assocApp B A C) (𝟙 D) ≫
      S.assocApp B (S.tensorObj A C) D ≫ S.tensorHom (𝟙 B) (S.assocApp A C D) ≫ S.tensorHom (𝟙 B)
      (β.bApp A (S.tensorObj C D)) ≫ S.tensorHom (𝟙 B) (S.assocApp C D A) :=
  𝟙 _ ⊗≫ (S.tensorHom (S.assocApp A B C) (𝟙 D) ≫ S.assocApp A (S.tensorObj B C) D ≫ β.bApp A
    (S.tensorObj (S.tensorObj B C) D)) ◁ (π.app B C D A).inv ⊗≫ ((S.tensorHom (S.assocApp A B C) (𝟙
    D) ≫ S.assocApp A (S.tensorObj B C) D) ◁ (β.bNat (𝟙 A) (S.assocApp B C D)).inv) ▷ (S.assocApp B
    (S.tensorObj C D) A ≫ S.tensorHom (𝟙 B) (S.assocApp C D A)) ⊗≫ (π.app A B C D).hom ▷ (β.bApp A
    (S.tensorObj B (S.tensorObj C D)) ≫ S.assocApp B (S.tensorObj C D) A ≫ S.tensorHom (𝟙 B)
    (S.assocApp C D A)) ⊗≫ (S.assocApp (S.tensorObj A B) C D ◁ (H.hexR A B (S.tensorObj C D)).hom) ▷
    S.tensorHom (𝟙 B) (S.assocApp C D A) ⊗≫ (S.assocNat (β.bApp A B) (𝟙 C) (𝟙 D) ≪≫ whiskerLeftIso _
    (S.tensorHomIso (Iso.refl _) (S.tensorIdIso C D))).inv ▷ (S.assocApp B A (S.tensorObj C D) ≫
    S.tensorHom (𝟙 B) (β.bApp A (S.tensorObj C D)) ≫ S.tensorHom (𝟙 B) (S.assocApp C D A)) ⊗≫
    (S.tensorHom (S.tensorHom (β.bApp A B) (𝟙 C)) (𝟙 D) ◁ (π.app B A C D).inv) ▷ (S.tensorHom (𝟙 B)
    (β.bApp A (S.tensorObj C D)) ≫ S.tensorHom (𝟙 B) (S.assocApp C D A)) ⊗≫ 𝟙 _

/-- The pasting diagram (SM3.i.b): one object `A` moves past `B`, `C`, `D`. -/
def shuffleOneThreeB (A B C D : M) :
    S.tensorHom (S.assocApp A B C) (𝟙 D) ≫ S.assocApp A (S.tensorObj B C) D ≫ β.bApp A (S.tensorObj
      (S.tensorObj B C) D) ≫ S.assocApp (S.tensorObj B C) D A ≫ S.assocApp B C (S.tensorObj D A) ⟶
      S.tensorHom (S.tensorHom (β.bApp A B) (𝟙 C)) (𝟙 D) ≫ S.tensorHom (S.assocApp B A C) (𝟙 D) ≫
      S.assocApp B (S.tensorObj A C) D ≫ S.tensorHom (𝟙 B) (S.assocApp A C D) ≫ S.tensorHom (𝟙 B)
      (β.bApp A (S.tensorObj C D)) ≫ S.tensorHom (𝟙 B) (S.assocApp C D A) :=
  𝟙 _ ⊗≫ (S.tensorHom (S.assocApp A B C) (𝟙 D) ◁ (H.hexR A (S.tensorObj B C) D).hom) ▷ S.assocApp B
    C (S.tensorObj D A) ⊗≫ (S.tensorHom (S.assocApp A B C) (𝟙 D) ≫ S.tensorHom (β.bApp A
    (S.tensorObj B C)) (𝟙 D) ≫ S.assocApp (S.tensorObj B C) A D) ◁ (whiskerRightIso (S.tensorHomIso
    (S.tensorIdIso B C).symm (Iso.refl _)) _ ≪≫ S.assocNat (𝟙 B) (𝟙 C) (β.bApp A D)).hom ⊗≫
    ((S.tensorHom (S.assocApp A B C) (𝟙 D) ≫ S.tensorHom (β.bApp A (S.tensorObj B C)) (𝟙 D)) ◁
    (π.app B C A D).inv) ▷ S.tensorHom (𝟙 B) (S.tensorHom (𝟙 C) (β.bApp A D)) ⊗≫ (S.tensorRightIso3
    (H.hexR A B C) D).hom ▷ (S.assocApp B (S.tensorObj C A) D ≫ S.tensorHom (𝟙 B) (S.assocApp C A D)
    ≫ S.tensorHom (𝟙 B) (S.tensorHom (𝟙 C) (β.bApp A D))) ⊗≫ ((S.tensorHom (S.tensorHom (β.bApp A B)
    (𝟙 C)) (𝟙 D) ≫ S.tensorHom (S.assocApp B A C) (𝟙 D)) ◁ (S.assocNat (𝟙 B) (β.bApp A C) (𝟙
    D)).hom) ▷ (S.tensorHom (𝟙 B) (S.assocApp C A D) ≫ S.tensorHom (𝟙 B) (S.tensorHom (𝟙 C) (β.bApp
    A D))) ⊗≫ (S.tensorHom (S.tensorHom (β.bApp A B) (𝟙 C)) (𝟙 D) ≫ S.tensorHom (S.assocApp B A C)
    (𝟙 D) ≫ S.assocApp B (S.tensorObj A C) D) ◁ (S.tensorLeftIso3 B (H.hexR A C D).symm).hom ⊗≫ 𝟙 _

/-- The law (SM3.i) of the `(1, 3)`-shuffle polytope. -/
def ShuffleOneThree : Prop :=
  ∀ A B C D : M, H.shuffleOneThreeA π A B C D = H.shuffleOneThreeB π A B C D

/-- The pasting diagram (SM3.ii.a): three objects `A`, `B`, `C` move past `D`. -/
def shuffleThreeOneA (A B C D : M) :
    S.tensorHom (𝟙 A) (S.assocInvApp B C D) ≫ S.assocInvApp A (S.tensorObj B C) D ≫ β.bApp
      (S.tensorObj A (S.tensorObj B C)) D ≫ S.assocInvApp D A (S.tensorObj B C) ≫ S.assocInvApp
      (S.tensorObj D A) B C ⟶ S.tensorHom (𝟙 A) (S.tensorHom (𝟙 B) (β.bApp C D)) ≫ S.tensorHom (𝟙 A)
      (S.assocInvApp B D C) ≫ S.assocInvApp A (S.tensorObj B D) C ≫ S.tensorHom (S.assocInvApp A B
      D) (𝟙 C) ≫ S.tensorHom (β.bApp (S.tensorObj A B) D) (𝟙 C) ≫ S.tensorHom (S.assocInvApp D A B)
      (𝟙 C) :=
  𝟙 _ ⊗≫ (S.tensorHom (𝟙 A) (S.assocInvApp B C D) ≫ S.assocInvApp A (S.tensorObj B C) D ≫ β.bApp
    (S.tensorObj A (S.tensorObj B C)) D) ◁ (π.conjApp D A B C).inv ⊗≫ ((S.tensorHom (𝟙 A)
    (S.assocInvApp B C D) ≫ S.assocInvApp A (S.tensorObj B C) D) ◁ (β.bNat (S.assocInvApp A B C) (𝟙
    D)).inv) ▷ (S.assocInvApp D (S.tensorObj A B) C ≫ S.tensorHom (S.assocInvApp D A B) (𝟙 C)) ⊗≫
    (π.conjApp A B C D).hom ▷ (β.bApp (S.tensorObj (S.tensorObj A B) C) D ≫ S.assocInvApp D
    (S.tensorObj A B) C ≫ S.tensorHom (S.assocInvApp D A B) (𝟙 C)) ⊗≫ (S.assocInvApp A B
    (S.tensorObj C D) ◁ (H.hexS (S.tensorObj A B) C D).hom) ▷ S.tensorHom (S.assocInvApp D A B) (𝟙
    C) ⊗≫ (S.assocInvNat (𝟙 A) (𝟙 B) (β.bApp C D) ≪≫ whiskerLeftIso _ (S.tensorHomIso (S.tensorIdIso
    A B) (Iso.refl _))).inv ▷ (S.assocInvApp (S.tensorObj A B) D C ≫ S.tensorHom (β.bApp
    (S.tensorObj A B) D) (𝟙 C) ≫ S.tensorHom (S.assocInvApp D A B) (𝟙 C)) ⊗≫ (S.tensorHom (𝟙 A)
    (S.tensorHom (𝟙 B) (β.bApp C D)) ◁ (π.conjApp A B D C).inv) ▷ (S.tensorHom (β.bApp (S.tensorObj
    A B) D) (𝟙 C) ≫ S.tensorHom (S.assocInvApp D A B) (𝟙 C)) ⊗≫ 𝟙 _

/-- The pasting diagram (SM3.ii.b): three objects `A`, `B`, `C` move past `D`. -/
def shuffleThreeOneB (A B C D : M) :
    S.tensorHom (𝟙 A) (S.assocInvApp B C D) ≫ S.assocInvApp A (S.tensorObj B C) D ≫ β.bApp
      (S.tensorObj A (S.tensorObj B C)) D ≫ S.assocInvApp D A (S.tensorObj B C) ≫ S.assocInvApp
      (S.tensorObj D A) B C ⟶ S.tensorHom (𝟙 A) (S.tensorHom (𝟙 B) (β.bApp C D)) ≫ S.tensorHom (𝟙 A)
      (S.assocInvApp B D C) ≫ S.assocInvApp A (S.tensorObj B D) C ≫ S.tensorHom (S.assocInvApp A B
      D) (𝟙 C) ≫ S.tensorHom (β.bApp (S.tensorObj A B) D) (𝟙 C) ≫ S.tensorHom (S.assocInvApp D A B)
      (𝟙 C) :=
  𝟙 _ ⊗≫ (S.tensorHom (𝟙 A) (S.assocInvApp B C D) ◁ (H.hexS A (S.tensorObj B C) D).hom) ▷
    S.assocInvApp (S.tensorObj D A) B C ⊗≫ (S.tensorHom (𝟙 A) (S.assocInvApp B C D) ≫ S.tensorHom (𝟙
    A) (β.bApp (S.tensorObj B C) D) ≫ S.assocInvApp A D (S.tensorObj B C)) ◁ (whiskerRightIso
    (S.tensorHomIso (Iso.refl _) (S.tensorIdIso B C).symm) _ ≪≫ S.assocInvNat (β.bApp A D) (𝟙 B) (𝟙
    C)).hom ⊗≫ ((S.tensorHom (𝟙 A) (S.assocInvApp B C D) ≫ S.tensorHom (𝟙 A) (β.bApp (S.tensorObj B
    C) D)) ◁ (π.conjApp A D B C).inv) ▷ S.tensorHom (S.tensorHom (β.bApp A D) (𝟙 B)) (𝟙 C) ⊗≫
    (S.tensorLeftIso3 A (H.hexS B C D)).hom ▷ (S.assocInvApp A (S.tensorObj D B) C ≫ S.tensorHom
    (S.assocInvApp A D B) (𝟙 C) ≫ S.tensorHom (S.tensorHom (β.bApp A D) (𝟙 B)) (𝟙 C)) ⊗≫
    ((S.tensorHom (𝟙 A) (S.tensorHom (𝟙 B) (β.bApp C D)) ≫ S.tensorHom (𝟙 A) (S.assocInvApp B D C))
    ◁ (S.assocInvNat (𝟙 A) (β.bApp B D) (𝟙 C)).hom) ▷ (S.tensorHom (S.assocInvApp A D B) (𝟙 C) ≫
    S.tensorHom (S.tensorHom (β.bApp A D) (𝟙 B)) (𝟙 C)) ⊗≫ (S.tensorHom (𝟙 A) (S.tensorHom (𝟙 B)
    (β.bApp C D)) ≫ S.tensorHom (𝟙 A) (S.assocInvApp B D C) ≫ S.assocInvApp A (S.tensorObj B D) C) ◁
    (S.tensorRightIso3 (H.hexS A B D).symm C).hom ⊗≫ 𝟙 _

/-- The law (SM3.ii) of the `(3, 1)`-shuffle polytope. -/
def ShuffleThreeOne : Prop :=
  ∀ A B C D : M, H.shuffleThreeOneA π A B C D = H.shuffleThreeOneB π A B C D

/-- The pasting diagram (SM4.a): two objects `A`, `B` move past `C`, `D`. -/
def shuffleTwoTwoA (A B C D : M) :
    S.tensorHom (S.assocInvApp A B C) (𝟙 D) ≫ S.tensorHom (β.bApp (S.tensorObj A B) C) (𝟙 D) ≫
      S.assocApp C (S.tensorObj A B) D ≫ S.tensorHom (𝟙 C) (β.bApp (S.tensorObj A B) D) ≫
      S.tensorHom (𝟙 C) (S.assocInvApp D A B) ⟶ S.assocApp A (S.tensorObj B C) D ≫ S.tensorHom (𝟙 A)
      (S.assocApp B C D) ≫ S.tensorHom (𝟙 A) (β.bApp B (S.tensorObj C D)) ≫ S.assocInvApp A
      (S.tensorObj C D) B ≫ S.tensorHom (β.bApp A (S.tensorObj C D)) (𝟙 B) ≫ S.tensorHom (S.assocApp
      C D A) (𝟙 B) ≫ S.assocApp C (S.tensorObj D A) B :=
  𝟙 _ ⊗≫ (S.tensorHom (S.assocInvApp A B C) (𝟙 D) ◁ (H.hexR (S.tensorObj A B) C D).inv) ▷
    S.tensorHom (𝟙 C) (S.assocInvApp D A B) ⊗≫ (π.leftMate A B C D) ▷ (β.bApp (S.tensorObj A B)
    (S.tensorObj C D) ≫ S.assocApp C D (S.tensorObj A B) ≫ S.tensorHom (𝟙 C) (S.assocInvApp D A B))
    ⊗≫ (S.assocApp A (S.tensorObj B C) D ≫ S.tensorHom (𝟙 A) (S.assocApp B C D) ≫ S.assocInvApp A B
    (S.tensorObj C D) ≫ β.bApp (S.tensorObj A B) (S.tensorObj C D)) ◁ (π.rightMate C D A B) ⊗≫
    ((S.assocApp A (S.tensorObj B C) D ≫ S.tensorHom (𝟙 A) (S.assocApp B C D)) ◁ (H.hexS A B
    (S.tensorObj C D)).hom) ▷ (S.tensorHom (S.assocApp C D A) (𝟙 B) ≫ S.assocApp C (S.tensorObj D A)
    B) ⊗≫ 𝟙 _

/-- The pasting diagram (SM4.b): two objects `A`, `B` move past `C`, `D`. -/
def shuffleTwoTwoB (A B C D : M) :
    S.tensorHom (S.assocInvApp A B C) (𝟙 D) ≫ S.tensorHom (β.bApp (S.tensorObj A B) C) (𝟙 D) ≫
      S.assocApp C (S.tensorObj A B) D ≫ S.tensorHom (𝟙 C) (β.bApp (S.tensorObj A B) D) ≫
      S.tensorHom (𝟙 C) (S.assocInvApp D A B) ⟶ S.assocApp A (S.tensorObj B C) D ≫ S.tensorHom (𝟙 A)
      (S.assocApp B C D) ≫ S.tensorHom (𝟙 A) (β.bApp B (S.tensorObj C D)) ≫ S.assocInvApp A
      (S.tensorObj C D) B ≫ S.tensorHom (β.bApp A (S.tensorObj C D)) (𝟙 B) ≫ S.tensorHom (S.assocApp
      C D A) (𝟙 B) ≫ S.assocApp C (S.tensorObj D A) B :=
  𝟙 _ ⊗≫ ((S.tensorHom (S.assocInvApp A B C) (𝟙 D) ≫ S.tensorHom (β.bApp (S.tensorObj A B) C) (𝟙 D))
    ◁ (S.whiskerTensorRight (S.assocCounitIso C A B).symm D).hom) ▷ (S.assocApp C (S.tensorObj A B)
    D ≫ S.tensorHom (𝟙 C) (β.bApp (S.tensorObj A B) D) ≫ S.tensorHom (𝟙 C) (S.assocInvApp D A B)) ⊗≫
    (S.tensorRightIso3 (H.hexS A B C) D).hom ▷ (S.tensorHom (S.assocApp C A B) (𝟙 D) ≫ S.assocApp C
    (S.tensorObj A B) D ≫ S.tensorHom (𝟙 C) (β.bApp (S.tensorObj A B) D) ≫ S.tensorHom (𝟙 C)
    (S.assocInvApp D A B)) ⊗≫ ((S.tensorHom (S.tensorHom (𝟙 A) (β.bApp B C)) (𝟙 D) ≫ S.tensorHom
    (S.assocInvApp A C B) (𝟙 D) ≫ S.tensorHom (S.tensorHom (β.bApp A C) (𝟙 B)) (𝟙 D) ≫ S.tensorHom
    (S.assocApp C A B) (𝟙 D) ≫ S.assocApp C (S.tensorObj A B) D) ◁ (S.whiskerTensorLeft C
    (S.assocUnitIso A B D)).hom) ▷ (S.tensorHom (𝟙 C) (β.bApp (S.tensorObj A B) D) ≫ S.tensorHom (𝟙
    C) (S.assocInvApp D A B)) ⊗≫ ((S.tensorHom (S.tensorHom (𝟙 A) (β.bApp B C)) (𝟙 D) ≫ S.tensorHom
    (S.assocInvApp A C B) (𝟙 D) ≫ S.tensorHom (S.tensorHom (β.bApp A C) (𝟙 B)) (𝟙 D)) ◁ (π.app C A B
    D).hom) ▷ (S.tensorHom (𝟙 C) (S.assocInvApp A B D) ≫ S.tensorHom (𝟙 C) (β.bApp (S.tensorObj A B)
    D) ≫ S.tensorHom (𝟙 C) (S.assocInvApp D A B)) ⊗≫ (S.tensorHom (S.tensorHom (𝟙 A) (β.bApp B C))
    (𝟙 D) ≫ S.tensorHom (S.assocInvApp A C B) (𝟙 D) ≫ S.tensorHom (S.tensorHom (β.bApp A C) (𝟙 B))
    (𝟙 D) ≫ S.assocApp (S.tensorObj C A) B D ≫ S.assocApp C A (S.tensorObj B D)) ◁ (S.tensorLeftIso3
    C (H.hexS A B D)).hom ⊗≫ ((S.tensorHom (S.tensorHom (𝟙 A) (β.bApp B C)) (𝟙 D) ≫ S.tensorHom
    (S.assocInvApp A C B) (𝟙 D) ≫ S.tensorHom (S.tensorHom (β.bApp A C) (𝟙 B)) (𝟙 D) ≫ S.assocApp
    (S.tensorObj C A) B D) ◁ (whiskerRightIso (S.tensorHomIso (S.tensorIdIso C A).symm (Iso.refl _))
    _ ≪≫ S.assocNat (𝟙 C) (𝟙 A) (β.bApp B D)).inv) ▷ (S.tensorHom (𝟙 C) (S.assocInvApp A D B) ≫
    S.tensorHom (𝟙 C) (S.tensorHom (β.bApp A D) (𝟙 B))) ⊗≫ ((S.tensorHom (S.tensorHom (𝟙 A) (β.bApp
    B C)) (𝟙 D) ≫ S.tensorHom (S.assocInvApp A C B) (𝟙 D)) ◁ (S.assocNat (β.bApp A C) (𝟙 B) (𝟙 D) ≪≫
    whiskerLeftIso _ (S.tensorHomIso (Iso.refl _) (S.tensorIdIso B D))).hom) ▷ (S.tensorHom (𝟙
    (S.tensorObj C A)) (β.bApp B D) ≫ S.assocApp C A (S.tensorObj D B) ≫ S.tensorHom (𝟙 C)
    (S.assocInvApp A D B) ≫ S.tensorHom (𝟙 C) (S.tensorHom (β.bApp A D) (𝟙 B))) ⊗≫ ((S.tensorHom
    (S.tensorHom (𝟙 A) (β.bApp B C)) (𝟙 D) ≫ S.tensorHom (S.assocInvApp A C B) (𝟙 D) ≫ S.assocApp
    (S.tensorObj A C) B D) ◁ (S.tensorInterchange (β.bApp A C) (β.bApp B D)).hom) ▷ (S.assocApp C A
    (S.tensorObj D B) ≫ S.tensorHom (𝟙 C) (S.assocInvApp A D B) ≫ S.tensorHom (𝟙 C) (S.tensorHom
    (β.bApp A D) (𝟙 B))) ⊗≫ (S.tensorHom (S.tensorHom (𝟙 A) (β.bApp B C)) (𝟙 D) ◁ (π.leftMate A C B
    D)) ▷ (S.tensorHom (𝟙 (S.tensorObj A C)) (β.bApp B D) ≫ S.tensorHom (β.bApp A C) (𝟙 (S.tensorObj
    D B)) ≫ S.assocApp C A (S.tensorObj D B) ≫ S.tensorHom (𝟙 C) (S.assocInvApp A D B) ≫ S.tensorHom
    (𝟙 C) (S.tensorHom (β.bApp A D) (𝟙 B))) ⊗≫ ((S.tensorHom (S.tensorHom (𝟙 A) (β.bApp B C)) (𝟙 D)
    ≫ S.assocApp A (S.tensorObj C B) D ≫ S.tensorHom (𝟙 A) (S.assocApp C B D)) ◁ (S.assocInvNat (𝟙
    A) (𝟙 C) (β.bApp B D) ≪≫ whiskerLeftIso _ (S.tensorHomIso (S.tensorIdIso A C) (Iso.refl
    _))).inv) ▷ (S.tensorHom (β.bApp A C) (𝟙 (S.tensorObj D B)) ≫ S.assocApp C A (S.tensorObj D B) ≫
    S.tensorHom (𝟙 C) (S.assocInvApp A D B) ≫ S.tensorHom (𝟙 C) (S.tensorHom (β.bApp A D) (𝟙 B))) ⊗≫
    (S.assocNat (𝟙 A) (β.bApp B C) (𝟙 D)).hom ▷ (S.tensorHom (𝟙 A) (S.assocApp C B D) ≫ S.tensorHom
    (𝟙 A) (S.tensorHom (𝟙 C) (β.bApp B D)) ≫ S.assocInvApp A C (S.tensorObj D B) ≫ S.tensorHom
    (β.bApp A C) (𝟙 (S.tensorObj D B)) ≫ S.assocApp C A (S.tensorObj D B) ≫ S.tensorHom (𝟙 C)
    (S.assocInvApp A D B) ≫ S.tensorHom (𝟙 C) (S.tensorHom (β.bApp A D) (𝟙 B))) ⊗≫ ((S.assocApp A
    (S.tensorObj B C) D ≫ S.tensorHom (𝟙 A) (S.tensorHom (β.bApp B C) (𝟙 D)) ≫ S.tensorHom (𝟙 A)
    (S.assocApp C B D) ≫ S.tensorHom (𝟙 A) (S.tensorHom (𝟙 C) (β.bApp B D)) ≫ S.assocInvApp A C
    (S.tensorObj D B) ≫ S.tensorHom (β.bApp A C) (𝟙 (S.tensorObj D B))) ◁ (π.rightMate C A D B)) ▷
    S.tensorHom (𝟙 C) (S.tensorHom (β.bApp A D) (𝟙 B)) ⊗≫ (S.assocApp A (S.tensorObj B C) D ≫
    S.tensorHom (𝟙 A) (S.tensorHom (β.bApp B C) (𝟙 D)) ≫ S.tensorHom (𝟙 A) (S.assocApp C B D) ≫
    S.tensorHom (𝟙 A) (S.tensorHom (𝟙 C) (β.bApp B D)) ≫ S.assocInvApp A C (S.tensorObj D B) ≫
    S.tensorHom (β.bApp A C) (𝟙 (S.tensorObj D B)) ≫ S.assocInvApp (S.tensorObj C A) D B ≫
    S.tensorHom (S.assocApp C A D) (𝟙 B)) ◁ (S.assocNat (𝟙 C) (β.bApp A D) (𝟙 B)).inv ⊗≫
    ((S.assocApp A (S.tensorObj B C) D ≫ S.tensorHom (𝟙 A) (S.tensorHom (β.bApp B C) (𝟙 D)) ≫
    S.tensorHom (𝟙 A) (S.assocApp C B D) ≫ S.tensorHom (𝟙 A) (S.tensorHom (𝟙 C) (β.bApp B D)) ≫
    S.assocInvApp A C (S.tensorObj D B)) ◁ (whiskerRightIso (S.tensorHomIso (Iso.refl _)
    (S.tensorIdIso D B).symm) _ ≪≫ S.assocInvNat (β.bApp A C) (𝟙 D) (𝟙 B)).hom) ▷ (S.tensorHom
    (S.assocApp C A D) (𝟙 B) ≫ S.tensorHom (S.tensorHom (𝟙 C) (β.bApp A D)) (𝟙 B) ≫ S.assocApp C
    (S.tensorObj D A) B) ⊗≫ ((S.assocApp A (S.tensorObj B C) D ≫ S.tensorHom (𝟙 A) (S.tensorHom
    (β.bApp B C) (𝟙 D)) ≫ S.tensorHom (𝟙 A) (S.assocApp C B D) ≫ S.tensorHom (𝟙 A) (S.tensorHom (𝟙
    C) (β.bApp B D))) ◁ (π.conjApp A C D B).inv) ▷ (S.tensorHom (S.tensorHom (β.bApp A C) (𝟙 D)) (𝟙
    B) ≫ S.tensorHom (S.assocApp C A D) (𝟙 B) ≫ S.tensorHom (S.tensorHom (𝟙 C) (β.bApp A D)) (𝟙 B) ≫
    S.assocApp C (S.tensorObj D A) B) ⊗≫ ((S.assocApp A (S.tensorObj B C) D ≫ S.tensorHom (𝟙 A)
    (S.tensorHom (β.bApp B C) (𝟙 D)) ≫ S.tensorHom (𝟙 A) (S.assocApp C B D) ≫ S.tensorHom (𝟙 A)
    (S.tensorHom (𝟙 C) (β.bApp B D)) ≫ S.tensorHom (𝟙 A) (S.assocInvApp C D B) ≫ S.assocInvApp A
    (S.tensorObj C D) B ≫ S.tensorHom (S.assocInvApp A C D) (𝟙 B)) ◁ (S.tensorRightIso3 (H.hexR A C
    D).symm B).hom) ▷ S.assocApp C (S.tensorObj D A) B ⊗≫ ((S.assocApp A (S.tensorObj B C) D ≫
    S.tensorHom (𝟙 A) (S.tensorHom (β.bApp B C) (𝟙 D)) ≫ S.tensorHom (𝟙 A) (S.assocApp C B D) ≫
    S.tensorHom (𝟙 A) (S.tensorHom (𝟙 C) (β.bApp B D)) ≫ S.tensorHom (𝟙 A) (S.assocInvApp C D B) ≫
    S.assocInvApp A (S.tensorObj C D) B) ◁ (S.whiskerTensorRight (S.assocCounitIso A C D).symm
    B).inv) ▷ (S.tensorHom (β.bApp A (S.tensorObj C D)) (𝟙 B) ≫ S.tensorHom (S.assocApp C D A) (𝟙 B)
    ≫ S.assocApp C (S.tensorObj D A) B) ⊗≫ (S.assocApp A (S.tensorObj B C) D ◁ (S.tensorLeftIso3 A
    (H.hexR B C D).symm).hom) ▷ (S.tensorHom (𝟙 A) (S.assocInvApp C D B) ≫ S.assocInvApp A
    (S.tensorObj C D) B ≫ S.tensorHom (β.bApp A (S.tensorObj C D)) (𝟙 B) ≫ S.tensorHom (S.assocApp C
    D A) (𝟙 B) ≫ S.assocApp C (S.tensorObj D A) B) ⊗≫ ((S.assocApp A (S.tensorObj B C) D ≫
    S.tensorHom (𝟙 A) (S.assocApp B C D) ≫ S.tensorHom (𝟙 A) (β.bApp B (S.tensorObj C D))) ◁
    (S.whiskerTensorLeft A (S.assocUnitIso C D B)).inv) ▷ (S.assocInvApp A (S.tensorObj C D) B ≫
    S.tensorHom (β.bApp A (S.tensorObj C D)) (𝟙 B) ≫ S.tensorHom (S.assocApp C D A) (𝟙 B) ≫
    S.assocApp C (S.tensorObj D A) B) ⊗≫ 𝟙 _

/-- The law (SM4) of the `(2, 2)`-shuffle polytope. -/
def ShuffleTwoTwo : Prop :=
  ∀ A B C D : M, H.shuffleTwoTwoA π A B C D = H.shuffleTwoTwoB π A B C D

/-- The hexagonator `R`, with its two outer associators moved to the other side. -/
def hexR₁ (A B C : M) : β.bApp A (S.tensorObj B C) ≅ S.assocInvApp A B C ≫
    S.tensorHom (β.bApp A B) (𝟙 C) ≫ S.assocApp B A C ≫ S.tensorHom (𝟙 B) (β.bApp A C) ≫
      S.assocInvApp B C A :=
  (λ_ _).symm ≪≫ whiskerRightIso (S.assocCounitIso A B C).symm _ ≪≫ (ρ_ _).symm ≪≫
    whiskerLeftIso _ (S.assocUnitIso B C A) ≪⊗≫
    whiskerLeftIso (S.assocInvApp A B C)
      (whiskerRightIso (H.hexR A B C) (S.assocInvApp B C A)) ≪⊗≫
    Iso.refl _

/-- The pasting diagram (SM5.a): the Yang–Baxter hexagon, filled with two copies of `R`. -/
def breenA (A B C : M) :
    S.assocInvApp A B C ≫ S.tensorHom (β.bApp A B) (𝟙 C) ≫ S.assocApp B A C ≫
        S.tensorHom (𝟙 B) (β.bApp A C) ≫ S.assocInvApp B C A ≫
        S.tensorHom (β.bApp B C) (𝟙 A) ⟶
      S.tensorHom (𝟙 A) (β.bApp B C) ≫ S.assocInvApp A C B ≫
        S.tensorHom (β.bApp A C) (𝟙 B) ≫ S.assocApp C A B ≫
        S.tensorHom (𝟙 C) (β.bApp A B) ≫ S.assocInvApp C B A :=
  𝟙 _ ⊗≫ (H.hexR₁ A B C).inv ▷ S.tensorHom (β.bApp B C) (𝟙 A) ≫
    (β.bNat (𝟙 A) (β.bApp B C)).inv ≫
    S.tensorHom (𝟙 A) (β.bApp B C) ◁ (H.hexR₁ A C B).hom ⊗≫ 𝟙 _

/-- The pasting diagram (SM5.b): the Yang–Baxter hexagon, filled with two copies of `S`. -/
def breenB (A B C : M) :
    S.assocInvApp A B C ≫ S.tensorHom (β.bApp A B) (𝟙 C) ≫ S.assocApp B A C ≫
        S.tensorHom (𝟙 B) (β.bApp A C) ≫ S.assocInvApp B C A ≫
        S.tensorHom (β.bApp B C) (𝟙 A) ⟶
      S.tensorHom (𝟙 A) (β.bApp B C) ≫ S.assocInvApp A C B ≫
        S.tensorHom (β.bApp A C) (𝟙 B) ≫ S.assocApp C A B ≫
        S.tensorHom (𝟙 C) (β.bApp A B) ≫ S.assocInvApp C B A :=
  𝟙 _ ⊗≫ (S.assocInvApp A B C ≫ S.tensorHom (β.bApp A B) (𝟙 C) ≫ S.assocApp B A C) ◁
      (H.hexS B A C).inv ⊗≫
    (S.assocInvApp A B C ≫ S.tensorHom (β.bApp A B) (𝟙 C)) ◁ (S.assocUnitIso B A C).inv ▷
      (β.bApp (S.tensorObj B A) C ≫ S.assocInvApp C B A) ⊗≫
    S.assocInvApp A B C ◁ (β.bNat (β.bApp A B) (𝟙 C)).hom ▷ S.assocInvApp C B A ⊗≫
    (S.assocInvApp A B C ≫ β.bApp (S.tensorObj A B) C) ◁ (S.assocCounitIso C A B).inv ▷
      (S.tensorHom (𝟙 C) (β.bApp A B) ≫ S.assocInvApp C B A) ⊗≫
    (H.hexS A B C).hom ▷ (S.assocApp C A B ≫ S.tensorHom (𝟙 C) (β.bApp A B) ≫
      S.assocInvApp C B A) ⊗≫ 𝟙 _

/-- The law (SM5) of the Breen polytope: both proofs of the Yang–Baxter equation agree. -/
def BreenPolytope : Prop := ∀ A B C : M, H.breenA A B C = H.breenB A B C

end Hexagonators

/-- A *syllepsis*: an invertible modification from the braiding `b` to the inverse braiding `b•`. -/
structure Syllepsis {S : TensorAssociator M} (β : Braiding S) where
  /-- The isomorphism from `b_{A,B}` to the chosen inverse of `b_{B,A}`. -/
  app (A B : M) : β.bApp A B ≅ β.bInvApp B A
  naturality {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B') :
    S.tensorHom f g ◁ (app A' B').hom ≫ (β.bInvNat g f).hom =
      (β.bNat f g).hom ≫ (app A B).hom ▷ S.tensorHom g f

namespace Syllepsis

variable {S : TensorAssociator M} {β : Braiding S} (σ : Syllepsis β) (H : Hexagonators β)

/-- The isomorphism from the full twist, `A` past `B` and back, to the identity. -/
def fullTwistIso (A B : M) : β.bApp A B ≫ β.bApp B A ≅ 𝟙 (S.tensorObj A B) :=
  whiskerRightIso (σ.app A B) (β.bApp B A) ≪≫ β.bCounitIso B A

include σ H in
/-- The other side of (SM6.i): the hexagonator `R` as computed from `S•` and the syllepsis. -/
def compatRSide (A B C : M) :
    S.assocApp A B C ≫ β.bApp A (S.tensorObj B C) ≫ S.assocApp B C A ⟶ S.tensorHom (β.bApp A B) (𝟙
      C) ≫ S.assocApp B A C ≫ S.tensorHom (𝟙 B) (β.bApp A C) :=
  𝟙 _ ⊗≫ (S.assocApp A B C ◁ (σ.app A (S.tensorObj B C)).hom) ▷ S.assocApp B C A ⊗≫ (H.hexSConj B C
    A).inv ⊗≫ (S.tensorHomIso (σ.app A B).symm (Iso.refl (𝟙 C))).hom ▷ (S.assocApp B A C ≫
    S.tensorHom (𝟙 B) (β.bInvApp C A)) ⊗≫ (S.tensorHom (β.bApp A B) (𝟙 C) ≫ S.assocApp B A C) ◁
    (S.tensorHomIso (Iso.refl (𝟙 B)) (σ.app A C).symm).hom ⊗≫ 𝟙 _

/-- The law (SM6.i) between the syllepsis and the hexagonators. -/
def CompatR : Prop := ∀ A B C : M, (H.hexR A B C).hom = σ.compatRSide H A B C

include σ H in
/-- The other side of (SM6.ii): the hexagonator `S` as computed from `R•` and the syllepsis. -/
def compatSSide (A B C : M) :
    S.assocInvApp A B C ≫ β.bApp (S.tensorObj A B) C ≫ S.assocInvApp C A B ⟶ S.tensorHom (𝟙 A)
      (β.bApp B C) ≫ S.assocInvApp A C B ≫ S.tensorHom (β.bApp A C) (𝟙 B) :=
  𝟙 _ ⊗≫ (S.assocInvApp A B C ◁ (σ.app (S.tensorObj A B) C).hom) ▷ S.assocInvApp C A B ⊗≫
    (H.hexRConj C A B).inv ⊗≫ (S.tensorHomIso (Iso.refl (𝟙 A)) (σ.app B C).symm).hom ▷
    (S.assocInvApp A C B ≫ S.tensorHom (β.bInvApp C A) (𝟙 B)) ⊗≫ (S.tensorHom (𝟙 A) (β.bApp B C) ≫
    S.assocInvApp A C B) ◁ (S.tensorHomIso (σ.app A C).symm (Iso.refl (𝟙 B))).hom ⊗≫ 𝟙 _

/-- The law (SM6.ii) between the syllepsis and the hexagonators. -/
def CompatS : Prop := ∀ A B C : M, (H.hexS A B C).hom = σ.compatSSide H A B C

/-- The law (SM7): the two ways to untwist `b_{A,B} ≫ b_{B,A} ≫ b_{A,B}` into `b_{A,B}` agree. -/
def Symmetric : Prop := ∀ A B : M,
  leftZigzag (σ.fullTwistIso A B).inv (σ.fullTwistIso B A).hom = (λ_ _).hom ≫ (ρ_ _).inv

end Syllepsis

/-- A *braided monoidal bicategory*: the monoidal bicategory with the parts `S`, `π`, `U`, `ν`,
together with a braiding and its hexagonators, subject to the laws of the shuffle polytopes and of
the Breen polytope.

See more: standard textbooks
See more: schommer-pries-thesis-2d-extended-tqft p.301
Convention: the monoidal bicategory has the parts `S`, `π`, `U` and 2-unitors with the middle part of `ν`, which determines the other two. Its laws are (SM1), (SM2.i), (SM2.ii); as in `MonoidalBicategory`, the redundant (SM2.iii), (SM2.iv) are left out. `R` and `S` have the directions of the thesis, p. 303. -/
structure BraidedMonoidalBicategory (S : TensorAssociator M) (π : Pentagonator S)
    (hπ : π.Associahedron) (U : TensorUnit S) (ν : TwoUnitors U) where
  /-- The 2-unitors of the monoidal bicategory. -/
  {twoUnitors : TwoUnitors U}
  /-- They have the middle part of `ν` and satisfy the laws (SM2.i) and (SM2.ii). -/
  [unitLaws : Supplements.MonoidalUnitLaws ν twoUnitors π]
  /-- The braiding `b`. -/
  braiding : Braiding S
  /-- The hexagonators `R` and `S`. -/
  hexagonators : Hexagonators braiding
  shuffleOneThree : hexagonators.ShuffleOneThree π
  shuffleThreeOne : hexagonators.ShuffleThreeOne π
  shuffleTwoTwo : hexagonators.ShuffleTwoTwo π
  breenPolytope : hexagonators.BreenPolytope

/-- A *sylleptic monoidal bicategory*: a braided monoidal bicategory with a syllepsis that is
compatible with both hexagonators.

See more: standard textbooks
See more: schommer-pries-thesis-2d-extended-tqft p.308 -/
structure SyllepticMonoidalBicategory (S : TensorAssociator M) (π : Pentagonator S)
    (hπ : π.Associahedron) (U : TensorUnit S) (ν : TwoUnitors U) extends
    BraidedMonoidalBicategory S π hπ U ν where
  /-- The syllepsis, from `b` to `b•`. -/
  syllepsis : Syllepsis braiding
  compatR : syllepsis.CompatR hexagonators
  compatS : syllepsis.CompatS hexagonators

end CategoryTheory.Bicategory

namespace Supplements

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} {β : Braiding S}

/-- The *horizontal* isomorphism from `b_{A,B}` to the inverse of `b_{B,A}`: the horizontal inverse
of the syllepsis at `B` and `A`, which goes from `b_{B,A}` to the inverse of `b_{A,B}`. -/
def horizontalSyllepsis (σ : Syllepsis β) (A B : M) : β.bApp A B ≅ β.bInvApp B A :=
  (λ_ _).symm ≪≫ whiskerRightIso (β.bCounitIso B A).symm (β.bApp A B) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (β.bInvApp B A) (σ.fullTwistIso B A) ≪≫ ρ_ _

instance : FactAbout S (@horizontalSyllepsis M _ S = @horizontalSyllepsis M _ S) := ⟨rfl⟩

end Supplements

namespace CategoryTheory.Bicategory

variable {M : Type u} [Bicategory.{w, v} M]

/-- A *symmetric monoidal bicategory*: a sylleptic monoidal bicategory with (SM7). In the words of
higher-dimensional algebra it is a strongly involutory braided monoidal 2-category.

The source assumes that the 2-category has duals. That isn't asked here.

See more: standard textbooks
See more: schommer-pries-thesis-2d-extended-tqft p.308
Convention: `I_{x,y}` is the syllepsis. The second isomorphism from `b_{x,y}` to the inverse of `b_{y,x}` is `horizontal syllepsis`, the horizontal inverse of `I_{y,x}`, and (SM7) says that both coincide. Of the duals only the adjoint inverse `b•` of the braiding enters, so no others are asked. -/
structure SymmetricMonoidalBicategory (S : TensorAssociator M) (π : Pentagonator S)
    (hπ : π.Associahedron) (U : TensorUnit S) (ν : TwoUnitors U) extends
    SyllepticMonoidalBicategory S π hπ U ν where
  /-- The second isomorphism from `b` to `b•` that a syllepsis gives, the horizontal one. -/
  {horizontal : ∀ {β : Braiding S}, Syllepsis β → ∀ A B : M, β.bApp A B ≅ β.bInvApp B A}
  /-- It is the horizontal inverse of the syllepsis of the exchanged objects. -/
  [isHorizontal : Supplements.FactAbout S
    (@horizontal = @Supplements.horizontalSyllepsis M _ S)]
  /-- The law (SM7): both isomorphisms coincide. -/
  symmetric : syllepsis.Symmetric

end CategoryTheory.Bicategory
