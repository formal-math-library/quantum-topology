import Canon.CategoryTheory.Bicategory.Linear.BicategoryLinear
import Canon.CategoryTheory.Monoidal.Frobenius.Canonical
import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory
import Mathlib.CategoryTheory.Bicategory.InducedBicategory
import Mathlib.CategoryTheory.Bicategory.End
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Bimod
import Mathlib.CategoryTheory.Retract


universe w v u

open CategoryTheory MonoidalCategory MonObj ComonObj Limits

namespace CategoryTheory

section Modules

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

structure Mon.ModuleBicategory (Q : Mon C) : Type where
  isB : Bool

namespace Mon.ModuleBicategory

variable (Q : Mon C)

noncomputable instance : Bicategory (Mon.ModuleBicategory Q) :=
  letI := Bimod.monBicategory (C := C)
  inferInstanceAs (Bicategory (Bicategory.InducedBicategory (Mon C)
    fun x : Mon.ModuleBicategory Q => bif x.isB then Q else Mon.trivial C))

def A : Mon.ModuleBicategory Q := ⟨false⟩

def B : Mon.ModuleBicategory Q := ⟨true⟩

end Mon.ModuleBicategory

end Modules

namespace Bicategory

variable (B : Type u) [Bicategory.{w, v} B]

structure MoritaContext where
  a : B
  b : B
  a_ne_b : a ≠ b
  eq_or_eq (x : B) : x = a ∨ x = b
  isIdempotentComplete (x y : B) : _root_.CategoryTheory.IsIdempotentComplete (x ⟶ y)
  J : b ⟶ a
  Jbar : a ⟶ b
  adj : Bicategory.Adjunction J Jbar
  adj' : Bicategory.Adjunction Jbar J
  isIso_bubble_a : IsIso (adj'.unit ≫ adj.counit)
  isIso_bubble_b : IsIso (adj.unit ≫ adj'.counit)

namespace MoritaContext

variable {B} (E : MoritaContext B)

open PivotalCategory in
noncomputable def dim [∀ x y : B, Preadditive (x ⟶ y)] [LeftRigidCategory (E.a ⟶ E.a)]
    [PivotalCategory (E.a ⟶ E.a)] [PivotalCategory.IsSpherical (E.a ⟶ E.a)] :
    𝟙 E.a ⟶ 𝟙 E.a :=
  ∑ᶠ X : SimpleClass (E.a ⟶ E.a), leftDim X.1.out ≫ leftDim X.1.out

variable [∀ x y : B, Preadditive (x ⟶ y)]

def IsIrreducible : Prop := Simple E.J

def HasDepthTwo : Prop :=
  ∀ S : E.b ⟶ E.a, Simple S → Nonempty (Retract S (E.J ≫ E.Jbar ≫ E.J)) →
    Nonempty (Retract S E.J)

end MoritaContext

def MoritaContext.IsStrong {B : Type u} [Bicategory.{w, v} B] (E : MoritaContext B) : Prop :=
  let w : E.Jbar ≫ E.J ⟶ (E.Jbar ≫ E.J) ≫ E.Jbar ≫ E.J :=
    Bicategory.whiskerRight (Bicategory.rightUnitor E.Jbar).inv E.J ≫
      Bicategory.whiskerRight (Bicategory.whiskerLeft E.Jbar E.adj.unit) E.J ≫
      Bicategory.whiskerRight (Bicategory.associator E.Jbar E.J E.Jbar).inv E.J ≫
      (Bicategory.associator (E.Jbar ≫ E.J) E.Jbar E.J).hom
  let w' : (E.Jbar ≫ E.J) ≫ E.Jbar ≫ E.J ⟶ E.Jbar ≫ E.J :=
    (Bicategory.associator (E.Jbar ≫ E.J) E.Jbar E.J).inv ≫
      Bicategory.whiskerRight (Bicategory.associator E.Jbar E.J E.Jbar).hom E.J ≫
      Bicategory.whiskerRight (Bicategory.whiskerLeft E.Jbar E.adj'.counit) E.J ≫
      Bicategory.whiskerRight (Bicategory.rightUnitor E.Jbar).hom E.J
  E.adj'.unit ≫ E.adj.counit = 𝟙 _ ∧ E.adj.counit ≫ E.adj'.unit = 𝟙 _ ∧
    w ≫ w' = 𝟙 _ ∧ w' ≫ w = 𝟙 _

end Bicategory

end CategoryTheory

namespace ComplementaryLemmas

universe w₀ v₀ u₀ v₁ u₁ v₂ u₂

variable (k : Type w) [CommRing k]

/-- A functor `F : C ⥤ D` of `k`-linear monoidal categories that is monoidal, `k`-linear, full and
faithful, and such that every object of `D` is a retract of a finite direct sum of objects `F X`. The
retraction is written by its components, so that the direct sum itself need not exist. Such a functor
extends to a monoidal equivalence between the completions of `C` and of `D` by finite direct sums and
retracts. -/
def IsMonoidalCompletion {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C]
    [Linear k C] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
    (F : C ⥤ D) : Prop :=
  Nonempty F.Monoidal ∧ F.Additive ∧ F.Linear k ∧ F.Full ∧ F.Faithful ∧
    ∀ Y : D, ∃ (n : ℕ) (X : Fin n → C) (p : ∀ i, Y ⟶ F.obj (X i)) (q : ∀ i, F.obj (X i) ⟶ Y),
      ∑ i, p i ≫ q i = 𝟙 Y

/-- The Morita context `E`, in a `k`-linear bicategory with objects `a` and `b`, is a context for the
`k`-linear monoidal categories `C` and `D`: up to finite direct sums and retracts, `C` is the
category of endomorphisms of `a` and `D` that of `b`. -/
def IsContextFor {B : Type u₀} [Bicategory.{w₀, v₀} B] [∀ x y : B, Preadditive (x ⟶ y)]
    [∀ x y : B, Linear k (x ⟶ y)] (E : Bicategory.MoritaContext B)
    (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
    (D : Type u₂) [Category.{v₂} D] [MonoidalCategory D] [Preadditive D] [Linear k D] : Prop :=
  (∃ F : C ⥤ (E.a ⟶ E.a), IsMonoidalCompletion k F) ∧
    ∃ G : D ⥤ (E.b ⟶ E.b), IsMonoidalCompletion k G

end ComplementaryLemmas

namespace CategoryTheory

open ComplementaryLemmas

/-- Two `k`-linear monoidal categories `C` and `D` are weakly monoidally Morita equivalent when some
`k`-linear Morita context has, up to finite direct sums and retracts, `C` and `D` as the categories of
endomorphisms of its two objects. For `k = ℤ` this is the relation between preadditive monoidal
categories.

Convention: on both sides finite direct sums and retracts are adjoined before the categories are compared; tensor categories whose morphisms have no sums are not treated.

See more: standard textbooks
See more: muger-subfactors-categories-i p.26 -/
def WeaklyMonoidallyMoritaEquivalent.{w₀, v₀, u₀, v₁, u₁, v₂, u₂} (k : Type w) [CommRing k]
    (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
    (D : Type u₂) [Category.{v₂} D] [MonoidalCategory D] [Preadditive D] [Linear k D] : Prop :=
  ∃ (B : Type u₀) (_ : Bicategory.{w₀, v₀} B) (_ : ∀ x y : B, Preadditive (x ⟶ y))
    (_ : ∀ x y : B, Linear k (x ⟶ y)) (_ : BicategoryLinear k B) (E : Bicategory.MoritaContext B),
    IsContextFor k E C D

/-- Two `k`-linear monoidal categories `C` and `D` are strongly monoidally Morita equivalent when they
have a `k`-linear Morita context that is strong: its two units are inverse to its two counits. The
categories of endomorphisms of the two objects are then equivalent as `k`-linear monoidal categories,
and so are `C` and `D` up to finite direct sums and retracts.

See more: standard textbooks
See more: muger-subfactors-categories-i p.26 -/
def StronglyMonoidallyMoritaEquivalent.{w₀, v₀, u₀, v₁, u₁, v₂, u₂} (k : Type w) [CommRing k]
    (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
    (D : Type u₂) [Category.{v₂} D] [MonoidalCategory D] [Preadditive D] [Linear k D] : Prop :=
  ∃ (B : Type u₀) (_ : Bicategory.{w₀, v₀} B) (_ : ∀ x y : B, Preadditive (x ⟶ y))
    (_ : ∀ x y : B, Linear k (x ⟶ y)) (_ : BicategoryLinear k B) (E : Bicategory.MoritaContext B),
    E.IsStrong ∧ IsContextFor k E C D

namespace FrobeniusObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (Q : C) [FrobeniusObj Q]

def moritaComp {X Y Z : C} (s : X ⊗ Q ⟶ Q ⊗ Y) (t : Y ⊗ Q ⟶ Q ⊗ Z) : X ⊗ Q ⟶ Q ⊗ Z :=
  X ◁ Δ[Q] ≫ (α_ X Q Q).inv ≫ s ▷ Q ≫ (α_ Q Y Q).hom ≫ Q ◁ t ≫ (α_ Q Q Z).inv ≫ μ[Q] ▷ Z

theorem moritaComp_assoc {W X Y Z : C} (r : W ⊗ Q ⟶ Q ⊗ X) (s : X ⊗ Q ⟶ Q ⊗ Y)
    (t : Y ⊗ Q ⟶ Q ⊗ Z) :
    moritaComp Q (moritaComp Q r s) t = moritaComp Q r (moritaComp Q s t) := by
  unfold moritaComp
  calc _ = W ◁ (Δ[Q] ≫ Δ[Q] ▷ Q) ≫ (α_ W (Q ⊗ Q) Q).inv ≫ (α_ W Q Q).inv ▷ Q ≫
        (r ▷ Q) ▷ Q ≫ (α_ Q X Q).hom ▷ Q ≫ (Q ◁ s) ▷ Q ≫ (α_ Q Q Y).inv ▷ Q ≫
        (μ[Q] ▷ Y) ▷ Q ≫ (α_ Q Y Q).hom ≫ Q ◁ t ≫ (α_ Q Q Z).inv ≫ μ[Q] ▷ Z := by
          monoidal
    _ = W ◁ Δ[Q] ≫ (α_ W Q Q).inv ≫ (W ⊗ Q) ◁ Δ[Q] ≫ r ▷ (Q ⊗ Q) ≫
        (α_ Q X (Q ⊗ Q)).hom ≫ Q ◁ (α_ X Q Q).inv ≫ Q ◁ (s ▷ Q) ≫
        (α_ Q (Q ⊗ Y) Q).inv ≫ (α_ Q Q Y).inv ▷ Q ≫ (α_ (Q ⊗ Q) Y Q).hom ≫
        μ[Q] ▷ (Y ⊗ Q) ≫ Q ◁ t ≫ (α_ Q Q Z).inv ≫ μ[Q] ▷ Z := by
          rw [ComonObj.comul_assoc_flip]; monoidal
    _ = W ◁ Δ[Q] ≫ (α_ W Q Q).inv ≫ r ▷ Q ≫ (α_ Q X Q).hom ≫ Q ◁ X ◁ Δ[Q] ≫
        Q ◁ (α_ X Q Q).inv ≫ Q ◁ (s ▷ Q) ≫ Q ◁ (α_ Q Y Q).hom ≫ (α_ Q Q (Y ⊗ Q)).inv ≫
        (Q ⊗ Q) ◁ t ≫ (α_ (Q ⊗ Q) Q Z).inv ≫ (μ[Q] ▷ Q ≫ μ[Q]) ▷ Z := by
          rw [whisker_exchange_assoc r Δ[Q], ← whisker_exchange_assoc μ[Q] t]; monoidal
    _ = _ := by rw [MonObj.mul_assoc]; monoidal

/-- An object of the dual category of `C` with respect to the Frobenius object `Q`: an object
`X` of `C` with a morphism `p : X ⊗ Q ⟶ Q ⊗ X` that is idempotent for `moritaComp`.

Convention: the part defined here is the objects of the dual category; its morphism sets, composition and tensor product are the other parts, defined on these objects. `Q` is any Frobenius object, which is wider than a canonical Frobenius algebra.

See more: standard textbooks -/
structure MoritaDualObj where
  X : C
  p : X ⊗ Q ⟶ Q ⊗ X
  idem : moritaComp Q p p = p

def MoritaDualObj.Hom (P P' : MoritaDualObj Q) : Type v :=
  {s : P.X ⊗ Q ⟶ Q ⊗ P'.X // moritaComp Q (moritaComp Q P.p s) P'.p = s}

namespace MoritaDualObj

variable {Q}

theorem Hom.moritaComp_p_left {P P' : MoritaDualObj Q} (s : Hom Q P P') :
    moritaComp Q P.p s.1 = s.1 := by
  conv_lhs => rw [← s.2, ← moritaComp_assoc, ← moritaComp_assoc, P.idem]
  exact s.2

theorem Hom.moritaComp_p_right {P P' : MoritaDualObj Q} (s : Hom Q P P') :
    moritaComp Q s.1 P'.p = s.1 := by
  conv_lhs => rw [← s.2, moritaComp_assoc, P'.idem]
  exact s.2

theorem Hom.id_mem (P : MoritaDualObj Q) : moritaComp Q (moritaComp Q P.p P.p) P.p = P.p := by
  rw [P.idem, P.idem]

theorem Hom.comp_mem {P P' P'' : MoritaDualObj Q} (s : Hom Q P P') (t : Hom Q P' P'') :
    moritaComp Q (moritaComp Q P.p (moritaComp Q s.1 t.1)) P''.p = moritaComp Q s.1 t.1 := by
  rw [← moritaComp_assoc, s.moritaComp_p_left, moritaComp_assoc, t.moritaComp_p_right]

end MoritaDualObj

instance : Category (MoritaDualObj Q) where
  Hom := MoritaDualObj.Hom Q
  id P := ⟨P.p, MoritaDualObj.Hom.id_mem P⟩
  comp s t := ⟨moritaComp Q s.1 t.1, MoritaDualObj.Hom.comp_mem s t⟩
  id_comp s := Subtype.ext (MoritaDualObj.Hom.moritaComp_p_left s)
  comp_id s := Subtype.ext (MoritaDualObj.Hom.moritaComp_p_right s)
  assoc r s t := Subtype.ext (moritaComp_assoc Q r.1 s.1 t.1)

def moritaTensorHom {X X' Y Y' : C} (s : X ⊗ Q ⟶ Q ⊗ X') (t : Y ⊗ Q ⟶ Q ⊗ Y') :
    (X ⊗ Q ⊗ Y) ⊗ Q ⟶ Q ⊗ X' ⊗ Q ⊗ Y' :=
  𝟙 _ ⊗≫ X ◁ Δ[Q] ▷ (Y ⊗ Q) ⊗≫ s ▷ (Q ⊗ Y ⊗ Q) ⊗≫ (Q ⊗ X' ⊗ Q) ◁ t ⊗≫
    (Q ⊗ X') ◁ μ[Q] ▷ Y' ⊗≫ 𝟙 _

theorem moritaComp_moritaTensorHom {X X' X'' Y Y' Y'' : C} (s : X ⊗ Q ⟶ Q ⊗ X')
    (s' : X' ⊗ Q ⟶ Q ⊗ X'') (t : Y ⊗ Q ⟶ Q ⊗ Y') (t' : Y' ⊗ Q ⟶ Q ⊗ Y'') :
    moritaComp Q (moritaTensorHom Q s t) (moritaTensorHom Q s' t') =
      moritaTensorHom Q (moritaComp Q s s') (moritaComp Q t t') := by
  let R : Q ⊗ Y ⊗ Q ⊗ Q ⟶ Q ⊗ Y'' := 𝟙 _ ⊗≫ Q ◁ t ▷ Q ⊗≫ (Q ⊗ Q) ◁ t' ⊗≫
    Q ◁ μ[Q] ▷ Y'' ⊗≫ μ[Q] ▷ Y'' ⊗≫ 𝟙 _
  let L : X ⊗ Q ⟶ Q ⊗ X'' ⊗ Q := 𝟙 _ ⊗≫ X ◁ Δ[Q] ⊗≫ X ◁ Δ[Q] ▷ Q ⊗≫ s ▷ (Q ⊗ Q) ⊗≫
    Q ◁ s' ▷ Q ⊗≫ μ[Q] ▷ (X'' ⊗ Q) ⊗≫ 𝟙 _
  calc _ = 𝟙 _ ⊗≫ (X ⊗ Q ⊗ Y) ◁ Δ[Q] ⊗≫ X ◁ Δ[Q] ▷ (Y ⊗ Q ⊗ Q) ⊗≫
          s ▷ (Q ⊗ Y ⊗ Q ⊗ Q) ⊗≫ (Q ⊗ X' ⊗ Q) ◁ t ▷ Q ⊗≫
          (Q ⊗ X') ◁ (μ[Q] ≫ Δ[Q]) ▷ (Y' ⊗ Q) ⊗≫ Q ◁ s' ▷ (Q ⊗ Y' ⊗ Q) ⊗≫
          (Q ⊗ Q ⊗ X'' ⊗ Q) ◁ t' ⊗≫ (Q ⊗ Q ⊗ X'') ◁ μ[Q] ▷ Y'' ⊗≫
          μ[Q] ▷ (X'' ⊗ Q ⊗ Y'') ⊗≫ 𝟙 _ := by
        unfold moritaComp moritaTensorHom; monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ Q ⊗ Y) ◁ Δ[Q] ⊗≫ X ◁ Δ[Q] ▷ (Y ⊗ Q ⊗ Q) ⊗≫
          s ▷ (Q ⊗ Y ⊗ Q ⊗ Q) ⊗≫ (Q ⊗ X') ◁ (Q ◁ t ≫ Δ[Q] ▷ (Q ⊗ Y')) ▷ Q ⊗≫
          (Q ⊗ X' ⊗ Q) ◁ μ[Q] ▷ (Y' ⊗ Q) ⊗≫ Q ◁ s' ▷ (Q ⊗ Y' ⊗ Q) ⊗≫
          (Q ⊗ Q ⊗ X'' ⊗ Q) ◁ t' ⊗≫ (Q ⊗ Q ⊗ X'') ◁ μ[Q] ▷ Y'' ⊗≫
          μ[Q] ▷ (X'' ⊗ Q ⊗ Y'') ⊗≫ 𝟙 _ := by
        conv_lhs => rw [FrobeniusObj.mul_comul]
        monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ Q ⊗ Y) ◁ Δ[Q] ⊗≫ X ◁ Δ[Q] ▷ (Y ⊗ Q ⊗ Q) ⊗≫
          (s ▷ Q ≫ (Q ⊗ X') ◁ Δ[Q]) ▷ (Y ⊗ Q ⊗ Q) ⊗≫ (Q ⊗ X' ⊗ Q ⊗ Q) ◁ t ▷ Q ⊗≫
          (Q ⊗ X' ⊗ Q) ◁ μ[Q] ▷ (Y' ⊗ Q) ⊗≫ Q ◁ s' ▷ (Q ⊗ Y' ⊗ Q) ⊗≫
          (Q ⊗ Q ⊗ X'' ⊗ Q) ◁ t' ⊗≫ (Q ⊗ Q ⊗ X'') ◁ μ[Q] ▷ Y'' ⊗≫
          μ[Q] ▷ (X'' ⊗ Q ⊗ Y'') ⊗≫ 𝟙 _ := by
        conv_lhs => rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ Q ⊗ Y) ◁ Δ[Q] ⊗≫ X ◁ (Δ[Q] ≫ Q ◁ Δ[Q]) ▷ (Y ⊗ Q ⊗ Q) ⊗≫
          s ▷ (Q ⊗ Q ⊗ Y ⊗ Q ⊗ Q) ⊗≫ (Q ⊗ X' ⊗ Q ⊗ Q) ◁ t ▷ Q ⊗≫
          (Q ⊗ X' ⊗ Q) ◁ μ[Q] ▷ (Y' ⊗ Q) ⊗≫ Q ◁ s' ▷ (Q ⊗ Y' ⊗ Q) ⊗≫
          (Q ⊗ Q ⊗ X'' ⊗ Q) ◁ t' ⊗≫ (Q ⊗ Q ⊗ X'') ◁ μ[Q] ▷ Y'' ⊗≫
          μ[Q] ▷ (X'' ⊗ Q ⊗ Y'') ⊗≫ 𝟙 _ := by
        conv_lhs => rw [← whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ Q ⊗ Y) ◁ Δ[Q] ⊗≫ X ◁ Δ[Q] ▷ (Y ⊗ Q ⊗ Q) ⊗≫
          X ◁ Δ[Q] ▷ (Q ⊗ Y ⊗ Q ⊗ Q) ⊗≫ s ▷ (Q ⊗ Q ⊗ Y ⊗ Q ⊗ Q) ⊗≫
          (Q ⊗ X' ⊗ Q ⊗ Q) ◁ t ▷ Q ⊗≫ Q ◁ ((X' ⊗ Q) ◁ μ[Q] ≫ s' ▷ Q) ▷ (Y' ⊗ Q) ⊗≫
          (Q ⊗ Q ⊗ X'' ⊗ Q) ◁ t' ⊗≫ (Q ⊗ Q ⊗ X'') ◁ μ[Q] ▷ Y'' ⊗≫
          μ[Q] ▷ (X'' ⊗ Q ⊗ Y'') ⊗≫ 𝟙 _ := by
        conv_lhs => rw [ComonObj.comul_assoc]
        monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ Q ⊗ Y) ◁ Δ[Q] ⊗≫ X ◁ Δ[Q] ▷ (Y ⊗ Q ⊗ Q) ⊗≫
          X ◁ Δ[Q] ▷ (Q ⊗ Y ⊗ Q ⊗ Q) ⊗≫ s ▷ (Q ⊗ Q ⊗ Y ⊗ Q ⊗ Q) ⊗≫
          (Q ⊗ X' ⊗ Q ⊗ Q) ◁ t ▷ Q ⊗≫ Q ◁ s' ▷ (Q ⊗ Q ⊗ Y' ⊗ Q) ⊗≫
          (Q ⊗ Q ⊗ X'') ◁ (μ[Q] ▷ (Y' ⊗ Q) ≫ Q ◁ t') ⊗≫ (Q ⊗ Q ⊗ X'') ◁ μ[Q] ▷ Y'' ⊗≫
          μ[Q] ▷ (X'' ⊗ Q ⊗ Y'') ⊗≫ 𝟙 _ := by
        conv_lhs => rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ Q ⊗ Y) ◁ Δ[Q] ⊗≫ X ◁ Δ[Q] ▷ (Y ⊗ Q ⊗ Q) ⊗≫
          X ◁ Δ[Q] ▷ (Q ⊗ Y ⊗ Q ⊗ Q) ⊗≫ s ▷ (Q ⊗ Q ⊗ Y ⊗ Q ⊗ Q) ⊗≫
          (Q ⊗ X' ⊗ Q ⊗ Q) ◁ t ▷ Q ⊗≫ Q ◁ s' ▷ (Q ⊗ Q ⊗ Y' ⊗ Q) ⊗≫
          (Q ⊗ Q ⊗ X'' ⊗ Q ⊗ Q) ◁ t' ⊗≫ (Q ⊗ Q ⊗ X'') ◁ (μ[Q] ▷ Q ≫ μ[Q]) ▷ Y'' ⊗≫
          μ[Q] ▷ (X'' ⊗ Q ⊗ Y'') ⊗≫ 𝟙 _ := by
        conv_lhs => rw [← whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ Q ⊗ Y) ◁ Δ[Q] ⊗≫ X ◁ Δ[Q] ▷ (Y ⊗ Q ⊗ Q) ⊗≫
          X ◁ Δ[Q] ▷ (Q ⊗ Y ⊗ Q ⊗ Q) ⊗≫ s ▷ (Q ⊗ Q ⊗ Y ⊗ Q ⊗ Q) ⊗≫
          Q ◁ ((X' ⊗ Q) ◁ (Q ◁ t) ≫ s' ▷ (Q ⊗ Q ⊗ Y')) ▷ Q ⊗≫
          (Q ⊗ Q ⊗ X'' ⊗ Q ⊗ Q) ◁ t' ⊗≫ (Q ⊗ Q ⊗ X'' ⊗ Q) ◁ μ[Q] ▷ Y'' ⊗≫
          (Q ⊗ Q ⊗ X'') ◁ μ[Q] ▷ Y'' ⊗≫ μ[Q] ▷ (X'' ⊗ Q ⊗ Y'') ⊗≫ 𝟙 _ := by
        conv_lhs => rw [MonObj.mul_assoc Q]
        monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ Q ⊗ Y) ◁ Δ[Q] ⊗≫ X ◁ Δ[Q] ▷ (Y ⊗ Q ⊗ Q) ⊗≫
          X ◁ Δ[Q] ▷ (Q ⊗ Y ⊗ Q ⊗ Q) ⊗≫ s ▷ (Q ⊗ Q ⊗ Y ⊗ Q ⊗ Q) ⊗≫
          Q ◁ s' ▷ (Q ⊗ Y ⊗ Q ⊗ Q) ⊗≫
          ((Q ⊗ Q) ◁ X'' ◁ R ≫ μ[Q] ▷ (X'' ⊗ Q ⊗ Y'')) ⊗≫ 𝟙 _ := by
        conv_lhs => rw [whisker_exchange]
        simp only [R]
        monoidal
    _ = 𝟙 _ ⊗≫ ((X ⊗ Q) ◁ Y ◁ Δ[Q] ≫ L ▷ (Y ⊗ Q ⊗ Q)) ⊗≫ (Q ⊗ X'') ◁ R ⊗≫ 𝟙 _ := by
        conv_lhs => rw [whisker_exchange]
        simp only [L]
        monoidal
    _ = _ := by
        rw [whisker_exchange]
        simp only [L, R]
        unfold moritaComp moritaTensorHom
        monoidal

namespace MoritaDualObj

variable {Q}

theorem moritaTensorHom_idem (P P' : MoritaDualObj Q) :
    moritaComp Q (moritaTensorHom Q P.p P'.p) (moritaTensorHom Q P.p P'.p) =
      moritaTensorHom Q P.p P'.p := by
  rw [moritaComp_moritaTensorHom, P.idem, P'.idem]

theorem Hom.moritaTensorHom_mem {P₁ P₁' P₂ P₂' : MoritaDualObj Q} (f : Hom Q P₁ P₁')
    (g : Hom Q P₂ P₂') :
    moritaComp Q (moritaComp Q (moritaTensorHom Q P₁.p P₂.p) (moritaTensorHom Q f.1 g.1))
      (moritaTensorHom Q P₁'.p P₂'.p) = moritaTensorHom Q f.1 g.1 := by
  rw [moritaComp_moritaTensorHom, moritaComp_moritaTensorHom, f.2, g.2]

end MoritaDualObj

def MoritaDualObj.tensor : MoritaDualObj Q × MoritaDualObj Q ⥤ MoritaDualObj Q where
  obj P :=
    { X := P.1.X ⊗ Q ⊗ P.2.X
      p := moritaTensorHom Q P.1.p P.2.p
      idem := MoritaDualObj.moritaTensorHom_idem P.1 P.2 }
  map f := ⟨moritaTensorHom Q f.1.1 f.2.1, MoritaDualObj.Hom.moritaTensorHom_mem f.1 f.2⟩
  map_id _ := rfl
  map_comp f g :=
    Subtype.ext (moritaComp_moritaTensorHom Q f.1.1 g.1.1 f.2.1 g.2.1).symm

end FrobeniusObj

end CategoryTheory
