import Canon.CategoryTheory.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.Free.Basic
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Signatures for graphical languages of monoidal categories

A signature is the syntactic input of a graphical language. It lists names for objects and names
for morphisms, and assigns to each morphism name a source and a target, both written as formal
expressions in the object names. In the monoidal case these expressions involve a unit and a
binary tensor; in the autonomous case left and right duals are available as well. Expressions are
purely syntactic: distinct ones are never identified.

## Main definitions

* `CategoryTheory.AutonomousObjTerm`, `CategoryTheory.AutonomousSignature`: expressions with both
  duals, and signatures over them, including the left and right autonomous variants.
* `CategoryTheory.MonoidalSignature`: signatures over dual-free expressions, together with formal
  morphisms, equations, interpretations in monoidal categories, and what it means to be free.
* `CategoryTheory.IsSpacial`: the condition that scalars can be slid across any strand.
-/

universe u u₁ v₁ u₂ v₂

namespace CategoryTheory

/-! ### Autonomous signatures -/

/-- Formal object expressions of the autonomous language, with variables taken from `V`. They are
the free algebra over `V` with one constant (the unit), one binary operation (the tensor) and two
unary operations (the left and right duals). -/
inductive AutonomousObjTerm (V : Type u) :
    Type u
  /-- The expression consisting of a single variable. -/
  | of (v : V)
  /-- The constant standing for the tensor unit. -/
  | unit
  /-- The formal tensor of two expressions. -/
  | tensor (s b : AutonomousObjTerm V)
  /-- The formal left dual of an expression. -/
  | leftDual (t : AutonomousObjTerm V)
  /-- The formal right dual of an expression. -/
  | rightDual (t : AutonomousObjTerm V)

namespace AutonomousObjTerm

variable {ι : Type u}

/-- The predicate that an expression is written without using left duals. -/
def AvoidsLeftDual :
    AutonomousObjTerm ι → Prop
  | rightDual t => t.AvoidsLeftDual
  | leftDual _ => False
  | tensor s t => s.AvoidsLeftDual ∧ t.AvoidsLeftDual
  | unit => True
  | of _ => True

/-- The predicate that an expression is written without using right duals. -/
def AvoidsRightDual :
    AutonomousObjTerm ι → Prop
  | leftDual t => t.AvoidsRightDual
  | rightDual _ => False
  | tensor s t => s.AvoidsRightDual ∧ t.AvoidsRightDual
  | unit => True
  | of _ => True

/-- The inclusion of dual-free words, the objects of the free monoidal category, into the
expressions of the autonomous language. -/
def ofFree :
    FreeMonoidalCategory ι → AutonomousObjTerm ι
  | .tensor p q => tensor (ofFree p) (ofFree q)
  | .unit => unit
  | .of v => of v

end AutonomousObjTerm

/-- An autonomous signature consists of a type of object variables, a type of morphism variables,
and a domain and a codomain for every morphism variable, which are object terms that may contain
duals on either side.

See more: standard textbooks -/
structure AutonomousSignature :
    Type (u + 1) where
  /-- The type of variables for objects. -/
  Obj : Type u
  /-- The type of variables for morphisms. -/
  Hom : Type u
  /-- The term at which a morphism variable starts. -/
  dom : Hom → AutonomousObjTerm Obj
  /-- The term at which a morphism variable ends. -/
  cod : Hom → AutonomousObjTerm Obj

namespace AutonomousSignature

variable (T : AutonomousSignature.{u})

/-- The signature is left autonomous: right duals appear in no domain and in no codomain. -/
def IsLeftAutonomous : Prop :=
  ∀ g : T.Hom, (T.dom g).AvoidsRightDual ∧ (T.cod g).AvoidsRightDual

/-- The signature is right autonomous: left duals appear in no domain and in no codomain. -/
def IsRightAutonomous : Prop :=
  ∀ g : T.Hom, (T.dom g).AvoidsLeftDual ∧ (T.cod g).AvoidsLeftDual

end AutonomousSignature

/-! ### Monoidal signatures -/

/-- A monoidal signature, also called a tensor scheme, consists of a type of object variables, a
type of morphism variables, and a domain and a codomain for every morphism variable. The latter
are fully bracketed words in the object variables, for which we use the objects of Mathlib's free
monoidal category.

See more: standard textbooks -/
structure MonoidalSignature :
    Type (u + 1) where
  /-- The type of variables for objects. -/
  Obj : Type u
  /-- The type of variables for morphisms. -/
  Hom : Type u
  /-- The word at which a morphism variable starts. -/
  dom (g : Hom) : FreeMonoidalCategory Obj
  /-- The word at which a morphism variable ends. -/
  cod (g : Hom) : FreeMonoidalCategory Obj

namespace MonoidalSignature

open MonoidalCategory
open FreeMonoidalCategory

/-- Interpreting a signature in a monoidal category `C` takes two choices. First, every object
variable is sent to an object of `C`, which gives every word a value. Second, every morphism
variable is sent to a morphism from the value of its domain to that of its codomain. -/
structure Interpretation (S : MonoidalSignature.{u})
    (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] where
  /-- The object chosen for each object variable. -/
  obj (v : S.Obj) : C
  /-- The morphism chosen for each morphism variable. -/
  hom (f : S.Hom) :
    projectObj obj (S.dom f) ⟶ projectObj obj (S.cod f)

/-- Formal morphisms between words. They are the expressions obtained from morphism variables,
identities, associators and unitors by composing and tensoring; no two expressions are
identified. -/
inductive Term (S : MonoidalSignature.{u}) :
    (p q : FreeMonoidalCategory S.Obj) → Type u
  /-- The expression consisting of a single morphism variable. -/
  | gen (g : S.Hom) : Term S (S.dom g) (S.cod g)
  /-- The identity expression on a word. -/
  | id (X : FreeMonoidalCategory S.Obj) :
      Term S X X
  /-- The composite of two expressions, the first one written first. -/
  | comp {X Y Z : FreeMonoidalCategory S.Obj}
      (a : Term S X Y) (b : Term S Y Z) : Term S X Z
  /-- The tensor product of two expressions. -/
  | tensor {X Y X' Y' : FreeMonoidalCategory S.Obj}
      (s : Term S X Y) (b : Term S X' Y') : Term S (X.tensor X') (Y.tensor Y')
  /-- The formal associator, rebracketing to the right. -/
  | α_hom (p q r : FreeMonoidalCategory S.Obj) :
      Term S ((p.tensor q).tensor r) (p.tensor (q.tensor r))
  /-- The formal inverse associator, rebracketing to the left. -/
  | α_inv (p q r : FreeMonoidalCategory S.Obj) :
      Term S (p.tensor (q.tensor r)) ((p.tensor q).tensor r)
  /-- The formal left unitor, removing a unit on the left. -/
  | l_hom (p : FreeMonoidalCategory S.Obj) : Term S (unit.tensor p) p
  /-- The formal inverse left unitor, inserting a unit on the left. -/
  | l_inv (p : FreeMonoidalCategory S.Obj) : Term S p (unit.tensor p)
  /-- The formal right unitor, removing a unit on the right. -/
  | ρ_hom (p : FreeMonoidalCategory S.Obj) : Term S (p.tensor unit) p
  /-- The formal inverse right unitor, inserting a unit on the right. -/
  | ρ_inv (p : FreeMonoidalCategory S.Obj) : Term S p (p.tensor unit)

variable {S : MonoidalSignature.{u}}
variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- Evaluation of formal morphisms: given an interpretation in `C`, each of them becomes an actual
morphism from the value of its first word to the value of its second. -/
def Term.eval (I : S.Interpretation C) :
    {X q : FreeMonoidalCategory S.Obj} → S.Term X q → (projectObj I.obj X ⟶ projectObj I.obj q)
  | _, _, .tensor s t => s.eval I ⊗ₘ t.eval I
  | _, _, .comp s t => s.eval I ≫ t.eval I
  | _, _, .gen g => I.hom g
  | _, _, .id _ => 𝟙 _
  | _, _, .α_hom .. => (α_ _ _ _).hom
  | _, _, .l_hom _ => (λ_ _).hom
  | _, _, .ρ_hom _ => (ρ_ _).hom
  | _, _, .α_inv .. => (α_ _ _ _).inv
  | _, _, .l_inv _ => (λ_ _).inv
  | _, _, .ρ_inv _ => (ρ_ _).inv

/-- An equation over a signature is a pair of formal morphisms with the same domain and the same
codomain. -/
structure Equation (T : MonoidalSignature.{u}) where
  /-- The word at which both sides start. -/
  {dom : FreeMonoidalCategory T.Obj}
  /-- The word at which both sides end. -/
  {cod : FreeMonoidalCategory T.Obj}
  /-- The left-hand and the right-hand side. -/
  (lhs rhs : T.Term dom cod)

/-- The equation is true under the given interpretation: its two sides evaluate to equal
morphisms. -/
def Equation.Holds (E : S.Equation) (I : S.Interpretation C) : Prop :=
  Term.eval I E.lhs = Term.eval I E.rhs

namespace Interpretation

variable {D : Type u₂}
variable [Category.{v₂} D] [MonoidalCategory D]

/-- Evaluating a word in `C` and then applying a monoidal functor `Φ` agrees, up to the canonical
isomorphism assembled from the structure maps of `Φ`, with applying `Φ` to the variables first and
then evaluating the word in the target `D`. -/
def mapObjIso (I : S.Interpretation C)
    (Φ : C ⥤ D) [Φ.Monoidal] :
    (p : FreeMonoidalCategory S.Obj) → Φ.obj (projectObj I.obj p) ≅ projectObj (Φ.obj ∘ I.obj) p
  | .tensor p q =>
      (Functor.Monoidal.μIso Φ _ _).symm ≪≫ (mapObjIso I Φ p ⊗ᵢ mapObjIso I Φ q)
  | .unit =>
      (Functor.Monoidal.εIso Φ).symm
  | .of _ => Iso.refl _

/-- Transport of an interpretation along a monoidal functor: apply the functor to all chosen
objects and morphisms, correcting the latter by the comparison isomorphisms `mapObjIso`. -/
def map (i : S.Interpretation C)
    (F : C ⥤ D) [F.Monoidal] :
    S.Interpretation D where
  obj :=
    F.obj ∘ i.obj
  hom g :=
    (i.mapObjIso F (S.dom g)).inv ≫ F.map (i.hom g) ≫ (i.mapObjIso F (S.cod g)).hom

/-- The universal property saying that `C` is the free monoidal category on the signature, via the
interpretation `I`. Any interpretation in any monoidal category arises from `I` by transport along
a monoidal functor; and between any two monoidal functors giving the same interpretation there is
a unique monoidal isomorphism whose components at the object variables are identities. -/
def IsFree (I : S.Interpretation C) : Prop :=
  ∀ (E : Type u₂) [Category.{v₂} E] [MonoidalCategory E]
    (J : S.Interpretation E),
    (∃ Φ : C ⥤ E, ∃ _ : Φ.Monoidal, I.map Φ = J) ∧
      ∀ (Φ Ψ : C ⥤ E) (_ : Φ.Monoidal) (_ : Ψ.Monoidal)
        (hΦ : I.map Φ = J) (hΨ : I.map Ψ = J),
        ∃! θ : Φ ≅ Ψ, NatTrans.IsMonoidal θ.hom ∧
          ∀ v : S.Obj, θ.hom.app (I.obj v) =
            eqToHom (congrFun (congrArg Interpretation.obj (hΦ.trans hΨ.symm)) v)

end Interpretation

end MonoidalSignature

/-! ### Spacial categories -/

open MonoidalCategory in
/-- In a spacial monoidal category, scalars (endomorphisms of the unit) can cross strands: for
every object, placing a scalar to its right or to its left yields one and the same endomorphism
once the unit is absorbed by the unitors. -/
class IsSpacial (K : Type u₁) [Category.{v₁} K]
    [MonoidalCategory K] : Prop where
  /-- A scalar on the right of a strand equals the same scalar on its left. -/
  slide (A : K) (s : 𝟙_ K ⟶ 𝟙_ K) :
    (ρ_ A).inv ≫ A ◁ s ≫ (ρ_ A).hom = (λ_ A).inv ≫ s ▷ A ≫ (λ_ A).hom

end CategoryTheory
