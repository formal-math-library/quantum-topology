/-
An action of a group on a category in which no element acts by the identity functor.
-/
import Canon.CategoryTheory.Monoidal.TensorCategory.GrCategory
import Mathlib.CategoryTheory.CodiscreteCategory

/-!
# An action by a functor that moves every object

On the codiscrete category of `Bool`, in which any two objects are isomorphic by a unique
isomorphism, the functor `notFunctor` exchanging the two objects is an autoequivalence that is
isomorphic to the identity functor without being equal to it. Letting every element of a group
`G` act by this functor gives an action `CategoryTheory.CategoryAction.codiscreteNot G`, as a
monoidal functor to the autoequivalences, in which even the unit element moves both objects.
-/

universe w

namespace CategoryTheory.CategoryAction

open MonoidalCategory

/-- The endofunctor of the codiscrete category of `Bool` that exchanges the two objects. -/
def notFunctor : Codiscrete Bool ⥤ Codiscrete Bool :=
  Codiscrete.functorOfFun not

/-- The functor exchanging the two objects of the codiscrete category of `Bool` is an equivalence.
-/
instance : notFunctor.IsEquivalence where
  faithful := ⟨fun _ => Subsingleton.elim _ _⟩
  full := ⟨fun _ => ⟨default, Subsingleton.elim _ _⟩⟩
  essSurj := ⟨fun Y => ⟨Codiscrete.mk (!Y.as), ⟨Codiscrete.iso _ _⟩⟩⟩

/-- The functor exchanging the two objects, as an autoequivalence. -/
def notAutoequivalence : Autoequivalences (Codiscrete Bool) :=
  ⟨⟨MonoidalOpposite.mop notFunctor, inferInstanceAs notFunctor.IsEquivalence⟩⟩

/-- Two morphisms between autoequivalences of a codiscrete category are equal. -/
instance subsingleton_hom_codiscrete (F F' : Autoequivalences (Codiscrete Bool)) :
    Subsingleton (F ⟶ F') :=
  ⟨fun _ _ => Core.hom_ext (ObjectProperty.hom_ext _
    (MonoidalOpposite.hom_ext (NatTrans.ext (funext fun _ => Subsingleton.elim _ _))))⟩

/-- Any two autoequivalences of a codiscrete category are isomorphic. -/
def isoOfCodiscrete (F F' : Autoequivalences (Codiscrete Bool)) : F ≅ F' :=
  Core.isoMk (ObjectProperty.isoMk _ ((mopFunctor _).mapIso Codiscrete.natIso))

/-- The monoidal structure of the constant functor at `notAutoequivalence`. -/
def notCoreMonoidal (G : Type w) [Group G] :
    ((Functor.const (Discrete G)).obj notAutoequivalence).CoreMonoidal where
  εIso := isoOfCodiscrete _ _
  μIso _ _ := isoOfCodiscrete _ _
  μIso_hom_natural_left _ _ := Subsingleton.elim _ _
  μIso_hom_natural_right _ _ := Subsingleton.elim _ _
  associativity _ _ _ := Subsingleton.elim _ _
  left_unitality _ := Subsingleton.elim _ _
  right_unitality _ := Subsingleton.elim _ _

/-- The action of `G` on the codiscrete category of `Bool` in which every element acts by the
functor exchanging the two objects. -/
def codiscreteNot (G : Type w) [Group G] : CategoryAction G (Codiscrete Bool) where
  functor := (Functor.const (Discrete G)).obj notAutoequivalence
  monoidal := (notCoreMonoidal G).toMonoidal

/-- In this action every element acts by the autoequivalence exchanging the two objects. -/
theorem codiscreteNot_functor_obj (G : Type w) [Group G] (g : Discrete G) :
    (codiscreteNot G).functor.obj g = notAutoequivalence :=
  rfl

end CategoryTheory.CategoryAction
