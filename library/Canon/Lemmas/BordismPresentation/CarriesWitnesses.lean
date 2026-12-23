/-
Small models on which the predicate of carrying one model to another is tested.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Eval
import Canon.Lemmas.Bicategory.ConnectedIntegerModel
import Canon.Lemmas.Bicategory.LocallyDiscreteSymMon
import Mathlib.Algebra.Group.PUnit

/-!
# Models with two objects and homs a commutative monoid

`TwoObject G` has two objects and the monoid `G` as every hom set; composition and tensor of
morphisms are addition.  Seen as a symmetric monoidal bicategory `twoObjectBicat G` it has models
of the presentation `arrow` of one object and one loop which differ only on the object, or only
on the loop.

* `twoObjectBicat G`: the symmetric monoidal bicategory.
* `arrow`: the presentation with one generating object and one generating loop on it.
* `arrowModel G o k`: the model sending the object to `o` and the loop to `k`.
* `collapseHom`, `shiftHom`: the homomorphisms sending both objects to the first, to the second.
* `cellModel n`: the model, in the connected integer bicategory, of the presentation `cell` of one
  2-morphism on the identity of the unit, sending it to the value `n`.
* `heq_of_as`, `heq₂`: heterogeneous equality of cells of `twoObjectBicat G`.
-/

open CategoryTheory Bicategory MonoidalCategory

namespace BordismPresentation.CarriesWitnesses

/-- The objects of the category with two objects in which every hom set is `G`. -/
structure TwoObject (G : Type) where
  /-- Which of the two objects. -/
  second : Bool

variable (G : Type) [AddCommMonoid G]

instance : Category.{0} (TwoObject G) where
  Hom _ _ := G
  id _ := (0 : G)
  comp f g := ((show G from f) + (show G from g) : G)
  id_comp f := zero_add (show G from f)
  comp_id f := add_zero (show G from f)
  assoc f g h := add_assoc (show G from f) (show G from g) (show G from h)

/-- The canonical isomorphism between two objects, the morphism `0`. -/
def TwoObject.iso (a b : TwoObject G) : a ≅ b :=
  ⟨(0 : G), (0 : G), zero_add (0 : G), zero_add (0 : G)⟩

instance : MonoidalCategoryStruct (TwoObject G) where
  tensorObj a b := ⟨a.second || b.second⟩
  whiskerLeft _ _ _ f := f
  whiskerRight f _ := f
  tensorHom f g := ((show G from f) + (show G from g) : G)
  tensorUnit := ⟨false⟩
  associator _ _ _ := TwoObject.iso G _ _
  leftUnitor _ := TwoObject.iso G _ _
  rightUnitor _ := TwoObject.iso G _ _

instance : MonoidalCategory (TwoObject G) where
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := zero_add (0 : G)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ :=
    add_add_add_comm (show G from f₁) (show G from f₂) (show G from g₁) (show G from g₂)
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality f₁ f₂ f₃ := by
    change (show G from f₁) + (show G from f₂) + (show G from f₃) + 0 =
      0 + ((show G from f₁) + ((show G from f₂) + (show G from f₃)))
    rw [add_zero, zero_add, add_assoc]
  leftUnitor_naturality f := (add_zero (show G from f)).trans (zero_add (show G from f)).symm
  rightUnitor_naturality f := (add_zero (show G from f)).trans (zero_add (show G from f)).symm
  pentagon _ _ _ _ := by
    change (0 : G) + (0 + 0) = 0 + 0
    simp
  triangle _ _ := zero_add (0 : G)

instance : SymmetricCategory (TwoObject G) where
  braiding _ _ := TwoObject.iso G _ _
  braiding_naturality_right _ _ _ f :=
    (add_zero (show G from f)).trans (zero_add (show G from f)).symm
  braiding_naturality_left f _ :=
    (add_zero (show G from f)).trans (zero_add (show G from f)).symm
  hexagon_forward _ _ _ := rfl
  hexagon_reverse _ _ _ := rfl
  symmetry _ _ := zero_add (0 : G)

/-- `TwoObject G` as a symmetric monoidal bicategory with only identity 2-cells. -/
def twoObjectBicat : SymMonBicat.{0, 0, 0} :=
  LocallyDiscrete.symMonBicat (TwoObject G)

/-- The generating 1-morphisms of `arrow`: one loop on the generating object. -/
inductive Loop : FreeMonoidalCategory PUnit.{1} → FreeMonoidalCategory PUnit.{1} → Type
  /-- The loop. -/
  | loop : Loop (.of PUnit.unit) (.of PUnit.unit)

/-- The presentation with one object, one loop on it, no 2-morphism and no relation. -/
def arrow : SymmetricMonoidalPresentation.{0} where
  gen₀ := PUnit
  gen₁ := Loop
  gen₂ := fun _ _ => PEmpty
  rel := fun _ _ => False

/-- The model of `arrow` in `twoObjectBicat G` with object `o` and loop `k`. -/
def arrowModel (o : Bool) (k : G) : arrow.Model (twoObjectBicat G) where
  obj _ := ⟨⟨o⟩⟩
  hom x := match x with | .loop => ⟨k⟩
  hom₂ e := PEmpty.elim e
  rel_eq _ _ h := h.elim

/-- The loop of `arrow` as a binary sentence. -/
def loopSentence :
    BinarySentence arrow.gen₁ (.of PUnit.unit) (.of PUnit.unit) :=
  .word (.gen .loop)

variable {G}

/-- A 1-cell of `twoObjectBicat G` is heterogeneously equal to another, whatever their ends,
when their values in `G` are equal. -/
theorem heq_of_as {a b a' b' : (twoObjectBicat G).carrier} (f : a ⟶ b) (g : a' ⟶ b')
    (h : (f.as : G) = g.as) : f ≍ g :=
  heq_of_eq (show (f : Discrete G) = g from Discrete.ext h)

/-- Two parallel pairs of 1-cells which both have a 2-cell between them have heterogeneously
equal 2-cells. -/
theorem heq₂ {a b a' b' : (twoObjectBicat G).carrier} {f g : a ⟶ b} {f' g' : a' ⟶ b'}
    (x : f ⟶ g) (y : f' ⟶ g') : x ≍ y := by
  have h : ((f.as : G) = g.as) = ((f'.as : G) = g'.as) :=
    propext ⟨fun _ => y.down.down, fun _ => x.down.down⟩
  have ht : ULift.{0} (PLift ((f.as : G) = g.as)) = ULift.{0} (PLift ((f'.as : G) = g'.as)) := by
    rw [h]
  exact @Subsingleton.helim (ULift.{0} (PLift ((f.as : G) = g.as)))
    (ULift.{0} (PLift ((f'.as : G) = g'.as))) _ ht x y

/-- The endofunctor of the category over the trivial monoid which is constant at the first
object. -/
def collapse : TwoObject PUnit.{1} ⥤ TwoObject PUnit.{1} where
  obj _ := ⟨false⟩
  map f := f

/-- Hom sets over the trivial monoid have at most one element. -/
instance (a b : TwoObject PUnit.{1}) : Subsingleton (a ⟶ b) :=
  inferInstanceAs (Subsingleton PUnit.{1})

instance : collapse.Braided where
  toMonoidal :=
    Functor.CoreMonoidal.toMonoidal
      { εIso := TwoObject.iso _ _ _
        μIso := fun _ _ => TwoObject.iso _ _ _
        μIso_hom_natural_left := fun _ _ => Subsingleton.elim _ _
        μIso_hom_natural_right := fun _ _ => Subsingleton.elim _ _
        associativity := fun _ _ _ => Subsingleton.elim _ _
        left_unitality := fun _ => Subsingleton.elim _ _
        right_unitality := fun _ => Subsingleton.elim _ _ }
  braided _ _ := Subsingleton.elim _ _

/-- The homomorphism of two-object bicategories which sends both objects to the first. -/
def collapseHom :
    SymmetricMonoidalHomomorphism (twoObjectBicat PUnit.{1}) (twoObjectBicat PUnit.{1}) :=
  LocallyDiscrete.symmetricMonoidalHomomorphism collapse

/-- The endofunctor of the category over the trivial monoid which is constant at the second
object. -/
def shift : TwoObject PUnit.{1} ⥤ TwoObject PUnit.{1} where
  obj _ := ⟨true⟩
  map f := f

instance : shift.Braided where
  toMonoidal :=
    Functor.CoreMonoidal.toMonoidal
      { εIso := TwoObject.iso _ _ _
        μIso := fun _ _ => TwoObject.iso _ _ _
        μIso_hom_natural_left := fun _ _ => Subsingleton.elim _ _
        μIso_hom_natural_right := fun _ _ => Subsingleton.elim _ _
        associativity := fun _ _ _ => Subsingleton.elim _ _
        left_unitality := fun _ => Subsingleton.elim _ _
        right_unitality := fun _ => Subsingleton.elim _ _ }
  braided _ _ := Subsingleton.elim _ _

/-- The homomorphism of two-object bicategories which sends both objects to the second, the unit
to an object equivalent but not equal to it. -/
def shiftHom :
    SymmetricMonoidalHomomorphism (twoObjectBicat PUnit.{1}) (twoObjectBicat PUnit.{1}) :=
  LocallyDiscrete.symmetricMonoidalHomomorphism shift

/-- In the model on the first object every binary word has the first object as its value. -/
theorem word_false : ∀ a : FreeMonoidalCategory arrow.gen₀,
    (arrowModel PUnit.{1} false 0).word a = ⟨⟨false⟩⟩
  | .of _ => rfl
  | .unit => rfl
  | .tensor a b =>
    congrArg₂ (fun x y => (twoObjectBicat PUnit.{1}).monoidal.tensorObj x y) (word_false a)
      (word_false b)

/-- The generating 2-morphism of `cell`, on the identity sentence of the unit word. -/
inductive Cell : {a b : FreeMonoidalCategory PEmpty.{1}} →
    BinarySentence (fun _ _ : FreeMonoidalCategory PEmpty.{1} => PEmpty.{1}) a b →
    BinarySentence (fun _ _ : FreeMonoidalCategory PEmpty.{1} => PEmpty.{1}) a b → Type
  /-- The 2-morphism. -/
  | cell : Cell (.word (.sym (.id .unit))) (.word (.sym (.id .unit)))

/-- The presentation with one 2-morphism on the identity of the unit and no relation. -/
def cell : SymmetricMonoidalPresentation.{0} where
  gen₀ := PEmpty
  gen₁ := fun _ _ => PEmpty
  gen₂ := Cell
  rel := fun _ _ => False

open ConnectedIntegerModel in
/-- The connected integer bicategory with its symmetric monoidal structure. -/
def integerBicat : SymMonBicat.{0, 0, 0} where
  carrier := KObj
  monoidal := kM
  sylleptic := kSm.toSyllepticMonoidalBicategory
  isSymmetric := kSm.symmetric

open ConnectedIntegerModel in
/-- The model of `cell` giving the 2-morphism the value `n`. -/
def cellModel (n : ℤ) : cell.Model integerBicat where
  obj := PEmpty.elim
  hom x := PEmpty.elim x
  hom₂ x := match x with | .cell => (isoOfInt rfl n).hom
  rel_eq _ _ h := h.elim

end BordismPresentation.CarriesWitnesses
