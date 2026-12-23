import Mathlib.AlgebraicTopology.SimplicialCategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
import Mathlib.Combinatorics.Quiver.ReflQuiver

universe v u v' u'

open CategoryTheory Simplicial MonoidalCategory Opposite

namespace CategoryTheory

variable {D : Type u} [Category.{v} D]

def IsAtomicArrow {a b : D} (f : a ⟶ b) : Prop :=
  ∀ (c : D) (g : a ⟶ c) (k : c ⟶ b), g ≫ k = f →
    (∃ h : a = c, g = eqToHom h) ∨ ∃ h : c = b, k = eqToHom h

variable (D) in
def AtomicGraph : Type u := D

instance : Quiver (AtomicGraph D) where
  Hom a b :=
    { f : @Quiver.Hom D _ a b // IsAtomicArrow f ∧ ¬ ∃ h : a = b, f = @eqToHom D _ a b h }

def AtomicGraph.compose {a : AtomicGraph D} :
    ∀ {b : AtomicGraph D}, Quiver.Path a b → @Quiver.Hom D _ a b
  | _, .nil => 𝟙 _
  | _, .cons p f => compose p ≫ f.1

variable (D) in
def IsFreelyGenerated : Prop :=
  ∀ a b : AtomicGraph D, Function.Bijective (AtomicGraph.compose (a := a) (b := b))

namespace SimplicialCategory

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

abbrev NArrow (a b : C) (n : ℕ) : Type v := (sHom a b) _⦋n⦌

namespace NArrow

variable {a b : C} {n : ℕ}

noncomputable def dim (f : NArrow a b n) : ℕ := (SSet.exists_nonDegenerate _ f).choose

noncomputable def degeneracy (f : NArrow a b n) : ⦋n⦌ ⟶ ⦋f.dim⦌ :=
  (SSet.exists_nonDegenerate _ f).choose_spec.choose

noncomputable def nonDegenerateQuotient (f : NArrow a b n) : (sHom a b).nonDegenerate f.dim :=
  (SSet.exists_nonDegenerate _ f).choose_spec.choose_spec.choose_spec.choose

end NArrow

variable (C) in
def Level (_n : ℕ) : Type u := C

def Level.of (n : ℕ) (a : C) : Level C n := a

instance (n : ℕ) : Category.{v} (Level C n) where
  Hom a b := NArrow (C := C) a b n
  id a := (eId SSet (C := C) a).app (op ⦋n⦌) PUnit.unit
  comp {a b c} f g := (sHomComp (C := C) a b c).app (op ⦋n⦌) ⟨f, g⟩
  id_comp {a b} f :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (e_id_comp SSet (C := C) a b) (op ⦋n⦌)) f
  comp_id {a b} f :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (e_comp_id SSet (C := C) a b) (op ⦋n⦌)) f
  assoc {a b c d} f g h :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (e_assoc SSet (C := C) a b c d) (op ⦋n⦌))
      ((f, (g, h)) : NArrow (C := C) a b n × (NArrow (C := C) b c n × NArrow (C := C) c d n))

variable (C) in
structure IsSimplicialComputad : Prop where
  isFreelyGenerated (n : ℕ) : IsFreelyGenerated (Level C n)
  isAtomicArrow_map {n m : ℕ} (α : ⦋n⦌ ⟶ ⦋m⦌) [Epi α] {a b : C} (f : NArrow a b m) :
    IsAtomicArrow (D := Level C m) (a := Level.of m a) (b := Level.of m b) f →
      IsAtomicArrow (D := Level C n) (a := Level.of n a) (b := Level.of n b)
        ((sHom a b).map α.op f)

variable (C) in
class LocallyKan : Prop where
  kanComplex (a b : C) : SSet.KanComplex (sHom a b)

def IsHomotopyCommutative {A : Type u'} [Category.{v'} A] (F : A ⥤rq C) : Prop :=
  ∀ ⦃x y z : A⦄ (f : x ⟶ y) (g : y ⟶ z),
    SSet.π₀.mk (homEquiv' _ _ (F.map (f ≫ g))) = SSet.π₀.mk (homEquiv' _ _ (F.map f ≫ F.map g))

variable (C) in
structure HomotopyCommutativeDiagram (A : Type u') [Category.{v'} A] where
  toReflPrefunctor : A ⥤rq C
  isHomotopyCommutative : IsHomotopyCommutative toReflPrefunctor

end SimplicialCategory

variable (D) in
def DiscreteSimplicial : Type u := D

instance : Category.{v} (DiscreteSimplicial D) := inferInstanceAs (Category D)

instance : SimplicialCategory (DiscreteSimplicial D) where
  Hom a b := (Functor.const SimplexCategoryᵒᵖ).obj (@Quiver.Hom D _ a b)
  id a := { app _ := TypeCat.ofHom fun _ ↦ @CategoryStruct.id D _ a, naturality _ _ _ := rfl }
  comp a b c := { app _ := TypeCat.ofHom fun p ↦ p.1 ≫ p.2, naturality _ _ _ := rfl }
  id_comp a b := by ext n x; exact @Category.id_comp D _ _ _ x
  comp_id a b := by ext n x; exact @Category.comp_id D _ _ _ x
  assoc a b c d := by ext n x; exact @Category.assoc D _ _ _ _ _ x.1 x.2.1 x.2.2
  homEquiv :=
    { toFun f := { app _ := TypeCat.ofHom fun _ ↦ f, naturality _ _ _ := rfl }
      invFun φ := φ.app (op ⦋0⦌) PUnit.unit
      left_inv _ := rfl
      right_inv φ := by
        ext n x
        exact (ConcreteCategory.congr_hom
          (φ.naturality (SimplexCategory.const n.unop ⦋0⦌ 0).op) PUnit.unit).symm }
  homEquiv_id _ := rfl
  homEquiv_comp _ _ := rfl

end CategoryTheory
