/-
The unbiased semistrict symmetric monoidal bicategory with one object, one 1-cell and one 2-cell.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Eval
import Canon.CategoryTheory.Bicategory.Monoidal.Semistrict
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete

/-!
# The point

The strict 2-category with one object, one 1-cell and one 2-cell carries exactly one structure of
every kind, because any two of its cells are equal.

* `ComplementaryLemmas.UnbiasedPoint.Point.symMonBicat`: it as a symmetric monoidal bicategory.
* `ComplementaryLemmas.UnbiasedPoint.Point.unbiased`: its unbiased semistrict operations.
* `ComplementaryLemmas.UnbiasedPoint.Point.model P`: the model of a presentation `P` in it.
-/

universe u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace ComplementaryLemmas.UnbiasedPoint

/-- The bicategory with one object, one 1-cell and one 2-cell. -/
abbrev Point : Type u := LocallyDiscrete (Discrete PUnit.{u + 1})

instance : Subsingleton Point.{u} := ⟨fun ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ => rfl⟩

namespace Point

instance subsingleton₁ (a b : Point.{u}) : Subsingleton (a ⟶ b) :=
  ⟨fun ⟨⟨⟨_⟩⟩⟩ ⟨⟨⟨_⟩⟩⟩ => rfl⟩

instance subsingleton₂ (a b : Point.{u}) (f g : a ⟶ b) : Subsingleton (f ⟶ g) := inferInstance

/-- Any two 1-cells agree. -/
theorem heq₁ {a b c d : Point.{u}} (f : a ⟶ b) (g : c ⟶ d) : f ≍ g := by
  obtain rfl := Subsingleton.elim a c
  obtain rfl := Subsingleton.elim b d
  exact heq_of_eq (Subsingleton.elim _ _)

/-- Any two 2-cells agree. -/
theorem heq₂ {a b c d : Point.{u}} {f g : a ⟶ b} {f' g' : c ⟶ d} (η : f ⟶ g) (θ : f' ⟶ g') :
    η ≍ θ := by
  obtain rfl := Subsingleton.elim a c
  obtain rfl := Subsingleton.elim b d
  obtain rfl := Subsingleton.elim f f'
  obtain rfl := Subsingleton.elim g g'
  exact heq_of_eq (Subsingleton.elim _ _)

/-- The 1-cell. -/
def hom (a b : Point.{u}) : a ⟶ b := ⟨⟨⟨Subsingleton.elim _ _⟩⟩⟩

/-- The 2-cell. -/
def iso {a b : Point.{u}} (f g : a ⟶ b) : f ≅ g := eqToIso (Subsingleton.elim f g)

variable {B : Type*} [Bicategory B]

/-- The transformation between two pseudofunctors to the point. -/
def trans (F G : B ⥤ᵖ Point.{u}) : F ⟶ G where
  app _ := hom _ _
  naturality _ := iso _ _
  naturality_naturality _ := Subsingleton.elim _ _
  naturality_id _ := Subsingleton.elim _ _
  naturality_comp _ _ := Subsingleton.elim _ _

/-- Two pseudofunctors to the point are equivalent. -/
def equiv (F G : B ⥤ᵖ Point.{u}) : F ≌ G :=
  Equivalence.mkOfAdjointifyCounit (f := trans F G) (g := trans G F)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => iso _ _) fun _ => Subsingleton.elim _ _)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => iso _ _) fun _ => Subsingleton.elim _ _)

/-- The monoidal bicategory. -/
def monoidal : MonoidalBicategory Point.{u} where
  tensor := (Bicategory.Prod.fst Point Point).toPseudofunctor
  associator := equiv _ _
  pentagonator := ⟨fun _ _ _ _ => iso _ _, fun _ _ _ _ => Subsingleton.elim _ _⟩
  associahedron _ _ _ _ _ := Subsingleton.elim _ _
  tensorUnit := ⟨⟨⟨PUnit.unit⟩⟩, equiv _ _, equiv _ _⟩
  twoUnitors := ⟨fun _ _ => iso _ _, fun _ _ => Subsingleton.elim _ _, fun _ _ => iso _ _,
    fun _ _ => Subsingleton.elim _ _, fun _ _ => iso _ _, fun _ _ => Subsingleton.elim _ _⟩
  unitPrism₂ _ _ _ := Subsingleton.elim _ _
  unitPrism₃ _ _ _ := Subsingleton.elim _ _

/-- The symmetric monoidal bicategory. -/
def symMonBicat : SymMonBicat.{u, u, u} where
  carrier := Point.{u}
  monoidal := monoidal
  sylleptic :=
    { unitLaws := ⟨rfl, monoidal.unitPrism₂, monoidal.unitPrism₃⟩
      braiding := equiv _ _
      hexagonators := ⟨fun _ _ _ => iso _ _, fun _ _ _ => Subsingleton.elim _ _,
        fun _ _ _ => iso _ _, fun _ _ _ => Subsingleton.elim _ _⟩
      shuffleOneThree _ _ _ _ := Subsingleton.elim _ _
      shuffleThreeOne _ _ _ _ := Subsingleton.elim _ _
      shuffleTwoTwo _ _ _ _ := Subsingleton.elim _ _
      breenPolytope _ _ _ := Subsingleton.elim _ _
      syllepsis := ⟨fun _ _ => iso _ _, fun _ _ => Subsingleton.elim _ _⟩
      compatR _ _ _ := Subsingleton.elim _ _
      compatS _ _ _ := Subsingleton.elim _ _ }
  isSymmetric _ _ := Subsingleton.elim _ _

/-- It is a Gray monoid. -/
theorem isGrayMonoid : IsGrayMonoid monoidal.{u}.toTensorAssociator monoidal.pentagonator
    monoidal.twoUnitors := by
  have h₁ {a b : Point.{u}} {f g : a ⟶ b} (e : f ≅ g) : ∃ p, e = eqToIso p :=
    ⟨Subsingleton.elim _ _, Iso.ext (Subsingleton.elim _ _)⟩
  have h₂ {a b : Point.{u}} {f g : a ⟶ b} (e : f ⟶ g) : ∃ p, e = eqToHom p :=
    ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  constructor <;> intros <;> first
    | exact ⟨fun _ => h₁ _, fun _ _ _ => h₁ _, fun _ _ _ => h₁ _⟩
    | exact Subsingleton.elim _ _
    | exact h₁ _
    | exact h₂ _

/-- The unbiased semistrict operations. -/
def unbiased : UnbiasedSemistrictSymmetricMonoidal monoidal.{u}.toTensorAssociator
    monoidal.pentagonator monoidal.twoUnitors where
  isGrayMonoid := isGrayMonoid
  braid _ _ := hom _ _
  braidNat _ _ _ _ := iso _ _
  braidNat_id _ _ := ⟨Subsingleton.elim _ _, Iso.ext (Subsingleton.elim _ _)⟩
  braidNat_comp _ _ _ _ _ _ := Subsingleton.elim _ _
  braidNat_naturality _ _ _ _ _ _ := Subsingleton.elim _ _
  X _ _ _ := iso _ _
  X_naturality _ _ _ _ _ := Subsingleton.elim _ _
  Xe _ := iso _ _
  Xe_naturality _ := Subsingleton.elim _ _
  X_assoc _ _ _ _ := heq₂ _ _
  X_right_unit _ _ := Subsingleton.elim _ _
  X_left_unit _ _ := Subsingleton.elim _ _
  braid_sum_left _ _ := heq₁ _ _
  braid_sum_right _ _ := heq₁ _ _
  braidNat_sum_left _ _ _ _ := heq₂ _ _
  braidNat_sum_right _ _ _ _ := heq₂ _ _
  X_sum_left _ _ _ := heq₂ _ _
  X_sum_right _ _ _ := heq₂ _ _
  braid_zero _ := ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  X_interchange _ _ _ _ _ _ _ _ _ _ _ := heq₂ _ _
  braid_blockComp _ _ _ := heq₁ _ _
  braidNat_blockComp _ _ _ _ _ := heq₂ _ _
  Xe_blockComp _ _ := heq₂ _ _
  X_blockComp _ _ _ _ := heq₂ _ _
  blockIso _ _ _ _ _ := iso _ _
  blockIso_zero _ _ _ _ _ := heq₂ _ _
  blockIso_succ _ _ _ _ _ _ _ _ _ := Subsingleton.elim _ _
  braidNat_braid _ _ _ _ _ _ _ _ _ _ _ _ _ := Subsingleton.elim _ _

instance : Subsingleton symMonBicat.{u}.carrier := inferInstanceAs (Subsingleton Point.{u})

instance (a b : symMonBicat.{u}.carrier) : Subsingleton (a ⟶ b) := subsingleton₁ a b

instance (a b : symMonBicat.{u}.carrier) (f g : a ⟶ b) : Subsingleton (f ⟶ g) :=
  subsingleton₂ a b f g

/-- The model of a presentation. -/
def model (P : SymmetricMonoidalPresentation.{u}) : P.Model symMonBicat.{u} where
  obj _ := symMonBicat.monoidal.tensorUnit.unit
  hom _ := hom _ _
  hom₂ _ := (iso _ _).hom
  rel_eq _ _ _ := Subsingleton.elim _ _

end Point

end ComplementaryLemmas.UnbiasedPoint
