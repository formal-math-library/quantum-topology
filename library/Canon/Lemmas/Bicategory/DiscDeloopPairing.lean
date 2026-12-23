/-
Syllepses on the delooping of a monoid with an abelian group of 2-cells, from pairings.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Defs.MonoidalBicategory
import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric
import Canon.Lemmas.Bicategory.DiscDeloop
import Mathlib.Algebra.Group.Hom.Defs

/-!
# Sylleptic and symmetric structures of pairings on `DiscDeloop G A`

For a commutative monoid `G` and an abelian group `A`, the bicategory `DiscDeloop G A` with the
sum as tensor product, all coherence cells zero, and the braiding `a + b = b + a` is a braided
monoidal bicategory. A pairing `v : G →+ G →+ A` is then a syllepsis, with components `v a b`,
and it satisfies the symmetry axiom exactly when `v a b = v b a` for all `a`, `b`.

* `DiscDeloop.strictMonoidal G A`: the monoidal bicategory with zero cells.
* `DiscDeloop.syllepticOfPairing v`: the sylleptic structure of the pairing `v`.
* `DiscDeloop.symmetric_syllepticOfPairing_iff`: it is symmetric exactly when `v` is.
* `DiscDeloop.not_symmetric_upperPairing`: a sylleptic structure without the symmetry axiom.
-/

universe u w

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.DiscDeloop

open TensorAssociator TensorUnit

variable (G : Type u) (A : Type w) [AddCommMonoid G] [AddCommGroup A]

/-- The monoidal bicategory `DiscDeloop G A` with zero pentagonator and zero 2-unitors. -/
def strictMonoidal : MonoidalBicategory (DiscDeloop G A) where
  toTensorAssociator := tensorAssociator G A
  pentagonator := pentagonator A fun _ _ _ _ => 0
  associahedron := (associahedron_iff _).2 fun _ _ _ _ _ => rfl
  tensorUnit := tensorUnit G A
  twoUnitors := twoUnitors A (fun _ _ => 0) (fun _ _ => 0) fun _ _ => 0
  unitPrism₂ := fun _ _ _ => val_injective (by simp [bicategoricalComp])
  unitPrism₃ := fun _ _ _ => val_injective (by simp [bicategoricalComp])

/-- The braiding of `DiscDeloop G A`: the 1-cells of the equations `a + b = b + a`, with zero
naturality cells. -/
def braiding : Braiding (tensorAssociator G A) :=
  equivOfEq _ _ (fun _ => DiscDeloop.ext (add_comm _ _))
    (fun η => add_comm (val A η.1) (val A η.2))
    (fun _ => by
      show (0 : A) = 0 + 0 + 0
      simp)
    fun _ _ => by
      show (0 : A) = 0 + 0 + 0
      simp

variable {G A}

/-- The naturality cells of the braiding of `DiscDeloop G A` are zero. -/
@[simp] theorem val_bNat_hom {X X' Y Y' : DiscDeloop G A} (f : X ⟶ X') (g : Y ⟶ Y') :
    val A ((braiding G A).bNat f g).hom = 0 := rfl

/-- The naturality cells of the inverse braiding of `DiscDeloop G A` are zero. -/
@[simp] theorem val_bInvNat_hom {X X' Y Y' : DiscDeloop G A} (f : X ⟶ X') (g : Y ⟶ Y') :
    val A ((braiding G A).bInvNat f g).hom = 0 := rfl

/-- The naturality cells of the inverse associator of `DiscDeloop G A` are zero. -/
@[simp] theorem val_assocInvNat_hom {X X' Y Y' Z Z' : DiscDeloop G A} (f : X ⟶ X') (g : Y ⟶ Y')
    (h : Z ⟶ Z') : val A ((tensorAssociator G A).assocInvNat f g h).hom = 0 := rfl

/-- The unit cell of the associator of `DiscDeloop G A` is zero. -/
@[simp] theorem val_assocUnitIso_hom (X Y Z : DiscDeloop G A) :
    val A ((tensorAssociator G A).assocUnitIso X Y Z).hom = 0 :=
  rfl

/-- The counit cell of the associator of `DiscDeloop G A` is zero. -/
@[simp] theorem val_assocCounitIso_hom (X Y Z : DiscDeloop G A) :
    val A ((tensorAssociator G A).assocCounitIso X Y Z).hom = 0 := by
  simp [assocCounitIso, tensorAssociator, equivOfEq, Equivalence.mkOfAdjointifyCounit,
    adjointifyCounit, bicategoricalIsoComp]

/-- The counit cell of the braiding of `DiscDeloop G A` is zero. -/
@[simp] theorem val_bCounitIso_hom (X Y : DiscDeloop G A) :
    val A ((braiding G A).bCounitIso X Y).hom = 0 := by
  simp [Braiding.bCounitIso, braiding, equivOfEq, Equivalence.mkOfAdjointifyCounit,
    adjointifyCounit, bicategoricalIsoComp]

section Adjunctions

section Plain

omit [AddCommMonoid G]

variable {a b c : DiscDeloop G A}

/-- The conjugate of a 2-cell adds the unit and the counit of the two adjunctions to it. -/
@[simp] theorem val_conjugateEquiv {l₁ l₂ : a ⟶ b} {r₁ r₂ : b ⟶ a} (adj₁ : l₁ ⊣ r₁)
    (adj₂ : l₂ ⊣ r₂) (α : l₂ ⟶ l₁) :
    val A (conjugateEquiv adj₁ adj₂ α) = val A adj₂.unit + val A α + val A adj₁.counit := by
  simp [conjugateEquiv_apply', add_assoc]

/-- The unit of an identity adjunction is zero. -/
@[simp] theorem val_id_unit : val A (Adjunction.id a).unit = 0 := by
  simp [Adjunction.id]

/-- The counit of an identity adjunction is zero. -/
@[simp] theorem val_id_counit : val A (Adjunction.id a).counit = 0 := by
  simp [Adjunction.id]

/-- The unit of a composite adjunction is the sum of the units. -/
@[simp] theorem val_adjunctionComp_unit {f₁ : a ⟶ b} {g₁ : b ⟶ a} {f₂ : b ⟶ c} {g₂ : c ⟶ b}
    (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂) :
    val A (adj₁.comp adj₂).unit = val A adj₁.unit + val A adj₂.unit := by
  simp [Adjunction.comp, Adjunction.compUnit, bicategoricalComp]

/-- The counit of a composite adjunction is the sum of the counits. -/
@[simp] theorem val_adjunctionComp_counit {f₁ : a ⟶ b} {g₁ : b ⟶ a} {f₂ : b ⟶ c} {g₂ : c ⟶ b}
    (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂) :
    val A (adj₁.comp adj₂).counit = val A adj₂.counit + val A adj₁.counit := by
  simp [Adjunction.comp, Adjunction.compCounit, bicategoricalComp, add_comm]

end Plain

variable {X X' Y Y' : DiscDeloop G A}

/-- The unit of a tensor of adjunctions is the sum of the units. -/
@[simp] theorem val_tensorAdjunction_unit {f : X ⟶ X'} {g : X' ⟶ X} {f' : Y ⟶ Y'}
    {g' : Y' ⟶ Y} (adj : f ⊣ g) (adj' : f' ⊣ g') :
    val A ((tensorAssociator G A).tensorAdjunction adj adj').unit =
      val A adj.unit + val A adj'.unit := by
  show -(0 : A) + ((val A adj.unit + val A adj'.unit) + 0) = _
  simp

/-- The counit of a tensor of adjunctions is the sum of the counits. -/
@[simp] theorem val_tensorAdjunction_counit {f : X ⟶ X'} {g : X' ⟶ X} {f' : Y ⟶ Y'}
    {g' : Y' ⟶ Y} (adj : f ⊣ g) (adj' : f' ⊣ g') :
    val A ((tensorAssociator G A).tensorAdjunction adj adj').counit =
      val A adj.counit + val A adj'.counit := by
  show -(0 : A) + ((val A adj.counit + val A adj'.counit) + 0) = _
  simp

/-- The unit of the associator adjunction is zero. -/
@[simp] theorem val_assocAdjunction_unit (X Y Z : DiscDeloop G A) :
    val A ((tensorAssociator G A).assocAdjunction X Y Z).unit = 0 :=
  val_assocUnitIso_hom X Y Z

/-- The counit of the associator adjunction is zero. -/
@[simp] theorem val_assocAdjunction_counit (X Y Z : DiscDeloop G A) :
    val A ((tensorAssociator G A).assocAdjunction X Y Z).counit = 0 :=
  val_assocCounitIso_hom X Y Z

/-- The unit of the inverse associator adjunction is zero. -/
@[simp] theorem val_assocInvAdjunction_unit (X Y Z : DiscDeloop G A) :
    val A ((tensorAssociator G A).assocInvAdjunction X Y Z).unit = 0 :=
  (val_inv _).trans (by simp)

/-- The counit of the inverse associator adjunction is zero. -/
@[simp] theorem val_assocInvAdjunction_counit (X Y Z : DiscDeloop G A) :
    val A ((tensorAssociator G A).assocInvAdjunction X Y Z).counit = 0 :=
  (val_inv _).trans (by simp)

/-- The unit of the braiding adjunction is zero. -/
@[simp] theorem val_bAdjunction_unit (X Y : DiscDeloop G A) :
    val A ((braiding G A).bAdjunction X Y).unit = 0 :=
  rfl

/-- The counit of the braiding adjunction is zero. -/
@[simp] theorem val_bAdjunction_counit (X Y : DiscDeloop G A) :
    val A ((braiding G A).bAdjunction X Y).counit = 0 :=
  val_bCounitIso_hom X Y

end Adjunctions

variable (G A) in
/-- The hexagonators `R = 0` and `S = 0` on the braiding of `DiscDeloop G A`. -/
def hexagonators : Hexagonators (braiding G A) where
  hexR _ _ _ := isoOf 0
  hexR_naturality _ _ _ := val_injective (by simp)
  hexS _ _ _ := isoOf 0
  hexS_naturality _ _ _ := val_injective (by simp)

/-- The first hexagonator of `DiscDeloop G A` is zero. -/
@[simp] theorem val_hexR_hom (X Y Z : DiscDeloop G A) :
    val A ((hexagonators G A).hexR X Y Z).hom = 0 := rfl

/-- The second hexagonator of `DiscDeloop G A` is zero. -/
@[simp] theorem val_hexS_hom (X Y Z : DiscDeloop G A) :
    val A ((hexagonators G A).hexS X Y Z).hom = 0 := rfl

section Cells

variable {a b c d b' c' : DiscDeloop G A} {x₁ : a ⟶ b} {x₂ : b ⟶ c} {x₃ : c ⟶ d}
  {y₁ : a ⟶ b'} {y₂ : b' ⟶ c'} {y₃ : c' ⟶ d}

/-- A 2-cell tensored with an object on the right keeps its value. -/
@[simp] theorem val_tensorRightIso3_hom (e : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂ ≫ y₃)
    (Z : DiscDeloop G A) :
    val A ((tensorAssociator G A).tensorRightIso3 e Z).hom = val A e.hom := by
  simp [tensorRightIso3]

/-- A 2-cell tensored with an object on the left keeps its value. -/
@[simp] theorem val_tensorLeftIso3_hom (X : DiscDeloop G A)
    (e : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂ ≫ y₃) :
    val A ((tensorAssociator G A).tensorLeftIso3 X e).hom = val A e.hom := by
  simp [tensorLeftIso3]

/-- The interchange cell of the tensor of `DiscDeloop G A` is zero. -/
@[simp] theorem val_tensorInterchange_hom (f : a ⟶ b) (g : c ⟶ d) :
    val A ((tensorAssociator G A).tensorInterchange f g).hom = 0 := by
  simp [tensorInterchange]

/-- An invertible unit cell tensored with an object on the left keeps its value. -/
@[simp] theorem val_whiskerTensorLeft_hom (X : DiscDeloop G A) {f : a ⟶ b} {g : b ⟶ a}
    (e : 𝟙 a ≅ f ≫ g) :
    val A ((tensorAssociator G A).whiskerTensorLeft X e).hom = val A e.hom := by
  simp [whiskerTensorLeft]

/-- An invertible unit cell tensored with an object on the right keeps its value. -/
@[simp] theorem val_whiskerTensorRight_hom {f : a ⟶ b} {g : b ⟶ a} (e : 𝟙 a ≅ f ≫ g)
    (Z : DiscDeloop G A) :
    val A ((tensorAssociator G A).whiskerTensorRight e Z).hom = val A e.hom := by
  simp [whiskerTensorRight]

variable (A) in
/-- The conjugate of the zero pentagonator is zero. -/
@[simp] theorem val_conjApp_hom (a b c d : DiscDeloop G A) :
    val A ((pentagonator A fun _ _ _ _ => 0).conjApp a b c d).hom = 0 := by
  simp [Pentagonator.conjApp, bicategoricalComp]

/-- The left mate of the zero pentagonator is zero. -/
@[simp] theorem val_leftMate (a b c d : DiscDeloop G A) :
    val A ((pentagonator A fun _ _ _ _ => 0).leftMate a b c d) = 0 := by
  simp [Pentagonator.leftMate, bicategoricalComp]

/-- The right mate of the zero pentagonator is zero. -/
@[simp] theorem val_rightMate (a b c d : DiscDeloop G A) :
    val A ((pentagonator A fun _ _ _ _ => 0).rightMate a b c d) = 0 := by
  simp [Pentagonator.rightMate, bicategoricalComp]
  simp [BicategoricalCoherence.iso]

/-- The bracketed form of the first hexagonator of `DiscDeloop G A` is zero. -/
@[simp] theorem val_hexR₁_hom (a b c : DiscDeloop G A) :
    val A ((hexagonators G A).hexR₁ a b c).hom = 0 := by
  simp [Hexagonators.hexR₁, bicategoricalIsoComp]
  simp [BicategoricalCoherence.iso]

end Cells

variable (G A) in
-- The pastings of the four shuffle axioms and the Breen polytope have many cells to evaluate.
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4000 in
/-- The braided monoidal bicategory `DiscDeloop G A` with all coherence cells zero. -/
def braided : BraidedMonoidalBicategory (tensorAssociator G A)
    (pentagonator A fun _ _ _ _ => 0) (strictMonoidal G A).associahedron (tensorUnit G A)
    (twoUnitors A (fun _ _ => 0) (fun _ _ => 0) fun _ _ => 0) where
  unitLaws := ⟨rfl, (strictMonoidal G A).unitPrism₂, (strictMonoidal G A).unitPrism₃⟩
  braiding := braiding G A
  hexagonators := hexagonators G A
  shuffleOneThree := fun _ _ _ _ => val_injective (by
    simp [Hexagonators.shuffleOneThreeA, Hexagonators.shuffleOneThreeB, bicategoricalComp])
  shuffleThreeOne := fun _ _ _ _ => val_injective (by
    simp [Hexagonators.shuffleThreeOneA, Hexagonators.shuffleThreeOneB, bicategoricalComp])
  shuffleTwoTwo := fun _ _ _ _ => val_injective (by
    simp [Hexagonators.shuffleTwoTwoA, Hexagonators.shuffleTwoTwoB, bicategoricalComp]
    simp [BicategoricalCoherence.iso])
  breenPolytope := fun _ _ _ => val_injective (by
    simp [Hexagonators.breenA, Hexagonators.breenB, bicategoricalComp]
    simp [BicategoricalCoherence.iso])

/-- The syllepsis with components `v a b`, for any function `v`. -/
def syllepsis (v : G → G → A) : Syllepsis (braiding G A) where
  app X Y := isoOf (v X.pt Y.pt)
  naturality f g := by
    obtain ⟨rfl⟩ := f
    obtain ⟨rfl⟩ := g
    apply val_injective
    simp

/-- The component of `syllepsis v` at two objects is the value of `v` at their elements. -/
@[simp] theorem val_syllepsis_app_hom (v : G → G → A) (X Y : DiscDeloop G A) :
    val A ((syllepsis v).app X Y).hom = v X.pt Y.pt := rfl

/-- The sylleptic monoidal bicategory of a pairing `v`: zero cells and syllepsis `v a b`. -/
def syllepticOfPairing (v : G →+ G →+ A) :
    SyllepticMonoidalBicategory (tensorAssociator G A) (pentagonator A fun _ _ _ _ => 0)
      (strictMonoidal G A).associahedron (tensorUnit G A)
      (twoUnitors A (fun _ _ => 0) (fun _ _ => 0) fun _ _ => 0) where
  toBraidedMonoidalBicategory := braided G A
  syllepsis := syllepsis fun a b => v a b
  compatR := fun _ _ _ => val_injective (by
    simp [Syllepsis.compatRSide, Hexagonators.hexSConj, bicategoricalComp]
    simp [braided]
    abel)
  compatS := fun _ _ _ => val_injective (by
    simp [Syllepsis.compatSSide, Hexagonators.hexRConj, bicategoricalComp]
    simp [braided])

/-- The symmetry axiom for the syllepsis of a pairing says that the pairing is symmetric. -/
theorem symmetric_syllepticOfPairing_iff (v : G →+ G →+ A) :
    (syllepticOfPairing v).syllepsis.Symmetric ↔ ∀ a b, v a b = v b a := by
  constructor
  · intro h a b
    have h' := congrArg (val A) (h ⟨a⟩ ⟨b⟩)
    simp [Syllepsis.fullTwistIso, leftZigzag, bicategoricalComp] at h'
    simp [syllepticOfPairing, braided] at h'
    exact (neg_add_eq_zero.1 h')
  · intro h X Y
    apply val_injective
    simp [Syllepsis.fullTwistIso, leftZigzag, bicategoricalComp]
    simp [syllepticOfPairing, braided, h X.pt Y.pt]

/-- The symmetric monoidal structure of a symmetric pairing. -/
def symmetricOfPairing (v : G →+ G →+ A) (h : ∀ a b, v a b = v b a) :
    SymmetricMonoidalBicategory (strictMonoidal G A).toTensorAssociator
      (strictMonoidal G A).pentagonator (strictMonoidal G A).associahedron
      (strictMonoidal G A).tensorUnit (strictMonoidal G A).twoUnitors where
  toSyllepticMonoidalBicategory := syllepticOfPairing v
  symmetric := (symmetric_syllepticOfPairing_iff v).2 h

variable (G A) in
/-- The identity of `DiscDeloop G A` compares the tensor product with itself by identities. -/
def idComparison : Bicategory.Equivalence
    (((Pseudofunctor.id (DiscDeloop G A)).prod (Pseudofunctor.id (DiscDeloop G A))).comp
      (tensorAssociator G A).tensor)
    ((tensorAssociator G A).tensor.comp (Pseudofunctor.id (DiscDeloop G A))) :=
  equivOfEq _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => by
      show ((0 : A) + 0) + 0 = 0 + 0
      simp) fun _ _ => by
      show ((0 : A) + 0) + 0 = 0 + 0
      simp

/-- A pairing on `ℤ × ℤ` that is not symmetric: `(a, b) ↦ a₁ b₂`. -/
def upperPairing : ℤ × ℤ →+ ℤ × ℤ →+ ℤ where
  toFun a :=
    { toFun := fun b => a.1 * b.2
      map_zero' := mul_zero a.1
      map_add' := fun b c => mul_add a.1 b.2 c.2 }
  map_zero' := AddMonoidHom.ext fun b => zero_mul b.2
  map_add' a a' := AddMonoidHom.ext fun b => add_mul a.1 a'.1 b.2

/-- A sylleptic monoidal bicategory need not be symmetric: the syllepsis of `upperPairing`
fails the symmetry axiom at `(1, 0)` and `(0, 1)`. -/
theorem not_symmetric_upperPairing :
    ¬ (syllepticOfPairing upperPairing).syllepsis.Symmetric := fun h =>
  one_ne_zero ((symmetric_syllepticOfPairing_iff upperPairing).1 h (1, 0) (0, 1))

end CategoryTheory.Bicategory.DiscDeloop
