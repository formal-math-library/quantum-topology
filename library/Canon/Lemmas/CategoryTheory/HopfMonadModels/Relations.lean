/-
Sets and relations, with the monad of the pair groupoid of the integers.
-/
import Mathlib.CategoryTheory.Monad.Basic
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Data.Int.Order.Units
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/-!
# Sets and relations

The rigid category of sets and relations, in which every set is its own dual, the monad
`ℤˣ × -` of a group with its antipode, the monad of the pair groupoid of the integers, two comultiplications that are those of matrix coefficients
in other coordinates, and a natural family that is inverse to the identity on one side only.

Used by the tests of `Canon.CategoryTheory.Monad.HopfMonad` and by their counter-proofs, so
nothing here imports that module.
-/

namespace CategoryTheory.Monad.HopfMonadSanity

open MonoidalCategory MonoidalCategoryStruct

/-- A set, as an object of the category of sets and relations. -/
structure RelObj where
  /-- The elements. -/
  carrier : Type

namespace RelObj

/-- A relation between two sets. -/
structure RelHom (X Y : RelObj) where
  /-- The relation. -/
  rel : X.carrier → Y.carrier → Prop

/-- Relations that hold of the same pairs are equal. -/
theorem hom_ext' {X Y : RelObj} {f g : RelHom X Y} (h : ∀ x y, f.rel x y ↔ g.rel x y) : f = g := by
  cases f; cases g
  congr
  exact funext fun x => funext fun y => propext (h x y)

instance : Category RelObj where
  Hom := RelHom
  id X := ⟨fun x y => x = y⟩
  comp f g := ⟨fun x z => ∃ y, f.rel x y ∧ g.rel y z⟩
  id_comp f := hom_ext' fun x y => ⟨fun ⟨_, e, h⟩ => e ▸ h, fun h => ⟨x, rfl, h⟩⟩
  comp_id f := hom_ext' fun x y => ⟨fun ⟨_, h, e⟩ => e ▸ h, fun h => ⟨y, h, rfl⟩⟩
  assoc f g h := hom_ext' fun x w =>
    ⟨fun ⟨z, ⟨y, hy, hz⟩, hw⟩ => ⟨y, hy, z, hz, hw⟩, fun ⟨y, hy, z, hz, hw⟩ => ⟨z, ⟨y, hy, hz⟩, hw⟩⟩

/-- Relations that hold of the same pairs are equal. -/
theorem hom_ext {X Y : RelObj} {f g : X ⟶ Y} (h : ∀ x y, f.rel x y ↔ g.rel x y) : f = g :=
  hom_ext' h

/-- A composite relation holds through an intermediate element. -/
theorem comp_rel {X Y Z : RelObj} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.carrier) (z : Z.carrier) :
    (f ≫ g).rel x z ↔ ∃ y, f.rel x y ∧ g.rel y z :=
  Iff.rfl

/-- The identity relation is equality. -/
theorem id_rel (X : RelObj) (x y : X.carrier) : (𝟙 X : X ⟶ X).rel x y ↔ x = y :=
  Iff.rfl

/-- The isomorphism given by a bijection. -/
def graphIso {X Y : RelObj} (e : X.carrier ≃ Y.carrier) : X ≅ Y where
  hom := ⟨fun x y => e x = y⟩
  inv := ⟨fun y x => e x = y⟩
  hom_inv_id := hom_ext fun x x' => by
    rw [comp_rel, id_rel]
    exact ⟨fun ⟨y, h, h'⟩ => e.injective (h.trans h'.symm), fun h => ⟨e x, rfl, h ▸ rfl⟩⟩
  inv_hom_id := hom_ext fun y y' => by
    rw [comp_rel, id_rel]
    exact ⟨fun ⟨_, h, h'⟩ => h.symm.trans h',
      fun h => ⟨e.symm y, e.apply_symm_apply y, h ▸ e.apply_symm_apply y⟩⟩

instance : MonoidalCategoryStruct RelObj where
  tensorObj X Y := ⟨X.carrier × Y.carrier⟩
  whiskerLeft X _ _ f := ⟨fun p q => p.1 = q.1 ∧ f.rel p.2 q.2⟩
  whiskerRight f Y := ⟨fun p q => f.rel p.1 q.1 ∧ p.2 = q.2⟩
  tensorHom f g := ⟨fun p q => f.rel p.1 q.1 ∧ g.rel p.2 q.2⟩
  tensorUnit := ⟨PUnit⟩
  associator X Y Z := graphIso (Equiv.prodAssoc X.carrier Y.carrier Z.carrier)
  leftUnitor X := graphIso (Equiv.punitProd X.carrier)
  rightUnitor X := graphIso (Equiv.prodPUnit X.carrier)

/-- Elements of a tensor product are pairs. -/
theorem forall_tensor {X Y : RelObj} {P : (X ⊗ Y).carrier → Prop} :
    (∀ p, P p) ↔ ∀ x y, P (x, y) :=
  Prod.forall

/-- Elements of a tensor product are pairs. -/
theorem exists_tensor {X Y : RelObj} {P : (X ⊗ Y).carrier → Prop} :
    (∃ p, P p) ↔ ∃ x y, P (x, y) :=
  Prod.exists

/-- Equality in a tensor product. -/
theorem tensor_eq {X Y : RelObj} (p q : (X ⊗ Y).carrier) : p = q ↔ p.1 = q.1 ∧ p.2 = q.2 :=
  Prod.ext_iff

/-- The unit has one element. -/
theorem exists_unit {P : (𝟙_ RelObj).carrier → Prop} : (∃ p, P p) ↔ P PUnit.unit :=
  ⟨fun ⟨⟨⟩, h⟩ => h, fun h => ⟨_, h⟩⟩

/-- The tensor product of relations. -/
theorem tensorHom_rel {X X' Y Y' : RelObj} (f : X ⟶ X') (g : Y ⟶ Y')
    (p : (X ⊗ Y).carrier) (q : (X' ⊗ Y').carrier) :
    (f ⊗ₘ g).rel p q ↔ f.rel p.1 q.1 ∧ g.rel p.2 q.2 := Iff.rfl

/-- Whiskering on the left. -/
theorem whiskerLeft_rel (X : RelObj) {Y Y' : RelObj} (g : Y ⟶ Y') (p : (X ⊗ Y).carrier)
    (q : (X ⊗ Y').carrier) : (X ◁ g).rel p q ↔ p.1 = q.1 ∧ g.rel p.2 q.2 := Iff.rfl

/-- Whiskering on the right. -/
theorem whiskerRight_rel {X X' : RelObj} (f : X ⟶ X') (Y : RelObj) (p : (X ⊗ Y).carrier)
    (q : (X' ⊗ Y).carrier) : (f ▷ Y).rel p q ↔ f.rel p.1 q.1 ∧ p.2 = q.2 := Iff.rfl

/-- The associator rebrackets. -/
theorem associator_hom_rel {X Y Z : RelObj} (p : ((X ⊗ Y) ⊗ Z).carrier)
    (q : (X ⊗ Y ⊗ Z).carrier) :
    (α_ X Y Z).hom.rel p q ↔ p.1.1 = q.1 ∧ p.1.2 = q.2.1 ∧ p.2 = q.2.2 := by
  obtain ⟨⟨x, y⟩, z⟩ := p
  exact ⟨fun h => by cases h; exact ⟨rfl, rfl, rfl⟩, fun ⟨a, b, c⟩ => by subst a b c; rfl⟩

/-- The inverse associator rebrackets. -/
theorem associator_inv_rel {X Y Z : RelObj} (p : (X ⊗ Y ⊗ Z).carrier)
    (q : ((X ⊗ Y) ⊗ Z).carrier) :
    (α_ X Y Z).inv.rel p q ↔ p.1 = q.1.1 ∧ p.2.1 = q.1.2 ∧ p.2.2 = q.2 := by
  obtain ⟨x, y, z⟩ := p
  exact ⟨fun h => by cases h; exact ⟨rfl, rfl, rfl⟩, fun ⟨a, b, c⟩ => by subst a b c; rfl⟩

/-- The left unitor forgets the point. -/
theorem leftUnitor_hom_rel {X : RelObj} (p : (𝟙_ RelObj ⊗ X).carrier) (y : X.carrier) :
    (λ_ X).hom.rel p y ↔ p.2 = y := Iff.rfl

/-- The inverse left unitor adds the point. -/
theorem leftUnitor_inv_rel {X : RelObj} (x : X.carrier) (q : (𝟙_ RelObj ⊗ X).carrier) :
    (λ_ X).inv.rel x q ↔ x = q.2 :=
  ⟨fun h => h.symm, fun h => h.symm⟩

/-- The right unitor forgets the point. -/
theorem rightUnitor_hom_rel {X : RelObj} (p : (X ⊗ 𝟙_ RelObj).carrier) (y : X.carrier) :
    (ρ_ X).hom.rel p y ↔ p.1 = y := Iff.rfl

/-- The inverse right unitor adds the point. -/
theorem rightUnitor_inv_rel {X : RelObj} (x : X.carrier) (q : (X ⊗ 𝟙_ RelObj).carrier) :
    (ρ_ X).inv.rel x q ↔ x = q.1 :=
  ⟨fun h => h.symm, fun h => h.symm⟩

instance : MonoidalCategory RelObj where
  tensorHom_def f g := hom_ext (forall_tensor.2 fun x y => forall_tensor.2 fun x' y' => by
    simp [comp_rel, exists_tensor, tensorHom_rel, whiskerLeft_rel, whiskerRight_rel] <;> tauto)
  id_tensorHom_id _ _ := hom_ext (forall_tensor.2 fun _ _ _ => by
    simp [tensorHom_rel, id_rel, tensor_eq])
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := hom_ext (forall_tensor.2 fun x y => forall_tensor.2
    fun x' y' => by simp [comp_rel, exists_tensor, tensorHom_rel] <;> tauto)
  whiskerLeft_id _ _ := hom_ext (forall_tensor.2 fun _ _ _ => by
    simp [whiskerLeft_rel, id_rel, tensor_eq])
  id_whiskerRight _ _ := hom_ext (forall_tensor.2 fun _ _ _ => by
    simp [whiskerRight_rel, id_rel, tensor_eq])
  associator_naturality f₁ f₂ f₃ := hom_ext (forall_tensor.2 <| forall_tensor.2 fun x y z q => by
    simp [comp_rel, exists_tensor, tensorHom_rel, associator_hom_rel] <;> tauto)
  leftUnitor_naturality f := hom_ext (forall_tensor.2 fun u x q => by
    simp [comp_rel, exists_tensor, whiskerLeft_rel, leftUnitor_hom_rel])
  rightUnitor_naturality f := hom_ext (forall_tensor.2 fun x u q => by
    simp [comp_rel, exists_tensor, whiskerRight_rel, rightUnitor_hom_rel])
  pentagon W X Y Z := hom_ext (forall_tensor.2 <| forall_tensor.2 <| forall_tensor.2
    fun w x y z q => by
      simp [comp_rel, exists_tensor, whiskerLeft_rel, whiskerRight_rel, associator_hom_rel,
        tensor_eq] <;> tauto)
  triangle X Y := hom_ext (forall_tensor.2 <| forall_tensor.2 fun x u y q => by
    simp [comp_rel, exists_tensor, whiskerLeft_rel, whiskerRight_rel,
      leftUnitor_hom_rel, rightUnitor_hom_rel, associator_hom_rel] <;> tauto)

/-- Every set is its own dual: the evaluation and the coevaluation are the diagonal. -/
instance (X : RelObj) : ExactPairing X X where
  coevaluation' := ⟨fun _ p => p.1 = p.2⟩
  evaluation' := ⟨fun p _ => p.1 = p.2⟩
  coevaluation_evaluation' := hom_ext (forall_tensor.2 fun x u => forall_tensor.2 fun u' x' => by
    simp [comp_rel, exists_tensor, whiskerLeft_rel, whiskerRight_rel, rightUnitor_hom_rel,
      leftUnitor_inv_rel, associator_inv_rel] <;> tauto)
  evaluation_coevaluation' := hom_ext (forall_tensor.2 fun u x => forall_tensor.2 fun x' u' => by
    simp [comp_rel, exists_tensor, whiskerLeft_rel, whiskerRight_rel, leftUnitor_hom_rel,
      rightUnitor_inv_rel, associator_hom_rel] <;> tauto)

instance : RightRigidCategory RelObj where
  rightDual X := ⟨X⟩

instance : LeftRigidCategory RelObj where
  leftDual X := ⟨X⟩

/-- The evaluation is the diagonal. -/
theorem evaluation_rel (X : RelObj) (p : (X ⊗ X).carrier) (q : (𝟙_ RelObj).carrier) :
    (ε_ X X).rel p q ↔ p.1 = p.2 :=
  Iff.rfl

/-- The coevaluation is the diagonal. -/
theorem coevaluation_rel (X : RelObj) (p : (𝟙_ RelObj).carrier) (q : (X ⊗ X).carrier) :
    (η_ X X).rel p q ↔ q.1 = q.2 :=
  Iff.rfl

/-- The transpose of a relation is its converse. -/
theorem rightAdjointMate_rel {X Y : RelObj} (f : X ⟶ Y) (y : Y.carrier) (x : X.carrier) :
    (rightAdjointMate f : Y ⟶ X).rel y x ↔ f.rel x y := by
  simp [rightAdjointMate, comp_rel, exists_tensor, exists_unit, whiskerLeft_rel, whiskerRight_rel,
    leftUnitor_hom_rel, rightUnitor_inv_rel, associator_inv_rel, evaluation_rel,
    coevaluation_rel, HasRightDual.rightDual]
  <;> tauto

/-- The transpose on the other side is the converse as well. -/
theorem leftAdjointMate_rel {X Y : RelObj} (f : X ⟶ Y) (y : Y.carrier) (x : X.carrier) :
    (leftAdjointMate f : Y ⟶ X).rel y x ↔ f.rel x y := by
  simp [leftAdjointMate, comp_rel, exists_tensor, exists_unit, whiskerLeft_rel, whiskerRight_rel,
    rightUnitor_hom_rel, leftUnitor_inv_rel, associator_hom_rel, evaluation_rel,
    coevaluation_rel, HasLeftDual.leftDual]
  <;> tauto

/-- The set `ℤˣ × X`. -/
abbrev units (X : RelObj) : RelObj :=
  ⟨ℤˣ × X.carrier⟩

/-- Elements of `ℤˣ × X` are pairs. -/
theorem forall_units {X : RelObj} {P : (units X).carrier → Prop} :
    (∀ p, P p) ↔ ∀ m x, P (m, x) :=
  Prod.forall

/-- The relation `ℤˣ × f`. -/
def unitsMap {X Y : RelObj} (f : X ⟶ Y) : units X ⟶ units Y :=
  ⟨fun p q => p.1 = q.1 ∧ f.rel p.2 q.2⟩

/-- The unit `x ↦ (1, x)`. -/
def unitsUnit (X : RelObj) : X ⟶ units X :=
  ⟨fun x q => q.1 = 1 ∧ x = q.2⟩

/-- The multiplication `(m, (a, x)) ↦ (m a, x)`. -/
def unitsMul (X : RelObj) : units (units X) ⟶ units X :=
  ⟨fun p q => p.1 * p.2.1 = q.1 ∧ p.2.2 = q.2⟩

/-- Copying the group element: `(m, (x, y)) ↦ ((m, x), (m, y))`. -/
def copyUnits (X Y : RelObj) : units (X ⊗ Y) ⟶ units X ⊗ units Y :=
  ⟨fun p q => p.1 = q.1.1 ∧ p.2.1 = q.1.2 ∧ p.1 = q.2.1 ∧ p.2.2 = q.2.2⟩

/-- Forgetting the group element. -/
def forgetUnits : units (𝟙_ RelObj) ⟶ 𝟙_ RelObj :=
  ⟨fun _ _ => True⟩

/-- The components `(m, (a, x)) ↦ x` for `m * a = 1`: the antipode of the group. -/
def inverseFamily (X : RelObj) : units (units X) ⟶ X :=
  ⟨fun p x => p.2.2 = x ∧ p.1 * p.2.1 = 1⟩

/-- The relation `ℤˣ × f` on elements. -/
theorem unitsMap_rel {X Y : RelObj} (f : X ⟶ Y) (p : (units X).carrier) (q : (units Y).carrier) :
    (unitsMap f).rel p q ↔ p.1 = q.1 ∧ f.rel p.2 q.2 :=
  Iff.rfl

/-- The unit on elements. -/
theorem unitsUnit_rel {X : RelObj} (x : X.carrier) (q : (units X).carrier) :
    (unitsUnit X).rel x q ↔ q.1 = 1 ∧ x = q.2 :=
  Iff.rfl

/-- The multiplication on elements. -/
theorem unitsMul_rel {X : RelObj} (p : (units (units X)).carrier) (q : (units X).carrier) :
    (unitsMul X).rel p q ↔ p.1 * p.2.1 = q.1 ∧ p.2.2 = q.2 :=
  Iff.rfl

/-- Copying on elements. -/
theorem copyUnits_rel {X Y : RelObj} (p : (units (X ⊗ Y)).carrier)
    (q : (units X ⊗ units Y).carrier) :
    (copyUnits X Y).rel p q ↔
      p.1 = q.1.1 ∧ p.2.1 = q.1.2 ∧ p.1 = q.2.1 ∧ p.2.2 = q.2.2 :=
  Iff.rfl

/-- Forgetting relates everything. -/
theorem forgetUnits_rel (p : (units (𝟙_ RelObj)).carrier) (q : (𝟙_ RelObj).carrier) :
    forgetUnits.rel p q ↔ True :=
  Iff.rfl

/-- The antipode of the group on elements. -/
theorem inverseFamily_rel {X : RelObj} (p : (units (units X)).carrier) (x : X.carrier) :
    (inverseFamily X).rel p x ↔ p.2.2 = x ∧ p.1 * p.2.1 = 1 :=
  Iff.rfl

/-- The monad `ℤˣ × -` of the group of units of the integers. -/
def unitsMonad : Monad RelObj where
  obj := units
  map := unitsMap
  map_id _ := hom_ext fun _ _ => Prod.ext_iff.symm
  map_comp f g := hom_ext fun p q =>
    ⟨fun ⟨e, y, h, h'⟩ => ⟨(p.1, y), ⟨rfl, h⟩, e, h'⟩,
      fun ⟨y, ⟨e, h⟩, e', h'⟩ => ⟨e.trans e', y.2, h, h'⟩⟩
  η :=
    { app := unitsUnit
      naturality := fun X Y f => hom_ext fun x => forall_units.2 fun m y => by
        simp [comp_rel, unitsUnit_rel, unitsMap_rel] <;> aesop }
  μ :=
    { app := unitsMul
      naturality := fun X Y f => hom_ext (forall_units.2 fun m => forall_units.2 fun a x =>
        forall_units.2 fun n y => by
          simp [comp_rel, unitsMul_rel, unitsMap_rel] <;> aesop) }
  assoc X := hom_ext (forall_units.2 fun m => forall_units.2 fun a => forall_units.2 fun b x =>
    forall_units.2 fun n y => by
      simp [comp_rel, unitsMul_rel, unitsMap_rel, mul_assoc] <;> aesop)
  left_unit X := hom_ext (forall_units.2 fun m x => forall_units.2 fun n y => by
    simp [comp_rel, unitsMul_rel, unitsUnit_rel, id_rel] <;> aesop)
  right_unit X := hom_ext (forall_units.2 fun m x => forall_units.2 fun n y => by
    simp [comp_rel, unitsMul_rel, unitsUnit_rel, unitsMap_rel, id_rel] <;> aesop)

/-- The diagonal comultiplication of `ℤˣ × -`. -/
instance unitsOplax : unitsMonad.toFunctor.OplaxMonoidal where
  η := forgetUnits
  δ := copyUnits
  δ_natural_left f X' := hom_ext (forall_units.2 fun m => forall_tensor.2 fun x x' =>
    forall_tensor.2 <| forall_units.2 fun n y => forall_units.2 fun n' y' => by
      simp [unitsMonad, comp_rel, exists_tensor, unitsMap_rel, copyUnits_rel,
        whiskerRight_rel] <;> aesop)
  δ_natural_right X' f := hom_ext (forall_units.2 fun m => forall_tensor.2 fun x' x =>
    forall_tensor.2 <| forall_units.2 fun n y => forall_units.2 fun n' y' => by
      simp [unitsMonad, comp_rel, exists_tensor, unitsMap_rel, copyUnits_rel,
        whiskerLeft_rel] <;> aesop)
  oplax_associativity X Y Z := hom_ext (forall_units.2 fun m => forall_tensor.2 <|
    forall_tensor.2 fun x y z => forall_tensor.2 <| forall_units.2 fun n x' => forall_tensor.2 <|
      forall_units.2 fun n' y' => forall_units.2 fun n'' z' => by
        simp [unitsMonad, comp_rel, exists_tensor, unitsMap_rel, copyUnits_rel,
          whiskerLeft_rel, whiskerRight_rel, associator_hom_rel]
        <;> erw [Prod.mk.injEq, Prod.mk.injEq] <;> grind)
  oplax_left_unitality X := hom_ext (forall_units.2 fun m x => forall_tensor.2 fun u =>
    forall_units.2 fun n y => by
      simp [unitsMonad, comp_rel, exists_tensor, exists_unit, unitsMap_rel,
        copyUnits_rel, forgetUnits_rel, whiskerRight_rel, leftUnitor_inv_rel] <;> tauto)
  oplax_right_unitality X := hom_ext (forall_units.2 fun m x => forall_tensor.2 <|
    forall_units.2 fun n y u => by
      simp [unitsMonad, comp_rel, exists_tensor, exists_unit, unitsMap_rel,
        copyUnits_rel, forgetUnits_rel, whiskerLeft_rel, rightUnitor_inv_rel] <;> tauto)

/-- The set `(ℤ × ℤ) × X`. -/
abbrev pairs (X : RelObj) : RelObj :=
  ⟨(ℤ × ℤ) × X.carrier⟩

/-- Elements of `(ℤ × ℤ) × X`, by their coordinates. -/
theorem forall_pairs {X : RelObj} {P : (pairs X).carrier → Prop} :
    (∀ p, P p) ↔ ∀ a b x, P ((a, b), x) :=
  ⟨fun h a b x => h ((a, b), x), fun h p => h p.1.1 p.1.2 p.2⟩

/-- The relation `(ℤ × ℤ) × f`. -/
def pairsMap {X Y : RelObj} (f : X ⟶ Y) : pairs X ⟶ pairs Y :=
  ⟨fun p q => p.1 = q.1 ∧ f.rel p.2 q.2⟩

/-- The unit: a point is related to its pairings with the diagonal. -/
def pairsUnit (X : RelObj) : X ⟶ pairs X :=
  ⟨fun x q => q.1.1 = q.1.2 ∧ x = q.2⟩

/-- The multiplication of the pair groupoid: `(a, b) (b, c) = (a, c)`. -/
def pairsMul (X : RelObj) : pairs (pairs X) ⟶ pairs X :=
  ⟨fun p q => p.1.2 = p.2.1.1 ∧ p.1.1 = q.1.1 ∧ p.2.1.2 = q.1.2 ∧ p.2.2 = q.2⟩

/-- The relation `(ℤ × ℤ) × f` on elements. -/
theorem pairsMap_rel {X Y : RelObj} (f : X ⟶ Y) (p : (pairs X).carrier) (q : (pairs Y).carrier) :
    (pairsMap f).rel p q ↔ p.1 = q.1 ∧ f.rel p.2 q.2 :=
  Iff.rfl

/-- The unit on elements. -/
theorem pairsUnit_rel {X : RelObj} (x : X.carrier) (q : (pairs X).carrier) :
    (pairsUnit X).rel x q ↔ q.1.1 = q.1.2 ∧ x = q.2 :=
  Iff.rfl

/-- The multiplication on elements. -/
theorem pairsMul_rel {X : RelObj} (p : (pairs (pairs X)).carrier) (q : (pairs X).carrier) :
    (pairsMul X).rel p q ↔
      p.1.2 = p.2.1.1 ∧ p.1.1 = q.1.1 ∧ p.2.1.2 = q.1.2 ∧ p.2.2 = q.2 :=
  Iff.rfl

/-- The monad of the pair groupoid of the integers. -/
def pairMonad : Monad RelObj where
  obj := pairs
  map := pairsMap
  map_id _ := hom_ext fun _ _ => Prod.ext_iff.symm
  map_comp f g := hom_ext fun p q =>
    ⟨fun ⟨e, y, h, h'⟩ => ⟨(p.1, y), ⟨rfl, h⟩, e, h'⟩,
      fun ⟨y, ⟨e, h⟩, e', h'⟩ => ⟨e.trans e', y.2, h, h'⟩⟩
  η :=
    { app := pairsUnit
      naturality := fun X Y f => hom_ext fun x => forall_pairs.2 fun a b y => by
        simp [comp_rel, pairsUnit_rel, pairsMap_rel] <;> tauto }
  μ :=
    { app := pairsMul
      naturality := fun X Y f => hom_ext (forall_pairs.2 fun a b => forall_pairs.2 fun c d x =>
        forall_pairs.2 fun m n y => by
          simp [comp_rel, pairsMul_rel, pairsMap_rel] <;> aesop) }
  assoc X := hom_ext (forall_pairs.2 fun a b => forall_pairs.2 fun c d => forall_pairs.2
    fun e g x => forall_pairs.2 fun m n y => by
      simp [comp_rel, pairsMul_rel, pairsMap_rel] <;> aesop)
  left_unit X := hom_ext (forall_pairs.2 fun a b x => forall_pairs.2 fun m n y => by
    simp [comp_rel, pairsMul_rel, pairsUnit_rel, id_rel] <;> aesop)
  right_unit X := hom_ext (forall_pairs.2 fun a b x => forall_pairs.2 fun m n y => by
    simp [comp_rel, pairsMul_rel, pairsUnit_rel, pairsMap_rel, id_rel] <;> aesop)

/-- The first coordinate `b - 2a` of `(a, b)`. -/
abbrev src (p : ℤ × ℤ) : ℤ := p.2 - 2 * p.1

/-- The second coordinate `2b - 3a` of `(a, b)`. -/
abbrev tgt (p : ℤ × ℤ) : ℤ := 2 * p.2 - 3 * p.1

/-- The comultiplication of matrix coefficients in the coordinates `(b - 2a, 2b - 3a)`. -/
def pairsCopy (X Y : RelObj) : pairs (X ⊗ Y) ⟶ pairs X ⊗ pairs Y :=
  ⟨fun p q => src p.1 = src q.1.1 ∧ tgt q.1.1 = src q.2.1 ∧ tgt q.2.1 = tgt p.1 ∧
    p.2.1 = q.1.2 ∧ p.2.2 = q.2.2⟩

/-- The same with the two factors exchanged. -/
def pairsCopyRev (X Y : RelObj) : pairs (X ⊗ Y) ⟶ pairs X ⊗ pairs Y :=
  ⟨fun p q => src p.1 = src q.2.1 ∧ tgt q.2.1 = src q.1.1 ∧ tgt q.1.1 = tgt p.1 ∧
    p.2.1 = q.1.2 ∧ p.2.2 = q.2.2⟩

/-- The counit: the diagonal, where the two coordinates agree. -/
def pairsForget : pairs (𝟙_ RelObj) ⟶ 𝟙_ RelObj :=
  ⟨fun p _ => p.1.1 = p.1.2⟩

/-- The comultiplication on elements. -/
theorem pairsCopy_rel {X Y : RelObj} (p : (pairs (X ⊗ Y)).carrier)
    (q : (pairs X ⊗ pairs Y).carrier) :
    (pairsCopy X Y).rel p q ↔ src p.1 = src q.1.1 ∧ tgt q.1.1 = src q.2.1 ∧
      tgt q.2.1 = tgt p.1 ∧ p.2.1 = q.1.2 ∧ p.2.2 = q.2.2 :=
  Iff.rfl

/-- The exchanged comultiplication on elements. -/
theorem pairsCopyRev_rel {X Y : RelObj} (p : (pairs (X ⊗ Y)).carrier)
    (q : (pairs X ⊗ pairs Y).carrier) :
    (pairsCopyRev X Y).rel p q ↔ src p.1 = src q.2.1 ∧ tgt q.2.1 = src q.1.1 ∧
      tgt q.1.1 = tgt p.1 ∧ p.2.1 = q.1.2 ∧ p.2.2 = q.2.2 :=
  Iff.rfl

/-- The counit on elements. -/
theorem pairsForget_rel (p : (pairs (𝟙_ RelObj)).carrier) (q : (𝟙_ RelObj).carrier) :
    pairsForget.rel p q ↔ p.1.1 = p.1.2 :=
  Iff.rfl

/-- The same monad, to carry the exchanged comultiplication. -/
def pairMonadRev : Monad RelObj :=
  pairMonad

/-- The opmonoidal structure of `pairsCopy`. -/
instance pairsOplax : pairMonad.toFunctor.OplaxMonoidal where
  η := pairsForget
  δ := pairsCopy
  δ_natural_left f X' := hom_ext (forall_pairs.2 fun a b => forall_tensor.2 fun x x' =>
    forall_tensor.2 <| forall_pairs.2 fun c d y => forall_pairs.2 fun e g y' => by
      simp [pairMonad, pairMonad, comp_rel, exists_tensor, pairsMap_rel, pairsCopy_rel, whiskerRight_rel]
      <;> aesop)
  δ_natural_right X' f := hom_ext (forall_pairs.2 fun a b => forall_tensor.2 fun x' x =>
    forall_tensor.2 <| forall_pairs.2 fun c d y => forall_pairs.2 fun e g y' => by
      simp [pairMonad, pairMonad, comp_rel, exists_tensor, pairsMap_rel, pairsCopy_rel, whiskerLeft_rel]
      <;> aesop)
  oplax_associativity X Y Z := hom_ext (forall_pairs.2 fun a b => forall_tensor.2 <|
    forall_tensor.2 fun x y z => forall_tensor.2 <| forall_pairs.2 fun c d x' => forall_tensor.2 <|
      forall_pairs.2 fun e g y' => forall_pairs.2 fun i j z' => by
        simp [pairMonad, pairMonad, comp_rel, exists_tensor, pairsMap_rel, pairsCopy_rel,
          whiskerLeft_rel, whiskerRight_rel, associator_hom_rel]
        <;> erw [Prod.mk.injEq, Prod.mk.injEq] <;> constructor <;> rintro ⟨u, v, h⟩
        · exact ⟨tgt (i, j) - 2 * src (e, g), 2 * tgt (i, j) - 3 * src (e, g), by grind⟩
        · exact ⟨tgt (e, g) - 2 * src (c, d), 2 * tgt (e, g) - 3 * src (c, d), by grind⟩)
  oplax_left_unitality X := hom_ext (forall_pairs.2 fun a b x => forall_tensor.2 fun u =>
    forall_pairs.2 fun c d y => by
      simp [pairMonad, pairMonad, comp_rel, exists_tensor, exists_unit, pairsMap_rel,
        pairsCopy_rel, pairsForget_rel, whiskerRight_rel, leftUnitor_inv_rel]
      <;> constructor
      · intro h
        exact ⟨-src (a, b), by grind⟩
      · rintro ⟨u, h⟩; grind)
  oplax_right_unitality X := hom_ext (forall_pairs.2 fun a b x => forall_tensor.2 <|
    forall_pairs.2 fun c d y u => by
      simp [pairMonad, pairMonad, comp_rel, exists_tensor, exists_unit, pairsMap_rel,
        pairsCopy_rel, pairsForget_rel, whiskerLeft_rel, rightUnitor_inv_rel]
      <;> constructor
      · intro h
        exact ⟨by grind, -tgt (a, b), by grind⟩
      · rintro ⟨h', u, h⟩; grind)

/-- The opmonoidal structure of `pairsCopyRev`. -/
instance pairsRevOplax : pairMonadRev.toFunctor.OplaxMonoidal where
  η := pairsForget
  δ := pairsCopyRev
  δ_natural_left f X' := hom_ext (forall_pairs.2 fun a b => forall_tensor.2 fun x x' =>
    forall_tensor.2 <| forall_pairs.2 fun c d y => forall_pairs.2 fun e g y' => by
      simp [pairMonadRev, pairMonad, comp_rel, exists_tensor, pairsMap_rel, pairsCopyRev_rel, whiskerRight_rel]
      <;> aesop)
  δ_natural_right X' f := hom_ext (forall_pairs.2 fun a b => forall_tensor.2 fun x' x =>
    forall_tensor.2 <| forall_pairs.2 fun c d y => forall_pairs.2 fun e g y' => by
      simp [pairMonadRev, pairMonad, comp_rel, exists_tensor, pairsMap_rel, pairsCopyRev_rel, whiskerLeft_rel]
      <;> aesop)
  oplax_associativity X Y Z := hom_ext (forall_pairs.2 fun a b => forall_tensor.2 <|
    forall_tensor.2 fun x y z => forall_tensor.2 <| forall_pairs.2 fun c d x' => forall_tensor.2 <|
      forall_pairs.2 fun e g y' => forall_pairs.2 fun i j z' => by
        simp [pairMonadRev, pairMonad, comp_rel, exists_tensor, pairsMap_rel, pairsCopyRev_rel,
          whiskerLeft_rel, whiskerRight_rel, associator_hom_rel]
        <;> erw [Prod.mk.injEq, Prod.mk.injEq] <;> constructor <;> rintro ⟨u, v, h⟩
        · exact ⟨tgt (e, g) - 2 * src (i, j), 2 * tgt (e, g) - 3 * src (i, j), by grind⟩
        · exact ⟨tgt (c, d) - 2 * src (e, g), 2 * tgt (c, d) - 3 * src (e, g), by grind⟩)
  oplax_left_unitality X := hom_ext (forall_pairs.2 fun a b x => forall_tensor.2 fun u =>
    forall_pairs.2 fun c d y => by
      simp [pairMonadRev, pairMonad, comp_rel, exists_tensor, exists_unit, pairsMap_rel,
        pairsCopyRev_rel, pairsForget_rel, whiskerRight_rel, leftUnitor_inv_rel]
      <;> constructor
      · intro h
        exact ⟨by grind, -tgt (a, b), by grind⟩
      · rintro ⟨h', u, h⟩; grind)
  oplax_right_unitality X := hom_ext (forall_pairs.2 fun a b x => forall_tensor.2 <|
    forall_pairs.2 fun c d y u => by
      simp [pairMonadRev, pairMonad, comp_rel, exists_tensor, exists_unit, pairsMap_rel,
        pairsCopyRev_rel, pairsForget_rel, whiskerLeft_rel, rightUnitor_inv_rel]
      <;> constructor
      · intro h
        exact ⟨-src (a, b), by grind⟩
      · rintro ⟨u, h⟩; grind)

/-- The map `(a, b) ↦ (5a - 4b, 4a - 3b)`, inverse on one side to the identity for convolution. -/
abbrev halfAntipode (p : ℤ × ℤ) : ℤ × ℤ :=
  (5 * p.1 - 4 * p.2, 4 * p.1 - 3 * p.2)

/-- The components `(m, (c, x)) ↦ x` for `c = S m`. -/
def halfFamily (X : RelObj) : pairs (pairs X) ⟶ X :=
  ⟨fun p x => p.2.2 = x ∧ p.2.1 = halfAntipode p.1⟩

/-- The components on elements. -/
theorem halfFamily_rel {X : RelObj} (p : (pairs (pairs X)).carrier) (x : X.carrier) :
    (halfFamily X).rel p x ↔ p.2.2 = x ∧ p.2.1 = halfAntipode p.1 :=
  Iff.rfl

end RelObj

end CategoryTheory.Monad.HopfMonadSanity
