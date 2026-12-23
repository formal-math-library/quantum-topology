/-
The twists of a row of tori in the values of a modular object.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.ModularTwists
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws

/-!
# Twists of a row of tori in a modular object

For data `D` of a modular object the torus with two holes is `T = Δ ≫ m` and the closed surface
of genus `g` is `u ≫ T^g ≫ e`, bracketed as the value of the standard closed sentence.  The twists
of its curves are automorphisms of these 1-cells.

## Main definitions

* `MappingClass.torus`, `MappingClass.tower`, `MappingClass.surface`: `T`, `T^g`, `u ≫ T^g ≫ e`.
* `MappingClass.leftTube`, `MappingClass.rightTube`: the twists of the two tubes of `T`.
* `MappingClass.segmentTwist`, `MappingClass.joinTube`: the twist II of `m ≫ Δ`, and the same on
  the tube joining two tori in `T ≫ T`.
* `MappingClass.torusAt`, `MappingClass.joinAt`, `MappingClass.neckAt`: the automorphisms of a
  torus, of two neighbouring tori and of the identity of the circle, placed in a tower.  Tori are
  numbered from `1` starting at the source and the neck `k` follows the torus `k`.
-/

universe w v u₁

open CategoryTheory Bicategory

noncomputable section

namespace BordismPresentation.MappingClass

section Whisker

variable {B : Type u₁} [Bicategory.{w, v} B] {a b c : B}

/-- A product of automorphisms applies the right one first. -/
@[simp]
theorem aut_mul_hom {C : Type*} [Category C] {X : C} (x y : Aut X) :
    (x * y).hom = y.hom ≫ x.hom :=
  rfl

/-- The inverse of an automorphism is its inverse cell. -/
@[simp]
theorem aut_inv_hom {C : Type*} [Category C] {X : C} (x : Aut X) : (x⁻¹).hom = x.inv :=
  rfl

/-- An automorphism carried along an isomorphism of 1-cells. -/
def carryHom {f g : a ⟶ b} (i : f ≅ g) : Aut f →* Aut g where
  toFun x := i.symm ≪≫ x ≪≫ i
  map_one' := Iso.ext (by
    show i.inv ≫ 𝟙 f ≫ i.hom = 𝟙 g
    simp)
  map_mul' x y := Iso.ext (by
    show i.inv ≫ (y.hom ≫ x.hom) ≫ i.hom = (i.inv ≫ y.hom ≫ i.hom) ≫ i.inv ≫ x.hom ≫ i.hom
    simp)

@[simp]
theorem carryHom_hom {f g : a ⟶ b} (i : f ≅ g) (x : Aut f) :
    (carryHom i x).hom = i.inv ≫ x.hom ≫ i.hom :=
  rfl

/-- An automorphism whiskered by a 1-cell before it. -/
def beforeHom (f : a ⟶ b) (g : b ⟶ c) : Aut g →* Aut (f ≫ g) :=
  (precomp c f).mapAut g

/-- An automorphism whiskered by a 1-cell after it. -/
def afterHom (f : a ⟶ b) (g : b ⟶ c) : Aut f →* Aut (f ≫ g) :=
  (postcomp a g).mapAut f

@[simp]
theorem beforeHom_hom (f : a ⟶ b) (g : b ⟶ c) (x : Aut g) :
    (beforeHom f g x).hom = f ◁ x.hom :=
  rfl

@[simp]
theorem afterHom_hom (f : a ⟶ b) (g : b ⟶ c) (x : Aut f) :
    (afterHom f g x).hom = x.hom ▷ g :=
  rfl

/-- Automorphisms of the two factors of a composite commute. -/
theorem commute_afterHom_beforeHom (f : a ⟶ b) (g : b ⟶ c) (x : Aut f) (y : Aut g) :
    Commute (afterHom f g x) (beforeHom f g y) :=
  Iso.ext (by simp [whisker_exchange])

/-- An automorphism of an identity 1-cell inserted into a composite. -/
def insertHom (f : a ⟶ b) (g : b ⟶ c) : Aut (𝟙 b) →* Aut (f ≫ g) :=
  (beforeHom f g).comp ((carryHom (λ_ g)).comp (afterHom (𝟙 b) g))

@[simp]
theorem insertHom_hom (f : a ⟶ b) (g : b ⟶ c) (x : Aut (𝟙 b)) :
    (insertHom f g x).hom = f ◁ ((λ_ g).inv ≫ x.hom ▷ g ≫ (λ_ g).hom) :=
  rfl

/-- An automorphism of an identity 1-cell before `f` commutes with those of `f`. -/
theorem commute_conj_leftUnitor (f : a ⟶ b) (x : Aut (𝟙 a)) (y : Aut f) :
    Commute (carryHom (λ_ f) (afterHom (𝟙 a) f x)) y := by
  refine Iso.ext ?_
  simp only [aut_mul_hom, carryHom_hom, afterHom_hom, Category.assoc]
  rw [← Category.assoc, leftUnitor_inv_naturality, Category.assoc, whisker_exchange_assoc]
  simp

/-- An automorphism of the middle one of three 1-cells, in the bracketing `(f ≫ g) ≫ h ≫ k`. -/
def betweenHom {d e : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (k : d ⟶ e) :
    Aut (g ≫ h) →* Aut ((f ≫ g) ≫ h ≫ k) :=
  ((carryHom (α_ f g (h ≫ k)).symm).comp (beforeHom f (g ≫ h ≫ k))).comp
    ((carryHom (α_ g h k)).comp (afterHom (g ≫ h) k))

@[simp]
theorem betweenHom_hom {d e : B} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (k : d ⟶ e)
    (x : Aut (g ≫ h)) : (betweenHom f g h k x).hom =
      (α_ f g (h ≫ k)).hom ≫ f ◁ ((α_ g h k).inv ≫ x.hom ▷ k ≫ (α_ g h k).hom) ≫
        (α_ f g (h ≫ k)).inv :=
  rfl

end Whisker

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- The torus with two holes `T = Δ ≫ m`. -/
abbrev torus : D.obj ⟶ D.obj :=
  D.comul ≫ D.mul

/-- The row of `g` tori. -/
def tower : ℕ → (D.obj ⟶ D.obj)
  | 0 => 𝟙 _
  | g + 1 => torus D ≫ tower g

/-- The closed surface of genus `g`. -/
abbrev surface (g : ℕ) : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit :=
  D.unit ≫ tower D g ≫ D.counit

/-- Two automorphisms of the identity of `A` acting on the two factors of `A ⊗ A`. -/
def factorAut (x y : Aut (𝟙 D.obj)) : Aut (𝟙 (N.monoidal.tensorObj D.obj D.obj)) where
  hom := ModularObjectData.factorLoop x.hom y.hom
  inv := ModularObjectData.factorLoop x.inv y.inv
  hom_inv_id := by
    rw [← ModularObjectData.factorLoop_comp, x.hom_inv_id, y.hom_inv_id,
      ModularObjectData.factorLoop_id]
  inv_hom_id := by
    rw [← ModularObjectData.factorLoop_comp, x.inv_hom_id, y.inv_hom_id,
      ModularObjectData.factorLoop_id]

/-- Automorphisms of different factors commute. -/
theorem commute_factorAut (x y : Aut (𝟙 D.obj)) :
    Commute (factorAut D x 1) (factorAut D 1 y) := by
  refine Iso.ext ?_
  show ModularObjectData.factorLoop (𝟙 _) y.hom ≫ ModularObjectData.factorLoop x.hom (𝟙 _) =
    ModularObjectData.factorLoop x.hom (𝟙 _) ≫ ModularObjectData.factorLoop (𝟙 _) y.hom
  rw [← ModularObjectData.factorLoop_comp, ← ModularObjectData.factorLoop_comp]
  simp

/-- The twist of the left tube of the torus: `θ` on the first factor. -/
def leftTube : Aut (torus D) :=
  insertHom D.comul D.mul (factorAut D D.twist 1)

/-- The twist of the right tube of the torus: `θ` on the second factor. -/
def rightTube : Aut (torus D) :=
  insertHom D.comul D.mul (factorAut D 1 D.twist)

/-- The two tubes commute. -/
theorem commute_leftTube_rightTube : Commute (leftTube D) (rightTube D) :=
  (commute_factorAut D _ _).map _

/-- The twist II of `m ≫ Δ`. -/
def segmentTwist (h : D.IsRibbon) : Aut (D.mul ≫ D.comul) where
  hom := D.dehnTwistII
  inv := D.dehnTwistIIInv
  hom_inv_id := ModularObjectData.dehnTwistII_hom_inv_id (rigidityLaw_of_isRibbon h).1.1
      (rigidityLaw_of_isRibbon h).1.2
  inv_hom_id := ModularObjectData.dehnTwistII_inv_hom_id (rigidityLaw_of_isRibbon h).1.1
      (rigidityLaw_of_isRibbon h).1.2

@[simp]
theorem segmentTwist_hom (h : D.IsRibbon) : (segmentTwist D h).hom = D.dehnTwistII :=
  rfl

@[simp]
theorem segmentTwist_inv (h : D.IsRibbon) : (segmentTwist D h).inv = D.dehnTwistIIInv :=
  rfl

/-- An automorphism of `m ≫ Δ` in the middle of two tori. -/
def joinHom : Aut (D.mul ≫ D.comul) →* Aut (torus D ≫ torus D) :=
  betweenHom D.comul D.mul D.comul D.mul

/-- The twist of the tube joining two tori. -/
def joinTube (h : D.IsRibbon) : Aut (torus D ≫ torus D) :=
  joinHom D (segmentTwist D h)

/-- `A` is `ε†` on the source side, the inverse of II in the middle and `ε` on the target side. -/
theorem dehnTwistA_eq (h : D.IsRibbon) :
    D.dehnTwistA = (λ_ (torus D)).inv ≫ D.epsilonDagger ▷ torus D ≫ (joinTube D h).inv ≫
      torus D ◁ D.epsilon ≫ (ρ_ (torus D)).hom := by
  rw [← aut_inv_hom (joinTube D h), joinTube, ← map_inv, joinHom, betweenHom_hom, aut_inv_hom,
    segmentTwist_inv, ModularObjectData.dehnTwistA]
  dsimp only [bicategoricalComp]
  bicategory

/-- An automorphism of the torus `k` in the row of `g`; trivial unless `1 ≤ k ≤ g`. -/
def torusAt : (g : ℕ) → ℕ → (Aut (torus D) →* Aut (tower D g))
  | 0, _ => 1
  | _ + 1, 0 => 1
  | g + 1, 1 => afterHom (torus D) (tower D g)
  | g + 1, k + 2 => (beforeHom (torus D) (tower D g)).comp (torusAt g (k + 1))

/-- An automorphism of the tori `k` and `k + 1` in the row of `g`; trivial unless `1 ≤ k < g`. -/
def joinAt : (g : ℕ) → ℕ → (Aut (torus D ≫ torus D) →* Aut (tower D g))
  | 0, _ => 1
  | _ + 1, 0 => 1
  | 1, 1 => 1
  | g + 2, 1 => (carryHom (α_ (torus D) (torus D) (tower D g))).comp
      (afterHom (torus D ≫ torus D) (tower D g))
  | g + 1, k + 2 => (beforeHom (torus D) (tower D g)).comp (joinAt g (k + 1))

/-- An automorphism of the identity of the circle at the neck `k` of the row of `g`; trivial
unless `k ≤ g`. -/
def neckAt : (g : ℕ) → ℕ → (Aut (𝟙 D.obj) →* Aut (tower D g))
  | g, 0 => (carryHom (λ_ (tower D g))).comp (afterHom (𝟙 D.obj) (tower D g))
  | g + 1, k + 1 => (beforeHom (torus D) (tower D g)).comp (neckAt g k)
  | 0, _ + 1 => 1

/-- An automorphism of a row of tori inside the closed surface. -/
def surfaceHom (g : ℕ) : Aut (tower D g) →* Aut (surface D g) :=
  (beforeHom D.unit (tower D g ≫ D.counit)).comp (afterHom (tower D g) D.counit)

/-- Elements at different tori commute. -/
theorem commute_torusAt_torusAt (x y : Aut (torus D)) :
    ∀ g i j : ℕ, i ≠ j → Commute (torusAt D g i x) (torusAt D g j y)
  | 0, _, _, _ => Commute.one_left _
  | _ + 1, 0, _, _ => Commute.one_left _
  | _ + 1, 1, 0, _ => Commute.one_right _
  | _ + 1, _ + 2, 0, _ => Commute.one_right _
  | _ + 1, 1, 1, hij => absurd rfl hij
  | g + 1, 1, j + 2, _ => commute_afterHom_beforeHom (torus D) (tower D g) _ _
  | g + 1, i + 2, 1, _ => (commute_afterHom_beforeHom (torus D) (tower D g) _ _).symm
  | g + 1, i + 2, j + 2, hij =>
    (commute_torusAt_torusAt x y g (i + 1) (j + 1) (by omega)).map
      (beforeHom (torus D) (tower D g))

/-- The first neck commutes with all automorphisms of the row. -/
theorem commute_neckAt_zero (g : ℕ) (x : Aut (𝟙 D.obj)) (y : Aut (tower D g)) :
    Commute (neckAt D g 0 x) y := by
  have h : neckAt D g 0 = (carryHom (λ_ (tower D g))).comp
      (afterHom (𝟙 D.obj) (tower D g)) := by cases g <;> rfl
  rw [h]
  exact commute_conj_leftUnitor _ _ _

end BordismPresentation.MappingClass
