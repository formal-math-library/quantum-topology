/-
The ribbon category of equivariant relations between sets with an action of a group.
-/
import Canon.CategoryTheory.Monoidal.Ribbon.Balanced
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Equivariant relations

For a group `G` and a subgroup `K`, by default all of `G`, the sets with an action of `G`, with
relations invariant under `K` as morphisms and products as tensor products, form a symmetric ribbon
category in which every object is its own dual.  For `K = G` the group itself, acting by
conjugation, is the end of `X ⊗ X*`, through the graphs of the action.

* `CategoryTheory.EquivariantRel G K`: the category.
* `CategoryTheory.EquivariantRel.conjugation`, `CategoryTheory.EquivariantRel.regular`: the group
  acting on itself by conjugation and from the left.
* `CategoryTheory.EquivariantRel.actionGraph`: the projections of the end.
-/

open CategoryTheory MonoidalCategory

namespace CategoryTheory

/-- A set with an action of the group `G`, as an object of the category of relations that are
invariant under the subgroup `K`. -/
@[nolint unusedArguments]
structure EquivariantRel (G : Type) [Group G] (K : Subgroup G := ⊤) : Type 1 where
  /-- The set. -/
  carrier : Type
  /-- The action. -/
  [action : MulAction G carrier]

namespace EquivariantRel

variable {G : Type} [Group G] {K : Subgroup G}

@[reducible]
instance mulAction (X : EquivariantRel G K) : MulAction G X.carrier :=
  X.action

/-- An invariant relation. -/
@[ext]
structure Hom (X Y : EquivariantRel G K) where
  /-- The relation. -/
  rel : X.carrier → Y.carrier → Prop
  /-- It is invariant. -/
  invariant : ∀ (g : G), g ∈ K → ∀ x y, rel x y → rel (g • x) (g • y)

theorem Hom.invariant_iff {X Y : EquivariantRel G K} (f : Hom X Y) {g : G} (hg : g ∈ K) (x : X.carrier)
    (y : Y.carrier) : f.rel (g • x) (g • y) ↔ f.rel x y :=
  ⟨fun h => by simpa using f.invariant g⁻¹ (K.inv_mem hg) _ _ h, f.invariant g hg x y⟩

/-- The graph of an equivariant map. -/
def graph {X Y : EquivariantRel G K} (f : X.carrier → Y.carrier)
    (hf : ∀ (g : G) x, f (g • x) = g • f x) : Hom X Y :=
  ⟨fun x y => y = f x, by rintro g - x y rfl; exact (hf g x).symm⟩

instance category : Category (EquivariantRel G K) where
  Hom := Hom
  id X := ⟨fun x y => y = x, by rintro g - x y rfl; rfl⟩
  comp f h := ⟨fun x z => ∃ y, f.rel x y ∧ h.rel y z,
    fun g hg x z ⟨y, a, b⟩ => ⟨g • y, f.invariant g hg x y a, h.invariant g hg y z b⟩⟩
  id_comp f := by ext x y; simp
  comp_id f := by ext x y; simp
  assoc f h k := by
    ext x w
    exact ⟨fun ⟨z, ⟨y, a, b⟩, c⟩ => ⟨y, a, z, b, c⟩, fun ⟨y, a, z, b, c⟩ => ⟨z, ⟨y, a, b⟩, c⟩⟩

@[ext]
theorem hom_ext {X Y : EquivariantRel G K} {f h : X ⟶ Y} (e : ∀ x y, f.rel x y ↔ h.rel x y) :
    f = h :=
  Hom.ext (funext fun x => funext fun y => propext (e x y))

@[simp]
theorem comp_rel {X Y Z : EquivariantRel G K} (f : X ⟶ Y) (h : Y ⟶ Z) (x : X.carrier)
    (z : Z.carrier) : (f ≫ h).rel x z ↔ ∃ y, f.rel x y ∧ h.rel y z :=
  Iff.rfl

@[simp]
theorem id_rel (X : EquivariantRel G K) (x y : X.carrier) : (𝟙 X : X ⟶ X).rel x y ↔ y = x :=
  Iff.rfl

/-- The isomorphism of an equivariant bijection. -/
def isoOfEquiv {X Y : EquivariantRel G K} (e : X.carrier ≃ Y.carrier)
    (he : ∀ (g : G) x, e (g • x) = g • e x) : X ≅ Y where
  hom := graph e he
  inv := graph e.symm fun g y => e.injective (by simp [he])
  hom_inv_id := by ext x x'; simp [graph]
  inv_hom_id := by ext y y'; simp [graph]

/-- The product of two sets with an action. -/
abbrev prod (X Y : EquivariantRel G K) : EquivariantRel G K :=
  ⟨X.carrier × Y.carrier⟩

/-- The point. -/
abbrev point : EquivariantRel G K :=
  { carrier := PUnit
    action :=
      { smul := fun _ _ => PUnit.unit
        one_smul := fun _ => rfl
        mul_smul := fun _ _ _ => rfl } }

/-- The product of two relations. -/
def prodHom {X₁ Y₁ X₂ Y₂ : EquivariantRel G K} (f : X₁ ⟶ Y₁) (h : X₂ ⟶ Y₂) :
    prod X₁ X₂ ⟶ prod Y₁ Y₂ :=
  ⟨fun x y => f.rel x.1 y.1 ∧ h.rel x.2 y.2,
    fun g hg _ _ ⟨a, b⟩ => ⟨f.invariant g hg _ _ a, h.invariant g hg _ _ b⟩⟩

@[reducible] instance monoidalStruct : MonoidalCategoryStruct (EquivariantRel G K) where
  tensorObj := prod
  tensorHom := prodHom
  whiskerLeft X _ _ f := prodHom (𝟙 X) f
  whiskerRight f Y := prodHom f (𝟙 Y)
  tensorUnit := point
  associator X Y Z := isoOfEquiv (Equiv.prodAssoc X.carrier Y.carrier Z.carrier) fun _ _ => rfl
  leftUnitor X := isoOfEquiv (Equiv.punitProd X.carrier) fun _ _ => rfl
  rightUnitor X := isoOfEquiv (Equiv.prodPUnit X.carrier) fun _ _ => rfl

@[simp]
theorem tensorHom_rel {X₁ Y₁ X₂ Y₂ : EquivariantRel G K} (f : X₁ ⟶ Y₁) (h : X₂ ⟶ Y₂)
    (x : X₁.carrier × X₂.carrier) (y : Y₁.carrier × Y₂.carrier) :
    (f ⊗ₘ h).rel x y ↔ f.rel x.1 y.1 ∧ h.rel x.2 y.2 :=
  Iff.rfl

@[simp]
theorem whiskerLeft_rel (X : EquivariantRel G K) {Y Z : EquivariantRel G K} (f : Y ⟶ Z)
    (x : X.carrier × Y.carrier) (y : X.carrier × Z.carrier) :
    (X ◁ f).rel x y ↔ y.1 = x.1 ∧ f.rel x.2 y.2 :=
  Iff.rfl

@[simp]
theorem whiskerRight_rel {Y Z : EquivariantRel G K} (f : Y ⟶ Z) (X : EquivariantRel G K)
    (x : Y.carrier × X.carrier) (y : Z.carrier × X.carrier) :
    (f ▷ X).rel x y ↔ f.rel x.1 y.1 ∧ y.2 = x.2 :=
  Iff.rfl

@[simp]
theorem associator_hom_rel (X Y Z : EquivariantRel G K)
    (x : (X.carrier × Y.carrier) × Z.carrier) (y : X.carrier × Y.carrier × Z.carrier) :
    (α_ X Y Z).hom.rel x y ↔ y = (x.1.1, x.1.2, x.2) :=
  Iff.rfl

@[simp]
theorem associator_inv_rel (X Y Z : EquivariantRel G K)
    (y : X.carrier × Y.carrier × Z.carrier) (x : (X.carrier × Y.carrier) × Z.carrier) :
    (α_ X Y Z).inv.rel y x ↔ x = ((y.1, y.2.1), y.2.2) :=
  Iff.rfl

@[simp]
theorem leftUnitor_hom_rel (X : EquivariantRel G K) (x : PUnit × X.carrier) (y : X.carrier) :
    (λ_ X).hom.rel x y ↔ y = x.2 :=
  Iff.rfl

@[simp]
theorem leftUnitor_inv_rel (X : EquivariantRel G K) (y : X.carrier) (x : PUnit × X.carrier) :
    (λ_ X).inv.rel y x ↔ x = (PUnit.unit, y) :=
  Iff.rfl

@[simp]
theorem rightUnitor_hom_rel (X : EquivariantRel G K) (x : X.carrier × PUnit) (y : X.carrier) :
    (ρ_ X).hom.rel x y ↔ y = x.1 :=
  Iff.rfl

@[simp]
theorem rightUnitor_inv_rel (X : EquivariantRel G K) (y : X.carrier) (x : X.carrier × PUnit) :
    (ρ_ X).inv.rel y x ↔ x = (y, PUnit.unit) :=
  Iff.rfl

@[simp]
theorem exists_tensor {X Y : EquivariantRel G K} {p : (X ⊗ Y).carrier → Prop} :
    (∃ x, p x) ↔ ∃ a b, p (a, b) :=
  ⟨fun ⟨x, h⟩ => ⟨x.1, x.2, h⟩, fun ⟨a, b, h⟩ => ⟨(a, b), h⟩⟩

@[simp]
theorem pair_eq_iff {X Y : EquivariantRel G K} (p q : (X ⊗ Y).carrier) :
    p = q ↔ p.1 = q.1 ∧ p.2 = q.2 :=
  Prod.ext_iff

@[simp]
theorem exists_unit {p : (𝟙_ (EquivariantRel G K)).carrier → Prop} :
    (∃ x, p x) ↔ p PUnit.unit :=
  ⟨fun ⟨PUnit.unit, h⟩ => h, fun h => ⟨_, h⟩⟩

@[reducible]
instance monoidalCategory : MonoidalCategory (EquivariantRel G K) where
  toMonoidalCategoryStruct := monoidalStruct
  tensorHom_def f g := by ext ⟨a, b⟩ ⟨c, d⟩; simp
  id_tensorHom_id X Y := by ext ⟨a, b⟩ ⟨c, d⟩; simp
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by ext ⟨a, b⟩ ⟨c, d⟩; simp [and_assoc]; aesop
  whiskerLeft_id X Y := by ext ⟨a, b⟩ ⟨c, d⟩; simp
  id_whiskerRight X Y := by ext ⟨a, b⟩ ⟨c, d⟩; simp
  associator_naturality f₁ f₂ f₃ := by ext ⟨⟨a, b⟩, c⟩ ⟨a', b', c'⟩; simp [and_assoc]
  leftUnitor_naturality f := by ext ⟨⟨⟩, a⟩ b; simp
  rightUnitor_naturality f := by ext ⟨a, ⟨⟩⟩ b; simp
  pentagon W X Y Z := by ext ⟨⟨⟨a, b⟩, c⟩, d⟩ ⟨a', b', c', d'⟩; simp [and_assoc]
  triangle X Y := by ext ⟨⟨a, ⟨⟩⟩, c⟩ ⟨a', c'⟩; simp

instance braidedCategory : BraidedCategory (EquivariantRel G K) where
  braiding X Y := isoOfEquiv (Equiv.prodComm X.carrier Y.carrier) fun _ _ => rfl
  braiding_naturality_right X Y Z f := by
    ext ⟨a, b⟩ ⟨c, d⟩; simp [isoOfEquiv, graph]; aesop
  braiding_naturality_left f Z := by
    ext ⟨a, b⟩ ⟨c, d⟩; simp [isoOfEquiv, graph]; aesop
  hexagon_forward X Y Z := by
    ext ⟨⟨a, b⟩, c⟩ ⟨b', c', a'⟩; simp [isoOfEquiv, graph]; aesop
  hexagon_reverse X Y Z := by
    ext ⟨a, b, c⟩ ⟨⟨c', a'⟩, b'⟩; simp [isoOfEquiv, graph]; aesop

@[simp]
theorem braiding_hom_rel (X Y : EquivariantRel G K) (x : X.carrier × Y.carrier)
    (y : Y.carrier × X.carrier) : (β_ X Y).hom.rel x y ↔ y = (x.2, x.1) :=
  Iff.rfl

@[simp]
theorem braiding_inv_rel (X Y : EquivariantRel G K) (y : Y.carrier × X.carrier)
    (x : X.carrier × Y.carrier) : (β_ X Y).inv.rel y x ↔ x = (y.2, y.1) :=
  Iff.rfl

/-- The diagonal as coevaluation and evaluation. -/
@[reducible]
instance exactPairing (X : EquivariantRel G K) : ExactPairing X X where
  coevaluation' :=
    ⟨fun _ (p : X.carrier × X.carrier) => p.2 = p.1,
      fun g _ _ (p : X.carrier × X.carrier) (h : p.2 = p.1) => congrArg (g • ·) h⟩
  evaluation' :=
    ⟨fun (p : X.carrier × X.carrier) _ => p.2 = p.1,
      fun g _ (p : X.carrier × X.carrier) _ (h : p.2 = p.1) => congrArg (g • ·) h⟩
  coevaluation_evaluation' := by
    ext ⟨a, ⟨⟩⟩ ⟨⟨⟩, b⟩; simp
  evaluation_coevaluation' := by
    ext ⟨⟨⟩, a⟩ ⟨b, ⟨⟩⟩; simp

@[reducible]
instance rightRigidCategory : RightRigidCategory (EquivariantRel G K) where
  rightDual X := ⟨X⟩

@[simp]
theorem coevaluation_rel (X : EquivariantRel G K) (p : X.carrier × X.carrier) :
    (η_ X Xᘁ).rel PUnit.unit p ↔ p.2 = p.1 :=
  Iff.rfl

@[simp]
theorem evaluation_rel (X : EquivariantRel G K) (p : X.carrier × X.carrier) :
    (ε_ X Xᘁ).rel p PUnit.unit ↔ p.2 = p.1 :=
  Iff.rfl

/-- The adjoint mate of a relation is its transpose. -/
@[simp]
theorem rightAdjointMate_rel {X Y : EquivariantRel G K} (f : X ⟶ Y) (y : Y.carrier)
    (x : X.carrier) : (fᘁ).rel y x ↔ f.rel x y := by
  unfold rightAdjointMate
  simp

instance ribbonCategory : RibbonCategory (EquivariantRel G K) where
  twist X := Iso.refl X
  twist_naturality f := by simp
  twist_tensor X Y := by ext ⟨a, b⟩ ⟨c, d⟩; simp
  twist_rightDual X := by simp

@[simp]
theorem twist_inv_rel (X : EquivariantRel G K) (x y : X.carrier) :
    (BalancedCategory.twist X).inv.rel x y ↔ y = x :=
  Iff.rfl

@[simp]
theorem twist_hom_rel (X : EquivariantRel G K) (x y : X.carrier) :
    (BalancedCategory.twist X).hom.rel x y ↔ y = x :=
  Iff.rfl

@[simp]
theorem canonicalPivotal_rel (X : EquivariantRel G K) (x y : X.carrier) :
    (RibbonCategory.canonicalPivotal X).rel x y ↔ y = x := by
  unfold RibbonCategory.canonicalPivotal
  change (((𝟙 X : X ⟶ X) ≫ _ : X ⟶ X)).rel x y ↔ _
  simp

/-- The coevaluation of a product. -/
@[simp]
theorem tensor_coevaluation_rel (X Y : EquivariantRel G K)
    (p : (X.carrier × Y.carrier) × Y.carrier × X.carrier) :
    (ExactPairing.tensor (X₁ := X) (X₂ := Y) (Y₁ := Xᘁ) (Y₂ := Yᘁ)).coevaluation'.rel
      PUnit.unit p ↔ p.2 = (p.1.2, p.1.1) := by
  obtain ⟨⟨a, b⟩, c, d⟩ := p
  change (η_ X Xᘁ ⊗≫ (X ◁ η_ Y Yᘁ) ▷ Xᘁ ⊗≫ 𝟙 ((X ⊗ Y) ⊗ Yᘁ ⊗ Xᘁ)).rel _ _ ↔ _
  simp [monoidalComp]

/-- The identification of the dual of a product is the exchange of the factors. -/
@[simp]
theorem rightDualTensorIso_rel (X Y : EquivariantRel G K) (p : X.carrier × Y.carrier)
    (q : Y.carrier × X.carrier) : (rightDualTensorIso X Y).hom.rel p q ↔ q = (p.2, p.1) := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  simp [rightDualTensorIso, rightDualIso, rightAdjointMate, ExactPairing.coevaluation]

/-- The group acting on itself by conjugation. -/
abbrev conjugation (G : Type) [Group G] {K : Subgroup G} : EquivariantRel G K :=
  { carrier := G
    action :=
      { smul := fun g h => g * h * g⁻¹
        one_smul := fun h => show 1 * h * 1⁻¹ = h by group
        mul_smul := fun g g' h => show g * g' * h * (g * g')⁻¹ = g * (g' * h * g'⁻¹) * g⁻¹ by
          group } }

/-- The group acting on itself from the left. -/
abbrev regular (G : Type) [Group G] {K : Subgroup G} : EquivariantRel G K :=
  ⟨G⟩

/-- The pairs `(h y, y)`: the projection of the end to `X ⊗ X*`. -/
def actionGraph (X : EquivariantRel G K) : (conjugation G : EquivariantRel G K) ⟶ X ⊗ X :=
  ⟨fun (h : G) (p : X.carrier × X.carrier) => p.1 = h • p.2,
    fun g _ (h : G) (p : X.carrier × X.carrier) (e : p.1 = h • p.2) =>
      show g • p.1 = (g * h * g⁻¹ : G) • g • p.2 by
        rw [smul_smul, e, smul_smul]; congr 1; group⟩

@[simp]
theorem actionGraph_rel (X : EquivariantRel G K) (h : G) (p : X.carrier × X.carrier) :
    (actionGraph X).rel h p ↔ p.1 = h • p.2 :=
  Iff.rfl

@[simp]
theorem graph_rel {X Y : EquivariantRel G K} (f : X.carrier → Y.carrier)
    (hf : ∀ (g : G) x, f (g • x) = g • f x) (x : X.carrier) (y : Y.carrier) :
    (graph f hf).rel x y ↔ y = f x :=
  Iff.rfl

/-- The multiplication as a relation. -/
def groupMul : (conjugation G : EquivariantRel G K) ⊗ (conjugation G : EquivariantRel G K) ⟶ (conjugation G : EquivariantRel G K) :=
  ⟨fun (p : G × G) (h : G) => h = p.1 * p.2,
    fun g _ (p : G × G) (h : G) (e : h = p.1 * p.2) =>
      show g * h * g⁻¹ = g * p.1 * g⁻¹ * (g * p.2 * g⁻¹) by subst e; group⟩

/-- The diagonal as a relation. -/
def groupDiag : (conjugation G : EquivariantRel G K) ⟶ (conjugation G : EquivariantRel G K) ⊗ (conjugation G : EquivariantRel G K) :=
  ⟨fun (h : G) (p : G × G) => p.1 = h ∧ p.2 = h,
    fun g _ (h : G) (p : G × G) ⟨e, e'⟩ => by subst e; exact ⟨rfl, by rw [← e']; rfl⟩⟩

/-- The neutral element as a morphism from the unit. -/
def groupOne : 𝟙_ (EquivariantRel G K) ⟶ (conjugation G : EquivariantRel G K) :=
  ⟨fun _ (h : G) => h = 1,
    fun g _ _ (h : G) (e : h = 1) => show g * h * g⁻¹ = 1 by subst e; group⟩

/-- The inversion as a relation. -/
def groupInv : (conjugation G : EquivariantRel G K) ⟶ (conjugation G : EquivariantRel G K) :=
  ⟨fun (h k : G) => k = h⁻¹,
    fun g _ (h k : G) (e : k = h⁻¹) => show g * k * g⁻¹ = (g * h * g⁻¹)⁻¹ by subst e; group⟩

/-- The whole group as a form. -/
def groupTotal : (conjugation G : EquivariantRel G K) ⟶ 𝟙_ (EquivariantRel G K) :=
  ⟨fun _ _ => True, fun _ _ _ _ _ => trivial⟩

theorem wedge_determined {M : EquivariantRel G K} (g : ∀ X : EquivariantRel G K, M ⟶ X ⊗ Xᘁ)
    (hg : ∀ {X Y : EquivariantRel G K} (f : X ⟶ Y), g X ≫ f ▷ Xᘁ = g Y ≫ Y ◁ fᘁ)
    (m : M.carrier) (X : EquivariantRel G K) (x y : X.carrier) :
    (g X).rel m (x, y) ↔ ∃ k : G, (g (regular G)).rel m (k, (1 : G)) ∧ x = k • y := by
  have e := congrArg (fun r : M ⟶ X ⊗ (regular G)ᘁ => r.rel m (x, (1 : G)))
    (hg (X := regular G) (Y := X)
      (EquivariantRel.graph (fun k : G => k • y) fun a k => mul_smul a k y))
  simp at e
  exact e.symm

theorem wedge_translate {M : EquivariantRel G K} (g : ∀ X : EquivariantRel G K, M ⟶ X ⊗ Xᘁ)
    (hg : ∀ {X Y : EquivariantRel G K} (f : X ⟶ Y), g X ≫ f ▷ Xᘁ = g Y ≫ Y ◁ fᘁ)
    (m : M.carrier) (a b : G) :
    (g (regular G)).rel m (a, b) ↔ (g (regular G)).rel m (a * b⁻¹, (1 : G)) := by
  rw [wedge_determined g hg m (regular G) a b]
  refine ⟨fun ⟨k, hk, e⟩ => ?_, fun h => ⟨a * b⁻¹, h, show a = a * b⁻¹ * b by group⟩⟩
  rw [show a = k * b from e, mul_inv_cancel_right]
  exact hk

theorem actionGraph_dinatural {X Y : EquivariantRel G} (f : X ⟶ Y) :
    actionGraph X ≫ f ▷ Xᘁ = actionGraph Y ≫ Y ◁ fᘁ := by
    ext (h : G) ⟨y, x⟩
    simp
    refine ⟨fun e => ⟨h⁻¹ • y, (smul_inv_smul h y).symm, ?_⟩, fun ⟨y', e, e'⟩ => ?_⟩
    · rw [← f.invariant_iff (g := h) trivial, smul_inv_smul]
      exact e
    · rw [e, f.invariant_iff (g := h) trivial]
      exact e'

theorem actionGraph_universal (M : EquivariantRel G K) (g : ∀ X : EquivariantRel G K, M ⟶ X ⊗ Xᘁ)
    (hg : ∀ {X Y : EquivariantRel G K} (f : X ⟶ Y), g X ≫ f ▷ Xᘁ = g Y ≫ Y ◁ fᘁ) :
    ∃! h : M ⟶ (conjugation G : EquivariantRel G K), ∀ X, h ≫ actionGraph X = g X := by
    refine ⟨⟨fun m (k : G) => (g (regular G)).rel m (k, (1 : G)), fun a ha m (k : G) e => ?_⟩,
      fun X => ?_, fun r hr => ?_⟩
    · have e' := (g (regular G)).invariant a ha m _ e
      exact (wedge_translate g hg _ (a * k) (a * 1)).1 e' |> fun h => by
        rw [mul_one] at h
        exact h
    · ext m ⟨x, y⟩
      rw [wedge_determined g hg]
      exact Iff.rfl
    · ext m (k : G)
      have e := congrArg (fun s : M ⟶ regular G ⊗ (regular G)ᘁ => s.rel m (k, (1 : G)))
        (hr (regular G))
      simp at e
      exact e

theorem actionGraph_pair_ext {M : EquivariantRel G K} {f g : M ⟶ (conjugation G : EquivariantRel G K) ⊗ (conjugation G : EquivariantRel G K)}
    (h : ∀ X Y : EquivariantRel G K,
      f ≫ (actionGraph X ⊗ₘ actionGraph Y) = g ≫ (actionGraph X ⊗ₘ actionGraph Y)) : f = g := by
    ext m ⟨(a : G), (b : G)⟩
    have e := congrArg (fun s : M ⟶ (regular G ⊗ (regular G)ᘁ) ⊗ regular G ⊗ (regular G)ᘁ =>
      s.rel m ((a, (1 : G)), b, (1 : G))) (h (regular G) (regular G))
    simp at e
    exact e

theorem groupMul_actionGraph (X : EquivariantRel G K) : groupMul ≫ actionGraph X =
    (actionGraph X ⊗ₘ actionGraph X) ≫ (α_ X Xᘁ (X ⊗ Xᘁ)).hom ≫ X ◁ (α_ Xᘁ X Xᘁ).inv ≫
      X ◁ (ε_ X Xᘁ ▷ Xᘁ) ≫ X ◁ (λ_ Xᘁ).hom := by
    ext ⟨(a : G), (b : G)⟩ ⟨x, z⟩
    simp [groupMul]
    exact mul_smul a b z |>.symm ▸ Iff.rfl

theorem groupOne_actionGraph (X : EquivariantRel G K) : groupOne ≫ actionGraph X = η_ X Xᘁ := by
    ext ⟨⟩ ⟨x, y⟩
    simp [groupOne, eq_comm]

theorem actionGraph_unit : actionGraph (G := G) (𝟙_ (EquivariantRel G K)) = groupTotal ≫
    (RightRigidCategory.rightDual (𝟙_ (EquivariantRel G K))).exact.coevaluation := by
    ext (h : G) ⟨⟨⟩, ⟨⟩⟩
    simp [groupTotal]
    exact Subsingleton.elim (α := PUnit) _ _

theorem groupDiag_actionGraph (X Y : EquivariantRel G K) :
    groupDiag ≫ (actionGraph X ⊗ₘ actionGraph Y) = actionGraph (X ⊗ Y) ≫
      (X ⊗ Y) ◁ (rightDualTensorIso X Y).hom ≫ (α_ X Y (Yᘁ ⊗ Xᘁ)).hom ≫
      X ◁ (α_ Y Yᘁ Xᘁ).inv ≫ X ◁ (β_ (Y ⊗ Yᘁ) Xᘁ).hom ≫ (α_ X Xᘁ (Y ⊗ Yᘁ)).inv := by
    ext (h : G) ⟨⟨x, x'⟩, y, y'⟩
    simp [groupDiag]
    aesop

theorem groupInv_actionGraph (X : EquivariantRel G K) :
    groupInv ≫ actionGraph X ≫ (BalancedCategory.twist X).inv ▷ Xᘁ ≫ (β_ Xᘁ X).inv ≫
      Xᘁ ◁ RibbonCategory.canonicalPivotal X = actionGraph Xᘁ := by
    ext (h : G) ⟨y, x⟩
    simp [groupInv, eq_inv_smul_iff, eq_comm]

theorem ribbon_actionGraph (X : EquivariantRel G K) :
    (Iso.refl ((conjugation G : EquivariantRel G K))).hom ≫ actionGraph X =
      actionGraph X ≫ (BalancedCategory.twist X).hom ▷ Xᘁ := by
    ext (h : G) ⟨x, y⟩
    simp [BalancedCategory.twist]


end EquivariantRel

end CategoryTheory
