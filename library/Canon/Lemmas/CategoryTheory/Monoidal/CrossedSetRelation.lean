/-
The ribbon category of relations between crossed sets of a group.
-/
import Canon.CategoryTheory.Monoidal.Ribbon.Balanced
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Tactic.Group

/-!
# Relations between crossed sets

A crossed set of a group `G` is a set with an action of `G` and a degree in `G` with
`|g x| = g |x| g⁻¹`.  Relations that are invariant and preserve the degree are the morphisms of a
ribbon category: the tensor product is the product with multiplied degrees, the braiding takes
`(x, y)` to `(|x| y, x)`, the twist takes `x` to `|x| x` and the right dual inverts the degree.
The braiding is not symmetric and the twist is not trivial; for a group that is not commutative
the degree is not invariant, unlike in `CategoryTheory.AbelianCrossedRel`.

* `CategoryTheory.CrossedSetRel G`: the category.
* `CategoryTheory.CrossedSetRel.translations`: the group acting on itself from the left, with
  degrees conjugate to a given element.
-/

open CategoryTheory MonoidalCategory

namespace CategoryTheory

/-- A crossed set of the group `G`. -/
structure CrossedSetRel (G : Type) [Group G] : Type 1 where
  /-- The set. -/
  carrier : Type
  /-- The action. -/
  [action : MulAction G carrier]
  /-- The degree. -/
  deg : carrier → G
  /-- The degree is equivariant for conjugation. -/
  deg_smul : ∀ (g : G) (x : carrier), deg (g • x) = g * deg x * g⁻¹

namespace CrossedSetRel

variable {G : Type} [Group G]

@[reducible]
instance mulAction (X : CrossedSetRel G) : MulAction G X.carrier :=
  X.action

/-- An invariant relation between elements of equal degree. -/
@[ext]
structure Hom (X Y : CrossedSetRel G) where
  /-- The relation. -/
  rel : X.carrier → Y.carrier → Prop
  /-- It is invariant. -/
  invariant : ∀ (g : G) x y, rel x y → rel (g • x) (g • y)
  /-- It preserves degrees. -/
  deg_eq : ∀ x y, rel x y → Y.deg y = X.deg x

theorem Hom.invariant_iff {X Y : CrossedSetRel G} (f : Hom X Y) (g : G) (x : X.carrier)
    (y : Y.carrier) : f.rel (g • x) (g • y) ↔ f.rel x y :=
  ⟨fun h => by simpa using f.invariant g⁻¹ _ _ h, f.invariant g x y⟩

/-- The graph of an equivariant map that preserves degrees. -/
def graph {X Y : CrossedSetRel G} (f : X.carrier → Y.carrier)
    (hf : ∀ (g : G) x, f (g • x) = g • f x) (hd : ∀ x, Y.deg (f x) = X.deg x) : Hom X Y :=
  ⟨fun x y => y = f x, by rintro g x y rfl; exact (hf g x).symm,
    by rintro x y rfl; exact hd x⟩

instance category : Category (CrossedSetRel G) where
  Hom := Hom
  id X := ⟨fun x y => y = x, by rintro g x y rfl; rfl, by rintro x y rfl; rfl⟩
  comp f h := ⟨fun x z => ∃ y, f.rel x y ∧ h.rel y z,
    fun g x z ⟨y, a, b⟩ => ⟨g • y, f.invariant g x y a, h.invariant g y z b⟩,
    fun x z ⟨y, a, b⟩ => (h.deg_eq y z b).trans (f.deg_eq x y a)⟩
  id_comp f := by ext x y; simp
  comp_id f := by ext x y; simp
  assoc f h k := by
    ext x w
    exact ⟨fun ⟨z, ⟨y, a, b⟩, c⟩ => ⟨y, a, z, b, c⟩, fun ⟨y, a, z, b, c⟩ => ⟨z, ⟨y, a, b⟩, c⟩⟩

@[ext]
theorem hom_ext {X Y : CrossedSetRel G} {f h : X ⟶ Y} (e : ∀ x y, f.rel x y ↔ h.rel x y) : f = h :=
  Hom.ext (funext fun x => funext fun y => propext (e x y))

@[simp]
theorem comp_rel {X Y Z : CrossedSetRel G} (f : X ⟶ Y) (h : Y ⟶ Z) (x : X.carrier)
    (z : Z.carrier) : (f ≫ h).rel x z ↔ ∃ y, f.rel x y ∧ h.rel y z :=
  Iff.rfl

@[simp]
theorem id_rel (X : CrossedSetRel G) (x y : X.carrier) : (𝟙 X : X ⟶ X).rel x y ↔ y = x :=
  Iff.rfl

/-- The isomorphism of an equivariant bijection that preserves degrees. -/
def isoOfEquiv {X Y : CrossedSetRel G} (e : X.carrier ≃ Y.carrier)
    (he : ∀ (g : G) x, e (g • x) = g • e x) (hd : ∀ x, Y.deg (e x) = X.deg x) : X ≅ Y where
  hom := graph e he hd
  inv := graph e.symm (fun g y => e.injective (by simp [he]))
    fun y => by rw [← hd (e.symm y), e.apply_symm_apply]
  hom_inv_id := by ext x x'; simp [graph]
  inv_hom_id := by ext y y'; simp [graph]

/-- The product of two crossed sets, with the product of the degrees. -/
abbrev prod (X Y : CrossedSetRel G) : CrossedSetRel G where
  carrier := X.carrier × Y.carrier
  deg p := X.deg p.1 * Y.deg p.2
  deg_smul g p := by simp only [Prod.smul_fst, Prod.smul_snd, deg_smul]; group

/-- The point, of neutral degree. -/
abbrev point : CrossedSetRel G :=
  { carrier := PUnit
    action :=
      { smul := fun _ _ => PUnit.unit
        one_smul := fun _ => rfl
        mul_smul := fun _ _ _ => rfl }
    deg := fun _ => 1
    deg_smul := fun g _ => by group }

/-- The crossed set with the inverse degrees. -/
abbrev dual (X : CrossedSetRel G) : CrossedSetRel G where
  carrier := X.carrier
  deg x := (X.deg x)⁻¹
  deg_smul g x := by rw [deg_smul]; group

/-- The group acting on itself from the left, the neutral element having degree `h`. -/
abbrev translations (h : G) : CrossedSetRel G where
  carrier := G
  deg k := k * h * k⁻¹
  deg_smul g k := by simp only [smul_eq_mul]; group

/-- The product of two relations. -/
def prodHom {X₁ Y₁ X₂ Y₂ : CrossedSetRel G} (f : X₁ ⟶ Y₁) (h : X₂ ⟶ Y₂) :
    prod X₁ X₂ ⟶ prod Y₁ Y₂ :=
  ⟨fun x y => f.rel x.1 y.1 ∧ h.rel x.2 y.2,
    fun g _ _ ⟨a, b⟩ => ⟨f.invariant g _ _ a, h.invariant g _ _ b⟩,
    fun x y ⟨a, b⟩ => show Y₁.deg y.1 * Y₂.deg y.2 = X₁.deg x.1 * X₂.deg x.2 by
      rw [f.deg_eq _ _ a, h.deg_eq _ _ b]⟩

@[reducible] instance monoidalStruct : MonoidalCategoryStruct (CrossedSetRel G) where
  tensorObj := prod
  tensorHom := prodHom
  whiskerLeft X _ _ f := prodHom (𝟙 X) f
  whiskerRight f Y := prodHom f (𝟙 Y)
  tensorUnit := point
  associator X Y Z := isoOfEquiv (Equiv.prodAssoc X.carrier Y.carrier Z.carrier) (fun _ _ => rfl)
    fun _ => (mul_assoc _ _ _).symm
  leftUnitor X := isoOfEquiv (Equiv.punitProd X.carrier) (fun _ _ => rfl)
    fun _ => (one_mul _).symm
  rightUnitor X := isoOfEquiv (Equiv.prodPUnit X.carrier) (fun _ _ => rfl)
    fun _ => (mul_one _).symm

@[simp]
theorem tensorHom_rel {X₁ Y₁ X₂ Y₂ : CrossedSetRel G} (f : X₁ ⟶ Y₁) (h : X₂ ⟶ Y₂)
    (x : X₁.carrier × X₂.carrier) (y : Y₁.carrier × Y₂.carrier) :
    (f ⊗ₘ h).rel x y ↔ f.rel x.1 y.1 ∧ h.rel x.2 y.2 :=
  Iff.rfl

@[simp]
theorem whiskerLeft_rel (X : CrossedSetRel G) {Y Z : CrossedSetRel G} (f : Y ⟶ Z)
    (x : X.carrier × Y.carrier) (y : X.carrier × Z.carrier) :
    (X ◁ f).rel x y ↔ y.1 = x.1 ∧ f.rel x.2 y.2 :=
  Iff.rfl

@[simp]
theorem whiskerRight_rel {Y Z : CrossedSetRel G} (f : Y ⟶ Z) (X : CrossedSetRel G)
    (x : Y.carrier × X.carrier) (y : Z.carrier × X.carrier) :
    (f ▷ X).rel x y ↔ f.rel x.1 y.1 ∧ y.2 = x.2 :=
  Iff.rfl

@[simp]
theorem associator_hom_rel (X Y Z : CrossedSetRel G)
    (x : (X.carrier × Y.carrier) × Z.carrier) (y : X.carrier × Y.carrier × Z.carrier) :
    (α_ X Y Z).hom.rel x y ↔ y = (x.1.1, x.1.2, x.2) :=
  Iff.rfl

@[simp]
theorem associator_inv_rel (X Y Z : CrossedSetRel G)
    (y : X.carrier × Y.carrier × Z.carrier) (x : (X.carrier × Y.carrier) × Z.carrier) :
    (α_ X Y Z).inv.rel y x ↔ x = ((y.1, y.2.1), y.2.2) :=
  Iff.rfl

@[simp]
theorem leftUnitor_hom_rel (X : CrossedSetRel G) (x : PUnit × X.carrier) (y : X.carrier) :
    (λ_ X).hom.rel x y ↔ y = x.2 :=
  Iff.rfl

@[simp]
theorem leftUnitor_inv_rel (X : CrossedSetRel G) (y : X.carrier) (x : PUnit × X.carrier) :
    (λ_ X).inv.rel y x ↔ x = (PUnit.unit, y) :=
  Iff.rfl

@[simp]
theorem rightUnitor_hom_rel (X : CrossedSetRel G) (x : X.carrier × PUnit) (y : X.carrier) :
    (ρ_ X).hom.rel x y ↔ y = x.1 :=
  Iff.rfl

@[simp]
theorem rightUnitor_inv_rel (X : CrossedSetRel G) (y : X.carrier) (x : X.carrier × PUnit) :
    (ρ_ X).inv.rel y x ↔ x = (y, PUnit.unit) :=
  Iff.rfl

@[simp]
theorem exists_tensor {X Y : CrossedSetRel G} {p : (X ⊗ Y).carrier → Prop} :
    (∃ x, p x) ↔ ∃ a b, p (a, b) :=
  ⟨fun ⟨x, h⟩ => ⟨x.1, x.2, h⟩, fun ⟨a, b, h⟩ => ⟨(a, b), h⟩⟩

@[simp]
theorem pair_eq_iff {X Y : CrossedSetRel G} (p q : (X ⊗ Y).carrier) :
    p = q ↔ p.1 = q.1 ∧ p.2 = q.2 :=
  Prod.ext_iff

@[simp]
theorem exists_unit {p : (𝟙_ (CrossedSetRel G)).carrier → Prop} :
    (∃ x, p x) ↔ p PUnit.unit :=
  ⟨fun ⟨PUnit.unit, h⟩ => h, fun h => ⟨_, h⟩⟩

@[reducible]
instance monoidalCategory : MonoidalCategory (CrossedSetRel G) where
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

/-- The exchange of the factors through the action of the degree of the first. -/
def exchange (X Y : CrossedSetRel G) : X ⊗ Y ≅ Y ⊗ X :=
  isoOfEquiv
    { toFun := fun p => (X.deg p.1 • p.2, p.1)
      invFun := fun q => (q.2, (X.deg q.2)⁻¹ • q.1)
      left_inv := fun p => Prod.ext rfl (inv_smul_smul _ _)
      right_inv := fun q => Prod.ext (smul_inv_smul _ _) rfl }
    (fun g p => Prod.ext (show X.deg (g • p.1) • g • p.2 = g • X.deg p.1 • p.2 by
      rw [X.deg_smul, smul_smul, smul_smul]; congr 1; group) rfl)
    fun p => show Y.deg (X.deg p.1 • p.2) * X.deg p.1 = X.deg p.1 * Y.deg p.2 by
      rw [Y.deg_smul]; group

@[simp]
theorem deg_tensor (X Y : CrossedSetRel G) (p : (X ⊗ Y).carrier) :
    (X ⊗ Y).deg p = X.deg p.1 * Y.deg p.2 :=
  rfl

@[simp]
theorem smul_tensor_fst (X Y : CrossedSetRel G) (g : G) (p : (X ⊗ Y).carrier) :
    (g • p).1 = g • p.1 :=
  rfl

@[simp]
theorem smul_tensor_snd (X Y : CrossedSetRel G) (g : G) (p : (X ⊗ Y).carrier) :
    (g • p).2 = g • p.2 :=
  rfl

theorem exchange_hom_rel (X Y : CrossedSetRel G) (x : X.carrier × Y.carrier)
    (y : Y.carrier × X.carrier) : (exchange X Y).hom.rel x y ↔ y = (X.deg x.1 • x.2, x.1) :=
  Iff.rfl

instance braidedCategory : BraidedCategory (CrossedSetRel G) where
  braiding := exchange
  braiding_naturality_right X Y Z f := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp [exchange_hom_rel]
    constructor
    · rintro ⟨y, hy, rfl, rfl⟩
      exact ⟨f.invariant _ _ _ hy, rfl⟩
    · rintro ⟨h, rfl⟩
      exact ⟨(X.deg d)⁻¹ • c, by simpa using f.invariant (X.deg d)⁻¹ _ _ h, by simp⟩
  braiding_naturality_left f Z := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp [exchange_hom_rel]
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨by rw [f.deg_eq _ _ h], h⟩
    · rintro ⟨rfl, h⟩
      exact ⟨h, by rw [f.deg_eq _ _ h]⟩
  hexagon_forward X Y Z := by
    ext ⟨⟨a, b⟩, c⟩ ⟨b', c', a'⟩
    simp [exchange_hom_rel]
  hexagon_reverse X Y Z := by
    ext ⟨a, b, c⟩ ⟨⟨c', a'⟩, b'⟩
    simp [exchange_hom_rel, mul_smul]
    aesop

@[simp]
theorem braiding_hom_rel (X Y : CrossedSetRel G) (x : X.carrier × Y.carrier)
    (y : Y.carrier × X.carrier) : (β_ X Y).hom.rel x y ↔ y = (X.deg x.1 • x.2, x.1) :=
  Iff.rfl

@[simp]
theorem braiding_inv_rel (X Y : CrossedSetRel G) (y : Y.carrier × X.carrier)
    (x : X.carrier × Y.carrier) : (β_ X Y).inv.rel y x ↔ x = (y.2, (X.deg y.2)⁻¹ • y.1) :=
  Iff.rfl

/-- The diagonal as coevaluation and evaluation. -/
@[reducible]
instance exactPairing (X : CrossedSetRel G) : ExactPairing X (dual X) where
  coevaluation' :=
    ⟨fun _ (p : X.carrier × X.carrier) => p.2 = p.1,
      fun g _ (p : X.carrier × X.carrier) (h : p.2 = p.1) => congrArg (g • ·) h,
      fun _ (p : X.carrier × X.carrier) (h : p.2 = p.1) =>
        show X.deg p.1 * (X.deg p.2)⁻¹ = 1 by rw [h, mul_inv_cancel]⟩
  evaluation' :=
    ⟨fun (p : X.carrier × X.carrier) _ => p.2 = p.1,
      fun g (p : X.carrier × X.carrier) _ (h : p.2 = p.1) => congrArg (g • ·) h,
      fun (p : X.carrier × X.carrier) _ (h : p.2 = p.1) =>
        show 1 = (X.deg p.1)⁻¹ * X.deg p.2 by rw [h, inv_mul_cancel]⟩
  coevaluation_evaluation' := by
    ext ⟨a, ⟨⟩⟩ ⟨⟨⟩, b⟩; simp
  evaluation_coevaluation' := by
    ext ⟨⟨⟩, a⟩ ⟨b, ⟨⟩⟩; simp

@[reducible]
instance rightRigidCategory : RightRigidCategory (CrossedSetRel G) where
  rightDual X := ⟨dual X⟩

@[simp]
theorem deg_rightDual (X : CrossedSetRel G) (x : X.carrier) : Xᘁ.deg x = (X.deg x)⁻¹ :=
  rfl

@[simp]
theorem deg_tensorUnit (x : (𝟙_ (CrossedSetRel G)).carrier) : (𝟙_ (CrossedSetRel G)).deg x = 1 :=
  rfl

@[simp]
theorem coevaluation_rel (X : CrossedSetRel G) (p : X.carrier × X.carrier) :
    (η_ X Xᘁ).rel PUnit.unit p ↔ p.2 = p.1 :=
  Iff.rfl

@[simp]
theorem evaluation_rel (X : CrossedSetRel G) (p : X.carrier × X.carrier) :
    (ε_ X Xᘁ).rel p PUnit.unit ↔ p.2 = p.1 :=
  Iff.rfl

/-- The adjoint mate of a relation is its transpose. -/
@[simp]
theorem rightAdjointMate_rel {X Y : CrossedSetRel G} (f : X ⟶ Y) (y : Y.carrier)
    (x : X.carrier) : (fᘁ).rel y x ↔ f.rel x y := by
  unfold rightAdjointMate
  simp

/-- The action of the degree on each element. -/
def degreeTwist (X : CrossedSetRel G) : X ≅ X :=
  isoOfEquiv
    { toFun := fun x => X.deg x • x
      invFun := fun x => (X.deg x)⁻¹ • x
      left_inv := fun x => show (X.deg (X.deg x • x))⁻¹ • X.deg x • x = x by
        rw [X.deg_smul, smul_smul]; group; exact one_smul G x
      right_inv := fun x => show X.deg ((X.deg x)⁻¹ • x) • (X.deg x)⁻¹ • x = x by
        rw [X.deg_smul, smul_smul]; group; exact one_smul G x }
    (fun g x => show X.deg (g • x) • g • x = g • X.deg x • x by
      rw [X.deg_smul, smul_smul, smul_smul]; congr 1; group)
    fun x => show X.deg (X.deg x • x) = X.deg x by rw [X.deg_smul]; group

@[simp]
theorem degreeTwist_hom_rel (X : CrossedSetRel G) (x y : X.carrier) :
    (degreeTwist X).hom.rel x y ↔ y = X.deg x • x :=
  Iff.rfl

@[simp]
theorem degreeTwist_inv_rel (X : CrossedSetRel G) (x y : X.carrier) :
    (degreeTwist X).inv.rel x y ↔ y = (X.deg x)⁻¹ • x :=
  Iff.rfl

instance ribbonCategory : RibbonCategory (CrossedSetRel G) where
  twist := degreeTwist
  twist_naturality {X Y} f := by
    ext x y
    simp
    constructor
    · rintro ⟨y', h, rfl⟩
      rw [f.deg_eq _ _ h]
      exact f.invariant _ _ _ h
    · intro h
      refine ⟨(X.deg x)⁻¹ • y, ?_, ?_⟩
      · simpa using f.invariant (X.deg x)⁻¹ _ _ h
      · have hd := f.deg_eq _ _ h
        rw [X.deg_smul, mul_inv_cancel_right] at hd
        rw [Y.deg_smul, hd, smul_smul]
        group
        exact (one_smul G y).symm
  twist_tensor X Y := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp [deg_smul, smul_smul]
  twist_rightDual X := by
    ext x y
    simp
    constructor
    · rintro rfl
      rw [X.deg_smul, smul_smul]; group; exact (one_smul G x).symm
    · rintro rfl
      rw [X.deg_smul, smul_smul]; group; exact (one_smul G y).symm

@[simp]
theorem twist_inv_rel (X : CrossedSetRel G) (x y : X.carrier) :
    (BalancedCategory.twist X).inv.rel x y ↔ y = (X.deg x)⁻¹ • x :=
  Iff.rfl

@[simp]
theorem twist_hom_rel (X : CrossedSetRel G) (x y : X.carrier) :
    (BalancedCategory.twist X).hom.rel x y ↔ y = X.deg x • x :=
  Iff.rfl

/-- The pivotal map is the identity on elements. -/
@[simp]
theorem canonicalPivotal_rel (X : CrossedSetRel G) (x y : X.carrier) :
    (RibbonCategory.canonicalPivotal X).rel x y ↔ y = x := by
  unfold RibbonCategory.canonicalPivotal
  simp [deg_smul]

/-- The coevaluation of a product. -/
@[simp]
theorem tensor_coevaluation_rel (X Y : CrossedSetRel G)
    (p : (X.carrier × Y.carrier) × Y.carrier × X.carrier) :
    (ExactPairing.tensor (X₁ := X) (X₂ := Y) (Y₁ := Xᘁ) (Y₂ := Yᘁ)).coevaluation'.rel
      PUnit.unit p ↔ p.2 = (p.1.2, p.1.1) := by
  obtain ⟨⟨a, b⟩, c, d⟩ := p
  change (η_ X Xᘁ ⊗≫ (X ◁ η_ Y Yᘁ) ▷ Xᘁ ⊗≫ 𝟙 ((X ⊗ Y) ⊗ Yᘁ ⊗ Xᘁ)).rel _ _ ↔ _
  simp [monoidalComp]

/-- The identification of the dual of a product is the exchange of the factors. -/
@[simp]
theorem rightDualTensorIso_rel (X Y : CrossedSetRel G) (p : X.carrier × Y.carrier)
    (q : Y.carrier × X.carrier) : (rightDualTensorIso X Y).hom.rel p q ↔ q = (p.2, p.1) := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  simp [rightDualTensorIso, rightDualIso, rightAdjointMate, ExactPairing.coevaluation]

end CrossedSetRel

end CategoryTheory
