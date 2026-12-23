/-
The ribbon category of graded sets with an action and invariant relations of degree one.
-/
import Canon.CategoryTheory.Monoidal.Ribbon.Balanced
import Canon.Lemmas.CategoryTheory.Monoidal.EquivariantRelation

/-!
# The category of crossed relations

For a commutative group `A` the sets with an action of `A` and a degree in `A` that the action
keeps, with invariant relations that keep the degree, form a ribbon category: a point passing in
front of another moves it by its degree, and the twist moves a point by its own degree.  The
braiding is symmetric only for the trivial group.  The pairs of a degree and an element, with the
graphs of the action on each degree, form a universal wedge.

* `CategoryTheory.AbelianCrossedRel A`: the category.
* `CategoryTheory.AbelianCrossedRel.degreeGraph`: the projections of the end.
-/

open CategoryTheory MonoidalCategory RibbonCategory

namespace CategoryTheory

/-- A set with an action of the commutative group `A` and an invariant degree in `A`. -/
structure AbelianCrossedRel (A : Type) [CommGroup A] : Type 1 where
  /-- The set with its action. -/
  obj : EquivariantRel A
  /-- The degree. -/
  deg : obj.carrier → A
  deg_smul : ∀ (a : A) x, deg (a • x) = deg x

namespace AbelianCrossedRel

variable {A : Type} [CommGroup A]

attribute [simp] deg_smul

/-- An invariant relation that keeps the degree. -/
@[ext]
structure Hom (X Y : AbelianCrossedRel A) where
  /-- The underlying relation. -/
  val : X.obj ⟶ Y.obj
  deg_eq : ∀ x y, val.rel x y → Y.deg y = X.deg x

instance category : Category (AbelianCrossedRel A) where
  Hom := Hom
  id X := ⟨𝟙 X.obj, by rintro x y (rfl : y = x); rfl⟩
  comp f g := ⟨f.val ≫ g.val, fun _ _ ⟨_, a, b⟩ => (g.deg_eq _ _ b).trans (f.deg_eq _ _ a)⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

@[ext]
theorem hom_ext {X Y : AbelianCrossedRel A} {f g : X ⟶ Y} (e : ∀ x y, f.val.rel x y ↔
    g.val.rel x y) :
    f = g :=
  Hom.ext (EquivariantRel.hom_ext e)

@[simp]
theorem comp_val {X Y Z : AbelianCrossedRel A} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).val = f.val ≫ g.val :=
  rfl

@[simp]
theorem id_val (X : AbelianCrossedRel A) : (𝟙 X : X ⟶ X).val = 𝟙 X.obj :=
  rfl

/-- The isomorphism of an equivariant bijection that keeps the degree. -/
def isoOfEquiv {X Y : AbelianCrossedRel A} (e : X.obj.carrier ≃ Y.obj.carrier)
    (he : ∀ (a : A) x, e (a • x) = a • e x) (hd : ∀ x, Y.deg (e x) = X.deg x) : X ≅ Y where
  hom := ⟨(EquivariantRel.isoOfEquiv e he).hom, fun x _ (h : _ = e x) => h ▸ hd x⟩
  inv := ⟨(EquivariantRel.isoOfEquiv e he).inv, fun y _ (h : _ = e.symm y) =>
    h ▸ (hd (e.symm y)).symm.trans (congrArg Y.deg (e.apply_symm_apply y))⟩
  hom_inv_id := Hom.ext (EquivariantRel.isoOfEquiv e he).hom_inv_id
  inv_hom_id := Hom.ext (EquivariantRel.isoOfEquiv e he).inv_hom_id

@[simp]
theorem isoOfEquiv_hom_rel {X Y : AbelianCrossedRel A} (e : X.obj.carrier ≃ Y.obj.carrier)
    (he : ∀ (a : A) x, e (a • x) = a • e x) (hd : ∀ x, Y.deg (e x) = X.deg x) (x) (y) :
    (isoOfEquiv e he hd).hom.val.rel x y ↔ y = e x :=
  Iff.rfl

@[simp]
theorem isoOfEquiv_inv_rel {X Y : AbelianCrossedRel A} (e : X.obj.carrier ≃ Y.obj.carrier)
    (he : ∀ (a : A) x, e (a • x) = a • e x) (hd : ∀ x, Y.deg (e x) = X.deg x) (y) (x) :
    (isoOfEquiv e he hd).inv.val.rel y x ↔ x = e.symm y :=
  Iff.rfl

/-- The product, whose degree is the product of the degrees. -/
abbrev prod (X Y : AbelianCrossedRel A) : AbelianCrossedRel A :=
  ⟨X.obj ⊗ Y.obj, fun p => X.deg p.1 * Y.deg p.2, fun a p =>
    congrArg₂ (· * ·) (X.deg_smul a p.1) (Y.deg_smul a p.2)⟩

/-- The product of two relations. -/
def prodHom {X₁ Y₁ X₂ Y₂ : AbelianCrossedRel A} (f : X₁ ⟶ Y₁) (h : X₂ ⟶ Y₂) :
    prod X₁ X₂ ⟶ prod Y₁ Y₂ :=
  ⟨f.val ⊗ₘ h.val, fun _ _ e => congrArg₂ (· * ·) (f.deg_eq _ _ e.1) (h.deg_eq _ _ e.2)⟩

@[reducible] instance monoidalStruct : MonoidalCategoryStruct (AbelianCrossedRel A) where
  tensorObj := prod
  tensorHom := prodHom
  whiskerLeft X _ _ f := prodHom (𝟙 X) f
  whiskerRight f Y := prodHom f (𝟙 Y)
  tensorUnit := ⟨𝟙_ (EquivariantRel A), fun _ => 1, fun _ _ => rfl⟩
  associator X Y Z := isoOfEquiv (Equiv.prodAssoc _ _ _) (fun _ _ => rfl)
    fun p => (mul_assoc (X.deg p.1.1) (Y.deg p.1.2) (Z.deg p.2)).symm
  leftUnitor X := isoOfEquiv (Equiv.punitProd _) (fun _ _ => rfl)
    fun p => (one_mul (X.deg p.2)).symm
  rightUnitor X := isoOfEquiv (Equiv.prodPUnit _) (fun _ _ => rfl)
    fun p => (mul_one (X.deg p.1)).symm

@[simp]
theorem tensorHom_val {X₁ Y₁ X₂ Y₂ : AbelianCrossedRel A} (f : X₁ ⟶ Y₁) (h : X₂ ⟶ Y₂) :
    (f ⊗ₘ h).val = f.val ⊗ₘ h.val :=
  rfl

@[simp]
theorem whiskerLeft_val (X : AbelianCrossedRel A) {Y Z : AbelianCrossedRel A} (f : Y ⟶ Z) :
    (X ◁ f).val = X.obj ◁ f.val :=
  rfl

@[simp]
theorem whiskerRight_val {Y Z : AbelianCrossedRel A} (f : Y ⟶ Z) (X : AbelianCrossedRel A) :
    (f ▷ X).val = f.val ▷ X.obj :=
  rfl

@[simp]
theorem associator_val (X Y Z : AbelianCrossedRel A) :
    (α_ X Y Z).hom.val = (α_ X.obj Y.obj Z.obj).hom ∧
      (α_ X Y Z).inv.val = (α_ X.obj Y.obj Z.obj).inv :=
  ⟨rfl, rfl⟩

@[simp]
theorem leftUnitor_val (X : AbelianCrossedRel A) :
    (λ_ X).hom.val = (λ_ X.obj).hom ∧ (λ_ X).inv.val = (λ_ X.obj).inv :=
  ⟨rfl, rfl⟩

@[simp]
theorem rightUnitor_val (X : AbelianCrossedRel A) :
    (ρ_ X).hom.val = (ρ_ X.obj).hom ∧ (ρ_ X).inv.val = (ρ_ X.obj).inv :=
  ⟨rfl, rfl⟩

@[reducible]
instance monoidalCategory : MonoidalCategory (AbelianCrossedRel A) where
  toMonoidalCategoryStruct := monoidalStruct
  tensorHom_def _ _ := Hom.ext (MonoidalCategory.tensorHom_def _ _)
  id_tensorHom_id _ _ := Hom.ext (MonoidalCategory.id_tensorHom_id _ _)
  tensorHom_comp_tensorHom _ _ _ _ := Hom.ext (MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _)
  whiskerLeft_id X Y := Hom.ext (MonoidalCategory.whiskerLeft_id X.obj Y.obj)
  id_whiskerRight X Y := Hom.ext (MonoidalCategory.id_whiskerRight X.obj Y.obj)
  associator_naturality _ _ _ := Hom.ext (MonoidalCategory.associator_naturality _ _ _)
  leftUnitor_naturality _ := Hom.ext (MonoidalCategory.leftUnitor_naturality _)
  rightUnitor_naturality _ := Hom.ext (MonoidalCategory.rightUnitor_naturality _)
  pentagon _ _ _ _ := Hom.ext (MonoidalCategory.pentagon _ _ _ _)
  triangle _ _ := Hom.ext (MonoidalCategory.triangle _ _)

@[simp]
theorem exists_tensor {X Y : AbelianCrossedRel A} {p : (X ⊗ Y).obj.carrier → Prop} :
    (∃ x, p x) ↔ ∃ a b, p (a, b) :=
  EquivariantRel.exists_tensor (X := X.obj) (Y := Y.obj)

@[simp]
theorem pair_eq_iff {X Y : AbelianCrossedRel A} (p q : (X ⊗ Y).obj.carrier) :
    p = q ↔ p.1 = q.1 ∧ p.2 = q.2 :=
  EquivariantRel.pair_eq_iff (X := X.obj) (Y := Y.obj) p q

@[simp]
theorem exists_unit {p : (𝟙_ (AbelianCrossedRel A)).obj.carrier → Prop} :
    (∃ x, p x) ↔ p PUnit.unit :=
  EquivariantRel.exists_unit

@[simp]
theorem deg_tensor (X Y : AbelianCrossedRel A) (p : (X ⊗ Y).obj.carrier) :
    (X ⊗ Y).deg p = X.deg p.1 * Y.deg p.2 :=
  rfl

@[simp]
theorem deg_unit (x : (𝟙_ (AbelianCrossedRel A)).obj.carrier) : (𝟙_ (AbelianCrossedRel A)).deg x =
    1 :=
  rfl

@[simp]
theorem smul_tensor (X Y : AbelianCrossedRel A) (a : A) (p : (X ⊗ Y).obj.carrier) :
    a • p = (a • p.1, a • p.2) :=
  rfl

/-- A point passing in front of another moves it by its degree. -/
def swap (X Y : AbelianCrossedRel A) :
    X.obj.carrier × Y.obj.carrier ≃ Y.obj.carrier × X.obj.carrier where
  toFun p := (X.deg p.1 • p.2, p.1)
  invFun q := (q.2, (X.deg q.2)⁻¹ • q.1)
  left_inv p := by simp
  right_inv q := by simp

instance braidedCategory : BraidedCategory (AbelianCrossedRel A) where
  braiding X Y := isoOfEquiv (swap X Y)
    (fun a p => Prod.ext (by
      show X.deg (a • p.1) • a • p.2 = a • X.deg p.1 • p.2
      rw [X.deg_smul, smul_smul, smul_smul, mul_comm]) rfl)
    (fun p => by
      show Y.deg (X.deg p.1 • p.2) * X.deg p.1 = X.deg p.1 * Y.deg p.2
      rw [Y.deg_smul, mul_comm])
  braiding_naturality_right X Y Z f := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp [swap]
    constructor
    · rintro ⟨z, h, rfl, rfl⟩
      exact ⟨rfl, f.val.invariant _ trivial _ _ h⟩
    · rintro ⟨rfl, h⟩
      exact ⟨(X.deg d)⁻¹ • c, by
        rw [← f.val.invariant_iff (g := X.deg d) trivial, smul_inv_smul]; exact h, by simp, rfl⟩
  braiding_naturality_left {X Y} f Z := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp [swap]
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨congrArg (· • b) (f.deg_eq _ _ h), h⟩
    · rintro ⟨rfl, h⟩
      exact ⟨h, (congrArg (· • b) (f.deg_eq _ _ h)).symm⟩
  hexagon_forward X Y Z := by
    ext ⟨⟨a, b⟩, c⟩ ⟨b', c', a'⟩
    simp [swap]
  hexagon_reverse X Y Z := by
    ext ⟨a, b, c⟩ ⟨⟨c', a'⟩, b'⟩
    simp [swap, mul_smul]
    aesop

@[simp]
theorem braiding_hom_rel (X Y : AbelianCrossedRel A) (p : X.obj.carrier × Y.obj.carrier)
    (q : Y.obj.carrier × X.obj.carrier) :
    (β_ X Y).hom.val.rel p q ↔ q = (X.deg p.1 • p.2, p.1) :=
  Iff.rfl

@[simp]
theorem braiding_inv_rel (X Y : AbelianCrossedRel A) (q : Y.obj.carrier × X.obj.carrier)
    (p : X.obj.carrier × Y.obj.carrier) :
    (β_ X Y).inv.val.rel q p ↔ p = (q.2, (X.deg q.2)⁻¹ • q.1) :=
  Iff.rfl

/-- The dual: the inverse degree. -/
abbrev dual (X : AbelianCrossedRel A) : AbelianCrossedRel A :=
  ⟨X.obj, fun x => (X.deg x)⁻¹, fun a x => congrArg (·⁻¹) (X.deg_smul a x)⟩

/-- The diagonal as coevaluation and evaluation. -/
@[reducible]
instance exactPairing (X : AbelianCrossedRel A) : ExactPairing X X.dual where
  coevaluation' := ⟨η_ X.obj (X.obj)ᘁ, fun _ p (e : p.2 = p.1) => by
    show X.deg p.1 * (X.deg p.2)⁻¹ = 1
    rw [e, mul_inv_cancel]⟩
  evaluation' := ⟨ε_ X.obj (X.obj)ᘁ, fun p _ (e : p.2 = p.1) => by
    show 1 = (X.deg p.1)⁻¹ * X.deg p.2
    rw [e, inv_mul_cancel]⟩
  coevaluation_evaluation' := Hom.ext (ExactPairing.coevaluation_evaluation X.obj (X.obj)ᘁ)
  evaluation_coevaluation' := Hom.ext (ExactPairing.evaluation_coevaluation X.obj (X.obj)ᘁ)

@[reducible]
instance rightRigidCategory : RightRigidCategory (AbelianCrossedRel A) where
  rightDual X := ⟨X.dual⟩

@[simp]
theorem coevaluation_rel (X : AbelianCrossedRel A) (p : X.obj.carrier × X.obj.carrier) :
    (η_ X Xᘁ).val.rel PUnit.unit p ↔ p.2 = p.1 :=
  Iff.rfl

@[simp]
theorem evaluation_rel (X : AbelianCrossedRel A) (p : X.obj.carrier × X.obj.carrier) :
    (ε_ X Xᘁ).val.rel p PUnit.unit ↔ p.2 = p.1 :=
  Iff.rfl

@[simp]
theorem deg_rightDual (X : AbelianCrossedRel A) (x : X.obj.carrier) : (Xᘁ).deg x = (X.deg x)⁻¹ :=
  rfl

/-- The adjoint mate of a relation is its transpose. -/
@[simp]
theorem rightAdjointMate_rel {X Y : AbelianCrossedRel A} (f : X ⟶ Y) (y : Y.obj.carrier)
    (x : X.obj.carrier) : (fᘁ).val.rel y x ↔ f.val.rel x y :=
  EquivariantRel.rightAdjointMate_rel f.val y x

instance ribbonCategory : RibbonCategory (AbelianCrossedRel A) where
  twist X := isoOfEquiv
    { toFun := fun x => X.deg x • x
      invFun := fun x => (X.deg x)⁻¹ • x
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
    (fun a x => by
      show X.deg (a • x) • a • x = a • X.deg x • x
      rw [X.deg_smul, smul_smul, smul_smul, mul_comm])
    (fun x => X.deg_smul _ _)
  twist_naturality {X Y} f := by
    ext x y
    simp
    constructor
    · rintro ⟨z, h, rfl⟩
      rw [f.deg_eq _ _ h]
      exact f.val.invariant _ trivial _ _ h
    · intro h
      have hd : Y.deg y = X.deg x := (f.deg_eq _ _ h).trans (X.deg_smul _ _)
      refine ⟨(Y.deg y)⁻¹ • y, ?_, by simp⟩
      rw [← f.val.invariant_iff (g := Y.deg y) trivial, smul_inv_smul]
      rwa [hd]
  twist_tensor X Y := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp [smul_smul, mul_comm]
  twist_rightDual X := by
    ext x y
    simp
    constructor
    · rintro rfl; simp
    · rintro rfl; simp

@[simp]
theorem twist_hom_rel (X : AbelianCrossedRel A) (x y : X.obj.carrier) :
    (BalancedCategory.twist X).hom.val.rel x y ↔ y = X.deg x • x :=
  Iff.rfl

@[simp]
theorem twist_inv_rel (X : AbelianCrossedRel A) (x y : X.obj.carrier) :
    (BalancedCategory.twist X).inv.val.rel x y ↔ y = (X.deg x)⁻¹ • x :=
  Iff.rfl

@[simp]
theorem canonicalPivotal_rel (X : AbelianCrossedRel A) (x y : X.obj.carrier) :
    (RibbonCategory.canonicalPivotal X).val.rel x y ↔ y = x := by
  unfold RibbonCategory.canonicalPivotal
  simp

/-- The identification of the dual of a product is the exchange of the factors. -/
@[simp]
theorem rightDualTensorIso_rel (X Y : AbelianCrossedRel A) (p : X.obj.carrier × Y.obj.carrier)
    (q : Y.obj.carrier × X.obj.carrier) :
    (rightDualTensorIso X Y).hom.val.rel p q ↔ q = (p.2, p.1) :=
  EquivariantRel.rightDualTensorIso_rel X.obj Y.obj p q

/-- The object of the end: pairs of a degree and an element, with trivial action and degree. -/
abbrev fullObj (A : Type) [CommGroup A] : AbelianCrossedRel A where
  obj :=
    { carrier := A × A
      action :=
        { smul := fun _ p => p
          one_smul := fun _ => rfl
          mul_smul := fun _ _ _ => rfl } }
  deg _ := 1
  deg_smul _ _ := rfl

/-- A relation out of the object of the end. -/
def fullHom {Y : AbelianCrossedRel A} (R : A × A → Y.obj.carrier → Prop)
    (hR : ∀ (a : A) p y, R p y → R p (a • y)) (hd : ∀ p y, R p y → Y.deg y = 1) : fullObj A ⟶ Y :=
  ⟨⟨R, fun a _ p y h => hR a p y h⟩, hd⟩

@[simp]
theorem fullHom_rel {Y : AbelianCrossedRel A} (R : A × A → Y.obj.carrier → Prop)
    (hR : ∀ (a : A) p y, R p y → R p (a • y)) (hd : ∀ p y, R p y → Y.deg y = 1) (p) (y) :
    (fullHom R hR hd).val.rel p y ↔ R p y :=
  Iff.rfl

/-- The free orbit of degree `d`. -/
abbrev orbit (d : A) : AbelianCrossedRel A :=
  ⟨EquivariantRel.regular A, fun _ => d, fun _ _ => rfl⟩

/-- The pairs `(a y, y)` with `y` of degree `d`: the projections of the end. -/
def degreeGraph (X : AbelianCrossedRel A) : fullObj A ⟶ X ⊗ Xᘁ :=
  fullHom (fun p q => q.1 = p.2 • q.2 ∧ X.deg q.2 = p.1)
    (fun a p q h => ⟨by
      show a • q.1 = p.2 • a • q.2
      rw [h.1, smul_smul, smul_smul, mul_comm], (X.deg_smul a q.2).trans h.2⟩)
    (fun p q h => by
      show X.deg q.1 * (X.deg q.2)⁻¹ = 1
      rw [h.1, X.deg_smul, mul_inv_cancel])

@[simp]
theorem degreeGraph_rel (X : AbelianCrossedRel A) (p : A × A) (q : X.obj.carrier × X.obj.carrier) :
    (degreeGraph X).val.rel p q ↔ q.1 = p.2 • q.2 ∧ X.deg q.2 = p.1 :=
  Iff.rfl

theorem wedge_determined {M : AbelianCrossedRel A} (g : ∀ X : AbelianCrossedRel A, M ⟶ X ⊗ Xᘁ)
    (hg : ∀ {X Y : AbelianCrossedRel A} (f : X ⟶ Y), g X ≫ f ▷ Xᘁ = g Y ≫ Y ◁ fᘁ)
    (m : M.obj.carrier) (X : AbelianCrossedRel A) (x y : X.obj.carrier) :
    (g X).val.rel m (x, y) ↔
      ∃ k : A, (g (orbit (X.deg y))).val.rel m (k, (1 : A)) ∧ x = k • y := by
  have e := congrArg (fun r : M ⟶ X ⊗ (orbit (X.deg y))ᘁ => r.val.rel m (x, (1 : A)))
    (hg (X := orbit (X.deg y)) (Y := X)
      ⟨EquivariantRel.graph (fun k : A => k • y) (fun a k => mul_smul a k y),
        fun k _ (h : _ = k • y) => h ▸ X.deg_smul k y⟩)
  simp at e
  exact e.symm

end AbelianCrossedRel

end CategoryTheory
