import Mathlib.Algebra.Group.Action.Prod
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Tactic.Group

/-!
# Crossed sets and relations

For a group `G`, a crossed `G`-set is a set with an action of `G` and a degree in `G` such that
`|g • x| = g |x| g⁻¹`.  The crossed `G`-sets, with the relations that respect the action and the
degree as morphisms, form a braided monoidal category in which every object has a dual: the
tensor product is the product of sets, with `|(x, y)| = |x| |y|`, the braiding is the bijection
`(x, y) ↦ (|x| • y, x)`, and the dual of `X` is `X` with the inverse degree.  For a group that is
not abelian the braiding is not a symmetry, and the double braiding of `X* ⊗ X` with another
object is not the identity.
-/

open CategoryTheory MonoidalCategory

namespace CategoryTheory

/-- A crossed set of a group `G`: a set with an action of `G` and a degree in `G` such that
`|g • x| = g |x| g⁻¹`. -/
structure CrossedRel (G : Type) [Group G] where
  /-- The set of points. -/
  α : Type
  /-- The action of the group. -/
  [action : MulAction G α]
  /-- The degree of a point. -/
  deg : α → G
  deg_smul : ∀ (g : G) (x : α), deg (g • x) = g * deg x * g⁻¹

namespace CrossedRel

variable {G : Type} [Group G]

/-- The action of the group on the points of a crossed set. -/
instance (X : CrossedRel G) : MulAction G X.α :=
  X.action

/-- A morphism of crossed sets: a relation that respects the degree and the action. -/
@[ext]
structure Hom (X Y : CrossedRel G) where
  /-- The relation. -/
  rel : X.α → Y.α → Prop
  deg_eq : ∀ {x y}, rel x y → X.deg x = Y.deg y
  smul_rel : ∀ (g : G) {x y}, rel x y → rel (g • x) (g • y)

/-- The category of crossed sets of `G`: a morphism is a relation that respects the degree and the
action, and morphisms are composed as relations. -/
instance : Category (CrossedRel G) where
  Hom := Hom
  id _ := ⟨fun x y => x = y, fun h => h ▸ rfl, fun _ _ _ h => h ▸ rfl⟩
  comp f g := ⟨fun x z => ∃ y, f.rel x y ∧ g.rel y z,
    fun ⟨_, h₁, h₂⟩ => (f.deg_eq h₁).trans (g.deg_eq h₂),
    fun a _ _ ⟨y, h₁, h₂⟩ => ⟨a • y, f.smul_rel a h₁, g.smul_rel a h₂⟩⟩
  id_comp _ := Hom.ext (funext fun x => funext fun _ => propext
    ⟨fun ⟨_, h₁, h₂⟩ => h₁ ▸ h₂, fun h => ⟨x, rfl, h⟩⟩)
  comp_id _ := Hom.ext (funext fun _ => funext fun y => propext
    ⟨fun ⟨_, h₁, h₂⟩ => h₂ ▸ h₁, fun h => ⟨y, h, rfl⟩⟩)
  assoc _ _ _ := Hom.ext (funext fun _ => funext fun _ => propext
    ⟨fun ⟨z, ⟨w, h₁, h₂⟩, h₃⟩ => ⟨w, h₁, z, h₂, h₃⟩,
      fun ⟨w, h₁, z, h₂, h₃⟩ => ⟨z, ⟨w, h₁, h₂⟩, h₃⟩⟩)

/-- Two morphisms of crossed sets with the same relation are equal. -/
theorem hom_ext {X Y : CrossedRel G} {f g : X ⟶ Y}
    (h : ∀ x y, Hom.rel f x y ↔ Hom.rel g x y) : f = g :=
  Hom.ext (funext fun x => funext fun y => propext (h x y))

/-- The identity of a crossed set is the relation of equality. -/
@[simp] theorem rel_id (X : CrossedRel G) (x y : X.α) : Hom.rel (𝟙 X) x y ↔ x = y := Iff.rfl

/-- The composite `f ≫ g` relates `x` to `z` if and only if `f` relates `x` to some `y` that `g`
relates to `z`. -/
@[simp] theorem rel_comp {X Y Z : CrossedRel G} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.α) (z : Z.α) :
    Hom.rel (f ≫ g) x z ↔ ∃ y, Hom.rel f x y ∧ Hom.rel g y z := Iff.rfl

/-- Points that a morphism of crossed sets relates have the same degree. -/
theorem deg_eq {X Y : CrossedRel G} (f : X ⟶ Y) {x : X.α} {y : Y.α} (h : Hom.rel f x y) :
    X.deg x = Y.deg y :=
  Hom.deg_eq f h

/-- A morphism of crossed sets that relates `x` to `y` relates `g • x` to `g • y`. -/
theorem smul_rel {X Y : CrossedRel G} (f : X ⟶ Y) (g : G) {x : X.α} {y : Y.α}
    (h : Hom.rel f x y) : Hom.rel f (g • x) (g • y) :=
  Hom.smul_rel f g h

/-- A morphism of crossed sets relates `g • x` to `g • y` if and only if it relates `x` to `y`. -/
theorem smul_rel_iff {X Y : CrossedRel G} (f : X ⟶ Y) (g : G) {x : X.α} {y : Y.α} :
    Hom.rel f (g • x) (g • y) ↔ Hom.rel f x y :=
  ⟨fun h => by simpa using smul_rel f g⁻¹ h, smul_rel f g⟩

/-- A morphism of crossed sets relates `g • x` to `y` if and only if it relates `x` to `g⁻¹ • y`. -/
theorem rel_smul_left {X Y : CrossedRel G} (f : X ⟶ Y) (g : G) {x : X.α} {y : Y.α} :
    Hom.rel f (g • x) y ↔ Hom.rel f x (g⁻¹ • y) := by
  rw [← smul_rel_iff f g (y := g⁻¹ • y), smul_inv_smul]

/-- The isomorphism of crossed sets given by a bijection that respects the action and the
degree. -/
def isoOfEquiv {X Y : CrossedRel G} (e : X.α ≃ Y.α) (hs : ∀ (g : G) (x : X.α), e (g • x) = g • e x)
    (hd : ∀ x, Y.deg (e x) = X.deg x) : X ≅ Y where
  hom := (⟨fun x y => e x = y, fun h => h ▸ (hd _).symm, fun g _ _ h => h ▸ hs g _⟩ : Hom X Y)
  inv := (⟨fun y x => e.symm y = x, fun {y x} h => by rw [← h, ← hd, e.apply_symm_apply],
    fun g y x h => by rw [← h, e.symm_apply_eq, hs, e.apply_symm_apply]⟩ : Hom Y X)
  hom_inv_id := hom_ext fun x y => ⟨fun ⟨_, h₁, h₂⟩ => by
      subst h₁
      exact (e.symm_apply_apply x).symm.trans h₂,
    fun h => ⟨e x, rfl, (e.symm_apply_apply x).trans h⟩⟩
  inv_hom_id := hom_ext fun x y => ⟨fun ⟨_, h₁, h₂⟩ => by
      subst h₁
      exact (e.apply_symm_apply x).symm.trans h₂,
    fun h => ⟨e.symm x, rfl, (e.apply_symm_apply x).trans h⟩⟩

/-- The tensor product of two crossed sets: the product of the sets, with the product of the
degrees. -/
abbrev tens (X Y : CrossedRel G) : CrossedRel G where
  α := X.α × Y.α
  deg p := X.deg p.1 * Y.deg p.2
  deg_smul g p := by
    rw [Prod.smul_fst, Prod.smul_snd, X.deg_smul, Y.deg_smul]
    group

/-- The unit crossed set: a point of degree `1`. -/
abbrev unit : CrossedRel G where
  α := PUnit
  action :=
    { smul := fun _ _ => PUnit.unit, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  deg _ := 1
  deg_smul g _ := by group

/-- The tensor product of two morphisms of crossed sets. -/
def tensHom {X₁ Y₁ X₂ Y₂ : CrossedRel G} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) : tens X₁ X₂ ⟶ tens Y₁ Y₂ :=
  (⟨fun p q => Hom.rel f p.1 q.1 ∧ Hom.rel g p.2 q.2,
    fun ⟨h₁, h₂⟩ => congrArg₂ (· * ·) (deg_eq f h₁) (deg_eq g h₂),
    fun a _ _ ⟨h₁, h₂⟩ => ⟨smul_rel f a h₁, smul_rel g a h₂⟩⟩ : Hom (tens X₁ X₂) (tens Y₁ Y₂))

/-- The tensor product of crossed sets: the product of the sets with the product of the degrees, the
unit being a point of degree `1`; the associator and the unitors are the bijections of products of
sets. -/
instance : MonoidalCategoryStruct (CrossedRel G) where
  tensorObj := tens
  whiskerLeft X _ _ f := tensHom (𝟙 X) f
  whiskerRight f Y := tensHom f (𝟙 Y)
  tensorHom f g := tensHom f g
  tensorUnit := unit
  associator X Y Z := isoOfEquiv (X := tens (tens X Y) Z) (Y := tens X (tens Y Z))
    (Equiv.prodAssoc X.α Y.α Z.α) (fun _ _ => rfl) fun _ => (mul_assoc _ _ _).symm
  leftUnitor X := isoOfEquiv (X := tens unit X) (Y := X) (Equiv.punitProd X.α) (fun _ _ => rfl)
    fun _ => (one_mul _).symm
  rightUnitor X := isoOfEquiv (X := tens X unit) (Y := X) (Equiv.prodPUnit X.α) (fun _ _ => rfl)
    fun _ => (mul_one _).symm

/-- The tensor product `f ⊗ₘ g` of two morphisms of crossed sets relates two pairs if and only if
`f` relates their first components and `g` relates their second components. -/
@[simp] theorem rel_tensorHom {X₁ Y₁ X₂ Y₂ : CrossedRel G} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
    (p : X₁.α × X₂.α) (q : Y₁.α × Y₂.α) :
    Hom.rel (f ⊗ₘ g) p q ↔ Hom.rel f p.1 q.1 ∧ Hom.rel g p.2 q.2 := Iff.rfl

/-- The morphism `X ◁ f` relates two pairs if and only if their first components are equal and `f`
relates their second components. -/
@[simp] theorem rel_whiskerLeft (X : CrossedRel G) {Y Z : CrossedRel G} (f : Y ⟶ Z)
    (p : X.α × Y.α) (q : X.α × Z.α) :
    Hom.rel (X ◁ f) p q ↔ p.1 = q.1 ∧ Hom.rel f p.2 q.2 := Iff.rfl

/-- The morphism `f ▷ Z` relates two pairs if and only if `f` relates their first components and
their second components are equal. -/
@[simp] theorem rel_whiskerRight {X Y : CrossedRel G} (f : X ⟶ Y) (Z : CrossedRel G)
    (p : X.α × Z.α) (q : Y.α × Z.α) :
    Hom.rel (f ▷ Z) p q ↔ Hom.rel f p.1 q.1 ∧ p.2 = q.2 := Iff.rfl

/-- The associator of crossed sets relates `((x, y), z)` to `(x, y, z)` and to nothing else. -/
@[simp] theorem rel_associator_hom (X Y Z : CrossedRel G) (p : (X.α × Y.α) × Z.α)
    (q : X.α × Y.α × Z.α) : Hom.rel (α_ X Y Z).hom p q ↔ (p.1.1, p.1.2, p.2) = q := Iff.rfl

/-- The inverse of the associator of crossed sets relates `(x, y, z)` to `((x, y), z)` and to
nothing else. -/
@[simp] theorem rel_associator_inv (X Y Z : CrossedRel G) (q : X.α × Y.α × Z.α)
    (p : (X.α × Y.α) × Z.α) : Hom.rel (α_ X Y Z).inv q p ↔ ((q.1, q.2.1), q.2.2) = p := Iff.rfl

/-- The left unitor of a crossed set relates a pair `(u, x)` to `x` and to nothing else. -/
@[simp] theorem rel_leftUnitor_hom (X : CrossedRel G) (p : PUnit × X.α) (x : X.α) :
    Hom.rel (λ_ X).hom p x ↔ p.2 = x := Iff.rfl

/-- The inverse of the left unitor of a crossed set relates `x` to the pair of the point of the unit
and `x`, and to nothing else. -/
@[simp] theorem rel_leftUnitor_inv (X : CrossedRel G) (x : X.α) (p : PUnit × X.α) :
    Hom.rel (λ_ X).inv x p ↔ (PUnit.unit, x) = p := Iff.rfl

/-- The right unitor of a crossed set relates a pair `(x, u)` to `x` and to nothing else. -/
@[simp] theorem rel_rightUnitor_hom (X : CrossedRel G) (p : X.α × PUnit) (x : X.α) :
    Hom.rel (ρ_ X).hom p x ↔ p.1 = x := Iff.rfl

/-- The inverse of the right unitor of a crossed set relates `x` to the pair of `x` and the point of
the unit, and to nothing else. -/
@[simp] theorem rel_rightUnitor_inv (X : CrossedRel G) (x : X.α) (p : X.α × PUnit) :
    Hom.rel (ρ_ X).inv x p ↔ (x, PUnit.unit) = p := Iff.rfl

/-- An existential over the points of a tensor product is one over pairs of points. -/
theorem exists_tensor {X Y : CrossedRel G} {P : (X ⊗ Y).α → Prop} :
    (∃ p : (X ⊗ Y).α, P p) ↔ ∃ (x : X.α) (y : Y.α), P ((x, y) : X.α × Y.α) :=
  Prod.exists

/-- The crossed sets of `G` form a monoidal category. -/
instance : MonoidalCategory (CrossedRel G) where
  tensorHom_def f g := hom_ext fun p q => by
    simp only [rel_tensorHom, rel_comp, rel_whiskerLeft, rel_whiskerRight, exists_tensor]
    exact ⟨fun ⟨h₁, h₂⟩ => ⟨q.1, p.2, ⟨h₁, rfl⟩, rfl, h₂⟩, fun ⟨_, _, ⟨h₁, h₂⟩, h₃, h₄⟩ =>
      ⟨h₃ ▸ h₁, h₂ ▸ h₄⟩⟩
  id_tensorHom_id X Y := hom_ext fun p q => by
    simp only [rel_tensorHom, rel_id]
    exact Prod.ext_iff.symm
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := hom_ext fun p q => by
    simp only [rel_tensorHom, rel_comp, exists_tensor]
    exact ⟨fun ⟨a, b, ⟨h₁, h₂⟩, h₃, h₄⟩ => ⟨⟨a, h₁, h₃⟩, b, h₂, h₄⟩,
      fun ⟨⟨a, h₁, h₃⟩, b, h₂, h₄⟩ => ⟨a, b, ⟨h₁, h₂⟩, h₃, h₄⟩⟩
  whiskerLeft_id X Y := hom_ext fun p q => by
    simp only [rel_whiskerLeft, rel_id]
    exact Prod.ext_iff.symm
  id_whiskerRight X Y := hom_ext fun p q => by
    simp only [rel_whiskerRight, rel_id]
    exact Prod.ext_iff.symm
  associator_naturality f₁ f₂ f₃ := hom_ext fun p q => by
    simp only [rel_tensorHom, rel_comp, rel_associator_hom, exists_tensor, exists_eq_left']
    aesop
  leftUnitor_naturality f := hom_ext fun p q => by
    simp only [rel_whiskerLeft, rel_comp, rel_leftUnitor_hom, exists_tensor, exists_eq_left']
    aesop
  rightUnitor_naturality f := hom_ext fun p q => by
    simp only [rel_whiskerRight, rel_comp, rel_rightUnitor_hom, exists_tensor, exists_eq_left']
    aesop
  pentagon W X Y Z := hom_ext fun p q => by
    simp only [rel_whiskerLeft, rel_whiskerRight, rel_comp, rel_associator_hom, exists_tensor,
      exists_eq_left']
    aesop
  triangle X Y := hom_ext fun p q => by
    simp only [rel_whiskerLeft, rel_whiskerRight, rel_comp, rel_associator_hom,
      rel_leftUnitor_hom, rel_rightUnitor_hom, exists_eq_left']

/-- The degree of a pair in a tensor product of crossed sets is the product of the degrees of its
components. -/
@[simp] theorem deg_tensorObj (X Y : CrossedRel G) (p : X.α × Y.α) :
    (X ⊗ Y).deg p = X.deg p.1 * Y.deg p.2 := rfl

/-- The group acts on a tensor product of crossed sets componentwise. -/
@[simp] theorem smul_tensorObj (X Y : CrossedRel G) (g : G) (p : (X ⊗ Y).α) :
    g • p = ((g • p.1, g • p.2) : X.α × Y.α) := rfl

/-- The bijection of the braiding of crossed sets: `(x, y) ↦ (|x| • y, x)`. -/
def braidEquiv (X Y : CrossedRel G) : X.α × Y.α ≃ Y.α × X.α where
  toFun p := (X.deg p.1 • p.2, p.1)
  invFun q := (q.2, (X.deg q.2)⁻¹ • q.1)
  left_inv _ := Prod.ext rfl (inv_smul_smul _ _)
  right_inv _ := Prod.ext (smul_inv_smul _ _) rfl

/-- The braiding of crossed sets: the bijection `(x, y) ↦ (|x| • y, x)`. -/
def braid (X Y : CrossedRel G) : X ⊗ Y ≅ Y ⊗ X :=
  isoOfEquiv (X := X ⊗ Y) (Y := Y ⊗ X) (braidEquiv X Y)
    (fun g p => Prod.ext (by
      change X.deg (g • p.1) • g • p.2 = g • X.deg p.1 • p.2
      rw [X.deg_smul, smul_smul, smul_smul, inv_mul_cancel_right]) rfl)
    fun p => by
      change Y.deg (X.deg p.1 • p.2) * X.deg p.1 = X.deg p.1 * Y.deg p.2
      rw [Y.deg_smul, inv_mul_cancel_right]

/-- The isomorphism `braid X Y` of crossed sets relates `(x, y)` to `(|x| • y, x)` and to nothing
else. -/
@[simp] theorem rel_braid_hom (X Y : CrossedRel G) (p : X.α × Y.α) (q : Y.α × X.α) :
    Hom.rel (braid X Y).hom p q ↔ (X.deg p.1 • p.2, p.1) = q := Iff.rfl

/-- The crossed sets of `G` form a braided monoidal category, with the braiding `(x, y) ↦ (|x| • y,
x)`. -/
instance : BraidedCategory (CrossedRel G) where
  braiding := braid
  braiding_naturality_right X Y Z f := hom_ext fun p q => by
    simp only [rel_whiskerLeft, rel_whiskerRight, rel_comp, rel_braid_hom, exists_tensor,
      exists_eq_left']
    constructor
    · rintro ⟨x, y, ⟨rfl, h⟩, rfl⟩
      exact ⟨smul_rel f _ h, rfl⟩
    · rintro ⟨h, h'⟩
      exact ⟨p.1, (X.deg p.1)⁻¹ • q.1, ⟨rfl, (rel_smul_left f _).1 h⟩,
        Prod.ext (smul_inv_smul _ _) h'⟩
  braiding_naturality_left {X Y} f Z := hom_ext fun p q => by
    simp only [rel_whiskerLeft, rel_whiskerRight, rel_comp, rel_braid_hom, exists_tensor,
      exists_eq_left']
    constructor
    · rintro ⟨x, y, ⟨h, rfl⟩, rfl⟩
      exact ⟨by rw [deg_eq f h], h⟩
    · rintro ⟨h, h'⟩
      exact ⟨q.2, p.2, ⟨h', rfl⟩, Prod.ext (by rw [← deg_eq f h']; exact h) rfl⟩
  hexagon_forward X Y Z := hom_ext fun p q => by
    simp only [rel_whiskerLeft, rel_whiskerRight, rel_comp, rel_braid_hom, rel_associator_hom,
      exists_tensor, exists_eq_left', smul_tensorObj]
    aesop
  hexagon_reverse X Y Z := hom_ext fun p q => by
    simp only [rel_whiskerLeft, rel_whiskerRight, rel_comp, rel_braid_hom, rel_associator_inv,
      exists_tensor, exists_eq_left', deg_tensorObj, mul_smul]
    aesop

/-- The braiding of crossed sets relates `(x, y)` to `(|x| • y, x)` and to nothing else. -/
@[simp] theorem rel_braiding_hom (X Y : CrossedRel G) (p : X.α × Y.α) (q : Y.α × X.α) :
    Hom.rel (β_ X Y).hom p q ↔ (X.deg p.1 • p.2, p.1) = q := Iff.rfl

/-- The inverse of the braiding of crossed sets relates `(y, x)` to `(x, |x|⁻¹ • y)` and to nothing
else. -/
@[simp] theorem rel_braiding_inv (X Y : CrossedRel G) (q : Y.α × X.α) (p : X.α × Y.α) :
    Hom.rel (β_ X Y).inv q p ↔ (q.2, (X.deg q.2)⁻¹ • q.1) = p := Iff.rfl

/-- The dual of a crossed set: the same set and action, with the inverse degree. -/
abbrev dual (X : CrossedRel G) : CrossedRel G where
  α := X.α
  deg x := (X.deg x)⁻¹
  deg_smul g x := by
    rw [X.deg_smul]
    group

/-- The unit of the duality of a crossed set with its dual: the diagonal. -/
def dualUnit (X : CrossedRel G) : 𝟙_ (CrossedRel G) ⟶ X ⊗ dual X :=
  (⟨fun _ p => p.1 = p.2, fun {_ p} h => by
      change (1 : G) = X.deg p.1 * (X.deg p.2)⁻¹
      rw [h, mul_inv_cancel],
    fun g _ p h => congrArg (g • ·) h⟩ : Hom (𝟙_ (CrossedRel G)) (X ⊗ dual X))

/-- The counit of the duality of a crossed set with its dual: the diagonal. -/
def dualCounit (X : CrossedRel G) : dual X ⊗ X ⟶ 𝟙_ (CrossedRel G) :=
  (⟨fun p _ => p.1 = p.2, fun {p _} h => by
      change (X.deg p.1)⁻¹ * X.deg p.2 = (1 : G)
      rw [h, inv_mul_cancel],
    fun g p _ h => congrArg (g • ·) h⟩ : Hom (dual X ⊗ X) (𝟙_ (CrossedRel G)))

/-- The unit of the duality of a crossed set with its dual relates the point of the unit to the
pairs of equal points. -/
@[simp] theorem rel_dualUnit (X : CrossedRel G) (u : PUnit) (p : X.α × X.α) :
    Hom.rel (dualUnit X) u p ↔ p.1 = p.2 := Iff.rfl

/-- The counit of the duality of a crossed set with its dual relates the pairs of equal points to
the point of the unit. -/
@[simp] theorem rel_dualCounit (X : CrossedRel G) (p : X.α × X.α) (u : PUnit) :
    Hom.rel (dualCounit X) p u ↔ p.1 = p.2 := Iff.rfl

/-- The unit of the duality of the dual of a crossed set with the crossed set: the diagonal. -/
def dualUnit' (X : CrossedRel G) : 𝟙_ (CrossedRel G) ⟶ dual X ⊗ X :=
  (⟨fun _ p => p.1 = p.2, fun {_ p} h => by
      change (1 : G) = (X.deg p.1)⁻¹ * X.deg p.2
      rw [h, inv_mul_cancel],
    fun g _ p h => congrArg (g • ·) h⟩ : Hom (𝟙_ (CrossedRel G)) (dual X ⊗ X))

/-- The counit of the duality of the dual of a crossed set with the crossed set: the
diagonal. -/
def dualCounit' (X : CrossedRel G) : X ⊗ dual X ⟶ 𝟙_ (CrossedRel G) :=
  (⟨fun p _ => p.1 = p.2, fun {p _} h => by
      change X.deg p.1 * (X.deg p.2)⁻¹ = (1 : G)
      rw [h, mul_inv_cancel],
    fun g p _ h => congrArg (g • ·) h⟩ : Hom (X ⊗ dual X) (𝟙_ (CrossedRel G)))

/-- The unit of the duality of the dual of a crossed set with the crossed set relates the point of
the unit to the pairs of equal points. -/
@[simp] theorem rel_dualUnit' (X : CrossedRel G) (u : PUnit) (p : X.α × X.α) :
    Hom.rel (dualUnit' X) u p ↔ p.1 = p.2 := Iff.rfl

/-- The counit of the duality of the dual of a crossed set with the crossed set relates the pairs of
equal points to the point of the unit. -/
@[simp] theorem rel_dualCounit' (X : CrossedRel G) (p : X.α × X.α) (u : PUnit) :
    Hom.rel (dualCounit' X) p u ↔ p.1 = p.2 := Iff.rfl

/-- A crossed set and its dual form an exact pairing. -/
instance exactPairingDual (X : CrossedRel G) : ExactPairing X (dual X) where
  coevaluation' := dualUnit X
  evaluation' := dualCounit X
  coevaluation_evaluation' := hom_ext fun p q => by
    simp only [rel_whiskerLeft, rel_whiskerRight, rel_comp, rel_associator_inv, rel_dualUnit,
      rel_dualCounit, rel_rightUnitor_hom, rel_leftUnitor_inv, exists_tensor, exists_eq_left']
    aesop
  evaluation_coevaluation' := hom_ext fun p q => by
    simp only [rel_whiskerLeft, rel_whiskerRight, rel_comp, rel_associator_hom, rel_dualUnit,
      rel_dualCounit, rel_leftUnitor_hom, rel_rightUnitor_inv, exists_tensor, exists_eq_left']
    aesop

/-- The dual of a crossed set and the crossed set form an exact pairing. -/
instance exactPairingDual' (X : CrossedRel G) : ExactPairing (dual X) X where
  coevaluation' := dualUnit' X
  evaluation' := dualCounit' X
  coevaluation_evaluation' := hom_ext fun p q => by
    simp only [rel_whiskerLeft, rel_whiskerRight, rel_comp, rel_associator_inv, rel_dualUnit',
      rel_dualCounit', rel_rightUnitor_hom, rel_leftUnitor_inv, exists_tensor, exists_eq_left']
    aesop
  evaluation_coevaluation' := hom_ext fun p q => by
    simp only [rel_whiskerLeft, rel_whiskerRight, rel_comp, rel_associator_hom, rel_dualUnit',
      rel_dualCounit', rel_leftUnitor_hom, rel_rightUnitor_inv, exists_tensor, exists_eq_left']
    aesop

/-- Every crossed set has a right dual, the crossed set with the inverse degree. -/
instance : RightRigidCategory (CrossedRel G) where
  rightDual X := ⟨dual X⟩

/-- Every crossed set has a left dual, the crossed set with the inverse degree. -/
instance : LeftRigidCategory (CrossedRel G) where
  leftDual X := ⟨dual X⟩

/-- The monoidal category of crossed sets is closed. -/
instance : MonoidalClosed (CrossedRel G) :=
  monoidalClosedOfLeftRigidCategory _

end CrossedRel

end CategoryTheory
