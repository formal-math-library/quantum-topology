import Canon.CategoryTheory.Monoidal.Ribbon.FreeOnObject
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace CategoryTheory.RibbonFreeOnObjectSanity

open MonoidalCategory RibbonCategory

universe v u

section Model

variable (M : Type) [CommGroup M]

/-- In `Discrete M`, `⟨m⁻¹⟩` is a right dual of `⟨m⟩`, with unit and counit the only
morphisms `⟨1⟩ ⟶ ⟨m m⁻¹⟩` and `⟨m⁻¹ m⟩ ⟶ ⟨1⟩`.

Catalogue: qt-def-free-ribbon-category-on-one-object. -/
instance exactPairingInv (X : Discrete M) : ExactPairing X ⟨X.as⁻¹⟩ where
  coevaluation' := Discrete.eqToHom (by simp)
  evaluation' := Discrete.eqToHom (by simp)
  coevaluation_evaluation' := Subsingleton.elim _ _
  evaluation_coevaluation' := Subsingleton.elim _ _

/-- `Discrete M` is right rigid, `⟨m⟩* = ⟨m⁻¹⟩`.

Catalogue: qt-def-free-ribbon-category-on-one-object. -/
instance rightRigid : RightRigidCategory (Discrete M) where
  rightDual X := { rightDual := ⟨X.as⁻¹⟩ }

/-- `Discrete M` with the identity twist is a ribbon category; all its equations hold
because every hom-set has at most one element.

Catalogue: qt-def-free-ribbon-category-on-one-object. -/
instance ribbon : RibbonCategory (Discrete M) where
  twist X := Iso.refl X
  twist_naturality _ := Subsingleton.elim _ _
  twist_tensor _ _ := Subsingleton.elim _ _
  twist_rightDual _ := Subsingleton.elim _ _

end Model

/-- Non-example: the unit object of `Discrete (Multiplicative (ZMod 2))` is not a free ribbon
category on one object. The target `Discrete (Multiplicative ℤ)` with `X = ⟨1⟩` is not reached:
a monoidal functor sends the unit to an object isomorphic to the unit.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Remark 8.10.3, pdf p. 233.
Catalogue: qt-def-free-ribbon-category-on-one-object. -/
theorem unit_not_free :
    ¬ IsFreeOnObject.{0, 0, 0, 0} (𝟙_ (Discrete (Multiplicative (ZMod 2)))) := by
  intro hfree
  obtain ⟨⟨F, _, _, h⟩, _⟩ :=
    hfree (Discrete (Multiplicative ℤ)) ⟨Multiplicative.ofAdd 1⟩
  have e := Discrete.eq_of_hom ((Functor.Monoidal.εIso F).hom ≫ eqToHom h)
  have e' := congrArg Multiplicative.toAdd e
  simp at e'

/-- Non-example: the generator `⟨1⟩` of `Discrete (Multiplicative (ZMod 2))` is not free, though
every object is a tensor power of it: a monoidal functor carries `⟨1⟩ ⊗ ⟨1⟩ = 𝟙` to
`X ⊗ X ≅ 𝟙`, which fails for `X = ⟨1⟩` in `Discrete (Multiplicative ℤ)`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Remark 8.10.3, pdf p. 233.
Catalogue: qt-def-free-ribbon-category-on-one-object. -/
theorem generator_of_order_two_not_free :
    ¬ IsFreeOnObject.{0, 0, 0, 0}
      (⟨Multiplicative.ofAdd 1⟩ : Discrete (Multiplicative (ZMod 2))) := by
  intro hfree
  obtain ⟨⟨F, _, _, h⟩, _⟩ :=
    hfree (Discrete (Multiplicative ℤ)) ⟨Multiplicative.ofAdd 1⟩
  have hgg : (⟨Multiplicative.ofAdd 1⟩ : Discrete (Multiplicative (ZMod 2))) ⊗
      ⟨Multiplicative.ofAdd 1⟩ = 𝟙_ _ := by
    ext
    decide
  have i := eqToHom (congrArg₂ (· ⊗ ·) h h).symm ≫
    (Functor.Monoidal.μIso F _ _).hom ≫ eqToHom (congrArg F.obj hgg) ≫
      (Functor.Monoidal.εIso F).inv
  have e' := congrArg Multiplicative.toAdd (Discrete.eq_of_hom i)
  simp at e'

variable {R : Type u} [Category.{v} R] [MonoidalCategory R] [BraidedCategory R]
  [RightRigidCategory R] [RibbonCategory R]

/-- Ribbon functors out of a free pair `(R, G)` are compatible with twists. Hence, as soon as one
ribbon category `D : Type` has an object with non-identity twist, the twist of `G` is not the
identity either.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Remark 8.10.3, pdf p. 233.
Catalogue: qt-def-free-ribbon-category-on-one-object. -/
theorem twist_ne_id_of_isFreeOnObject {G : R} (hG : IsFreeOnObject.{v, u, 0, 0} G)
    (D : Type) [Category.{0} D] [MonoidalCategory D] [BraidedCategory D] [RightRigidCategory D]
    [RibbonCategory D] (X : D) (hX : (BalancedCategory.twist X).hom ≠ 𝟙 X) :
    (BalancedCategory.twist G).hom ≠ 𝟙 G := by
  intro hθ
  obtain ⟨⟨F, _, hbal, h⟩, _⟩ := hG D X
  subst h
  apply hX
  rw [← hbal.map_twist, hθ, F.map_id]

/-- The identity functor is balanced.

Catalogue: qt-def-free-ribbon-category-on-one-object. -/
instance idIsBalanced : (𝟭 R).IsBalanced := ⟨fun _ => rfl⟩

/-- The clause ⸤uniquely determined⸥: if `(R, G)` is free, a braided balanced endofunctor `F`
with `F G = G` is isomorphic to the identity functor by a monoidal natural isomorphism that is
the identity on `G`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Remark 8.10.3, pdf p. 233.
Catalogue: qt-def-free-ribbon-category-on-one-object. -/
theorem iso_id_of_isFreeOnObject {G : R} (hG : IsFreeOnObject.{v, u, v, u} G) (F : R ⥤ R)
    [F.Braided] [F.IsBalanced] (h : F.obj G = G) :
    ∃ θ : F ≅ 𝟭 R, NatTrans.IsMonoidal θ.hom ∧ θ.hom.app G = eqToHom h := by
  obtain ⟨_, huniq⟩ := hG R G
  obtain ⟨θ, ⟨hθ, hG'⟩, _⟩ :=
    huniq F (𝟭 R) inferInstance inferInstance inferInstance inferInstance h rfl
  exact ⟨θ, hθ, hG'⟩

/-- A line of degree `as`.

Catalogue: qt-def-free-ribbon-category-on-one-object. -/
structure Ln where
  /-- The degree. -/
  as : ℤ

/-- The scalars allowed from `X` to `Y`, zero unless the degrees agree.

Catalogue: qt-def-free-ribbon-category-on-one-object. -/
def homSub (X Y : Ln) : Submodule ℂ ℂ where
  carrier := {z | X.as ≠ Y.as → z = 0}
  add_mem' {a b} ha hb := by
    change X.as ≠ Y.as → a = 0 at ha
    change X.as ≠ Y.as → b = 0 at hb
    change X.as ≠ Y.as → a + b = 0
    intro h; rw [ha h, hb h, add_zero]
  zero_mem' := by change X.as ≠ Y.as → (0 : ℂ) = 0; exact fun _ => rfl
  smul_mem' c z hz := by
    change X.as ≠ Y.as → z = 0 at hz
    change X.as ≠ Y.as → c • z = 0
    intro h; rw [hz h, smul_zero]

/-- Composition multiplies scalars.

Catalogue: qt-def-free-ribbon-category-on-one-object. -/
def lcomp {X Y Z : Ln} (f : homSub X Y) (g : homSub Y Z) : homSub X Z :=
  ⟨f.1 * g.1, show X.as ≠ Z.as → f.1 * g.1 = 0 from fun h => by
    by_cases hXY : X.as = Y.as
    · rw [(g.2 : Y.as ≠ Z.as → g.1 = 0) (fun e => h (hXY.trans e)), mul_zero]
    · rw [(f.2 : X.as ≠ Y.as → f.1 = 0) hXY, zero_mul]⟩

/-- Graded lines form a category.

Catalogue: qt-def-free-ribbon-category-on-one-object. -/
instance lnCategory : Category Ln where
  Hom X Y := homSub X Y
  id X := ⟨1, show X.as ≠ X.as → (1 : ℂ) = 0 from fun h => (h rfl).elim⟩
  comp := lcomp
  id_comp _ := Subtype.ext (one_mul _)
  comp_id _ := Subtype.ext (mul_one _)
  assoc _ _ _ := Subtype.ext (mul_assoc _ _ _)

/-- The scalar of a morphism.

Catalogue: qt-def-free-ribbon-category-on-one-object. -/
def v {X Y : Ln} (f : X ⟶ Y) : ℂ := Subtype.val (f : homSub X Y)

/-- Morphisms are determined by their scalars.

Catalogue: qt-def-free-ribbon-category-on-one-object. -/
theorem hom_ext {X Y : Ln} {f g : X ⟶ Y} (h : v f = v g) : f = g := Subtype.ext h

/-- A morphism across degrees has scalar `0`.

Catalogue: qt-def-free-ribbon-category-on-one-object. -/
theorem v_eq_zero {X Y : Ln} (f : X ⟶ Y) (h : X.as ≠ Y.as) : v f = 0 :=
  ((f : homSub X Y).2 : X.as ≠ Y.as → v f = 0) h

/-- The morphism with scalar `z` between lines of equal degree.

Catalogue: qt-def-free-ribbon-category-on-one-object. -/
def ofEq {X Y : Ln} (h : X.as = Y.as) (z : ℂ) : X ⟶ Y :=
  ⟨z, show X.as ≠ Y.as → z = 0 from fun h' => (h' h).elim⟩

/-- The morphism with scalar `z`, given that `z = 0` across degrees.

Catalogue: qt-def-free-ribbon-category-on-one-object. -/
def mk {X Y : Ln} (z : ℂ) (hz : X.as ≠ Y.as → z = 0) : X ⟶ Y := ⟨z, hz⟩

/-- The scalar of `ofEq h z` is `z`.

Catalogue: qt-def-free-ribbon-category-on-one-object. -/
@[simp] theorem v_ofEq {X Y : Ln} (h : X.as = Y.as) (z : ℂ) : v (ofEq h z) = z := rfl

/-- The scalar of `mk z hz` is `z`.

Catalogue: qt-def-free-ribbon-category-on-one-object. -/
@[simp] theorem v_mk {X Y : Ln} (z : ℂ) (hz : X.as ≠ Y.as → z = 0) : v (mk z hz) = z := rfl

/-- The identity has scalar `1`.

Catalogue: qt-def-free-ribbon-category-on-one-object. -/
@[simp] theorem v_id (X : Ln) : v (𝟙 X) = 1 := rfl

/-- Composition multiplies scalars.

Catalogue: qt-def-free-ribbon-category-on-one-object. -/
@[simp] theorem v_comp {X Y Z : Ln} (f : X ⟶ Y) (g : Y ⟶ Z) : v (f ≫ g) = v f * v g := rfl

/-- A morphism is zero or between equal objects.

Catalogue: qt-def-free-ribbon-category-on-one-object. -/
theorem deg_cases {X Y : Ln} (f : X ⟶ Y) : X = Y ∨ v f = 0 := by
  by_cases h : X.as = Y.as
  · exact Or.inl (congrArg Ln.mk h)
  · exact Or.inr (v_eq_zero f h)

/-- The isomorphism with scalar `1` between lines of equal degree.

Catalogue: qt-def-free-ribbon-category-on-one-object. -/
def isoOfEq {X Y : Ln} (h : X.as = Y.as) : X ≅ Y :=
  ⟨ofEq h 1, ofEq h.symm 1, hom_ext (mul_one 1), hom_ext (mul_one 1)⟩

/-- The tensor product adds degrees and multiplies scalars.

Catalogue: qt-def-free-ribbon-category-on-one-object. -/
instance lnMonoidalStruct : MonoidalCategoryStruct Ln where
  tensorObj X Y := ⟨X.as + Y.as⟩
  whiskerLeft X _ _ f := mk (v f) (fun h => v_eq_zero f (fun e => h (congrArg (X.as + ·) e)))
  whiskerRight f Y := mk (v f) (fun h => v_eq_zero f (fun e => h (congrArg (· + Y.as) e)))
  tensorHom f g := mk (v f * v g) (fun h => by
    rcases deg_cases f with rfl | hf
    · rw [v_eq_zero g (fun e => h (congrArg (_ + ·) e)), mul_zero]
    · rw [hf, zero_mul])
  tensorUnit := ⟨0⟩
  associator X Y Z := isoOfEq (add_assoc X.as Y.as Z.as)
  leftUnitor X := isoOfEq (zero_add X.as)
  rightUnitor X := isoOfEq (add_zero X.as)

/-- The degree of a tensor product is the sum of the degrees.

Catalogue: qt-def-free-ribbon-category-on-one-object. -/
@[simp] theorem tensorObj_as (X Y : Ln) : (X ⊗ Y).as = X.as + Y.as := rfl

/-- Whiskering on the left keeps the scalar.

Catalogue: qt-def-free-ribbon-category-on-one-object. -/
@[simp] theorem v_whiskerLeft (X : Ln) {Y Z : Ln} (f : Y ⟶ Z) : v (X ◁ f) = v f := rfl

/-- Whiskering on the right keeps the scalar.

Catalogue: qt-def-free-ribbon-category-on-one-object. -/
@[simp] theorem v_whiskerRight {X Y : Ln} (f : X ⟶ Y) (Z : Ln) : v (f ▷ Z) = v f := rfl

/-- The tensor product of morphisms multiplies scalars.

Catalogue: qt-def-free-ribbon-category-on-one-object. -/
@[simp] theorem v_tensorHom {X₁ Y₁ X₂ Y₂ : Ln} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    v (f ⊗ₘ g) = v f * v g := rfl

/-- The associator has scalar `1`.

Catalogue: qt-def-free-ribbon-category-on-one-object. -/
@[simp] theorem v_associator_hom (X Y Z : Ln) : v (α_ X Y Z).hom = 1 := rfl

/-- The inverse associator has scalar `1`.

Catalogue: qt-def-free-ribbon-category-on-one-object. -/
@[simp] theorem v_associator_inv (X Y Z : Ln) : v (α_ X Y Z).inv = 1 := rfl

/-- The left unitor has scalar `1`.

Catalogue: qt-def-free-ribbon-category-on-one-object. -/
@[simp] theorem v_leftUnitor_hom (X : Ln) : v (λ_ X).hom = 1 := rfl

/-- The inverse left unitor has scalar `1`.

Catalogue: qt-def-free-ribbon-category-on-one-object. -/
@[simp] theorem v_leftUnitor_inv (X : Ln) : v (λ_ X).inv = 1 := rfl

/-- The right unitor has scalar `1`.

Catalogue: qt-def-free-ribbon-category-on-one-object. -/
@[simp] theorem v_rightUnitor_hom (X : Ln) : v (ρ_ X).hom = 1 := rfl

/-- The inverse right unitor has scalar `1`.

Catalogue: qt-def-free-ribbon-category-on-one-object. -/
@[simp] theorem v_rightUnitor_inv (X : Ln) : v (ρ_ X).inv = 1 := rfl

/-- Graded lines form a monoidal category.

Catalogue: qt-def-free-ribbon-category-on-one-object. -/
instance lnMonoidal : MonoidalCategory Ln where
  tensorHom_def _ _ := hom_ext (by simp)
  id_tensorHom_id _ _ := hom_ext (by simp)
  tensorHom_comp_tensorHom _ _ _ _ := hom_ext (by simp [mul_left_comm, mul_assoc])
  whiskerLeft_id _ _ := hom_ext (by simp)
  id_whiskerRight _ _ := hom_ext (by simp)
  associator_naturality _ _ _ := hom_ext (by simp [mul_assoc])
  leftUnitor_naturality _ := hom_ext (by simp)
  rightUnitor_naturality _ := hom_ext (by simp)
  pentagon _ _ _ _ := hom_ext (by simp)
  triangle _ _ := hom_ext (by simp)

/-- Lines of opposite degrees are dual, unit and counit of scalar `1`.

Catalogue: qt-def-free-ribbon-category-on-one-object. -/
@[instance_reducible] def pair (X Y : Ln) (h : X.as + Y.as = 0) : ExactPairing X Y where
  coevaluation' := ofEq h.symm 1
  evaluation' := ofEq ((add_comm Y.as X.as).trans h) 1
  coevaluation_evaluation' := hom_ext (by simp)
  evaluation_coevaluation' := hom_ext (by simp)

/-- Right duals `⟨a⟩ᘁ = ⟨-a⟩`.

Catalogue: qt-def-free-ribbon-category-on-one-object. -/
instance lnRightRigid : RightRigidCategory Ln where
  rightDual X := { rightDual := ⟨-X.as⟩, exact := pair X ⟨-X.as⟩ (add_neg_cancel X.as) }

/-- The unit of a right duality has scalar `1`.

Catalogue: qt-def-free-ribbon-category-on-one-object. -/
@[simp] theorem v_coev_right (X : Ln) : v (η_ X Xᘁ) = 1 := rfl

/-- The counit of a right duality has scalar `1`.

Catalogue: qt-def-free-ribbon-category-on-one-object. -/
@[simp] theorem v_ev_right (X : Ln) : v (ε_ X Xᘁ) = 1 := rfl

/-- The right mate keeps the scalar.

Catalogue: qt-def-free-ribbon-category-on-one-object. -/
theorem v_rightAdjointMate {X Y : Ln} (f : X ⟶ Y) : v (fᘁ) = v f := by
  simp only [rightAdjointMate, v_comp, v_whiskerLeft, v_whiskerRight, v_rightUnitor_inv,
    v_leftUnitor_hom, v_associator_inv, v_coev_right, v_ev_right, one_mul, mul_one]

/-- `2 ≠ 0` in `ℂ`.

Catalogue: qt-def-free-ribbon-category-on-one-object. -/
theorem h2 : (2 : ℂ) ≠ 0 := two_ne_zero

/-- The braiding of scalar `2 ^ (a c)` on `ℤ`-graded lines.

Catalogue: qt-def-free-ribbon-category-on-one-object. -/
noncomputable instance lnBraided : BraidedCategory Ln where
  braiding X Y :=
    { hom := ofEq (add_comm X.as Y.as) ((2 : ℂ) ^ (X.as * Y.as))
      inv := ofEq (add_comm Y.as X.as) ((2 : ℂ) ^ (X.as * Y.as))⁻¹
      hom_inv_id := hom_ext (mul_inv_cancel₀ (zpow_ne_zero _ h2))
      inv_hom_id := hom_ext (inv_mul_cancel₀ (zpow_ne_zero _ h2)) }
  braiding_naturality_right X _ _ f := hom_ext (by
    rcases deg_cases f with h | h
    · subst h; simp [mul_comm]
    · simp [h])
  braiding_naturality_left f _ := hom_ext (by
    rcases deg_cases f with h | h
    · subst h; simp [mul_comm]
    · simp [h])
  hexagon_forward _ _ _ := hom_ext (by simp [mul_add, zpow_add₀ h2])
  hexagon_reverse X Y Z := hom_ext (by
    simp only [v_comp, v_associator_inv, v_whiskerLeft, v_whiskerRight, v_ofEq, tensorObj_as,
      one_mul, mul_one]
    rw [show (X.as + Y.as) * Z.as = Y.as * Z.as + X.as * Z.as by ring, zpow_add₀ h2])

/-- The twist of scalar `2 ^ (a a)` on the line of degree `a`.

Catalogue: qt-def-free-ribbon-category-on-one-object. -/
noncomputable def twZ (X : Ln) : X ≅ X :=
  ⟨ofEq rfl ((2 : ℂ) ^ (X.as * X.as)), ofEq rfl ((2 : ℂ) ^ (X.as * X.as))⁻¹,
    hom_ext (mul_inv_cancel₀ (zpow_ne_zero _ h2)), hom_ext (inv_mul_cancel₀ (zpow_ne_zero _ h2))⟩

/-- `ℤ`-graded lines braided by `2 ^ (a c)` with the twist `θ_a = 2 ^ (a a)` form a
ribbon category (the quadratic form of a bicharacter is a twist).

Catalogue: qt-def-free-ribbon-category-on-one-object. -/
noncomputable instance lnRibbon : RibbonCategory Ln where
  twist := twZ
  twist_naturality f := hom_ext (by
    rcases deg_cases f with h | h
    · subst h; exact mul_comm _ _
    · simp [h])
  twist_tensor X Y := hom_ext (by
    show (2 : ℂ) ^ ((X.as + Y.as) * (X.as + Y.as)) =
      2 ^ (X.as * Y.as) * (2 ^ (Y.as * X.as) * (2 ^ (X.as * X.as) * 2 ^ (Y.as * Y.as)))
    simp only [← zpow_add₀ h2]; congr 1; ring)
  twist_rightDual X := hom_ext (by
    rw [v_rightAdjointMate]
    show (2 : ℂ) ^ (-X.as * -X.as) = 2 ^ (X.as * X.as)
    rw [neg_mul_neg])

/-- The twist of the line of degree `1` has scalar `2`, so it is not the identity.

Catalogue: qt-def-free-ribbon-category-on-one-object. -/
theorem lnTwist_one_ne_id : (BalancedCategory.twist (⟨1⟩ : Ln)).hom ≠ 𝟙 _ := fun h => by
  have h' := congrArg v h
  change (2 : ℂ) ^ ((1 : ℤ) * 1) = 1 at h'
  norm_num at h'

/-- Non-example (testing, in a specific case, that the functor must respect braiding and twist):
the generator `⟨1⟩` of `Discrete (Multiplicative ℤ)`, whose objects are the free group on it,
is not a free ribbon category on one object: its twist is the identity, while the twist of the
line of degree `1` in `ℤ`-graded lines is `2`, and a balanced functor would carry the one to the
other.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Remark 8.10.3, pdf p. 233.
Catalogue: qt-def-free-ribbon-category-on-one-object. -/
theorem free_group_generator_not_free :
    ¬ IsFreeOnObject.{0, 0, 0, 0}
      (⟨Multiplicative.ofAdd 1⟩ : Discrete (Multiplicative ℤ)) := fun hfree =>
  twist_ne_id_of_isFreeOnObject hfree Ln ⟨1⟩ lnTwist_one_ne_id (Subsingleton.elim _ _)

end CategoryTheory.RibbonFreeOnObjectSanity
