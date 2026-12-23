import Canon.CategoryTheory.Monoidal.Spherical.Basic
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.Tactic.Ring

/-!
# Lines graded by a group, with the pivotal structure of a character

For a field `k`, a group `G` and a character `χ : G →* kˣ`, the category `TwistedLine k G χ` has
the elements of `G` as objects, `k` as the space of morphisms from an object to itself and no
nonzero morphism between distinct objects. It is a skeletal model of the one-dimensional
`G`-graded vector spaces: a `k`-linear left rigid monoidal category with `g ⊗ h = g h`, strict
coherence isomorphisms and left duals `ᘁg = g⁻¹`. The pivotal isomorphism of the object `g` is
the scalar `χ g`, so that the left trace of an endomorphism `f` of `g` is `f χ(g)` and its right
trace is `χ(g)⁻¹ f`: the category is spherical exactly when `χ` takes the values `1` and `-1`
only. Morphisms are read through their scalar `TwistedLine.scalar`.
-/

noncomputable section

namespace CategoryTheory

open MonoidalCategory PivotalCategory

/-- An object of the category of lines graded by the group `G`: a line of degree `deg`. The
field `k` and the character `χ` enter the morphisms and the pivotal structure. -/
structure TwistedLine (k : Type) [Field k] (G : Type) [Group G] (χ : G →* kˣ) : Type where
  /-- The degree of the line. -/
  deg : G

namespace TwistedLine

variable {k : Type} [Field k] {G : Type} [Group G] {χ : G →* kˣ}

/-- The scalars that are morphisms from a line of degree `g` to a line of degree `h`: all of
`k` if `g = h`, and only `0` otherwise. -/
def homSubmodule (k : Type) [Field k] {G : Type} (g h : G) : Submodule k k where
  carrier := {x | g ≠ h → x = 0}
  add_mem' {a b} ha hb hne := by rw [ha hne, hb hne, add_zero]
  zero_mem' _ := rfl
  smul_mem' c x hx hne := by rw [hx hne, smul_zero]

/-- The category of lines: a morphism from a line of degree `g` to a line of degree `h` is a scalar
of `homSubmodule k g h`, and morphisms are composed by multiplying their scalars. -/
instance : Category (TwistedLine k G χ) where
  Hom X Y := ↥(homSubmodule k X.deg Y.deg)
  id _ := ⟨1, fun h => (h rfl).elim⟩
  comp {X Y Z} f g := ⟨f.1 * g.1, fun h => by
    by_cases hXY : X.deg = Y.deg
    · rw [g.2 (fun hYZ => h (hXY.trans hYZ)), mul_zero]
    · rw [f.2 hXY, zero_mul]⟩
  id_comp f := Subtype.ext (one_mul f.1)
  comp_id f := Subtype.ext (mul_one f.1)
  assoc f g h := Subtype.ext (mul_assoc f.1 g.1 h.1)

/-- The scalar of a morphism of lines. -/
def scalar {X Y : TwistedLine k G χ} (f : X ⟶ Y) : k := f.1

/-- Two morphisms of lines with the same scalar are equal. -/
lemma hom_ext {X Y : TwistedLine k G χ} {f g : X ⟶ Y} (h : scalar f = scalar g) : f = g :=
  Subtype.ext h

/-- A morphism between lines of distinct degrees is zero. -/
lemma scalar_eq_zero {X Y : TwistedLine k G χ} (f : X ⟶ Y) (h : X.deg ≠ Y.deg) :
    scalar f = 0 :=
  f.2 h

/-- The morphism with scalar `x` between lines of equal degree. -/
def ofEq {A B : TwistedLine k G χ} (h : A.deg = B.deg) (x : k) : A ⟶ B :=
  ⟨x, fun h' => (h' h).elim⟩

/-- The isomorphism with scalar `u` between lines of equal degree. -/
def isoOfEq {A B : TwistedLine k G χ} (h : A.deg = B.deg) (u : kˣ) : A ≅ B where
  hom := ofEq h u
  inv := ofEq h.symm ↑u⁻¹
  hom_inv_id := Subtype.ext (u.mul_inv)
  inv_hom_id := Subtype.ext (u.inv_mul)

/-- The scalar of a composite is the product of the scalars. -/
@[simp] lemma scalar_comp {X Y Z : TwistedLine k G χ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    scalar (f ≫ g) = scalar f * scalar g := rfl

/-- The scalar of an identity is `1`. -/
@[simp] lemma scalar_id (X : TwistedLine k G χ) : scalar (𝟙 X) = 1 := rfl

/-- The scalar of `ofEq h x` is `x`. -/
@[simp] lemma scalar_ofEq {A B : TwistedLine k G χ} (h : A.deg = B.deg) (x : k) :
    scalar (ofEq h x) = x := rfl

/-- The scalar of the isomorphism `isoOfEq h u` is `u`. -/
@[simp] lemma scalar_isoOfEq_hom {A B : TwistedLine k G χ} (h : A.deg = B.deg) (u : kˣ) :
    scalar (isoOfEq h u).hom = u := rfl

/-- The scalar of the inverse of `isoOfEq h u` is `u⁻¹`. -/
@[simp] lemma scalar_isoOfEq_inv {A B : TwistedLine k G χ} (h : A.deg = B.deg) (u : kˣ) :
    scalar (isoOfEq h u).inv = ↑u⁻¹ := rfl

/-- The monoidal structure of the lines: degrees multiply, morphisms multiply, and the
associator and the unitors have scalar `1`. -/
instance monoidalCategoryStruct : MonoidalCategoryStruct (TwistedLine k G χ) where
  tensorObj X Y := ⟨X.deg * Y.deg⟩
  whiskerLeft X _ _ f := ⟨f.1, fun h => f.2 fun e => h (congrArg (X.deg * ·) e)⟩
  whiskerRight f Y := ⟨f.1, fun h => f.2 fun e => h (congrArg (· * Y.deg) e)⟩
  tensorHom {X₁ Y₁ X₂ Y₂} f g := ⟨f.1 * g.1, fun h => by
    by_cases e : X₁.deg = Y₁.deg
    · rw [g.2 (fun e' => h (congrArg₂ (· * ·) e e')), mul_zero]
    · rw [f.2 e, zero_mul]⟩
  tensorUnit := ⟨1⟩
  associator X Y Z := isoOfEq (mul_assoc X.deg Y.deg Z.deg) 1
  leftUnitor X := isoOfEq (one_mul X.deg) 1
  rightUnitor X := isoOfEq (mul_one X.deg) 1

/-- The degree of a tensor product is the product of the degrees. -/
@[simp] lemma deg_tensorObj (X Y : TwistedLine k G χ) : (X ⊗ Y).deg = X.deg * Y.deg := rfl

/-- The unit object has degree `1`. -/
@[simp] lemma deg_tensorUnit : (𝟙_ (TwistedLine k G χ)).deg = 1 := rfl

/-- Whiskering on the left keeps the scalar. -/
@[simp] lemma scalar_whiskerLeft (X : TwistedLine k G χ) {Y Z : TwistedLine k G χ} (f : Y ⟶ Z) :
    scalar (X ◁ f) = scalar f := rfl

/-- Whiskering on the right keeps the scalar. -/
@[simp] lemma scalar_whiskerRight {X Y : TwistedLine k G χ} (f : X ⟶ Y) (Z : TwistedLine k G χ) :
    scalar (f ▷ Z) = scalar f := rfl

/-- The scalar of a tensor product of morphisms is the product of the scalars. -/
@[simp] lemma scalar_tensorHom {X₁ Y₁ X₂ Y₂ : TwistedLine k G χ} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    scalar (f ⊗ₘ g) = scalar f * scalar g := rfl

/-- The associator has scalar `1`. -/
@[simp] lemma scalar_associator_hom (X Y Z : TwistedLine k G χ) :
    scalar (α_ X Y Z).hom = 1 := rfl

/-- The inverse of the associator has scalar `1`. -/
@[simp] lemma scalar_associator_inv (X Y Z : TwistedLine k G χ) :
    scalar (α_ X Y Z).inv = 1 := by simp [scalar]; rfl

/-- The left unitor has scalar `1`. -/
@[simp] lemma scalar_leftUnitor_hom (X : TwistedLine k G χ) : scalar (λ_ X).hom = 1 := rfl

/-- The inverse of the left unitor has scalar `1`. -/
@[simp] lemma scalar_leftUnitor_inv (X : TwistedLine k G χ) : scalar (λ_ X).inv = 1 := by
  simp [scalar]; rfl

/-- The right unitor has scalar `1`. -/
@[simp] lemma scalar_rightUnitor_hom (X : TwistedLine k G χ) : scalar (ρ_ X).hom = 1 := rfl

/-- The inverse of the right unitor has scalar `1`. -/
@[simp] lemma scalar_rightUnitor_inv (X : TwistedLine k G χ) : scalar (ρ_ X).inv = 1 := by
  simp [scalar]; rfl

/-- The lines form a monoidal category with the structure `monoidalCategoryStruct`. -/
instance : MonoidalCategory (TwistedLine k G χ) where
  tensorHom_def _ _ := hom_ext (by simp)
  id_tensorHom_id _ _ := hom_ext (by simp)
  tensorHom_comp_tensorHom _ _ _ _ := hom_ext (by simp; ring)
  whiskerLeft_id _ _ := hom_ext (by simp)
  id_whiskerRight _ _ := hom_ext (by simp)
  associator_naturality _ _ _ := hom_ext (by simp; ring)
  leftUnitor_naturality _ := hom_ext (by simp)
  rightUnitor_naturality _ := hom_ext (by simp)
  pentagon _ _ _ _ := hom_ext (by simp)
  triangle _ _ := hom_ext (by simp)

/-- The left dual of the line of degree `g` is the line of degree `g⁻¹`; the coevaluation and
the evaluation have scalar `1`. -/
instance : LeftRigidCategory (TwistedLine k G χ) where
  leftDual X :=
    { leftDual := ⟨X.deg⁻¹⟩
      exact :=
        { coevaluation' := ofEq (by exact (inv_mul_cancel X.deg).symm) 1
          evaluation' := ofEq (by exact mul_inv_cancel X.deg) 1
          coevaluation_evaluation' := hom_ext (by simp)
          evaluation_coevaluation' := hom_ext (by simp) } }

/-- The degree of the left dual is the inverse of the degree. -/
@[simp] lemma deg_leftDual (X : TwistedLine k G χ) : (ᘁX).deg = X.deg⁻¹ := rfl

/-- The coevaluation of a line with its left dual has scalar `1`. -/
@[simp] lemma scalar_coevaluation (X : TwistedLine k G χ) : scalar (η_ (ᘁX) X) = 1 := rfl

/-- The evaluation of a line with its left dual has scalar `1`. -/
@[simp] lemma scalar_evaluation (X : TwistedLine k G χ) : scalar (ε_ (ᘁX) X) = 1 := rfl

/-- The coevaluation field of the pairing of a line with its left dual has scalar `1`. -/
@[simp] lemma scalar_coevaluation' (X : TwistedLine k G χ) :
    scalar (@ExactPairing.coevaluation' _ _ _ (ᘁX) X _) = 1 := rfl

/-- The evaluation field of the pairing of a line with its left dual has scalar `1`. -/
@[simp] lemma scalar_evaluation' (X : TwistedLine k G χ) :
    scalar (@ExactPairing.evaluation' _ _ _ (ᘁX) X _) = 1 := rfl

/-- The pivotal structure of the character `χ`: the pivotal isomorphism of the line of degree
`g` is the scalar `χ g`. -/
instance : PivotalCategory (TwistedLine k G χ) where
  pivot X := isoOfEq (by exact (inv_inv X.deg).symm) (χ X.deg)
  pivot_naturality {X Y} f := by
    apply hom_ext
    simp only [leftAdjointMate, scalar_comp, scalar_isoOfEq_hom, scalar_whiskerLeft,
      scalar_whiskerRight, scalar_leftUnitor_inv, scalar_rightUnitor_hom, scalar_associator_hom,
      scalar_coevaluation, scalar_evaluation]
    by_cases h : X.deg = Y.deg
    · rw [h]; ring
    · rw [scalar_eq_zero f h]; ring
  pivot_tensor X Y := by
    apply hom_ext
    simp [leftAdjointMate, leftDualTensorIso, leftDualIso, ExactPairing.tensor_coevaluation,
      ExactPairing.tensor_evaluation, monoidalComp]

/-- The pivotal isomorphism of a line has scalar `χ` of its degree. -/
@[simp] lemma scalar_pivot_hom (X : TwistedLine k G χ) : scalar (pivot X).hom = χ X.deg := rfl

/-- The inverse of the pivotal isomorphism of a line has scalar `χ⁻¹` of its degree. -/
@[simp] lemma scalar_pivot_inv (X : TwistedLine k G χ) :
    scalar (pivot X).inv = ↑(χ X.deg)⁻¹ := rfl

/-- The category of lines is preadditive: morphisms are added as scalars. -/
instance : Preadditive (TwistedLine k G χ) where
  homGroup X Y := inferInstanceAs (AddCommGroup ↥(homSubmodule k X.deg Y.deg))
  add_comp _ _ _ f f' g := Subtype.ext (add_mul f.1 f'.1 g.1)
  comp_add _ _ _ f g g' := Subtype.ext (mul_add f.1 g.1 g'.1)

/-- The category of lines is `k`-linear: an element of `k` multiplies the scalar of a morphism. -/
instance : Linear k (TwistedLine k G χ) where
  homModule X Y := inferInstanceAs (Module k ↥(homSubmodule k X.deg Y.deg))
  smul_comp _ _ _ r f g := Subtype.ext (smul_mul_assoc r f.1 g.1)
  comp_smul _ _ _ f r g := Subtype.ext (mul_smul_comm r f.1 g.1)

/-- Whiskering in the category of lines is additive. -/
instance : MonoidalPreadditive (TwistedLine k G χ) :=
  { whiskerLeft_zero := rfl
    zero_whiskerRight := rfl
    whiskerLeft_add := fun _ _ => rfl
    add_whiskerRight := fun _ _ => rfl }

/-- Whiskering in the category of lines is `k`-linear. -/
instance : MonoidalLinear k (TwistedLine k G χ) :=
  { whiskerLeft_smul := fun _ _ _ _ _ => rfl
    smul_whiskerRight := fun _ _ _ _ _ => rfl }

/-- The scalar of a multiple of a morphism. -/
@[simp] lemma scalar_smul {X Y : TwistedLine k G χ} (r : k) (f : X ⟶ Y) :
    scalar (r • f) = r * scalar f := rfl

/-- The scalar of a sum of morphisms. -/
@[simp] lemma scalar_add {X Y : TwistedLine k G χ} (f g : X ⟶ Y) :
    scalar (f + g) = scalar f + scalar g := rfl

/-- The zero morphism has scalar `0`. -/
@[simp] lemma scalar_zero {X Y : TwistedLine k G χ} : scalar (0 : X ⟶ Y) = 0 := rfl

/-- The scalar of a morphism of lines, as a linear form on the space of morphisms. -/
def scalarₗ (X Y : TwistedLine k G χ) : (X ⟶ Y) →ₗ[k] k where
  toFun := scalar
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The linear form `scalarₗ` takes a morphism to its scalar. -/
@[simp] lemma scalarₗ_apply {X Y : TwistedLine k G χ} (f : X ⟶ Y) :
    scalarₗ X Y f = scalar f := rfl

/-- The left trace of an endomorphism `f` of the line of degree `g` is the scalar `f χ(g)`. -/
lemma scalar_leftTrace {X : TwistedLine k G χ} (f : X ⟶ X) :
    scalar (leftTrace f) = scalar f * χ X.deg := by
  simp [leftTrace]

/-- The right trace of an endomorphism `f` of the line of degree `g` is the scalar
`χ(g)⁻¹ f`. -/
lemma scalar_rightTrace {X : TwistedLine k G χ} (f : X ⟶ X) :
    scalar (rightTrace f) = ↑(χ X.deg)⁻¹ * scalar f := by
  simp [rightTrace]

end TwistedLine

end CategoryTheory
