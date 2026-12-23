import Canon.Topology.Category.CompactlyGenerated.PointedSmash
import Mathlib.Algebra.Field.ZMod

/-!
# A monoidal category with an indiscretely topologised endomorphism monoid

The category has objects `e` and `p`, with `p ⊗ p = p`, no morphisms between them, one
endomorphism of `e` and the endomorphisms `(ℤ/2, ·)` of `p`, with the indiscrete topology; its
functor `actFunctor` has value `S⁰` at both objects, `0` acting by the constant map.
-/

open CategoryTheory MonoidalCategory KTop KTopStar Topology OnePoint

noncomputable section

namespace DiagramSpectraModels

/-- The objects `e` and `p`. -/
structure TwoObj : Type where
  /-- Whether the object is `p`. -/
  pos : Bool

/-- The morphisms: endomorphisms in `(ℤ/2, ·)`, only `1` at `e`. -/
abbrev TwoHom (a b : TwoObj) : Type :=
  {m : ZMod 2 // a = b ∧ (a.pos = false → m = 1)}

instance : Category.{0} TwoObj where
  Hom := TwoHom
  id _ := ⟨1, rfl, fun _ => rfl⟩
  comp f g := ⟨f.1 * g.1, f.2.1.trans g.2.1, fun h => by
    rw [f.2.2 h, g.2.2 (f.2.1 ▸ h), one_mul]⟩
  id_comp f := Subtype.ext (one_mul f.1)
  comp_id f := Subtype.ext (mul_one f.1)
  assoc f g h := Subtype.ext (mul_assoc f.1 g.1 h.1)

/-- The morphism `1` between equal objects. -/
def oneHom {a b : TwoObj} (h : a = b) : a ≅ b where
  hom := ⟨1, h, fun _ => rfl⟩
  inv := ⟨1, h.symm, fun _ => rfl⟩
  hom_inv_id := Subtype.ext (one_mul 1)
  inv_hom_id := Subtype.ext (one_mul 1)

/-- The product of objects. -/
def twoTensor (a b : TwoObj) : TwoObj :=
  ⟨a.pos || b.pos⟩

/-- The product of morphisms. -/
def twoTensorHom {a b c d : TwoObj} (f : a ⟶ b) (g : c ⟶ d) : twoTensor a c ⟶ twoTensor b d :=
  ⟨f.1 * g.1, congrArg₂ twoTensor f.2.1 g.2.1, fun h => by
    change (a.pos || c.pos) = false at h
    rw [Bool.or_eq_false_iff] at h
    rw [f.2.2 h.1, g.2.2 h.2, one_mul]⟩

instance : MonoidalCategory TwoObj where
  tensorObj := twoTensor
  whiskerLeft a _ _ f := twoTensorHom (𝟙 a) f
  whiskerRight f a := twoTensorHom f (𝟙 a)
  tensorHom := twoTensorHom
  tensorUnit := ⟨false⟩
  associator a b c := oneHom (congrArg TwoObj.mk (Bool.or_assoc a.pos b.pos c.pos))
  leftUnitor a := oneHom (congrArg TwoObj.mk (Bool.false_or a.pos))
  rightUnitor a := oneHom (congrArg TwoObj.mk (Bool.or_false a.pos))
  tensorHom_def f g := Subtype.ext (by
    change f.1 * g.1 = f.1 * 1 * (1 * g.1)
    ring)
  id_tensorHom_id _ _ := Subtype.ext (one_mul 1)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := Subtype.ext (by
    change f₁.1 * f₂.1 * (g₁.1 * g₂.1) = f₁.1 * g₁.1 * (f₂.1 * g₂.1)
    ring)
  whiskerLeft_id _ _ := Subtype.ext (one_mul 1)
  id_whiskerRight _ _ := Subtype.ext (one_mul 1)
  associator_naturality f g h := Subtype.ext (by
    change f.1 * g.1 * h.1 * 1 = 1 * (f.1 * (g.1 * h.1))
    ring)
  leftUnitor_naturality f := Subtype.ext (by
    change 1 * f.1 * 1 = 1 * f.1
    ring)
  rightUnitor_naturality f := Subtype.ext (by
    change f.1 * 1 * 1 = 1 * f.1
    ring)
  pentagon _ _ _ _ := Subtype.ext (by
    change (1 * 1 : ZMod 2) * (1 * (1 * 1)) = 1 * 1
    ring)
  triangle _ _ := Subtype.ext (by
    change (1 : ZMod 2) * (1 * 1) = 1 * 1
    ring)

instance (a b : TwoObj) : TopologicalSpace (a ⟶ b) :=
  ⊤

/-- A morphism acts on `S⁰` by the constant map if it is `0`. -/
def actHom (m : ZMod 2) : (⟨S0, isWH_S0⟩ : TObj.{0}) ⟶ ⟨S0, isWH_S0⟩ :=
  if m = 0 then ObjectProperty.homMk (bmk (fun _ => base S0) continuous_const rfl) else 𝟙 _

/-- The action is multiplicative. -/
theorem actHom_mul (m m' : ZMod 2) : actHom (m * m') = actHom m ≫ actHom m' := by
  unfold actHom
  by_cases hm : m = 0
  · subst hm
    rw [zero_mul, if_pos rfl]
    by_cases hm' : m' = 0
    · subst hm'
      rw [if_pos rfl]
      rfl
    · rw [if_neg hm', Category.comp_id]
  · by_cases hm' : m' = 0
    · subst hm'
      rw [mul_zero, if_pos rfl, if_neg hm, Category.id_comp]
    · rw [if_neg (mul_ne_zero hm hm'), if_neg hm, if_neg hm', Category.id_comp]

/-- The functor with value `S⁰` on which `0` acts by the constant map. -/
def actFunctor : TwoObj ⥤ TObj.{0} where
  obj _ := ⟨S0, isWH_S0⟩
  map f := actHom f.1
  map_id _ := if_neg one_ne_zero
  map_comp f g := actHom_mul f.1 g.1

end DiagramSpectraModels

end
