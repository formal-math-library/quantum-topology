/-
A group as a Hopf algebra among equivariant relations.
-/
import Canon.Lemmas.CategoryTheory.Monoidal.EquivariantRelation
import Mathlib.CategoryTheory.Monoidal.Hopf_

/-!
# A group as a Hopf algebra among equivariant relations

A group acting on itself by conjugation is a cocommutative Hopf algebra among equivariant
relations, with the multiplication, the neutral element, the diagonal, the total form and the
inversion.  The form at the neutral element, the whole group and a translation by a central
element are the candidates for an integral form, an integral element and a ribbon morphism.

* `CategoryTheory.EquivariantRel.groupHopf`: the Hopf algebra.
* `CategoryTheory.EquivariantRel.groupIntegral`, `CategoryTheory.EquivariantRel.groupWhole`,
  `CategoryTheory.EquivariantRel.translation`: the candidates.
-/

open CategoryTheory MonoidalCategory

namespace CategoryTheory.EquivariantRel

variable {G : Type} [Group G]

/-- The group as a Hopf algebra. -/
@[reducible]
def groupHopf (G : Type) [Group G] : HopfObj (conjugation G : EquivariantRel G) where
  mul := groupMul
  one := groupOne
  counit := groupTotal
  comul := groupDiag
  antipode := groupInv
  one_mul := by ext ⟨⟨⟩, (a : G)⟩ (b : G); simp [groupMul, groupOne]
  mul_one := by ext ⟨(a : G), ⟨⟩⟩ (b : G); simp [groupMul, groupOne]
  mul_assoc := by
    ext ⟨⟨(a : G), (b : G)⟩, (c : G)⟩ (d : G); simp [groupMul, mul_assoc]
  counit_comul := by ext (a : G) ⟨⟨⟩, (b : G)⟩; simp [groupDiag, groupTotal]
  comul_counit := by ext (a : G) ⟨(b : G), ⟨⟩⟩; simp [groupDiag, groupTotal]
  comul_assoc := by ext (a : G) ⟨(b : G), (c : G), (d : G)⟩; simp [groupDiag]; aesop
  mul_comul := by
    ext ⟨(a : G), (b : G)⟩ ⟨(c : G), (d : G)⟩; simp [groupMul, groupDiag, tensorμ]
  one_comul := by ext ⟨⟩ ⟨(a : G), (b : G)⟩; simp [groupOne, groupDiag, MonObj.tensorObj.one_def]; aesop
  mul_counit := by ext ⟨(a : G), (b : G)⟩ ⟨⟩; simp [groupMul, groupTotal]
  one_counit := by ext ⟨⟩ ⟨⟩; simp [groupOne, groupTotal]
  antipode_left := by
    ext (a : G) (b : G); simp [groupMul, groupDiag, groupInv, groupTotal, groupOne]
  antipode_right := by
    ext (a : G) (b : G); simp [groupMul, groupDiag, groupInv, groupTotal, groupOne]

@[simp]
theorem groupHopf_mul : (groupHopf G).toBimonObj.toMonObj.mul = (groupMul : _ ⟶ _) :=
  rfl

@[simp]
theorem groupHopf_one : (groupHopf G).toBimonObj.toMonObj.one = (groupOne : _ ⟶ _) :=
  rfl

@[simp]
theorem groupHopf_comul : (groupHopf G).toBimonObj.toComonObj.comul = (groupDiag : _ ⟶ _) :=
  rfl

@[simp]
theorem groupHopf_counit : (groupHopf G).toBimonObj.toComonObj.counit = (groupTotal : _ ⟶ _) :=
  rfl

@[simp]
theorem groupHopf_antipode : (groupHopf G).antipode = (groupInv : _ ⟶ _) :=
  rfl

/-- The form at the neutral element. -/
def groupIntegral : (conjugation G : EquivariantRel G) ⟶ 𝟙_ (EquivariantRel G) :=
  ⟨fun (h : G) _ => h = 1, fun g _ (h : G) _ (e : h = 1) =>
    show g * h * g⁻¹ = 1 by subst e; group⟩

/-- The whole group, from the unit. -/
def groupWhole : 𝟙_ (EquivariantRel G) ⟶ (conjugation G : EquivariantRel G) :=
  ⟨fun _ _ => True, fun _ _ _ _ _ => trivial⟩

/-- The empty form. -/
def groupNone : (conjugation G : EquivariantRel G) ⟶ 𝟙_ (EquivariantRel G) :=
  ⟨fun _ _ => False, fun _ _ _ _ h => h⟩

/-- The empty set, from the unit. -/
def noneGroup : 𝟙_ (EquivariantRel G) ⟶ (conjugation G : EquivariantRel G) :=
  ⟨fun _ _ => False, fun _ _ _ _ h => h⟩

/-- The translation by a central element. -/
def translation (z : G) (hz : ∀ g : G, g * z = z * g) :
    (conjugation G : EquivariantRel G) ≅ conjugation G where
  hom := ⟨fun (h k : G) => k = z * h, fun g _ (h k : G) (e : k = z * h) =>
    show g * k * g⁻¹ = z * (g * h * g⁻¹) by subst e; rw [← mul_assoc g z h, hz g]; group⟩
  inv := ⟨fun (h k : G) => k = z⁻¹ * h, fun g _ (h k : G) (e : k = z⁻¹ * h) =>
    show g * k * g⁻¹ = z⁻¹ * (g * h * g⁻¹) by
      subst e
      rw [← mul_assoc g z⁻¹ h, (Commute.inv_right (hz g) : g * z⁻¹ = z⁻¹ * g)]
      group⟩
  hom_inv_id := by ext (a : G) (b : G); simp
  inv_hom_id := by ext (a : G) (b : G); simp

end CategoryTheory.EquivariantRel
