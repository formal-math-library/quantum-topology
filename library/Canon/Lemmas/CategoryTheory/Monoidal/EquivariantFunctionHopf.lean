/-
The functions on a group as a Hopf algebra among equivariant relations.
-/
import Canon.Lemmas.CategoryTheory.Monoidal.EquivariantHopf

/-!
# The functions on a group among equivariant relations

A group acting on itself by conjugation carries, beside the Hopf algebra of the group, that of
its functions: equal elements multiply and an element splits into the ways to write it as a
product.

* `CategoryTheory.EquivariantRel.functionHopf`: the Hopf algebra.
-/

open CategoryTheory MonoidalCategory

namespace CategoryTheory.EquivariantRel

variable {G : Type} [Group G]

/-- The pointwise product: equal elements only. -/
def pointMul : (conjugation G : EquivariantRel G) ⊗ conjugation G ⟶ conjugation G :=
  ⟨fun (p : G × G) (h : G) => p.1 = h ∧ p.2 = h,
    fun g _ (p : G × G) (h : G) ⟨e, e'⟩ => by subst e; exact ⟨rfl, by rw [← e']; rfl⟩⟩

/-- The ways to write an element as a product. -/
def splitting : (conjugation G : EquivariantRel G) ⟶ conjugation G ⊗ conjugation G :=
  ⟨fun (h : G) (p : G × G) => h = p.1 * p.2,
    fun g _ (h : G) (p : G × G) (e : h = p.1 * p.2) =>
      show g * h * g⁻¹ = g * p.1 * g⁻¹ * (g * p.2 * g⁻¹) by subst e; group⟩

/-- The functions on the group. -/
@[reducible]
def functionHopf (G : Type) [Group G] : HopfObj (conjugation G : EquivariantRel G) where
  mul := pointMul
  one := groupWhole
  counit := groupIntegral
  comul := splitting
  antipode := groupInv
  one_mul := by ext ⟨⟨⟩, (a : G)⟩ (b : G); simp [pointMul, groupWhole, eq_comm]
  mul_one := by ext ⟨(a : G), ⟨⟩⟩ (b : G); simp [pointMul, groupWhole, eq_comm]
  mul_assoc := by ext ⟨⟨(a : G), (b : G)⟩, (c : G)⟩ (d : G); simp [pointMul]; aesop
  counit_comul := by
    ext (a : G) ⟨⟨⟩, (b : G)⟩; simp [splitting, groupIntegral, eq_comm]
  comul_counit := by
    ext (a : G) ⟨(b : G), ⟨⟩⟩; simp [splitting, groupIntegral, eq_comm]
  comul_assoc := by
    ext (a : G) ⟨(b : G), (c : G), (d : G)⟩; simp [splitting, mul_assoc]
    exact ⟨fun e => ⟨d, c, e, rfl⟩, fun ⟨x, y, e, e'⟩ => by cases e'; exact e⟩
  mul_comul := by
    ext ⟨(a : G), (b : G)⟩ ⟨(c : G), (d : G)⟩
    simp [pointMul, splitting, tensorμ]
  one_comul := by
    ext ⟨⟩ ⟨(a : G), (b : G)⟩; simp [splitting, groupWhole, MonObj.tensorObj.one_def]
    exact ⟨trivial, trivial⟩
  mul_counit := by
    ext ⟨(a : G), (b : G)⟩ ⟨⟩; simp [pointMul, groupIntegral]
  one_counit := by ext ⟨⟩ ⟨⟩; simp [groupWhole, groupIntegral]
  antipode_left := by
    ext (a : G) (b : G); simp [pointMul, splitting, groupIntegral, groupWhole, groupInv]
    exact ⟨fun ⟨x, e, e'⟩ => by rw [e, e', mul_inv_cancel],
      fun e => ⟨b⁻¹, by rw [e, inv_mul_cancel], (inv_inv b).symm⟩⟩
  antipode_right := by
    ext (a : G) (b : G); simp [pointMul, splitting, groupIntegral, groupWhole, groupInv]
    exact ⟨fun ⟨x, e, e'⟩ => by rw [e, e', inv_mul_cancel],
      fun e => ⟨b⁻¹, by rw [e, mul_inv_cancel], (inv_inv b).symm⟩⟩

@[simp]
theorem functionHopf_mul : (functionHopf G).toBimonObj.toMonObj.mul = (pointMul : _ ⟶ _) :=
  rfl

@[simp]
theorem functionHopf_one : (functionHopf G).toBimonObj.toMonObj.one = (groupWhole : _ ⟶ _) :=
  rfl

@[simp]
theorem functionHopf_comul : (functionHopf G).toBimonObj.toComonObj.comul = (splitting : _ ⟶ _) :=
  rfl

@[simp]
theorem functionHopf_counit :
    (functionHopf G).toBimonObj.toComonObj.counit = (groupIntegral : _ ⟶ _) :=
  rfl

@[simp]
theorem functionHopf_antipode : (functionHopf G).antipode = (groupInv : _ ⟶ _) :=
  rfl

end CategoryTheory.EquivariantRel
