/-
A crossing of framed tangles, closed on the right.
-/
import Canon.Lemmas.Homfly.SkeinCategory.Circle
import Canon.Lemmas.Pivotal.CyclicTrace
import Canon.Lemmas.TensorCat.DualKink

/-!
# A closed crossing and the value of a circle

The second strand of a positive crossing of two upward strands, closed on the right, gives a full
positive turn of the ribbon.  A negative crossing gives a negative turn, and two parallel strands
give a strand and a circle.  So the crossing relation and the value of a kink determine the value of
a circle beside a strand.

## Main results

* `ComparisonTheorems.TangleSkein.exists_closed_crossing`: the closed crossings of framed tangles.
* `ComparisonTheorems.TangleSkein.circle_of_crossing_of_kink`: the value of a circle.
-/

open CategoryTheory MonoidalCategory TangleB

universe v u

namespace ComparisonTheorems.TangleSkein

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Closing the last strands of a box on the right, beside other strands. -/
theorem exists_closing (X X' : C) [ExactPairing X X'] [ExactPairing X' X] (p q V : C) :
    ∃ (a : p ⊗ V ⊗ q ⟶ p ⊗ (V ⊗ X) ⊗ X' ⊗ q) (b : p ⊗ (V ⊗ X) ⊗ X' ⊗ q ⟶ p ⊗ V ⊗ q),
      ∀ h : V ⊗ X ⟶ V ⊗ X,
        a ≫ p ◁ h ▷ (X' ⊗ q) ≫ b = p ◁ Pivotal.rightPartialTrace X X' h ▷ q := by
  refine ⟨p ◁ (((ρ_ V).inv ≫ V ◁ η_ X X' ≫ (α_ V X X').inv) ▷ q ≫ (α_ (V ⊗ X) X' q).hom),
    p ◁ ((α_ (V ⊗ X) X' q).inv ≫ ((α_ V X X').hom ≫ V ◁ ε_ X' X ≫ (ρ_ V).hom) ▷ q), fun h => ?_⟩
  dsimp only [Pivotal.rightPartialTrace]
  monoidal

/-- An endomorphism of the unit may be moved away from other strands, to the left end below. -/
theorem comp_scalar_comp [BraidedCategory C] {U W p q : C} (f : U ⟶ p ⊗ 𝟙_ C ⊗ q)
    (c : 𝟙_ C ⟶ 𝟙_ C) (g : p ⊗ 𝟙_ C ⊗ q ⟶ W) :
    f ≫ p ◁ c ▷ q ≫ g = (λ_ U).inv ≫ c ▷ U ≫ (λ_ U).hom ≫ f ≫ g := by
  have h1 : p ◁ c = (ρ_ p).hom ≫ (λ_ p).inv ≫ c ▷ p ≫ (λ_ p).hom ≫ (ρ_ p).inv := by
    have h := BraidedCategory.braiding_naturality_left c p
    rw [braiding_tensorUnit_left] at h
    simp only [Category.assoc] at h
    rw [h]
    simp
  have h2 : p ◁ c ▷ q =
      (λ_ (p ⊗ 𝟙_ C ⊗ q)).inv ≫ c ▷ (p ⊗ 𝟙_ C ⊗ q) ≫ (λ_ (p ⊗ 𝟙_ C ⊗ q)).hom := by
    calc p ◁ c ▷ q = (α_ p (𝟙_ C) q).inv ≫ (p ◁ c) ▷ q ≫ (α_ p (𝟙_ C) q).hom := by monoidal
      _ = _ := by rw [h1]; monoidal
  rw [h2]
  simp only [Category.assoc]
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, leftUnitor_naturality_assoc]

/-- An endomorphism of the unit may be moved away from other strands, to the right of the first
object below. -/
theorem comp_scalar_comp_beside [BraidedCategory C] {X U W p q : C} (f : X ⊗ U ⟶ p ⊗ 𝟙_ C ⊗ q)
    (c : 𝟙_ C ⟶ 𝟙_ C) (g : p ⊗ 𝟙_ C ⊗ q ⟶ W) :
    f ≫ p ◁ c ▷ q ≫ g = (λ_ (X ⊗ U)).inv ≫
      𝟙_ C ◁ ((ρ_ X).inv ≫ X ◁ c ≫ (ρ_ X).hom) ▷ U ≫ (λ_ (X ⊗ U)).hom ≫ f ≫ g := by
  have h := comp_scalar_comp (X ◁ (λ_ U).inv) c (X ◁ (λ_ U).hom ≫ f ≫ g)
  rw [whiskerLeft_inv_hom_assoc] at h
  rw [comp_scalar_comp, ← h]
  monoidal

end Monoidal

/-- The closed crossings of two upward strands, beside other strands. -/
theorem exists_closed_crossing (p q : FT) :
    ∃ (r : FT) (a : p ⊗ FT.of [false] ⊗ q ⟶ p ⊗ (FT.of [false] ⊗ FT.of [false]) ⊗ r)
      (b : p ⊗ (FT.of [false] ⊗ FT.of [false]) ⊗ r ⟶ p ⊗ FT.of [false] ⊗ q),
      a ≫ p ◁ (β_ (FT.of [false]) (FT.of [false])).hom ▷ r ≫ b =
          p ◁ FT.twist.hom.app (FT.of [false]) ▷ q ∧
        a ≫ p ◁ (β_ (FT.of [false]) (FT.of [false])).inv ▷ r ≫ b =
          p ◁ FT.twist.inv.app (FT.of [false]) ▷ q ∧
        a ≫ b = p ◁ ((ρ_ (FT.of [false])).inv ≫ FT.of [false] ◁ Homfly.circle ≫
          (ρ_ (FT.of [false])).hom) ▷ q := by
  let X := FT.of [false]
  let _ := TensorCat.twistedPairing FT.twist X
  obtain ⟨a, b, h⟩ := exists_closing X (Xᘁ : FT) p q X
  refine ⟨(Xᘁ : FT) ⊗ q, a, b, ?_, ?_, ?_⟩
  · rw [h, Pivotal.rightPartialTrace_braiding_self X (Xᘁ : FT) (FT.twist.app X), Iso.app_hom]
  · rw [h, FT.isRibbon_twist.rightPartialTrace_braiding_inv_self X]
  · have h1 := h (𝟙 _)
    rw [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      Pivotal.rightPartialTrace_id, ← TensorCat.ribbonTrace_eq_rightTrace] at h1
    rw [h1, Homfly.circle_eq_ribbonDim]
    rfl

/-- **The value of a circle beside a strand.**  A function of framed tangles from a non-empty row of
upward points that satisfies the crossing relation and sees a kink as `x v⁻¹` satisfies the relation
of a trivial circle. -/
theorem circle_of_crossing_of_kink {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (x v : Rˣ) (z : R) {U W : FT} (φ : (FT.of [false] ⊗ U ⟶ W) → M)
    (crossing : ∀ {p q : FT} (f : FT.of [false] ⊗ U ⟶ p ⊗ (FT.of [false] ⊗ FT.of [false]) ⊗ q)
      (g : p ⊗ (FT.of [false] ⊗ FT.of [false]) ⊗ q ⟶ W),
      (↑x⁻¹ : R) • φ (f ≫ p ◁ (β_ (FT.of [false]) (FT.of [false])).hom ▷ q ≫ g) -
        (x : R) • φ (f ≫ p ◁ (β_ (FT.of [false]) (FT.of [false])).inv ▷ q ≫ g) = z • φ (f ≫ g))
    (kink : ∀ {p q : FT} (f : FT.of [false] ⊗ U ⟶ p ⊗ FT.of [false] ⊗ q)
      (g : p ⊗ FT.of [false] ⊗ q ⟶ W),
      φ (f ≫ p ◁ FT.twist.hom.app (FT.of [false]) ▷ q ≫ g) =
        ((x : R) * (↑v⁻¹ : R)) • φ (f ≫ g))
    {p q : FT} (f : FT.of [false] ⊗ U ⟶ p ⊗ FT.of [] ⊗ q) (g : p ⊗ FT.of [] ⊗ q ⟶ W) :
    z • φ (f ≫ p ◁ Homfly.circle ▷ q ≫ g) = ((↑v⁻¹ : R) - v) • φ (f ≫ g) := by
  let X := FT.of [false]
  obtain ⟨r, a, b, h₁, h₂, h₃⟩ := exists_closed_crossing (𝟙_ FT) U
  let a' := (λ_ (X ⊗ U)).inv
  let b' := (λ_ (X ⊗ U)).hom ≫ f ≫ g
  have hab : a' ≫ b' = f ≫ g := Iso.inv_hom_id_assoc _ _
  have e (c : X ⊗ X ⟶ X ⊗ X) : (a' ≫ a) ≫ 𝟙_ FT ◁ c ▷ r ≫ b ≫ b' =
      a' ≫ (a ≫ 𝟙_ FT ◁ c ▷ r ≫ b) ≫ b' := by simp only [Category.assoc]
  have hc := crossing (a' ≫ a) (b ≫ b')
  rw [e, e, h₁, h₂, show (a' ≫ a) ≫ b ≫ b' = a' ≫ (a ≫ b) ≫ b' by simp only [Category.assoc],
    h₃] at hc
  have hk := kink a' b'
  have hk' := kink a' (𝟙_ FT ◁ FT.twist.inv.app X ▷ U ≫ b')
  have ht : 𝟙_ FT ◁ FT.twist.hom.app X ▷ U ≫ 𝟙_ FT ◁ FT.twist.inv.app X ▷ U ≫ b' = b' := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← comp_whiskerRight, Iso.hom_inv_id_app]
    simp
  rw [ht] at hk'
  have hi : φ (a' ≫ 𝟙_ FT ◁ FT.twist.inv.app X ▷ U ≫ b') =
      ((v : R) * (↑x⁻¹ : R)) • φ (f ≫ g) := by
    rw [← hab, hk', smul_smul, mul_assoc, Units.inv_mul_cancel_left, Units.mul_inv, one_smul]
  rw [hk, hi, hab] at hc
  refine (congrArg (z • φ ·) (comp_scalar_comp_beside f Homfly.circle g)).trans (hc.symm.trans ?_)
  rw [smul_smul, smul_smul, ← sub_smul, Units.inv_mul_cancel_left, mul_left_comm, Units.mul_inv,
    mul_one]

end ComparisonTheorems.TangleSkein
