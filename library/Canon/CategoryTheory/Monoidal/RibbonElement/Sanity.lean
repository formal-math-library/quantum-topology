import Canon.CategoryTheory.Monoidal.RibbonElement
import Canon.Lemmas.CategoryTheory.Monoidal.EquivariantHopf
import Canon.Lemmas.CategoryTheory.BPHopf.TruncatedPolynomialModel
import Canon.Lemmas.CategoryTheory.Monoidal.EquivariantFunctionHopf
import Canon.Lemmas.CategoryTheory.Monoidal.ModuleRibbon
import Canon.Lemmas.CategoryTheory.Monoidal.RibbonCopairing
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.GroupTheory.Perm.Fin

/-!
# Tests for Hopf copairings and ribbon elements

Among equivariant relations a group has the pair of neutral elements as a Hopf copairing, for
which a central element of order at most two is a ribbon element; a central element of order
three is none, and neither the empty relation nor a pair with one factor off the unit is a Hopf
copairing. In `𝔽₃[x]/(x³)` with `x` primitive the truncated exponential `exp (x ⊗ x)` is a Hopf
copairing and the image of the unit under the inverse ribbon morphism is a ribbon element for it.
Between the functions on a group and the group, the pairs of an element and its inverse form a
Hopf copairing, and the pairs of equal elements of the six-element group do not.

For every Hopf copairing `w` the map `x ⊗ y ↦ x w' ⊗ w'' y` is invertible, and its inverse is the
same map for `w` with the antipode on one of its legs; which leg makes no difference.

The copairing of a ribbon element is always a Hopf copairing, and the inverse element gives it
back by the formula of Bobtcheva and Piergallini. In `ℚ[ℤ/2]` a central unit fixed by the antipode,
of counit one, whose coproduct gives no copairing is no ribbon element.

For a quasitriangular Hopf algebra whose universal R-matrix `R` has `R₂₁ R` central, as when the
algebra is commutative, the ribbon elements for `R` are the ribbon elements among modules for the
copairing `(R₂₁ R)⁻¹`.
-/

noncomputable section

namespace CategoryTheory.RibbonElementTests

open MonoidalCategory EquivariantRel
open scoped MonObj ComonObj HopfObj TensorProduct

section Relations

variable {G : Type} [Group G]

/-- The pair of neutral elements. -/
def unitPair (G : Type) [Group G] : 𝟙_ (EquivariantRel G) ⟶ conjugation G ⊗ conjugation G :=
  letI := groupHopf G
  η[(conjugation G : EquivariantRel G)] ≫ Δ[(conjugation G : EquivariantRel G)]

/-- The singleton of a central element. -/
def point (z : G) (hz : ∀ g : G, g * z = z * g) :
    𝟙_ (EquivariantRel G) ⟶ conjugation G :=
  groupOne ≫ (translation z hz).hom

/-- The singleton of the inverse of a central element. -/
def pointInv (z : G) (hz : ∀ g : G, g * z = z * g) :
    𝟙_ (EquivariantRel G) ⟶ conjugation G :=
  groupOne ≫ (translation z hz).inv

/-- Example: the pair of neutral elements is a Hopf copairing. -/
theorem isHopfCopairing_unitPair :
    letI := groupHopf G
    IsHopfCopairing (unitPair G) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext ⟨⟩ ⟨(a : G), (b : G), (c : G)⟩
    simp [unitPair, groupMul, groupDiag, groupOne]
    aesop
  · ext ⟨⟩ ⟨(a : G), (b : G), (c : G)⟩
    simp [unitPair, groupMul, groupDiag, groupOne]
    aesop
  · ext ⟨⟩ (a : G)
    simp [unitPair, groupDiag, groupOne, groupTotal]
  · ext ⟨⟩ (a : G)
    simp [unitPair, groupDiag, groupOne, groupTotal]

/-- Non-example: the empty relation is no Hopf copairing. -/
theorem not_isHopfCopairing_none :
    letI := groupHopf G
    ¬ IsHopfCopairing ((λ_ (𝟙_ (EquivariantRel G))).inv ≫
      (noneGroup (G := G) ⊗ₘ groupOne)) := by
  intro h
  have e := congrArg (fun q : 𝟙_ (EquivariantRel G) ⟶ conjugation G =>
    q.rel PUnit.unit (1 : G)) h.2.2.1
  simp [noneGroup, groupOne, groupTotal] at e

/-- Non-example: a central element off the unit paired with the unit is no Hopf copairing. -/
theorem not_isHopfCopairing_point (z : G) (hz : ∀ g : G, g * z = z * g) (h1 : z ≠ 1) :
    letI := groupHopf G
    ¬ IsHopfCopairing ((λ_ (𝟙_ (EquivariantRel G))).inv ≫ (point z hz ⊗ₘ groupOne)) := by
  intro h
  have e := congrArg (fun q : 𝟙_ (EquivariantRel G) ⟶ conjugation G =>
    q.rel PUnit.unit (1 : G)) h.2.2.2
  simp [point, translation, groupOne, groupTotal] at e
  exact h1 (by simpa using e.symm)

/-- Example: a central element of order at most two is a ribbon element for the pair of neutral
elements. -/
theorem isRibbonElement_point (z : G) (hz : ∀ g : G, g * z = z * g) (h2 : z * z = 1) :
    letI := groupHopf G
    IsRibbonElement (unitPair G) (point z hz) (pointInv z hz) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, isHopfCopairing_unitPair.1⟩
  · ext (a : G) (b : G)
    simp [point, translation, groupMul, groupOne, hz]
  · ext ⟨⟩ (a : G)
    simp [point, pointInv, translation, groupMul, groupOne]
  · ext ⟨⟩ (a : G)
    simp [point, pointInv, translation, groupMul, groupOne]
  · ext ⟨⟩ ⟨⟩
    simp [point, translation, groupOne, groupTotal]
  · ext ⟨⟩ (a : G)
    simp [point, translation, groupInv, groupOne]
    rw [inv_eq_of_mul_eq_one_left h2]
  · ext ⟨⟩ ⟨(a : G), (b : G)⟩
    simp [unitPair, point, pointInv, translation, groupMul, groupDiag, groupOne]

/-- Non-example: a central element with square other than one is no ribbon element. -/
theorem not_isRibbonElement_point (z : G) (hz : ∀ g : G, g * z = z * g) (h2 : z * z ≠ 1)
    (w : 𝟙_ (EquivariantRel G) ⟶ conjugation G ⊗ conjugation G) :
    letI := groupHopf G
    ¬ IsRibbonElement w (point z hz) (pointInv z hz) := by
  intro h
  have e := congrArg (fun q : 𝟙_ (EquivariantRel G) ⟶ conjugation G =>
    q.rel PUnit.unit (z : G)) h.2.2.2.2.1
  simp [point, translation, groupInv, groupOne] at e
  exact h2 (mul_eq_one_iff_eq_inv.mpr e)

/-- The pairs of an element and its inverse. -/
def inversePairs : 𝟙_ (EquivariantRel G) ⟶ conjugation G ⊗ conjugation G :=
  ⟨fun _ (p : G × G) => p.2 = p.1⁻¹, fun g _ _ (p : G × G) (e : p.2 = p.1⁻¹) =>
    show g * p.2 * g⁻¹ = (g * p.1 * g⁻¹)⁻¹ by rw [e]; group⟩

/-- Example: between the functions on a group and the group, the pairs of an element and its
inverse are a Hopf copairing. -/
theorem isHopfCopairing_inversePairs :
    @IsHopfCopairing _ _ _ _ (conjugation G : EquivariantRel G) (conjugation G)
      (functionHopf G) (groupHopf G) inversePairs := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext ⟨⟩ ⟨(a : G), (b : G), (c : G)⟩
    simp [inversePairs, pointMul, groupDiag]
    exact ⟨fun ⟨e, e'⟩ => Prod.ext e e', fun e => Prod.mk.inj e⟩
  · ext ⟨⟩ ⟨(a : G), (b : G), (c : G)⟩
    simp [inversePairs, splitting, groupMul]
    exact ⟨fun ⟨x, e⟩ => by obtain ⟨rfl, e'⟩ := Prod.mk.inj e; exact e',
      fun e => ⟨b, Prod.ext rfl e⟩⟩
  · ext ⟨⟩ (a : G)
    simp [inversePairs, groupIntegral, groupOne]
  · ext ⟨⟩ (a : G)
    simp [inversePairs, groupTotal, groupWhole]

/-- The pairs of equal elements. -/
def equalPairs : 𝟙_ (EquivariantRel G) ⟶ conjugation G ⊗ conjugation G :=
  ⟨fun _ (p : G × G) => p.2 = p.1, fun g _ _ (p : G × G) (e : p.2 = p.1) =>
    show g * p.2 * g⁻¹ = g * p.1 * g⁻¹ by rw [e]⟩

/-- Non-example: for the six-element group the pairs of equal elements are no Hopf copairing
between the functions and the group: the products come in the opposite order. -/
theorem not_isHopfCopairing_equalPairs :
    ¬ @IsHopfCopairing _ _ _ _ (conjugation (Equiv.Perm (Fin 3)) : EquivariantRel _)
      (conjugation (Equiv.Perm (Fin 3))) (functionHopf _) (groupHopf _) equalPairs := by
  intro h
  let s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let t : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have e := congrArg (fun q : 𝟙_ (EquivariantRel (Equiv.Perm (Fin 3))) ⟶
      conjugation (Equiv.Perm (Fin 3)) ⊗ conjugation (Equiv.Perm (Fin 3)) ⊗
        conjugation (Equiv.Perm (Fin 3)) => q.rel PUnit.unit (s, t, t * s)) h.2.1
  simp [equalPairs, splitting, groupMul] at e
  obtain ⟨x, e⟩ := e
  obtain ⟨rfl, e'⟩ := Prod.mk.inj e
  exact absurd e' (by decide)

end Relations

section Middle

variable {C : Type*} [Category C] [MonoidalCategory C]

section Monoids

variable {X Y : C} [MonObj X] [MonObj Y]

/-- The product with a two-tensor `w` in the middle, `x ⊗ y ↦ x w' ⊗ w'' y`. -/
def middle (w : 𝟙_ C ⟶ X ⊗ Y) : X ⊗ Y ⟶ X ⊗ Y :=
  ((ρ_ X).inv ≫ X ◁ w ≫ (α_ X X Y).inv) ▷ Y ≫ (α_ (X ⊗ X) Y Y).hom ≫ (μ[X] ⊗ₘ μ[Y])

/-- The products in the middle with `w` and then with `u` make that with `w' u' ⊗ u'' w''`. -/
theorem middle_comp_middle (w u : 𝟙_ C ⟶ X ⊗ Y) :
    middle w ≫ middle u = middle (w ≫ middle u) := by
  calc _ = 𝟙 _ ⊗≫ X ◁ w ▷ Y ⊗≫ μ[X] ▷ (Y ⊗ Y) ⊗≫ X ◁ (𝟙_ C ◁ μ[Y] ≫ u ▷ Y) ⊗≫
          μ[X] ▷ (Y ⊗ Y) ⊗≫ X ◁ μ[Y] := by
        simp only [middle, MonoidalCategory.tensorHom_def]
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ w ▷ Y ⊗≫ (μ[X] ▷ 𝟙_ C ≫ X ◁ u) ▷ (Y ⊗ Y) ⊗≫
          ((X ⊗ X) ◁ (Y ◁ μ[Y]) ≫ μ[X] ▷ (Y ⊗ Y)) ⊗≫ X ◁ μ[Y] := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ w ▷ Y ⊗≫ (X ⊗ X) ◁ u ▷ (Y ⊗ Y) ⊗≫
          (μ[X] ▷ X ≫ μ[X]) ▷ (Y ⊗ Y ⊗ Y) ⊗≫ X ◁ (Y ◁ μ[Y] ≫ μ[Y]) := by
        rw [← whisker_exchange μ[X] u, whisker_exchange μ[X] (Y ◁ μ[Y])]
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ w ▷ Y ⊗≫ (X ⊗ X) ◁ u ▷ (Y ⊗ Y) ⊗≫ X ◁ μ[X] ▷ (Y ⊗ Y ⊗ Y) ⊗≫
          (μ[X] ▷ ((Y ⊗ Y) ⊗ Y) ≫ X ◁ (μ[Y] ▷ Y)) ⊗≫ X ◁ μ[Y] := by
        rw [MonObj.mul_assoc X, MonObj.mul_assoc_flip Y]
        monoidal
    _ = _ := by
        rw [← whisker_exchange]
        simp only [middle, MonoidalCategory.tensorHom_def]
        monoidal

/-- The product in the middle with the two units is the identity. -/
theorem middle_one : middle ((λ_ (𝟙_ C)).inv ≫ (η[X] ⊗ₘ η[Y])) = 𝟙 (X ⊗ Y) := by
  calc _ = 𝟙 _ ⊗≫ X ◁ η[X] ▷ Y ⊗≫ ((X ⊗ X) ◁ η[Y] ▷ Y ≫ μ[X] ▷ (Y ⊗ Y)) ⊗≫ X ◁ μ[Y] := by
        simp only [middle, MonoidalCategory.tensorHom_def]
        monoidal
    _ = 𝟙 _ ⊗≫ (X ◁ η[X] ≫ μ[X]) ▷ Y ⊗≫ X ◁ (η[Y] ▷ Y ≫ μ[Y]) := by
        rw [whisker_exchange]
        monoidal
    _ = _ := by
        rw [MonObj.mul_one, MonObj.one_mul]
        monoidal

/-- The product in the middle with `w`, taken at the two units, is `w`. -/
theorem one_comp_middle (w : 𝟙_ C ⟶ X ⊗ Y) :
    ((λ_ (𝟙_ C)).inv ≫ (η[X] ⊗ₘ η[Y])) ≫ middle w = w := by
  calc _ = 𝟙 _ ⊗≫ η[X] ⊗≫ X ◁ (𝟙_ C ◁ η[Y] ≫ w ▷ Y) ⊗≫ μ[X] ▷ (Y ⊗ Y) ⊗≫ X ◁ μ[Y] := by
        simp only [middle, MonoidalCategory.tensorHom_def]
        monoidal
    _ = 𝟙 _ ⊗≫ (η[X] ▷ 𝟙_ C ≫ X ◁ w) ⊗≫ ((X ⊗ X) ◁ (Y ◁ η[Y]) ≫ μ[X] ▷ (Y ⊗ Y)) ⊗≫
          X ◁ μ[Y] := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ w ⊗≫ (η[X] ▷ X ≫ μ[X]) ▷ Y ⊗≫ X ◁ (Y ◁ η[Y] ≫ μ[Y]) := by
        rw [← whisker_exchange η[X] w, whisker_exchange μ[X] (Y ◁ η[Y])]
        monoidal
    _ = _ := by
        rw [MonObj.one_mul, MonObj.mul_one]
        monoidal

end Monoids

variable [BraidedCategory C] {X Y : C} [HopfObj X] [HopfObj Y] {w : 𝟙_ C ⟶ X ⊗ Y}

/-- For a Hopf copairing `w` the product with `w` in the middle is invertible; the inverse is the
product with `w` after the antipode on its second leg. -/
theorem middle_comp_antipode (h : IsHopfCopairing w) :
    middle w ≫ middle (w ≫ X ◁ HopfObj.antipode (X := Y)) = 𝟙 _ ∧
      middle (w ≫ X ◁ HopfObj.antipode (X := Y)) ≫ middle w = 𝟙 _ := by
  have e : w ≫ X ◁ (ε[Y] ≫ η[Y]) = (λ_ (𝟙_ C)).inv ≫ (η[X] ⊗ₘ η[Y]) := by
    have h4 : w ≫ X ◁ ε[Y] = η[X] ≫ (ρ_ X).inv := by
      rw [← h.2.2.2, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [MonoidalCategory.whiskerLeft_comp, reassoc_of% h4, MonoidalCategory.tensorHom_def,
      rightUnitor_inv_naturality_assoc, unitors_inv_equal]
  rw [middle_comp_middle, middle_comp_middle, ← middle_one, ← e]
  constructor
  · rw [← HopfObj.antipode_left Y, MonoidalCategory.whiskerLeft_comp, reassoc_of% h.1]
    congr 2
    calc _ = 𝟙 _ ⊗≫ X ◁ w ▷ Y ⊗≫ ((X ⊗ X) ◁ (HopfObj.antipode (X := Y) ▷ Y) ≫ μ[X] ▷ (Y ⊗ Y)) ⊗≫
            X ◁ μ[Y] := by
          simp only [middle, MonoidalCategory.tensorHom_def]
          monoidal
      _ = _ := by
          rw [whisker_exchange]
          monoidal
  · rw [← HopfObj.antipode_right Y, MonoidalCategory.whiskerLeft_comp, reassoc_of% h.1,
      Category.assoc]
    congr 2
    calc _ = 𝟙 _ ⊗≫ X ◁ (𝟙_ C ◁ HopfObj.antipode (X := Y) ≫ w ▷ Y) ⊗≫ μ[X] ▷ (Y ⊗ Y) ⊗≫
            X ◁ μ[Y] := by
          simp only [middle, MonoidalCategory.tensorHom_def]
          monoidal
      _ = 𝟙 _ ⊗≫ X ◁ w ▷ Y ⊗≫ ((X ⊗ X) ◁ (Y ◁ HopfObj.antipode (X := Y)) ≫ μ[X] ▷ (Y ⊗ Y)) ⊗≫
            X ◁ μ[Y] := by
          rw [whisker_exchange]
          monoidal
      _ = _ := by
          rw [whisker_exchange]
          monoidal

/-- The antipode may stand on either leg of a Hopf copairing. -/
theorem copairing_antipode (h : IsHopfCopairing w) :
    w ≫ HopfObj.antipode (X := X) ▷ Y = w ≫ X ◁ HopfObj.antipode (X := Y) := by
  have e : w ≫ (ε[X] ≫ η[X]) ▷ Y = (λ_ (𝟙_ C)).inv ≫ (η[X] ⊗ₘ η[Y]) := by
    have h3 : w ≫ ε[X] ▷ Y = η[Y] ≫ (λ_ Y).inv := by
      rw [← h.2.2.1, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [comp_whiskerRight, reassoc_of% h3, MonoidalCategory.tensorHom_def',
      leftUnitor_inv_naturality_assoc]
  have h2 : middle w ≫ middle (w ≫ HopfObj.antipode (X := X) ▷ Y) = 𝟙 _ := by
    have h1 : w ≫ Δ[X] ▷ Y = (w ≫ ((ρ_ X).inv ≫ X ◁ w ≫ (α_ X X Y).inv) ▷ Y ≫
        (α_ (X ⊗ X) Y Y).hom ≫ (α_ X X (Y ⊗ Y)).hom ≫ X ◁ X ◁ μ[Y]) ≫ (α_ X X Y).inv := by
      rw [← h.2.1, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [middle_comp_middle, ← middle_one, ← e, ← HopfObj.antipode_right X, comp_whiskerRight,
      reassoc_of% h1]
    congr 2
    calc _ = 𝟙 _ ⊗≫ X ◁ w ▷ Y ⊗≫ X ◁ HopfObj.antipode (X := X) ▷ (Y ⊗ Y) ⊗≫
            (μ[X] ▷ (Y ⊗ Y) ≫ X ◁ μ[Y]) := by
          simp only [middle, MonoidalCategory.tensorHom_def]
          monoidal
      _ = 𝟙 _ ⊗≫ X ◁ w ▷ Y ⊗≫ X ◁ (HopfObj.antipode (X := X) ▷ (Y ⊗ Y) ≫ X ◁ μ[Y]) ⊗≫
            μ[X] ▷ Y := by
          rw [← whisker_exchange]
          monoidal
      _ = _ := by
          rw [← whisker_exchange]
          monoidal
  have h3 : middle (w ≫ HopfObj.antipode (X := X) ▷ Y) =
      middle (w ≫ X ◁ HopfObj.antipode (X := Y)) := by
    rw [← Category.id_comp (middle (w ≫ _ ▷ Y)), ← (middle_comp_antipode h).2, Category.assoc, h2,
      Category.comp_id]
  rw [← one_comp_middle (w ≫ _ ▷ Y), h3, one_comp_middle]

end Middle

section General

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

/-- The units of any two Hopf algebras form their trivial Hopf copairing. -/
theorem isHopfCopairing_trivial (X Y : C) [HopfObj X] [HopfObj Y] :
    IsHopfCopairing ((λ_ (𝟙_ C)).inv ≫ (η[X] ⊗ₘ η[Y])) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Category.assoc]
  · rw [← id_tensorHom X Δ[Y], tensorHom_comp_tensorHom, Category.comp_id, Bimon.one_comul]
    symm
    calc _ = 𝟙 (𝟙_ C) ⊗≫ η[X] ⊗≫ (X ◁ η[Y] ≫ ((ρ_ X).inv ≫
          X ◁ ((λ_ (𝟙_ C)).inv ≫ (η[X] ⊗ₘ η[Y]))) ▷ Y) ⊗≫ μ[X] ▷ (Y ⊗ Y) := by
          rw [MonoidalCategory.tensorHom_def η[X] η[Y]]
          monoidal
      _ = 𝟙 (𝟙_ C) ⊗≫ η[X] ⊗≫ X ◁ η[X] ⊗≫
          ((X ⊗ X) ◁ ((λ_ (𝟙_ C)).inv ≫ (η[Y] ⊗ₘ η[Y])) ≫ μ[X] ▷ (Y ⊗ Y)) := by
          rw [whisker_exchange, MonoidalCategory.tensorHom_def η[X] η[Y],
            MonoidalCategory.tensorHom_def η[Y] η[Y]]
          monoidal
      _ = 𝟙 (𝟙_ C) ⊗≫ η[X] ⊗≫ (X ◁ η[X] ≫ μ[X]) ⊗≫
          X ◁ ((λ_ (𝟙_ C)).inv ≫ (η[Y] ⊗ₘ η[Y])) := by
          rw [whisker_exchange]
          monoidal
      _ = _ := by
          rw [MonObj.mul_one, MonoidalCategory.tensorHom_def η[X],
            MonoidalCategory.tensorHom_def η[Y]]
          monoidal
  · rw [← tensorHom_id Δ[X] Y, tensorHom_comp_tensorHom_assoc, Category.comp_id, Bimon.one_comul]
    symm
    calc _ = 𝟙 (𝟙_ C) ⊗≫ η[X] ⊗≫ (X ◁ η[Y] ≫ ((ρ_ X).inv ≫
          X ◁ ((λ_ (𝟙_ C)).inv ≫ (η[X] ⊗ₘ η[Y]))) ▷ Y) ⊗≫ X ◁ X ◁ μ[Y] := by
          rw [MonoidalCategory.tensorHom_def η[X] η[Y]]
          monoidal
      _ = 𝟙 (𝟙_ C) ⊗≫ η[X] ⊗≫ X ◁ η[X] ⊗≫ (X ⊗ X) ◁ η[Y] ⊗≫
          X ◁ X ◁ (Y ◁ η[Y] ≫ μ[Y]) := by
          rw [whisker_exchange, MonoidalCategory.tensorHom_def η[X] η[Y]]
          monoidal
      _ = _ := by
          rw [MonObj.mul_one]
          simp only [MonoidalCategory.tensorHom_def]
          monoidal
  · rw [← tensorHom_id ε[X] Y, tensorHom_comp_tensorHom_assoc, Category.comp_id,
      BimonObj.one_counit, id_tensorHom]
    simp
  · rw [← id_tensorHom X ε[Y], tensorHom_comp_tensorHom_assoc, Category.comp_id,
      BimonObj.one_counit, tensorHom_id, unitors_inv_equal]
    simp

variable {X : C} [HopfObj X] {w : 𝟙_ C ⟶ X ⊗ X} {v v' : 𝟙_ C ⟶ X}

/-- The copairing of a ribbon element is a Hopf copairing. -/
theorem isHopfCopairing_of_isRibbonElement (h : IsRibbonElement w v v') : IsHopfCopairing w := by
  obtain ⟨hc, h₁, h₂, he, hs, h5, h6⟩ := h
  have e := RibbonCopairing.comul_left hc h₁ hs h5 (h6.trans (by
    rw [BPHopfObj.insertCopairing, Category.assoc]))
  exact ⟨h6, e, RibbonCopairing.counit_left hc h₁ h₂ he h5,
    RibbonCopairing.counit_right hc h₁ h₂ he h5⟩

/-- The inverse of a ribbon element satisfies the definition of Bobtcheva and Piergallini: their
formula, with the antipode on the right leg, gives the same copairing, which is multiplicative
in its first leg. -/
theorem monograph_of_isRibbonElement (h : IsRibbonElement w v v') :
    v' ≫ HopfObj.antipode (X := X) = v' ∧ v' ≫ ε[X] = 𝟙 (𝟙_ C) ∧
      (λ_ X).inv ≫ v' ▷ X ≫ μ[X] = (ρ_ X).inv ≫ X ◁ v' ≫ μ[X] ∧
      v' ≫ Δ[X] ≫ X ◁ HopfObj.antipode (X := X) ≫
        (((λ_ X).inv ≫ v ▷ X ≫ μ[X]) ⊗ₘ ((ρ_ X).inv ≫ X ◁ v ≫ μ[X])) = w ∧
      w ≫ Δ[X] ▷ X ≫ (α_ X X X).hom =
        w ≫ ((ρ_ X).inv ≫ X ◁ w ≫ (α_ X X X).inv) ▷ X ≫ (α_ (X ⊗ X) X X).hom ≫
          (α_ X X (X ⊗ X)).hom ≫ X ◁ X ◁ μ[X] := by
  have hw := (isHopfCopairing_of_isRibbonElement h).2.1
  obtain ⟨hc, h₁, h₂, he, hs, h5, h6⟩ := h
  exact ⟨RibbonCopairing.inverse_antipode h₁ hs, RibbonCopairing.inverse_counit h₂ he,
    RibbonCopairing.central_inverse hc h₁,
    RibbonCopairing.eq_antipode_form hc h₁ h₂ he hs h5 (h6.trans (by
      rw [BPHopfObj.insertCopairing, Category.assoc])), hw⟩

end General

section Ordinary

universe u

variable {k A : Type u} [CommRing k] [Ring A] [HopfAlgebra k A]

/-- An element of a module, as a morphism from the unit object. -/
def moduleElement (M : ModuleCat.{u} k) (m : M) : 𝟙_ (ModuleCat.{u} k) ⟶ M :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton k M m)

/-- Two morphisms from the unit object agree when they send `1` to the same element. -/
theorem moduleElement_ext_iff {M : ModuleCat.{u} k} {f g : 𝟙_ (ModuleCat.{u} k) ⟶ M} :
    f = g ↔ f.hom (1 : k) = g.hom (1 : k) :=
  ⟨fun h => by rw [h], fun h => ModuleCat.hom_ext (LinearMap.ext_ring h)⟩

attribute [local instance] moduleHopf

/-- Among modules an invertible element `v` of a Hopf algebra is a ribbon element for the
two-tensor `w` when it is central, of counit one and fixed by the antipode, and
`w = (v⁻¹ ⊗ 1) Δ(v) (1 ⊗ v⁻¹)` satisfies `(id ⊗ Δ)(w) = w₁₃ w₁₂`. -/
theorem isRibbonElement_moduleElement_iff (w : A ⊗[k] A) (v : Aˣ) :
    IsRibbonElement (X := ModuleCat.of k A) (moduleElement (ModuleCat.of k (A ⊗[k] A)) w)
        (moduleElement (ModuleCat.of k A) (v : A))
        (moduleElement (ModuleCat.of k A) ((v⁻¹ : Aˣ) : A)) ↔
      (∀ a : A, v * a = a * v) ∧ Coalgebra.counit (R := k) (v : A) = 1 ∧
        HopfAlgebra.antipode k (v : A) = v ∧
        w = TensorProduct.map (LinearMap.mulLeft k ((v⁻¹ : Aˣ) : A))
          (LinearMap.mulRight k ((v⁻¹ : Aˣ) : A)) (Coalgebra.comul (v : A)) ∧
        Hopf.comulSnd k A w = Hopf.leg13 k w * Hopf.leg12 k w := by
  have h₁ : (λ_ (𝟙_ (ModuleCat.{u} k))).inv ≫ (moduleElement (ModuleCat.of k A) (v : A) ⊗ₘ
      moduleElement (ModuleCat.of k A) ((v⁻¹ : Aˣ) : A)) ≫ μ[ModuleCat.of k A] =
      η[ModuleCat.of k A] := by
    refine moduleElement_ext_iff.2 ?_
    change ((1 : k) • (v : A)) * ((1 : k) • ((v⁻¹ : Aˣ) : A)) = algebraMap k A 1
    simp
  have h₂ : (λ_ (𝟙_ (ModuleCat.{u} k))).inv ≫
      (moduleElement (ModuleCat.of k A) ((v⁻¹ : Aˣ) : A) ⊗ₘ
        moduleElement (ModuleCat.of k A) (v : A)) ≫ μ[ModuleCat.of k A] =
      η[ModuleCat.of k A] := by
    refine moduleElement_ext_iff.2 ?_
    change ((1 : k) • ((v⁻¹ : Aˣ) : A)) * ((1 : k) • (v : A)) = algebraMap k A 1
    simp
  unfold IsRibbonElement
  rw [and_iff_right h₁, and_iff_right h₂]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
  · have h (a : A) : (((λ_ (ModuleCat.of k A)).inv ≫ moduleElement (ModuleCat.of k A) (v : A) ▷ _ ≫
        μ[ModuleCat.of k A]).hom a = ((ρ_ (ModuleCat.of k A)).inv ≫
          _ ◁ moduleElement (ModuleCat.of k A) (v : A) ≫ μ[ModuleCat.of k A]).hom a) ↔
        v * a = a * v := by
      change ((1 : k) • (v : A)) * a = a * ((1 : k) • (v : A)) ↔ _
      rw [one_smul]
    exact ⟨fun e a => (h a).1 (by rw [e]), fun e => ModuleCat.hom_ext (LinearMap.ext fun a =>
      (h a).2 (e a))⟩
  · rw [moduleElement_ext_iff]
    change Coalgebra.counit (R := k) ((1 : k) • (v : A)) = 1 ↔ _
    rw [one_smul]
  · rw [moduleElement_ext_iff]
    change HopfAlgebra.antipode k ((1 : k) • (v : A)) = (1 : k) • (v : A) ↔ _
    rw [one_smul]
  · rw [moduleElement_ext_iff]
    change (1 : k) • w = TensorProduct.map (LinearMap.mulLeft k ((1 : k) • ((v⁻¹ : Aˣ) : A)))
      (LinearMap.mulRight k ((1 : k) • ((v⁻¹ : Aˣ) : A))) (Coalgebra.comul ((1 : k) • (v : A))) ↔ _
    simp only [one_smul]
  · rw [moduleElement_ext_iff]
    change LinearMap.lTensor A Coalgebra.comul ((1 : k) • w) =
      LinearMap.rTensor (A ⊗[k] A) (LinearMap.mul' k A)
        ((TensorProduct.assoc k (A ⊗[k] A) A A)
          (LinearMap.rTensor A
            ((TensorProduct.assoc k A A A).symm.toLinearMap ∘ₗ
              (TensorProduct.mk k A (A ⊗[k] A)).flip ((1 : k) • w)) ((1 : k) • w))) ↔ _
    rw [one_smul, Hopf.insert_eq_leg_mul, Hopf.comulSnd_apply, LinearEquiv.symm_apply_eq]

/-- Link. Let `R` be a universal R-matrix of a Hopf algebra `A` with `R₂₁ R` central in `A ⊗ A`, as
it is when `A` is commutative. The ribbon elements for `R` are the invertible elements of `A` that
are ribbon elements among modules for the copairing `(R₂₁ R)⁻¹`. -/
theorem isRibbonElement_iff_hopf {R : A ⊗[k] A} (hR : Hopf.IsUniversalRMatrix k R)
    (hc : ∀ x, TensorProduct.comm k A A R * R * x = x * (TensorProduct.comm k A A R * R))
    (v : Aˣ) :
    Hopf.IsRibbonElement k R (v : A) ↔
      IsRibbonElement (X := ModuleCat.of k A)
        (moduleElement (ModuleCat.of k (A ⊗[k] A))
          (Ring.inverse (TensorProduct.comm k A A R * R)))
        (moduleElement (ModuleCat.of k A) (v : A))
        (moduleElement (ModuleCat.of k A) ((v⁻¹ : Aˣ) : A)) :=
  (hR.isRibbonElement_iff_copairing hc v).trans (isRibbonElement_moduleElement_iff _ v).symm

end Ordinary

section SignGroup

attribute [local instance] moduleHopf

/-- The group with two elements. -/
abbrev Two : Type := Multiplicative (ZMod 2)

/-- The group algebra `ℚ[ℤ/2]`. -/
abbrev twoAlgebra : Type := MonoidAlgebra ℚ Two

/-- The element that is one on the trivial and two on the sign representation. -/
def twist : twoAlgebra :=
  (3 / 2 : ℚ) • 1 - (1 / 2 : ℚ) • MonoidAlgebra.single (Multiplicative.ofAdd 1) 1

/-- Its inverse. -/
def twistInv : twoAlgebra :=
  (3 / 4 : ℚ) • 1 + (1 / 4 : ℚ) • MonoidAlgebra.single (Multiplicative.ofAdd 1) 1

/-- An element as a morphism from the unit. -/
def elementHom (a : twoAlgebra) : 𝟙_ (ModuleCat.{0} ℚ) ⟶ ModuleCat.of ℚ twoAlgebra :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ twoAlgebra a)

/-- The pair given by the coproduct of the twist and its inverse. -/
def twistPair :
    𝟙_ (ModuleCat.{0} ℚ) ⟶ ModuleCat.of ℚ twoAlgebra ⊗ ModuleCat.of ℚ twoAlgebra :=
  elementHom twist ≫ Δ[ModuleCat.of ℚ twoAlgebra] ≫
    (((λ_ _).inv ≫ elementHom twistInv ▷ _ ≫ μ[ModuleCat.of ℚ twoAlgebra]) ⊗ₘ
      ((ρ_ _).inv ≫ _ ◁ elementHom twistInv ≫ μ[ModuleCat.of ℚ twoAlgebra]))

theorem twist_mul_twistInv : twist * twistInv = 1 := by
  have hg : (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by decide
  simp only [twist, twistInv, sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    MonoidAlgebra.single_mul_single, hg, ← MonoidAlgebra.one_def]
  module

/-- The conditions on the twist other than the law of the copairing hold. -/
theorem twist_conditions :
    (λ_ (ModuleCat.of ℚ twoAlgebra)).inv ≫ elementHom twist ▷ _ ≫ μ[ModuleCat.of ℚ twoAlgebra] =
        (ρ_ _).inv ≫ _ ◁ elementHom twist ≫ μ[ModuleCat.of ℚ twoAlgebra] ∧
      (λ_ _).inv ≫ (elementHom twist ⊗ₘ elementHom twistInv) ≫ μ[ModuleCat.of ℚ twoAlgebra] =
        η[ModuleCat.of ℚ twoAlgebra] ∧
      elementHom twist ≫ ε[ModuleCat.of ℚ twoAlgebra] = 𝟙 _ ∧
      elementHom twist ≫ HopfObj.antipode = elementHom twist := by
  have hg : (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ = Multiplicative.ofAdd 1 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
    change (1 : ℚ) • twist * a = a * ((1 : ℚ) • twist)
    exact mul_comm _ _
  · refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change ((1 : ℚ) • twist) * ((1 : ℚ) • twistInv) = algebraMap ℚ twoAlgebra 1
    simp [twist_mul_twistInv]
    rfl
  · refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change Coalgebra.counit (R := ℚ) ((1 : ℚ) • twist) = 1
    simp [twist, MonoidAlgebra.one_def]
    norm_num
  · refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change HopfAlgebra.antipode ℚ ((1 : ℚ) • twist) = (1 : ℚ) • twist
    simp [twist, MonoidAlgebra.one_def, hg]

/-- The sign character. -/
def signChar : Two →* ℚ where
  toFun g := if g = 1 then 1 else -1
  map_one' := rfl
  map_mul' g g' := by
    have cases : ∀ h : Two, h = 1 ∨ h = Multiplicative.ofAdd 1 := by decide
    have hne : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
    have hsq : (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by decide
    rcases cases g with rfl | rfl <;> rcases cases g' with rfl | rfl <;> simp [hne, hsq]

/-- The sign representation. -/
def sign : twoAlgebra →ₐ[ℚ] ℚ :=
  MonoidAlgebra.lift ℚ ℚ Two signChar

/-- Two signs at once. -/
def signTwo : twoAlgebra ⊗[ℚ] twoAlgebra →ₗ[ℚ] ℚ :=
  TensorProduct.lid ℚ ℚ ∘ₗ TensorProduct.map sign.toLinearMap sign.toLinearMap

/-- Non-example: with all the other conditions, the twist is no ribbon element, since its pair
is not multiplicative in the second leg. -/
theorem not_isRibbonElement_twist :
    ¬ IsRibbonElement twistPair (elementHom twist) (elementHom twistInv) := by
  intro h
  let Φ : twoAlgebra ⊗[ℚ] (twoAlgebra ⊗[ℚ] twoAlgebra) →ₗ[ℚ] ℚ :=
    TensorProduct.lid ℚ ℚ ∘ₗ TensorProduct.map sign.toLinearMap signTwo
  let W : twoAlgebra ⊗[ℚ] twoAlgebra :=
    TensorProduct.map (LinearMap.mulLeft ℚ ((1 : ℚ) • twistInv))
      (LinearMap.mulRight ℚ ((1 : ℚ) • twistInv)) (Coalgebra.comul ((1 : ℚ) • twist))
  have e : LinearMap.lTensor twoAlgebra Coalgebra.comul W =
      LinearMap.rTensor (twoAlgebra ⊗[ℚ] twoAlgebra) (LinearMap.mul' ℚ twoAlgebra)
        ((TensorProduct.assoc ℚ (twoAlgebra ⊗[ℚ] twoAlgebra) twoAlgebra twoAlgebra)
          (LinearMap.rTensor twoAlgebra
            ((TensorProduct.assoc ℚ twoAlgebra twoAlgebra twoAlgebra).symm.toLinearMap ∘ₗ
              (TensorProduct.mk ℚ twoAlgebra (twoAlgebra ⊗[ℚ] twoAlgebra)).flip W) W)) :=
    congrArg (fun q : 𝟙_ (ModuleCat.{0} ℚ) ⟶ ModuleCat.of ℚ twoAlgebra ⊗
      ModuleCat.of ℚ twoAlgebra ⊗ ModuleCat.of ℚ twoAlgebra => q.hom (1 : ℚ)) h.2.2.2.2.2.2
  have key : ∀ p q : twoAlgebra ⊗[ℚ] twoAlgebra,
      Φ (LinearMap.rTensor (twoAlgebra ⊗[ℚ] twoAlgebra) (LinearMap.mul' ℚ twoAlgebra)
        ((TensorProduct.assoc ℚ (twoAlgebra ⊗[ℚ] twoAlgebra) twoAlgebra twoAlgebra)
          (LinearMap.rTensor twoAlgebra
            ((TensorProduct.assoc ℚ twoAlgebra twoAlgebra twoAlgebra).symm.toLinearMap ∘ₗ
              (TensorProduct.mk ℚ twoAlgebra (twoAlgebra ⊗[ℚ] twoAlgebra)).flip q) p))) =
        signTwo p * signTwo q := by
    intro p q
    induction p using TensorProduct.induction_on with
    | zero => simp
    | add p p' hp hp' => simp only [map_add, add_mul, hp, hp']
    | tmul a b =>
      induction q using TensorProduct.induction_on with
      | zero => simp
      | add q q' hq hq' =>
        simp only [map_add, mul_add, LinearMap.rTensor_add,
          LinearMap.comp_add, LinearMap.add_apply, hq, hq']
      | tmul c d =>
        simp [Φ, signTwo]
        ring
  have e' := congrArg Φ e
  rw [key W W] at e'
  have hg : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
  have hsq : (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by decide
  have hs : signChar (Multiplicative.ofAdd 1) = (-1 : ℚ) := by
    show (if Multiplicative.ofAdd (1 : ZMod 2) = 1 then (1 : ℚ) else -1) = -1
    exact if_neg hg
  simp [Φ, W, signTwo, twist, twistInv, sign, hs, MonoidAlgebra.one_def, hsq, mul_add,
    MonoidAlgebra.single_mul_single] at e'
  norm_num at e'

end SignGroup

section Truncated

open BPHopfTruncated

attribute [local instance] hopfAlgebra moduleHopf

/-- Example: the copairing `exp (x ⊗ x)` of `𝔽₃[x]/(x³)` is a Hopf copairing. -/
theorem isHopfCopairing_truncated : IsHopfCopairing (X := ModuleCat.of k H) model.copairing := by
  refine ⟨model.copairing_comul.trans (by rw [BPHopfObj.insertCopairing, Category.assoc]; rfl),
    ?_, ?_, ?_⟩
  · refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    have key : ∀ p q : H ⊗[k] H,
        LinearMap.lTensor H (LinearMap.lTensor H (LinearMap.mul' k H))
          ((TensorProduct.assoc k H H (H ⊗[k] H))
            ((TensorProduct.assoc k (H ⊗[k] H) H H)
              (LinearMap.rTensor H
                ((TensorProduct.assoc k H H H).symm.toLinearMap ∘ₗ
                  (TensorProduct.mk k H (H ⊗[k] H)).flip q) p))) =
          Algebra.TensorProduct.map (AlgHom.id k H) Algebra.TensorProduct.includeRight p *
            (1 ⊗ₜ[k] q) := by
      intro p q
      induction p using TensorProduct.induction_on with
      | zero => simp
      | add p p' hp hp' => simp only [map_add, add_mul, hp, hp']
      | tmul u w =>
        induction q using TensorProduct.induction_on with
        | zero => simp
        | add q q' hq hq' =>
          simp only [map_add, TensorProduct.tmul_add, mul_add, LinearMap.rTensor_add,
            LinearMap.comp_add, LinearMap.add_apply, hq, hq']
        | tmul c e => simp [mul_comm e w]
    have hassoc : ∀ p : H ⊗[k] H,
        (TensorProduct.assoc k H H H) (LinearMap.rTensor H Coalgebra.comul p) =
          Algebra.TensorProduct.assoc k k k H H H
            (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k H) p) := by
      intro p
      induction p using TensorProduct.induction_on with
      | zero => simp
      | add p p' hp hp' => simp only [map_add, hp, hp']
      | tmul u w => rfl
    change (TensorProduct.assoc k H H H)
        (LinearMap.rTensor H Coalgebra.comul ((1 : k) • expTensor)) =
      LinearMap.lTensor H (LinearMap.lTensor H (LinearMap.mul' k H))
        ((TensorProduct.assoc k H H (H ⊗[k] H))
          ((TensorProduct.assoc k (H ⊗[k] H) H H)
            (LinearMap.rTensor H
              ((TensorProduct.assoc k H H H).symm.toLinearMap ∘ₗ
                (TensorProduct.mk k H (H ⊗[k] H)).flip ((1 : k) • expTensor))
              ((1 : k) • expTensor))))
    rw [one_smul, key, hassoc]
    simp only [expTensor, map_add, map_sub, map_one, map_pow, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, Bialgebra.comulAlgHom_apply, comul_x, TensorProduct.add_tmul,
      Algebra.TensorProduct.assoc_tmul, Algebra.TensorProduct.includeRight_apply]
    rw [show (1 : H) ⊗ₜ[k] ((1 : H ⊗[k] H) + x ⊗ₜ[k] x - (x ⊗ₜ[k] x) ^ 2) =
      1 + (1 : H) ⊗ₜ[k] (x ⊗ₜ[k] x) - ((1 : H) ⊗ₜ[k] (x ⊗ₜ[k] x)) ^ 2 by
        simp [Algebra.TensorProduct.tmul_pow, TensorProduct.tmul_sub, TensorProduct.tmul_add,
          ← Algebra.TensorProduct.one_def]]
    have ha : (x ⊗ₜ[k] ((1 : H) ⊗ₜ[k] x)) ^ 3 = 0 := by
      simp [Algebra.TensorProduct.tmul_pow, x_cube]
    have hab : (x ⊗ₜ[k] ((1 : H) ⊗ₜ[k] x)) ^ 2 * ((1 : H) ⊗ₜ[k] (x ⊗ₜ[k] x)) = 0 := by
      simp [Algebra.TensorProduct.tmul_pow, ← pow_succ, x_cube]
    have hba : (x ⊗ₜ[k] ((1 : H) ⊗ₜ[k] x)) * ((1 : H) ⊗ₜ[k] (x ⊗ₜ[k] x)) ^ 2 = 0 := by
      simp [Algebra.TensorProduct.tmul_pow, ← pow_succ', x_cube]
    generalize x ⊗ₜ[k] ((1 : H) ⊗ₜ[k] x) = a at ha hab hba ⊢
    generalize (1 : H) ⊗ₜ[k] (x ⊗ₜ[k] x) = b at hab hba ⊢
    linear_combination hba + hab - b * hab -
      (a * b) * three_eq_zero (A := H ⊗[k] (H ⊗[k] H))
  · refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change TensorProduct.lid k H
      (LinearMap.rTensor H Coalgebra.counit ((1 : k) • expTensor)) = algebraMap k H 1
    simp [expTensor, Algebra.TensorProduct.one_def, Algebra.TensorProduct.tmul_pow,
      Bialgebra.counit_pow, counit_x]
  · refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change TensorProduct.rid k H
      (LinearMap.lTensor H Coalgebra.counit ((1 : k) • expTensor)) = algebraMap k H 1
    simp [expTensor, Algebra.TensorProduct.one_def, Algebra.TensorProduct.tmul_pow,
      Bialgebra.counit_pow, counit_x]

/-- Example: in `𝔽₃[x]/(x³)` the image of the unit under the inverse ribbon morphism is a ribbon
element for the copairing, with the image under the ribbon morphism as inverse. -/
theorem isRibbonElement_truncated :
    IsRibbonElement (X := ModuleCat.of k H) model.copairing
      (η[ModuleCat.of k H] ≫ model.ribbon.inv) (η[ModuleCat.of k H] ≫ model.ribbon.hom) := by
  refine ⟨ModuleCat.hom_ext (LinearMap.ext fun a => ?_), ?_, ?_, ?_, ?_, ?_,
    isHopfCopairing_truncated.1⟩
  · change ((theta⁻¹ : Hˣ) : H) * algebraMap k H 1 * a =
      a * (((theta⁻¹ : Hˣ) : H) * algebraMap k H 1)
    exact mul_comm _ _
  · refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change ((theta⁻¹ : Hˣ) : H) * algebraMap k H 1 * ((theta : H) * algebraMap k H 1) =
      algebraMap k H 1
    simp
  · refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change (theta : H) * algebraMap k H 1 * (((theta⁻¹ : Hˣ) : H) * algebraMap k H 1) =
      algebraMap k H 1
    simp
  · refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change Coalgebra.counit (R := k) ((1 - x ^ 2) * algebraMap k H 1) = 1
    simp [Bialgebra.counit_pow, counit_x]
  · refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change antipodeHom ((1 - x ^ 2) * algebraMap k H 1) = (1 - x ^ 2) * algebraMap k H 1
    simp [antipodeHom_x]
  · refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    have h : ∀ (c : H) (t : H ⊗[k] H), TensorProduct.map (LinearMap.mulLeft k c)
        (LinearMap.mulRight k c) t = (c ⊗ₜ[k] c) * t := fun c t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [mul_add, map_add, hp, hq]
      | tmul p q => simp [mul_comm q c]
    change (1 : k) • expTensor =
      TensorProduct.map (LinearMap.mulLeft k ((theta : H) * algebraMap k H 1))
        (LinearMap.mulRight k ((theta : H) * algebraMap k H 1))
        (Coalgebra.comul (((theta⁻¹ : Hˣ) : H) * algebraMap k H 1))
    rw [one_smul, map_one, mul_one, mul_one, h]
    exact data.W_eq

end Truncated

end CategoryTheory.RibbonElementTests

end
