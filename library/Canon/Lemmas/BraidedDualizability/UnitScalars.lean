/-
Zigzags of endomorphisms of one object, with unitors twisted by an endomorphism of the unit.
-/
import Canon.Lemmas.BraidedDualizability.DualAbsorption

/-!
# Zigzags with twisted unitors

In a bicategory let `s` be an invertible endomorphism of the identity of `o`. It acts naturally
on every 1-morphism `f : o ⟶ o` from the left, and following the unitors by this action gives
twisted unitors. A zigzag of endomorphisms of `o`, before a point `P : 𝟙 o ⟶ f` or after a
copoint `Q : f ⟶ 𝟙 o`, is a composite written with twisted unitors only.

* `BraidedDualizability.UnitScalars.leftScalar`: the action.
* `BraidedDualizability.UnitScalars.comp_zigzag`, `zigzag_comp`, `comp_cozigzag`,
  `cozigzag_comp`: the four composites.
-/

namespace BraidedDualizability.UnitScalars

open CategoryTheory Bicategory Category ThreeCells

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {o : B} (s : 𝟙 o ⟶ 𝟙 o) {f g : o ⟶ o}

/-- An endomorphism of the identity acting on a 1-morphism from the left. -/
def leftScalar (f : o ⟶ o) : f ⟶ f :=
  (λ_ f).inv ≫ s ▷ f ≫ (λ_ f).hom

instance [IsIso s] (f : o ⟶ o) : IsIso (leftScalar s f) := by
  unfold leftScalar
  infer_instance

/-- The action is natural. -/
theorem comp_leftScalar (φ : f ⟶ g) : φ ≫ leftScalar s g = leftScalar s f ≫ φ := by
  calc φ ≫ leftScalar s g = (λ_ f).inv ≫ (𝟙 o ◁ φ ≫ s ▷ g) ≫ (λ_ g).hom := by
        simp [leftScalar]
    _ = leftScalar s f ≫ φ := by
        rw [whisker_exchange]; simp [leftScalar]

/-- On the identity the action is the endomorphism itself. -/
theorem leftScalar_id : leftScalar s (𝟙 o) = s := by
  simp [leftScalar, unitors_equal, unitors_inv_equal]

/-- The right unitor followed by the action. -/
def rightUnitorTwist (f : o ⟶ o) : f ≫ 𝟙 o ⟶ f :=
  (ρ_ f).hom ≫ leftScalar s f

/-- The left unitor followed by the action. -/
def leftUnitorTwist (f : o ⟶ o) : 𝟙 o ≫ f ⟶ f :=
  (λ_ f).hom ≫ leftScalar s f

instance [IsIso s] (f : o ⟶ o) : IsIso (rightUnitorTwist s f) := by
  unfold rightUnitorTwist
  infer_instance

instance [IsIso s] (f : o ⟶ o) : IsIso (leftUnitorTwist s f) := by
  unfold leftUnitorTwist
  infer_instance

/-- The twisted right unitor after a 2-morphism out of the identity. -/
theorem whiskerRight_rightUnitorTwist (P : 𝟙 o ⟶ f) :
    P ▷ 𝟙 o ≫ rightUnitorTwist s f = ((ρ_ (𝟙 o)).hom ≫ s) ≫ P := by
  simp only [rightUnitorTwist, assoc]
  rw [rightUnitor_naturality_assoc, comp_leftScalar, leftScalar_id]

/-- The twisted left unitor after a 2-morphism out of the identity. -/
theorem whiskerLeft_leftUnitorTwist (P : 𝟙 o ⟶ f) :
    𝟙 o ◁ P ≫ leftUnitorTwist s f = ((ρ_ (𝟙 o)).hom ≫ s) ≫ P := by
  simp only [leftUnitorTwist, assoc]
  rw [leftUnitor_naturality_assoc, comp_leftScalar, leftScalar_id, unitors_equal]

/-- The twisted right unitor before a 2-morphism into the identity. -/
theorem rightUnitorTwist_comp (Q : f ⟶ 𝟙 o) :
    rightUnitorTwist s f ≫ Q = Q ▷ 𝟙 o ≫ (ρ_ (𝟙 o)).hom ≫ s := by
  simp only [rightUnitorTwist, assoc]
  rw [← comp_leftScalar, leftScalar_id, rightUnitor_naturality_assoc]

/-- The twisted left unitor before a 2-morphism into the identity. -/
theorem leftUnitorTwist_comp (Q : f ⟶ 𝟙 o) :
    leftUnitorTwist s f ≫ Q = 𝟙 o ◁ Q ≫ (ρ_ (𝟙 o)).hom ≫ s := by
  simp only [leftUnitorTwist, assoc]
  rw [← comp_leftScalar, leftScalar_id, ← leftUnitor_naturality_assoc, unitors_equal]

variable [IsIso s] (η : 𝟙 o ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 o)

/-- The inverse of the twisted right unitor. -/
theorem inv_rightUnitorTwist (f : o ⟶ o) :
    inv (rightUnitorTwist s f) = inv (leftScalar s f) ≫ (ρ_ f).inv := by
  simp [rightUnitorTwist]

/-- The inverse of the twisted left unitor. -/
theorem inv_leftUnitorTwist (f : o ⟶ o) :
    inv (leftUnitorTwist s f) = inv (leftScalar s f) ≫ (λ_ f).inv := by
  simp [leftUnitorTwist]

/-- A point followed by the zigzag. -/
theorem comp_zigzag (P : 𝟙 o ⟶ f) :
    P ≫ zigzag η ε =
      η ≫ f ◁ (inv (rightUnitorTwist s g) ≫ g ◁ P ≫ ε) ≫ rightUnitorTwist s f := by
  let X : g ⟶ 𝟙 o := (ρ_ g).inv ≫ g ◁ P ≫ ε
  let Z : 𝟙 o ⟶ f := η ≫ f ◁ X ≫ (ρ_ f).hom
  have hz : P ≫ zigzag η ε = Z := by
    calc P ≫ zigzag η ε = 𝟙 _ ⊗≫ (𝟙 o ◁ P ≫ η ▷ f) ⊗≫ f ◁ ε ⊗≫ 𝟙 _ := by
          simp only [zigzag]; bicategory
      _ = Z := by
          rw [whisker_exchange]; simp only [Z, X]; bicategory
  have hs : inv s ≫ Z ≫ leftScalar s f = Z := by
    rw [comp_leftScalar, leftScalar_id, IsIso.inv_hom_id_assoc]
  have hr : Z ≫ (ρ_ f).inv ≫ f ◁ inv s ≫ (ρ_ f).hom = inv s ≫ Z := by
    calc Z ≫ (ρ_ f).inv ≫ f ◁ inv s ≫ (ρ_ f).hom
        = (ρ_ (𝟙 o)).inv ≫ (Z ▷ 𝟙 o ≫ f ◁ inv s) ≫ (ρ_ f).hom := by simp
      _ = inv s ≫ Z := by
          rw [← whisker_exchange]
          simp [unitors_inv_equal]
  have hX : inv (rightUnitorTwist s g) ≫ g ◁ P ≫ ε = X ≫ inv s := by
    rw [inv_rightUnitorTwist, assoc, IsIso.inv_comp_eq, ← assoc (leftScalar s g),
      ← comp_leftScalar s X, leftScalar_id, assoc X, IsIso.hom_inv_id, comp_id]
  rw [hz, hX]
  calc Z = (Z ≫ (ρ_ f).inv ≫ f ◁ inv s ≫ (ρ_ f).hom) ≫ leftScalar s f := by
        rw [hr, assoc, hs]
    _ = η ≫ f ◁ (X ≫ inv s) ≫ rightUnitorTwist s f := by
        simp [Z, rightUnitorTwist]

/-- The zigzag followed by a copoint. -/
theorem zigzag_comp (Q : f ⟶ 𝟙 o) :
    zigzag η ε ≫ Q =
      inv (leftUnitorTwist s f) ≫ (η ≫ Q ▷ g ≫ leftUnitorTwist s g) ▷ f ≫ ε := by
  let Y : 𝟙 o ⟶ g := η ≫ Q ▷ g ≫ (λ_ g).hom
  have hz : zigzag η ε ≫ Q = (λ_ f).inv ≫ Y ▷ f ≫ ε := by
    calc zigzag η ε ≫ Q = 𝟙 _ ⊗≫ η ▷ f ⊗≫ (f ◁ ε ≫ Q ▷ 𝟙 o) ⊗≫ 𝟙 _ := by
          simp only [zigzag]; bicategory
      _ = (λ_ f).inv ≫ Y ▷ f ≫ ε := by
          rw [whisker_exchange]; simp only [Y]; bicategory
  have hY : η ≫ Q ▷ g ≫ leftUnitorTwist s g = s ≫ Y := by
    have h := comp_leftScalar s Y
    rw [leftScalar_id] at h
    rw [← h]
    simp [Y, leftUnitorTwist]
  rw [hz, hY, inv_leftUnitorTwist, assoc, IsIso.eq_inv_comp]
  simp [leftScalar]

/-- A point followed by the other zigzag. -/
theorem comp_cozigzag (P : 𝟙 o ⟶ g) :
    P ≫ cozigzag η ε =
      η ≫ (inv (leftUnitorTwist s f) ≫ P ▷ f ≫ ε) ▷ g ≫ leftUnitorTwist s g := by
  let X : f ⟶ 𝟙 o := (λ_ f).inv ≫ P ▷ f ≫ ε
  have hz : P ≫ cozigzag η ε = η ≫ X ▷ g ≫ (λ_ g).hom := by
    calc P ≫ cozigzag η ε = 𝟙 _ ⊗≫ (P ▷ 𝟙 o ≫ g ◁ η) ⊗≫ ε ▷ g ⊗≫ 𝟙 _ := by
          simp only [cozigzag]; bicategory
      _ = η ≫ X ▷ g ≫ (λ_ g).hom := by
          rw [← whisker_exchange]; simp only [X]; bicategory
  have hX : inv (leftUnitorTwist s f) ≫ P ▷ f ≫ ε = X ≫ inv s := by
    rw [inv_leftUnitorTwist, assoc, IsIso.inv_comp_eq, ← assoc (leftScalar s f),
      ← comp_leftScalar s X, leftScalar_id, assoc X, IsIso.hom_inv_id, comp_id]
  have hs : (inv s) ▷ g ≫ leftUnitorTwist s g = (λ_ g).hom := by
    simp only [leftUnitorTwist, leftScalar, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight_assoc, IsIso.inv_hom_id]
    simp
  rw [hz, hX, ← hs, ← comp_whiskerRight_assoc]

/-- The other zigzag followed by a copoint. -/
theorem cozigzag_comp (Q : g ⟶ 𝟙 o) :
    cozigzag η ε ≫ Q =
      inv (rightUnitorTwist s g) ≫ g ◁ (η ≫ f ◁ Q ≫ rightUnitorTwist s f) ≫ ε := by
  let Z : 𝟙 o ⟶ f := η ≫ f ◁ Q ≫ (ρ_ f).hom
  let Y : g ⟶ 𝟙 o := (ρ_ g).inv ≫ g ◁ Z ≫ ε
  have hz : cozigzag η ε ≫ Q = Y := by
    calc cozigzag η ε ≫ Q = 𝟙 _ ⊗≫ g ◁ η ⊗≫ (ε ▷ g ≫ 𝟙 o ◁ Q) ⊗≫ 𝟙 _ := by
          simp only [cozigzag]; bicategory
      _ = Y := by
          rw [← whisker_exchange]; simp only [Y, Z]; bicategory
  have hZ : η ≫ f ◁ Q ≫ rightUnitorTwist s f = s ≫ Z := by
    have h := comp_leftScalar s Z
    rw [leftScalar_id] at h
    rw [← h]
    simp [Z, rightUnitorTwist]
  have hr : (ρ_ g).inv ≫ g ◁ (s ≫ Z) ≫ ε = Y ≫ s := by
    calc (ρ_ g).inv ≫ g ◁ (s ≫ Z) ≫ ε = ((ρ_ g).inv ≫ g ◁ s ≫ (ρ_ g).hom) ≫ Y := by
          simp [Y]
      _ = (ρ_ g).inv ≫ (g ◁ s ≫ Y ▷ 𝟙 o) ≫ (ρ_ (𝟙 o)).hom := by simp
      _ = Y ≫ s := by
          rw [whisker_exchange]; simp [unitors_equal]
  rw [hz, hZ, inv_rightUnitorTwist, assoc, hr, IsIso.eq_inv_comp, ← comp_leftScalar,
    leftScalar_id]

end BraidedDualizability.UnitScalars
