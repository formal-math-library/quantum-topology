import Canon.CategoryTheory.Monoidal.Fusion.ColoredGraph

namespace CategoryTheory.MonoidalCategory

open SphericalGraph

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]
variable (p : ∀ X : C, X ≅ ᘁ(ᘁX : C))

/-- The crossing coupon of an arc coloured `Y ∈ Z(C)` over an edge coloured `X` is the cup of `Y`,
then on the `Y`-strand the cup of the edge drawn to its right, the half-braiding
`ϕ_Y = (Y.2.β V^±).hom` moving the first leg `V^±` of that cup past `Y`, and an associator: the
crossing read with `ϕ_Y` itself rather than the inverse half-braiding of its definition.
Catalogue: qt-con-colored-graph-on-the-sphere-with-z-c-colored-arcs-and-its-in. -/
theorem crossingCoupon_eq_halfBraiding_hom (Y : Center C) (X : C) (b : Bool) :
    (crossingCoupon p Y X b :
        𝟙_ C ⟶ (ᘁY.1 : C) ⊗ (signedObj X b ⊗ (Y.1 ⊗ signedObj X (!b)))) =
      η_ (ᘁY.1 : C) Y.1 ≫ (ᘁY.1 : C) ◁ ((ρ_ Y.1).inv ≫ Y.1 ◁ legCup p X b ≫ (α_ _ _ _).inv ≫
        (Y.2.β (signedObj X b)).hom ▷ signedObj X (!b) ≫ (α_ _ _ _).hom) := by
  have hβ : (Y.2.β (𝟙_ C)).hom = (ρ_ Y.1).hom ≫ (λ_ Y.1).inv := by
    have h : (Y.2.β (𝟙_ C)).hom = (Y.2.β (𝟙_ C)).hom ≫ (λ_ Y.1).hom ≫ (ρ_ Y.1).inv ≫
        (Y.2.β (𝟙_ C)).hom := by
      calc _ = Y.1 ◁ (λ_ (𝟙_ C)).inv ≫ Y.1 ◁ (λ_ (𝟙_ C)).hom ≫ (Y.2.β (𝟙_ C)).hom := by
            rw [whiskerLeft_inv_hom_assoc]
        _ = Y.1 ◁ (λ_ (𝟙_ C)).inv ≫ (Y.2.β (𝟙_ C ⊗ 𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).hom ▷ Y.1 := by
            rw [Y.2.naturality]
        _ = _ := by rw [Y.2.monoidal]; monoidal
    have h' := (cancel_epi (Y.2.β (𝟙_ C)).hom).1 ((Category.comp_id _).trans h)
    calc _ = ((ρ_ Y.1).hom ≫ (λ_ Y.1).inv) ≫ (λ_ Y.1).hom ≫ (ρ_ Y.1).inv ≫
          (Y.2.β (𝟙_ C)).hom := by
            simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
      _ = _ := by rw [← h', Category.comp_id]
  have key : ∀ {A B : C} (f : 𝟙_ C ⟶ A ⊗ B),
      (λ_ Y.1).inv ≫ f ▷ Y.1 ≫ (α_ A B Y.1).hom ≫ A ◁ (Y.2.β B).inv =
        (ρ_ Y.1).inv ≫ Y.1 ◁ f ≫ (α_ _ _ _).inv ≫ (Y.2.β A).hom ▷ B ≫ (α_ _ _ _).hom := by
    intro A B f
    have e : (λ_ Y.1).inv ≫ f ▷ Y.1 = (ρ_ Y.1).inv ≫ Y.1 ◁ f ≫ (Y.2.β (A ⊗ B)).hom := by
      rw [Y.2.naturality, hβ, Category.assoc, Iso.inv_hom_id_assoc]
    rw [reassoc_of% e, Y.2.monoidal]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv, Category.comp_id]
  exact congrArg (fun g => η_ (ᘁY.1 : C) Y.1 ≫ (ᘁY.1 : C) ◁ g) (key (legCup p X b))

/-- Bending back the two `Y`-legs and the last `X`-leg of the crossing coupon at an outgoing edge
(`b = true`) by the evaluations `ε_{Y*}` and the cap `legCap p X false` leaves the half-braiding
`ϕ_Y = (Y.2.β X).hom : Y ⊗ X ⟶ X ⊗ Y`.
Catalogue: qt-con-colored-graph-on-the-sphere-with-z-c-colored-arcs-and-its-in. -/
theorem crossingCoupon_bend_true (Y : Center C) (X : C) :
    (ρ_ Y.1).inv ▷ X ≫ (Y.1 ◁ crossingCoupon p Y X true) ▷ X ≫ (α_ _ _ _).inv ▷ X ≫
      (ε_ (ᘁY.1 : C) Y.1 ▷ _) ▷ X ≫ (λ_ _).hom ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ (α_ _ _ _).hom ≫
      X ◁ Y.1 ◁ legCap p X false ≫ X ◁ (ρ_ Y.1).hom = (Y.2.β X).hom := by
  have bend : ∀ {A B : C} (cup : 𝟙_ C ⟶ A ⊗ B) (cap : B ⊗ A ⟶ 𝟙_ C),
      cup ▷ A ≫ (α_ _ _ _).hom ≫ A ◁ cap = (λ_ A).hom ≫ (ρ_ A).inv →
      ((ρ_ Y.1).inv ≫ Y.1 ◁ cup ≫ (α_ _ _ _).inv ≫ (Y.2.β A).hom ▷ B ≫ (α_ _ _ _).hom) ▷ A ≫
        (α_ _ _ _).hom ≫ A ◁ (α_ _ _ _).hom ≫ A ◁ Y.1 ◁ cap ≫ A ◁ (ρ_ Y.1).hom =
      (Y.2.β A).hom := by
    intro A B cup cap h
    calc _ = 𝟙 (Y.1 ⊗ A) ⊗≫ (Y.1 ◁ cup) ▷ A ⊗≫
          ((Y.2.β A).hom ▷ (B ⊗ A) ≫ (A ⊗ Y.1) ◁ cap) ⊗≫ 𝟙 (A ⊗ Y.1) := by
          monoidal
      _ = 𝟙 (Y.1 ⊗ A) ⊗≫ (Y.1 ◁ cup) ▷ A ⊗≫
          ((Y.1 ⊗ A) ◁ cap ≫ (Y.2.β A).hom ▷ 𝟙_ C) ⊗≫ 𝟙 (A ⊗ Y.1) := by
          rw [← whisker_exchange]
      _ = 𝟙 (Y.1 ⊗ A) ⊗≫ Y.1 ◁ (cup ▷ A ≫ (α_ _ _ _).hom ≫ A ◁ cap) ⊗≫
          (Y.2.β A).hom ▷ 𝟙_ C ⊗≫ 𝟙 (A ⊗ Y.1) := by
          monoidal
      _ = _ := by rw [h]; monoidal
  have zz : ∀ {T : C} (g : Y.1 ⟶ T), (ρ_ Y.1).inv ≫
      Y.1 ◁ (η_ (ᘁY.1 : C) Y.1 ≫ (ᘁY.1 : C) ◁ g) ≫ (α_ _ _ _).inv ≫
      ε_ (ᘁY.1 : C) Y.1 ▷ T ≫ (λ_ T).hom = g := by
    intro T g
    calc _ = (ρ_ Y.1).inv ≫ Y.1 ◁ η_ (ᘁY.1 : C) Y.1 ⊗≫
          ((Y.1 ⊗ (ᘁY.1 : C)) ◁ g ≫ ε_ (ᘁY.1 : C) Y.1 ▷ T) ⊗≫ 𝟙 T := by
          monoidal
      _ = (ρ_ Y.1).inv ≫ Y.1 ◁ η_ (ᘁY.1 : C) Y.1 ⊗≫
          (ε_ (ᘁY.1 : C) Y.1 ▷ Y.1 ≫ 𝟙_ C ◁ g) ⊗≫ 𝟙 T := by
          rw [whisker_exchange]
      _ = (ρ_ Y.1).inv ≫ (Y.1 ◁ η_ (ᘁY.1 : C) Y.1 ≫ (α_ _ _ _).inv ≫
          ε_ (ᘁY.1 : C) Y.1 ▷ Y.1) ⊗≫ g := by
          monoidal
      _ = g := by rw [ExactPairing.coevaluation_evaluation]; monoidal
  have gen : ∀ {A B : C} (cup : 𝟙_ C ⟶ A ⊗ B) (cap : B ⊗ A ⟶ 𝟙_ C),
      cup ▷ A ≫ (α_ _ _ _).hom ≫ A ◁ cap = (λ_ A).hom ≫ (ρ_ A).inv →
      (ρ_ Y.1).inv ▷ A ≫ (Y.1 ◁ (η_ (ᘁY.1 : C) Y.1 ≫ (ᘁY.1 : C) ◁ ((ρ_ Y.1).inv ≫
        Y.1 ◁ cup ≫ (α_ _ _ _).inv ≫ (Y.2.β A).hom ▷ B ≫ (α_ _ _ _).hom))) ▷ A ≫
        (α_ _ _ _).inv ▷ A ≫ (ε_ (ᘁY.1 : C) Y.1 ▷ _) ▷ A ≫ (λ_ _).hom ▷ A ≫
        (α_ _ _ _).hom ≫ A ◁ (α_ _ _ _).hom ≫ A ◁ Y.1 ◁ cap ≫ A ◁ (ρ_ Y.1).hom =
      (Y.2.β A).hom := by
    intro A B cup cap h
    refine Eq.trans ?_ (bend cup cap h)
    conv_rhs => rw [← zz ((ρ_ Y.1).inv ≫ Y.1 ◁ cup ≫ (α_ _ _ _).inv ≫
      (Y.2.β A).hom ▷ B ≫ (α_ _ _ _).hom)]
    simp only [comp_whiskerRight, Category.assoc]
  have hz : (η_ (ᘁ(ᘁX : C) : C) (ᘁX : C) ≫ (p X).inv ▷ (ᘁX : C)) ▷ X ≫ (α_ _ _ _).hom ≫
      X ◁ ((ᘁX : C) ◁ (p X).hom ≫ ε_ (ᘁ(ᘁX : C) : C) (ᘁX : C)) = (λ_ X).hom ≫ (ρ_ X).inv := by
    calc _ = η_ (ᘁ(ᘁX : C) : C) (ᘁX : C) ▷ X ⊗≫
          ((p X).inv ▷ ((ᘁX : C) ⊗ X) ≫ X ◁ (ᘁX : C) ◁ (p X).hom) ⊗≫
          X ◁ ε_ (ᘁ(ᘁX : C) : C) (ᘁX : C) ⊗≫ 𝟙 _ := by
          monoidal
      _ = η_ (ᘁ(ᘁX : C) : C) (ᘁX : C) ▷ X ⊗≫
          ((ᘁ(ᘁX : C) : C) ◁ (ᘁX : C) ◁ (p X).hom ≫ (p X).inv ▷ ((ᘁX : C) ⊗ (ᘁ(ᘁX : C) : C))) ⊗≫
          X ◁ ε_ (ᘁ(ᘁX : C) : C) (ᘁX : C) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]
      _ = (η_ (ᘁ(ᘁX : C) : C) (ᘁX : C) ▷ X ≫ ((ᘁ(ᘁX : C) : C) ⊗ (ᘁX : C)) ◁ (p X).hom) ⊗≫
          ((p X).inv ▷ ((ᘁX : C) ⊗ (ᘁ(ᘁX : C) : C)) ≫ X ◁ ε_ (ᘁ(ᘁX : C) : C) (ᘁX : C)) ⊗≫
          𝟙 _ := by
          monoidal
      _ = (𝟙_ C ◁ (p X).hom ≫ η_ (ᘁ(ᘁX : C) : C) (ᘁX : C) ▷ (ᘁ(ᘁX : C) : C)) ⊗≫
          ((ᘁ(ᘁX : C) : C) ◁ ε_ (ᘁ(ᘁX : C) : C) (ᘁX : C) ≫ (p X).inv ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange, ← whisker_exchange]
      _ = 𝟙_ C ◁ (p X).hom ⊗≫ (η_ (ᘁ(ᘁX : C) : C) (ᘁX : C) ▷ (ᘁ(ᘁX : C) : C) ≫
          (α_ _ _ _).hom ≫ (ᘁ(ᘁX : C) : C) ◁ ε_ (ᘁ(ᘁX : C) : C) (ᘁX : C)) ⊗≫
          (p X).inv ▷ 𝟙_ C ⊗≫ 𝟙 _ := by
          monoidal
      _ = (λ_ X).hom ≫ ((p X).hom ≫ (p X).inv) ≫ (ρ_ X).inv := by
          rw [ExactPairing.evaluation_coevaluation]; monoidal
      _ = _ := by simp
  rw [crossingCoupon_eq_halfBraiding_hom]
  exact gen (legCup p X true) (legCap p X false) hz

/-- Bending back the two `Y`-legs and the last leg of the crossing coupon at an incoming edge
(`b = false`, first edge leg `ᘁX`) by the evaluations `ε_{Y*}` and the cap `legCap p X true`
leaves the half-braiding `ϕ_Y = (Y.2.β ᘁX).hom : Y ⊗ ᘁX ⟶ ᘁX ⊗ Y`.
Catalogue: qt-con-colored-graph-on-the-sphere-with-z-c-colored-arcs-and-its-in. -/
theorem crossingCoupon_bend_false (Y : Center C) (X : C) :
    (ρ_ Y.1).inv ▷ (ᘁX : C) ≫ (Y.1 ◁ crossingCoupon p Y X false) ▷ (ᘁX : C) ≫
      (α_ _ _ _).inv ▷ (ᘁX : C) ≫ (ε_ (ᘁY.1 : C) Y.1 ▷ _) ▷ (ᘁX : C) ≫
      (λ_ _).hom ▷ (ᘁX : C) ≫ (α_ _ _ _).hom ≫ (ᘁX : C) ◁ (α_ _ _ _).hom ≫
      (ᘁX : C) ◁ Y.1 ◁ legCap p X true ≫ (ᘁX : C) ◁ (ρ_ Y.1).hom = (Y.2.β (ᘁX : C)).hom := by
  have bend : ∀ {A B : C} (cup : 𝟙_ C ⟶ A ⊗ B) (cap : B ⊗ A ⟶ 𝟙_ C),
      cup ▷ A ≫ (α_ _ _ _).hom ≫ A ◁ cap = (λ_ A).hom ≫ (ρ_ A).inv →
      ((ρ_ Y.1).inv ≫ Y.1 ◁ cup ≫ (α_ _ _ _).inv ≫ (Y.2.β A).hom ▷ B ≫ (α_ _ _ _).hom) ▷ A ≫
        (α_ _ _ _).hom ≫ A ◁ (α_ _ _ _).hom ≫ A ◁ Y.1 ◁ cap ≫ A ◁ (ρ_ Y.1).hom =
      (Y.2.β A).hom := by
    intro A B cup cap h
    calc _ = 𝟙 (Y.1 ⊗ A) ⊗≫ (Y.1 ◁ cup) ▷ A ⊗≫
          ((Y.2.β A).hom ▷ (B ⊗ A) ≫ (A ⊗ Y.1) ◁ cap) ⊗≫ 𝟙 (A ⊗ Y.1) := by
          monoidal
      _ = 𝟙 (Y.1 ⊗ A) ⊗≫ (Y.1 ◁ cup) ▷ A ⊗≫
          ((Y.1 ⊗ A) ◁ cap ≫ (Y.2.β A).hom ▷ 𝟙_ C) ⊗≫ 𝟙 (A ⊗ Y.1) := by
          rw [← whisker_exchange]
      _ = 𝟙 (Y.1 ⊗ A) ⊗≫ Y.1 ◁ (cup ▷ A ≫ (α_ _ _ _).hom ≫ A ◁ cap) ⊗≫
          (Y.2.β A).hom ▷ 𝟙_ C ⊗≫ 𝟙 (A ⊗ Y.1) := by
          monoidal
      _ = _ := by rw [h]; monoidal
  have zz : ∀ {T : C} (g : Y.1 ⟶ T), (ρ_ Y.1).inv ≫
      Y.1 ◁ (η_ (ᘁY.1 : C) Y.1 ≫ (ᘁY.1 : C) ◁ g) ≫ (α_ _ _ _).inv ≫
      ε_ (ᘁY.1 : C) Y.1 ▷ T ≫ (λ_ T).hom = g := by
    intro T g
    calc _ = (ρ_ Y.1).inv ≫ Y.1 ◁ η_ (ᘁY.1 : C) Y.1 ⊗≫
          ((Y.1 ⊗ (ᘁY.1 : C)) ◁ g ≫ ε_ (ᘁY.1 : C) Y.1 ▷ T) ⊗≫ 𝟙 T := by
          monoidal
      _ = (ρ_ Y.1).inv ≫ Y.1 ◁ η_ (ᘁY.1 : C) Y.1 ⊗≫
          (ε_ (ᘁY.1 : C) Y.1 ▷ Y.1 ≫ 𝟙_ C ◁ g) ⊗≫ 𝟙 T := by
          rw [whisker_exchange]
      _ = (ρ_ Y.1).inv ≫ (Y.1 ◁ η_ (ᘁY.1 : C) Y.1 ≫ (α_ _ _ _).inv ≫
          ε_ (ᘁY.1 : C) Y.1 ▷ Y.1) ⊗≫ g := by
          monoidal
      _ = g := by rw [ExactPairing.coevaluation_evaluation]; monoidal
  have gen : ∀ {A B : C} (cup : 𝟙_ C ⟶ A ⊗ B) (cap : B ⊗ A ⟶ 𝟙_ C),
      cup ▷ A ≫ (α_ _ _ _).hom ≫ A ◁ cap = (λ_ A).hom ≫ (ρ_ A).inv →
      (ρ_ Y.1).inv ▷ A ≫ (Y.1 ◁ (η_ (ᘁY.1 : C) Y.1 ≫ (ᘁY.1 : C) ◁ ((ρ_ Y.1).inv ≫
        Y.1 ◁ cup ≫ (α_ _ _ _).inv ≫ (Y.2.β A).hom ▷ B ≫ (α_ _ _ _).hom))) ▷ A ≫
        (α_ _ _ _).inv ▷ A ≫ (ε_ (ᘁY.1 : C) Y.1 ▷ _) ▷ A ≫ (λ_ _).hom ▷ A ≫
        (α_ _ _ _).hom ≫ A ◁ (α_ _ _ _).hom ≫ A ◁ Y.1 ◁ cap ≫ A ◁ (ρ_ Y.1).hom =
      (Y.2.β A).hom := by
    intro A B cup cap h
    refine Eq.trans ?_ (bend cup cap h)
    conv_rhs => rw [← zz ((ρ_ Y.1).inv ≫ Y.1 ◁ cup ≫ (α_ _ _ _).inv ≫
      (Y.2.β A).hom ▷ B ≫ (α_ _ _ _).hom)]
    simp only [comp_whiskerRight, Category.assoc]
  rw [crossingCoupon_eq_halfBraiding_hom]
  exact gen (legCup p X false) (legCap p X true)
    (ExactPairing.evaluation_coevaluation (ᘁX : C) X)

end CategoryTheory.MonoidalCategory
