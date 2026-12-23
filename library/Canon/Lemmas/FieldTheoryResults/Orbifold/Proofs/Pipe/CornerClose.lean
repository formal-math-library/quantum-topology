/-
A vertex with its right legs bent across each other.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.BackSlide
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.BendActions
import Canon.Lemmas.DefectTQFT.Orbifold.Average.Slides

/-!
# Vertices with crossed legs

The two right legs of a map `T ⊗ T ⟶ T ⊗ T` are bent to the other ends, one passing the other.
An object passes such a bend by passing the two caps, and the axioms of an orbifold datum with
crossed legs say that the bent weighted vertices are inverse to each other with weights.

## Main definitions

* `FieldTheoryResults.Orbifold.crossClose`: the map with crossed bent legs.
* `FieldTheoryResults.Orbifold.vertexAt`, `FieldTheoryResults.Orbifold.cornerAt`: the two weighted vertices, and
  their closures.

## Main results

* `FieldTheoryResults.Orbifold.cap_pass`, `FieldTheoryResults.Orbifold.cup_pass`: an object passes a cap or a cup.
* `FieldTheoryResults.Orbifold.cornerAt_comp`: the closed vertices are inverse to each other.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] (ov : Bool)

/-- A crossing is natural in the object that is passed. -/
theorem crossLeftwards_natural_snd (A : C) {V V' : C} (g : V ⟶ V') :
    g ▷ A ≫ (crossLeftwards ov A V').hom = (crossLeftwards ov A V).hom ≫ A ◁ g := by
  cases ov <;> simp [crossLeftwards]

/-- An inverse crossing is natural in the object that is passed. -/
theorem crossLeftwards_inv_natural_snd (A : C) {V V' : C} (g : V ⟶ V') :
    A ◁ g ≫ (crossLeftwards ov A V').inv = (crossLeftwards ov A V).inv ≫ g ▷ A := by
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, crossLeftwards_natural_snd]

/-- The crossing the other way on the other side is the inverse. -/
theorem crossLeftwards_not (A V : C) :
    (crossLeftwards (!ov) A V).hom = (crossLeftwards ov V A).inv := by
  cases ov <;> simp [crossLeftwards]

/-- A cap passes an object. -/
theorem cap_pass (T S V : C) (e : T ⊗ S ⟶ 𝟙_ C) :
    (crossLeftwards ov T V).inv ▷ S ≫ (α_ V T S).hom ≫ V ◁ e =
      (α_ T V S).hom ≫ T ◁ (crossLeftwards ov S V).hom ≫ (α_ T S V).inv ≫ e ▷ V ≫
        (λ_ V).hom ≫ (ρ_ V).inv := by
  have h := crossLeftwards_naturality ov e V
  rw [BraidedCategory.crossLeftwards_tensor, BraidedCategory.crossLeftwards_unit] at h
  simp only [Category.assoc] at h
  rw [← cancel_mono ((ρ_ V).hom ≫ (λ_ V).inv)]
  simp only [Category.assoc, h]
  simp

/-- A cup passes an object. -/
theorem cup_pass (T S V : C) (h : 𝟙_ C ⟶ T ⊗ S) :
    V ◁ h ≫ (α_ V T S).inv ≫ (crossLeftwards ov T V).hom ▷ S ≫ (α_ T V S).hom =
      (ρ_ V).hom ≫ (λ_ V).inv ≫ h ▷ V ≫ (α_ T S V).hom ≫
        T ◁ (crossLeftwards ov S V).inv := by
  have e := crossLeftwards_naturality ov h V
  rw [BraidedCategory.crossLeftwards_tensor, BraidedCategory.crossLeftwards_unit] at e
  simp only [Category.assoc] at e
  rw [← cancel_mono (T ◁ (crossLeftwards ov S V).hom ≫ (α_ T S V).inv)]
  simp only [Category.assoc, e]
  simp

variable [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) {T : C}

/-- An endomorphism of `T ⊗ T` with its second input bent up and its second output bent down,
the latter crossing the former on the given side. -/
def crossClose (f : T ⊗ T ⟶ T ⊗ T) : T ⊗ (Tᘁ : C) ⟶ T ⊗ (Tᘁ : C) :=
  T ◁ ((λ_ _).inv ≫ η_ T (Tᘁ : C) ▷ (Tᘁ : C)) ⊗≫ f ▷ ((Tᘁ : C) ⊗ (Tᘁ : C)) ⊗≫
    T ◁ (crossLeftwards ov T (Tᘁ : C)).inv ▷ (Tᘁ : C) ⊗≫
      (T ⊗ (Tᘁ : C)) ◁ evaluationTwisted θ T ≫ (ρ_ _).hom

/-- The cap with crossed legs of the axioms. -/
theorem crossedCap_eq (f : T ⊗ T ⟶ T ⊗ T) : crossedCap θ f = crossClose false θ f := rfl

/-- The legs may cross before the map instead. -/
theorem crossClose_eq (f : T ⊗ T ⟶ T ⊗ T) :
    crossClose ov θ f = T ◁ ((λ_ _).inv ≫ η_ T (Tᘁ : C) ▷ (Tᘁ : C)) ⊗≫
      (T ⊗ T) ◁ (crossLeftwards ov (Tᘁ : C) (Tᘁ : C)).hom ⊗≫ f ▷ ((Tᘁ : C) ⊗ (Tᘁ : C)) ⊗≫
        T ◁ evaluationTwisted θ T ▷ (Tᘁ : C) ⊗≫ 𝟙 (T ⊗ (Tᘁ : C)) := by
  have h := cap_pass ov T (Tᘁ : C) (Tᘁ : C) (evaluationTwisted θ T)
  calc
    _ = 𝟙 _ ⊗≫ T ◁ η_ T (Tᘁ : C) ▷ (Tᘁ : C) ⊗≫ f ▷ ((Tᘁ : C) ⊗ (Tᘁ : C)) ⊗≫
        T ◁ ((crossLeftwards ov T (Tᘁ : C)).inv ▷ (Tᘁ : C) ≫
          (α_ (Tᘁ : C) T (Tᘁ : C)).hom ≫ (Tᘁ : C) ◁ evaluationTwisted θ T) ⊗≫ 𝟙 _ := by
      simp only [crossClose]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ η_ T (Tᘁ : C) ▷ (Tᘁ : C) ⊗≫
        (f ▷ ((Tᘁ : C) ⊗ (Tᘁ : C)) ≫
          (T ⊗ T) ◁ (crossLeftwards ov (Tᘁ : C) (Tᘁ : C)).hom) ⊗≫
        T ◁ evaluationTwisted θ T ▷ (Tᘁ : C) ⊗≫ 𝟙 _ := by
      rw [h]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- The cup with crossed legs of the axioms. -/
theorem crossedCup_eq (f : T ⊗ T ⟶ T ⊗ T) : crossedCup θ f = crossClose true θ f := by
  rw [crossClose_eq]; rfl

/-- Maps of the first line stay outside the bend. -/
theorem crossClose_whiskerRight (x : T ⟶ T) (f : T ⊗ T ⟶ T ⊗ T) (y : T ⟶ T) :
    crossClose ov θ (x ▷ T ≫ f ≫ y ▷ T) =
      x ▷ (Tᘁ : C) ≫ crossClose ov θ f ≫ y ▷ (Tᘁ : C) := by
  calc
    _ = 𝟙 _ ⊗≫ (T ◁ (η_ T (Tᘁ : C) ▷ (Tᘁ : C)) ≫ x ▷ ((T ⊗ (Tᘁ : C)) ⊗ (Tᘁ : C))) ⊗≫
        f ▷ ((Tᘁ : C) ⊗ (Tᘁ : C)) ⊗≫
        (y ▷ ((T ⊗ (Tᘁ : C)) ⊗ (Tᘁ : C)) ≫
          T ◁ ((crossLeftwards ov T (Tᘁ : C)).inv ▷ (Tᘁ : C) ≫
            (α_ (Tᘁ : C) T (Tᘁ : C)).hom ≫ (Tᘁ : C) ◁ evaluationTwisted θ T)) ⊗≫ 𝟙 _ := by
      simp only [crossClose]; monoidal
    _ = _ := by
      rw [whisker_exchange, ← whisker_exchange (f := y)]; simp only [crossClose]; monoidal

variable {A : C}

/-- The dual of the left action of the bent input is the right action of the line beside it. -/
theorem crossClose_right {r : T ⊗ A ⟶ T} {l : A ⊗ T ⟶ T} {f : T ⊗ T ⟶ T ⊗ T}
    (hf : IsBalancedPairing r l f) :
    crossClose ov θ f ▷ A ≫ actSecondRight (dualActLeft l) T =
      actFirstRight (!ov) r (Tᘁ : C) ≫ crossClose ov θ f := by
  have hc : (crossLeftwards ov T (Tᘁ : C)).inv ▷ A ≫ (α_ (Tᘁ : C) T A).hom ≫
      (Tᘁ : C) ◁ (crossLeftwards (!ov) A T).hom ≫ (α_ (Tᘁ : C) A T).inv ≫ dualActLeft l ▷ T =
      (α_ T (Tᘁ : C) A).hom ≫ T ◁ dualActLeft l ≫ (crossLeftwards ov T (Tᘁ : C)).inv := by
    rw [crossLeftwards_not, crossLeftwards_inv_natural_snd]
    cases ov <;> simp [crossLeftwards]
  have hcap : evaluationTwisted θ T ▷ A =
      (α_ T (Tᘁ : C) A).hom ≫ T ◁ (crossLeftwards (!ov) A (Tᘁ : C)).hom ≫
        (α_ T A (Tᘁ : C)).inv ≫ (crossLeftwards (!ov) A T).hom ▷ (Tᘁ : C) ≫
        (α_ A T (Tᘁ : C)).hom ≫ A ◁ evaluationTwisted θ T ≫ (ρ_ A).hom ≫ (λ_ A).inv := by
    have e := crossLeftwards_natural_snd (!ov) A (evaluationTwisted θ T)
    rw [crossLeftwards_pair] at e
    have u : (crossLeftwards (!ov) A (𝟙_ C)).hom ≫ (ρ_ A).hom ≫ (λ_ A).inv = 𝟙 _ := by
      cases ov <;> simp [crossLeftwards, braiding_tensorUnit_left, braiding_inv_tensorUnit_right]
    have e' := congrArg (fun z => z ≫ (ρ_ A).hom ≫ (λ_ A).inv) e
    simp only [Category.assoc, u, Category.comp_id] at e'
    exact e'
  unfold IsBalancedPairing at hf
  simp only [actSecondRight, actFirstRight, crossClose]
  calc
    _ = 𝟙 _ ⊗≫ T ◁ η_ T (Tᘁ : C) ▷ ((Tᘁ : C) ⊗ A) ⊗≫ f ▷ (((Tᘁ : C) ⊗ (Tᘁ : C)) ⊗ A) ⊗≫
        T ◁ (crossLeftwards ov T (Tᘁ : C)).inv ▷ ((Tᘁ : C) ⊗ A) ⊗≫
        (T ⊗ (Tᘁ : C)) ◁ (evaluationTwisted θ T ▷ A) ⊗≫ T ◁ dualActLeft l := by monoidal
    _ = 𝟙 _ ⊗≫ T ◁ η_ T (Tᘁ : C) ▷ ((Tᘁ : C) ⊗ A) ⊗≫ f ▷ (((Tᘁ : C) ⊗ (Tᘁ : C)) ⊗ A) ⊗≫
        (T ◁ ((crossLeftwards ov T (Tᘁ : C)).inv ▷ ((Tᘁ : C) ⊗ A)) ≫
          T ◁ (((Tᘁ : C) ⊗ T) ◁ (crossLeftwards (!ov) A (Tᘁ : C)).hom)) ⊗≫
        T ◁ (Tᘁ : C) ◁ (crossLeftwards (!ov) A T).hom ▷ (Tᘁ : C) ⊗≫
        (T ◁ (((Tᘁ : C) ⊗ A) ◁ evaluationTwisted θ T ≫ dualActLeft l ▷ 𝟙_ C)) ⊗≫ 𝟙 _ := by
      rw [hcap]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ η_ T (Tᘁ : C) ▷ ((Tᘁ : C) ⊗ A) ⊗≫
        (f ▷ ((Tᘁ : C) ⊗ ((Tᘁ : C) ⊗ A)) ≫
          (T ⊗ T) ◁ ((Tᘁ : C) ◁ (crossLeftwards (!ov) A (Tᘁ : C)).hom)) ⊗≫
        T ◁ ((crossLeftwards ov T (Tᘁ : C)).inv ▷ A ≫ (α_ (Tᘁ : C) T A).hom ≫
          (Tᘁ : C) ◁ (crossLeftwards (!ov) A T).hom ≫ (α_ (Tᘁ : C) A T).inv ≫
            dualActLeft l ▷ T) ▷ (Tᘁ : C) ⊗≫
        (T ⊗ (Tᘁ : C)) ◁ evaluationTwisted θ T ⊗≫ 𝟙 _ := by
      rw [← MonoidalCategory.whiskerLeft_comp, ← whisker_exchange,
        whisker_exchange (f := dualActLeft l)]
      monoidal
    _ = 𝟙 _ ⊗≫ (T ◁ η_ T (Tᘁ : C) ▷ ((Tᘁ : C) ⊗ A) ≫
          T ◁ ((T ⊗ (Tᘁ : C)) ◁ (crossLeftwards (!ov) A (Tᘁ : C)).hom)) ⊗≫
        (f ▷ (((Tᘁ : C) ⊗ A) ⊗ (Tᘁ : C)) ≫ (T ⊗ T) ◁ (dualActLeft l ▷ (Tᘁ : C))) ⊗≫
        T ◁ (crossLeftwards ov T (Tᘁ : C)).inv ▷ (Tᘁ : C) ⊗≫
        (T ⊗ (Tᘁ : C)) ◁ evaluationTwisted θ T ⊗≫ 𝟙 _ := by
      rw [hc, ← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ (crossLeftwards (!ov) A (Tᘁ : C)).hom ⊗≫
        T ◁ (η_ T (Tᘁ : C) ▷ A ≫ (α_ T (Tᘁ : C) A).hom ≫ T ◁ dualActLeft l) ▷ (Tᘁ : C) ⊗≫
        f ▷ ((Tᘁ : C) ⊗ (Tᘁ : C)) ⊗≫
        T ◁ (crossLeftwards ov T (Tᘁ : C)).inv ▷ (Tᘁ : C) ⊗≫
        (T ⊗ (Tᘁ : C)) ◁ evaluationTwisted θ T ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, ← MonoidalCategory.whiskerLeft_comp, ← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ (crossLeftwards (!ov) A (Tᘁ : C)).hom ⊗≫
        (T ⊗ A) ◁ η_ T (Tᘁ : C) ▷ (Tᘁ : C) ⊗≫
        ((α_ T A T).hom ≫ T ◁ l ≫ f) ▷ ((Tᘁ : C) ⊗ (Tᘁ : C)) ⊗≫
        T ◁ (crossLeftwards ov T (Tᘁ : C)).inv ▷ (Tᘁ : C) ⊗≫
        (T ⊗ (Tᘁ : C)) ◁ evaluationTwisted θ T ⊗≫ 𝟙 _ := by
      rw [coevaluation_dualActLeft]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ (crossLeftwards (!ov) A (Tᘁ : C)).hom ⊗≫
        ((T ⊗ A) ◁ η_ T (Tᘁ : C) ▷ (Tᘁ : C) ≫ r ▷ ((T ⊗ (Tᘁ : C)) ⊗ (Tᘁ : C))) ⊗≫
        f ▷ ((Tᘁ : C) ⊗ (Tᘁ : C)) ⊗≫
        T ◁ (crossLeftwards ov T (Tᘁ : C)).inv ▷ (Tᘁ : C) ⊗≫
        (T ⊗ (Tᘁ : C)) ◁ evaluationTwisted θ T ⊗≫ 𝟙 _ := by
      rw [← hf]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- The closed map is linear on the left when the map is. -/
theorem crossClose_left {l : A ⊗ T ⟶ T} {f : T ⊗ T ⟶ T ⊗ T}
    (hf : actFirstLeft l T ≫ f = A ◁ f ≫ actFirstLeft l T) :
    actFirstLeft l (Tᘁ : C) ≫ crossClose ov θ f =
      A ◁ crossClose ov θ f ≫ actFirstLeft l (Tᘁ : C) := by
  simp only [actFirstLeft, Category.assoc] at hf ⊢
  simp only [crossClose]
  calc
    _ = 𝟙 _ ⊗≫ (l ▷ (𝟙_ C ⊗ (Tᘁ : C)) ≫ T ◁ (η_ T (Tᘁ : C) ▷ (Tᘁ : C))) ⊗≫
        f ▷ ((Tᘁ : C) ⊗ (Tᘁ : C)) ⊗≫
        T ◁ ((crossLeftwards ov T (Tᘁ : C)).inv ▷ (Tᘁ : C) ≫
          (α_ (Tᘁ : C) T (Tᘁ : C)).hom ≫ (Tᘁ : C) ◁ evaluationTwisted θ T) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (A ⊗ T) ◁ (η_ T (Tᘁ : C) ▷ (Tᘁ : C)) ⊗≫
        ((α_ A T T).inv ≫ l ▷ T ≫ f) ▷ ((Tᘁ : C) ⊗ (Tᘁ : C)) ⊗≫
        T ◁ ((crossLeftwards ov T (Tᘁ : C)).inv ▷ (Tᘁ : C) ≫
          (α_ (Tᘁ : C) T (Tᘁ : C)).hom ≫ (Tᘁ : C) ◁ evaluationTwisted θ T) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (A ⊗ T) ◁ (η_ T (Tᘁ : C) ▷ (Tᘁ : C)) ⊗≫
        A ◁ f ▷ ((Tᘁ : C) ⊗ (Tᘁ : C)) ⊗≫
        (l ▷ ((T ⊗ (Tᘁ : C)) ⊗ (Tᘁ : C)) ≫
          T ◁ ((crossLeftwards ov T (Tᘁ : C)).inv ▷ (Tᘁ : C) ≫
            (α_ (Tᘁ : C) T (Tᘁ : C)).hom ≫ (Tᘁ : C) ◁ evaluationTwisted θ T)) ⊗≫ 𝟙 _ := by
      rw [hf]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

section Datum

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ} (D : SpecialOrbifoldDatum k θ)

/-- The weighted vertices, numbered by the sheet of the contraction of their input. -/
def vertexAt (i : Fin 2) : D.T ⊗ D.T ⟶ D.T ⊗ D.T :=
  ![D.vertexBar, D.vertex] i

/-- The weighted vertices with crossed bent legs. -/
def cornerAt (i : Fin 2) : D.T ⊗ (D.Tᘁ : C) ⟶ D.T ⊗ (D.Tᘁ : C) :=
  crossClose (decide (i = 0)) θ (vertexAt D i)

/-- The quotient of the weights of a corner. -/
def cornerWeight (i : Fin 2) : D.T ⟶ D.T :=
  D.weightAt i ≫ D.weightAtInv i.rev

/-- A weighted vertex absorbs the contraction of its input. -/
theorem contraction_vertexAt (i : Fin 2) :
    contraction (D.actAt i) D.bimodule.actLeft ≫ vertexAt D i = vertexAt D i := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact D.contraction_vertexBar
  · exact D.contraction_vertex

/-- A weighted vertex absorbs the contraction of its output. -/
theorem vertexAt_contraction (i : Fin 2) :
    vertexAt D i.rev ≫ contraction (D.actAt i) D.bimodule.actLeft = vertexAt D i.rev := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact D.vertex_contraction
  · exact D.vertexBar_contraction

/-- A weighted vertex is balanced below. -/
theorem vertexAt_isBalanced (i : Fin 2) :
    IsBalancedPairing (D.actAt i) D.bimodule.actLeft (vertexAt D i) := by
  rw [← contraction_vertexAt D i]
  exact (contraction_isBalanced (D.actAt_mul i) D.bimodule.mul_actLeft).comp _

/-- A weighted vertex is linear on the left. -/
theorem vertexAt_left (i : Fin 2) :
    actFirstLeft D.bimodule.actLeft D.T ≫ vertexAt D i =
      D.A ◁ vertexAt D i ≫ actFirstLeft D.bimodule.actLeft D.T := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · simp only [vertexAt, Matrix.cons_val_zero, vertexBar, MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
    rw [actFirstLeft_natural_fst (D.actLeft_sheetWeight 1), ← reassoc_of% D.alphaBar_left,
      reassoc_of% actFirstLeft_natural_fst (D.actLeft_sheetWeight 0) D.T]
  · exact vertex_left

/-- The sheet of the first line passes a weighted vertex to the second line. -/
theorem vertexAt_right (i : Fin 2) :
    vertexAt D i.rev ▷ D.A ≫ actSecondRight (D.actAt i) D.T =
      actFirstRight (!decide (i = 0)) (D.actAt i) D.T ≫ vertexAt D i.rev := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact D.vertex_right_first
  · change D.vertexBar ▷ D.A ≫ _ = actFirstRight true _ _ ≫ D.vertexBar
    simp only [vertexBar, comp_whiskerRight, Category.assoc]
    rw [actSecondRight_natural_fst]
    have e : D.alphaBar ▷ D.A ≫ actSecondRight (D.actAt 1) D.T =
        actFirstRight true (D.actAt 1) D.T ≫ D.alphaBar := D.alphaBar_right_third.symm
    rw [reassoc_of% e, actFirstRight_natural_fst_assoc true (D.actAt_sheetWeight 0 1) D.T]

/-- The weighted vertices are inverse on the contraction. -/
theorem vertexAt_comp (i : Fin 2) :
    vertexAt D i ≫ vertexAt D i.rev = contraction (D.actAt i) D.bimodule.actLeft := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact D.vertexBar_vertex
  · exact D.vertex_vertexBar

/-- The closed vertices are inverse to each other, with the weights of their sheets. -/
theorem cornerAt_comp (i : Fin 2) :
    cornerAt D i ≫ cornerWeight D i ▷ (D.Tᘁ : C) ≫ cornerAt D i.rev =
      cornerWeight D i ▷ (D.Tᘁ : C) ≫
        contraction (D.actAt i.rev) (dualActRight θ (D.actAt i.rev)) := by
  have hc : ∀ a b : Fin 2, (D.sheetWeight a).hom ▷ (D.Tᘁ : C) ≫
      contraction (D.actAt b) (dualActRight θ (D.actAt b)) =
      contraction (D.actAt b) (dualActRight θ (D.actAt b)) ≫
        (D.sheetWeight a).hom ▷ (D.Tᘁ : C) := fun a b =>
    whiskerRight_comp_contraction D (D.actAt_sheetWeight a b)
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · have e : crossClose true θ D.alphaBar ≫ D.weightAt 0 ▷ (D.Tᘁ : C) ≫
        crossClose false θ D.alpha = D.weightAtInv 1 ▷ (D.Tᘁ : C) ≫
          contraction (D.actAt 1) (dualActRight θ (D.actAt 1)) := by
      rw [← crossedCup_eq, ← crossedCap_eq]; exact D.crossed_alphaBar_alpha
    have em : (D.sheetWeight 1).hom ≫ cornerWeight D 0 ≫ (D.sheetWeight 1).hom =
        D.weightAt 0 := by
      simp only [cornerWeight, weightAt_eq_sheetWeight, weightAtInv_eq_sheetWeight, Category.assoc,
        Fin.rev_zero]
      rw [reassoc_of% D.sheetWeight_comm 1 0, reassoc_of% D.sheetWeight_comm 1 0]
      simp
    have eo : (D.sheetWeight 0).hom ≫ D.weightAtInv 1 ≫ (D.sheetWeight 0).hom =
        cornerWeight D 0 := by
      have q : (D.sheetWeight 1).inv ≫ (D.sheetWeight 0).hom =
          (D.sheetWeight 0).hom ≫ (D.sheetWeight 1).inv := by
        rw [Iso.inv_comp_eq, reassoc_of% D.sheetWeight_comm 1 0]; simp
      simp only [cornerWeight, weightAt_eq_sheetWeight, weightAtInv_eq_sheetWeight, Category.assoc,
        Fin.rev_zero]
      rw [q, reassoc_of% q]
      rfl
    change crossClose true θ D.vertexBar ≫ _ ≫ crossClose false θ D.vertex = _
    simp only [vertex, vertexBar, crossClose_whiskerRight, Category.assoc]
    rw [← comp_whiskerRight_assoc (D.sheetWeight 1).hom,
      ← comp_whiskerRight_assoc _ (D.sheetWeight 1).hom,
      Category.assoc, em, reassoc_of% e, ← hc 0 1, ← comp_whiskerRight_assoc,
      ← comp_whiskerRight_assoc, Category.assoc, eo]
    rfl
  · have e : crossClose false θ D.alpha ≫ D.weightAt 1 ▷ (D.Tᘁ : C) ≫
        crossClose true θ D.alphaBar = D.weightAtInv 0 ▷ (D.Tᘁ : C) ≫
          contraction (D.actAt 0) (dualActRight θ (D.actAt 0)) := by
      rw [← crossedCup_eq, ← crossedCap_eq]; exact D.crossed_alpha_alphaBar
    have em : (D.sheetWeight 0).hom ≫ cornerWeight D 1 ≫ (D.sheetWeight 0).hom =
        D.weightAt 1 := by
      simp only [cornerWeight, weightAt_eq_sheetWeight, weightAtInv_eq_sheetWeight, Category.assoc]
      change (D.sheetWeight 0).hom ≫ (D.sheetWeight 1).hom ≫ (D.sheetWeight 1).hom ≫
        (D.sheetWeight 0).inv ≫ (D.sheetWeight 0).inv ≫ (D.sheetWeight 0).hom = _
      rw [reassoc_of% D.sheetWeight_comm 0 1, reassoc_of% D.sheetWeight_comm 0 1]
      simp
    have eo : (D.sheetWeight 1).hom ≫ D.weightAtInv 0 ≫ (D.sheetWeight 1).hom =
        cornerWeight D 1 := by
      have q : (D.sheetWeight 0).inv ≫ (D.sheetWeight 1).hom =
          (D.sheetWeight 1).hom ≫ (D.sheetWeight 0).inv := by
        rw [Iso.inv_comp_eq, reassoc_of% D.sheetWeight_comm 0 1]; simp
      simp only [cornerWeight, weightAt_eq_sheetWeight, weightAtInv_eq_sheetWeight, Category.assoc]
      change (D.sheetWeight 1).hom ≫ (D.sheetWeight 0).inv ≫ (D.sheetWeight 0).inv ≫ _ =
        (D.sheetWeight 1).hom ≫ (D.sheetWeight 1).hom ≫ (D.sheetWeight 0).inv ≫
          (D.sheetWeight 0).inv
      rw [q, reassoc_of% q]
    change crossClose false θ D.vertex ≫ _ ≫ crossClose true θ D.vertexBar = _
    simp only [vertex, vertexBar, crossClose_whiskerRight, Category.assoc]
    rw [← comp_whiskerRight_assoc (D.sheetWeight 0).hom,
      ← comp_whiskerRight_assoc _ (D.sheetWeight 0).hom,
      Category.assoc, em, reassoc_of% e, ← hc 1 0, ← comp_whiskerRight_assoc,
      ← comp_whiskerRight_assoc, Category.assoc, eo]
    rfl

end Datum

end FieldTheoryResults.Orbifold

end
