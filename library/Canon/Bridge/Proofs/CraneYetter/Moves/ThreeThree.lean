import Canon.Bridge.Proofs.CraneYetter.Moves.Completeness
import Canon.Other.Proofs.QuantumInvariant.StateSum.CraneYetter

/-!
# The identity of three 4-simplices with three others

Six vertices `0, …, 5` span a 5-simplex. The three of its faces opposite to `1`, `3`, `5`,
contracted over their three common tetrahedra with the label of the triangle `024` summed, have
the same value as those opposite to `0`, `2`, `4` with the label of `135` summed: both are the
trace of one composite of the maps of the nine other tetrahedra.

## Main results

* `CraneYetter.Bridge.sum_three_three`: the identity.
-/

open CategoryTheory MonoidalCategory Canon Canon.StateSum Module

namespace CraneYetter.Bridge

universe w v u i

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFiniteSemisimpleSpherical k C]

/-- The trace is unchanged by conjugation. -/
theorem traceScalar_conj {X Y : C} (e : X ≅ Y) (f : Y ⟶ Y) :
    traceScalar k X (e.hom ≫ f ≫ e.inv) = traceScalar k Y f := by
  rw [traceScalar_comp_comm, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- A vector and a dual vector contracted, one under a partial trace. -/
theorem sum_trace_glue {A Z X Y F : C} {κ : Type*} [Fintype κ] (E : Frame k X Y κ)
    (L : A ⟶ Z ⊗ X) (R : Z ⊗ Y ⟶ A) (B : X ⊗ F ⟶ Y ⊗ F) :
    ∑ m, traceScalar k A (L ≫ Z ◁ E.vec m ≫ R) *
        traceScalar k (X ⊗ F) (B ≫ E.dual m ▷ F) =
      traceScalar k (A ⊗ F)
        (L ▷ F ≫ (α_ Z X F).hom ≫ Z ◁ B ≫ (α_ Z Y F).inv ≫ R ▷ F) := by
  let Φ : (X ⟶ Y) →ₗ[k] k :=
    { toFun := fun e => traceScalar k A (L ≫ Z ◁ e ≫ R)
      map_add' := fun a b => by simp
      map_smul' := fun r a => by simp }
  have h : ∀ m, traceScalar k (X ⊗ F) (B ≫ E.dual m ▷ F) =
      traceScalar k X (rightPartialTrace F B ≫ E.dual m) := fun m => by
    rw [← traceScalar_rightPartialTrace]
    congr 1
    simpa using rightPartialTrace_naturality (𝟙 X) B (E.dual m)
  calc _ = ∑ m, traceScalar k X (rightPartialTrace F B ≫ E.dual m) * Φ (E.vec m) :=
        Finset.sum_congr rfl fun m _ => by rw [h]; exact mul_comm _ _
    _ = Φ (rightPartialTrace F B) := E.sum_trace_mul Φ _
    _ = _ := by
        rw [← traceScalar_rightPartialTrace A F]
        have e := rightPartialTrace_naturality L ((α_ Z X F).hom ≫ Z ◁ B ≫ (α_ Z Y F).inv) R
        simp only [Category.assoc, rightPartialTrace_whiskerLeft] at e
        rw [e]
        rfl

/-- A loop conjugated by crossings is moved to the left. -/
theorem traceScalar_braiding_loop {A Z X Y : C} (W : C) (L : A ⟶ Z ⊗ X) (R : Z ⊗ Y ⟶ A)
    (N : W ⊗ X ⟶ W ⊗ Y) :
    traceScalar k (A ⊗ W) (L ▷ W ≫ (α_ Z X W).hom ≫
        Z ◁ ((β_ W X).inv ≫ N ≫ (β_ W Y).hom) ≫ (α_ Z Y W).inv ≫ R ▷ W) =
      traceScalar k (W ⊗ A) (W ◁ L ≫ (α_ W Z X).inv ≫ (β_ W Z).hom ▷ X ≫ (α_ Z W X).hom ≫
        Z ◁ N ≫ (α_ Z W Y).inv ≫ (β_ W Z).inv ▷ Y ≫ (α_ W Z Y).hom ≫ W ◁ R) := by
  rw [← traceScalar_conj (β_ W A)]
  congr 1
  simp only [Category.assoc]
  rw [← BraidedCategory.braiding_naturality_right_assoc,
    BraidedCategory.braiding_inv_naturality_left,
    BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_right_inv]
  simp

omit [Preadditive C] [MonoidalPreadditive C] [RightRigidCategory C] [RibbonCategory C]
  [IsFiniteSemisimpleSpherical k C] [Linear k C] [MonoidalLinear k C] in
/-- A map of the strands that another crosses slides through the crossings. -/
theorem slide_passage {X Y P P' Q Q' : C} (h : X ⟶ Y) (u : P ⊗ Q ⟶ P' ⊗ Q') :
    (P ◁ h) ▷ Q ≫ (β_ P Y).hom ▷ Q ≫ (α_ Y P Q).hom ≫ Y ◁ u ≫ (α_ Y P' Q').inv ≫
        (β_ P' Y).inv ▷ Q' =
      (β_ P X).hom ▷ Q ≫ (α_ X P Q).hom ≫ X ◁ u ≫ (α_ X P' Q').inv ≫ (β_ P' X).inv ▷ Q' ≫
        (P' ◁ h) ▷ Q' := by
  rw [← comp_whiskerRight_assoc, BraidedCategory.braiding_naturality_right, comp_whiskerRight_assoc,
    associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc,
    ← comp_whiskerRight, BraidedCategory.braiding_inv_naturality_left, comp_whiskerRight]

section Simplex

variable {a012 a013 a014 a023 a024 a034 a123 a124 a134 a234 : C}

/-- The composite of the maps of the even faces of a positive simplex. -/
def evenMaps (g4 : a023 ⊗ a012 ⟶ a123 ⊗ a013) (g2 : a034 ⊗ a013 ⟶ a134 ⊗ a014)
    (g0 : a134 ⊗ a123 ⟶ a234 ⊗ a124) : (a034 ⊗ a023) ⊗ a012 ⟶ a234 ⊗ a124 ⊗ a014 :=
  (α_ a034 a023 a012).hom ≫ a034 ◁ g4 ≫ (α_ a034 a123 a013).inv ≫ (β_ a034 a123).hom ▷ a013 ≫
    (α_ a123 a034 a013).hom ≫ a123 ◁ g2 ≫ (α_ a123 a134 a014).inv ≫
    (β_ a134 a123).inv ▷ a014 ≫ g0 ▷ a014 ≫ (α_ a234 a124 a014).hom

/-- The network of a positive simplex as the trace of its even and odd composites. -/
theorem fifteenJPos_eq_traceScalar (g4 : a023 ⊗ a012 ⟶ a123 ⊗ a013)
    (g2 : a034 ⊗ a013 ⟶ a134 ⊗ a014) (g0 : a134 ⊗ a123 ⟶ a234 ⊗ a124)
    (f3 : a124 ⊗ a014 ⟶ a024 ⊗ a012) (f1 : a234 ⊗ a024 ⟶ a034 ⊗ a023) :
    fifteenJPos k g4 g2 g0 f3 f1 =
      traceScalar k ((a034 ⊗ a023) ⊗ a012) (evenMaps g4 g2 g0 ≫ backThrough f3 f1) := by
  rw [fifteenJPos, ← traceScalar_apply, ← traceScalar_conj (α_ a034 a023 a012)]
  simp [evenMaps, backThrough]

end Simplex

section Six

variable {a012 a013 a014 a015 a023 a025 a034 a035 a045 a123 a124 a125 a134 a145 a234 a235 a245
  a345 : C} {μ : Type*} [Fintype μ]

/-- The maps of `0123`, `0134`, `0145`, ending in the strands that enter the simplex `12345`. -/
def headMaps (u0123 : a023 ⊗ a012 ⟶ a123 ⊗ a013) (u0134 : a034 ⊗ a013 ⟶ a134 ⊗ a014)
    (u0145 : a045 ⊗ a014 ⟶ a145 ⊗ a015) :
    (a045 ⊗ a034) ⊗ a023 ⊗ a012 ⟶ ((a145 ⊗ a134) ⊗ a123) ⊗ a015 :=
  (a045 ⊗ a034) ◁ u0123 ⊗≫ a045 ◁ (β_ a034 a123).hom ▷ a013 ⊗≫ (a045 ⊗ a123) ◁ u0134 ⊗≫
    (β_ a045 (a123 ⊗ a134)).hom ▷ a014 ⊗≫ (a123 ⊗ a134) ◁ u0145 ⊗≫
    (β_ a145 (a123 ⊗ a134)).inv ▷ a015 ⊗≫ a145 ◁ (β_ a134 a123).inv ▷ a015 ⊗≫ 𝟙 _

/-- The maps of `0125`, `0235`, `0345`. -/
def tailMaps (d0125 : a125 ⊗ a015 ⟶ a025 ⊗ a012) (d0235 : a235 ⊗ a025 ⟶ a035 ⊗ a023)
    (d0345 : a345 ⊗ a035 ⟶ a045 ⊗ a034) :
    (a345 ⊗ a235 ⊗ a125) ⊗ a015 ⟶ (a045 ⊗ a034) ⊗ a023 ⊗ a012 :=
  𝟙 _ ⊗≫ (a345 ⊗ a235) ◁ d0125 ⊗≫ a345 ◁ d0235 ▷ a012 ⊗≫ d0345 ▷ (a023 ⊗ a012)

variable {x : C} (u0123 : a023 ⊗ a012 ⟶ a123 ⊗ a013) (u0134 : a034 ⊗ a013 ⟶ a134 ⊗ a014)
  (u0145 : a045 ⊗ a014 ⟶ a145 ⊗ a015) (u1234 : a134 ⊗ a123 ⟶ a234 ⊗ a124)
  (u1245 : a145 ⊗ a124 ⟶ a245 ⊗ a125) (u2345 : a245 ⊗ a234 ⟶ a345 ⊗ a235)
  (d0125 : a125 ⊗ a015 ⟶ a025 ⊗ a012) (d0235 : a235 ⊗ a025 ⟶ a035 ⊗ a023)
  (d0345 : a345 ⊗ a035 ⟶ a045 ⊗ a034)

variable (k) in
/-- The two simplices `02345` and `01245` contracted over `0245`, as a function of the composite
through `024`. -/
noncomputable def oldPair : ((a034 ⊗ a023) ⊗ a012 ⟶ a234 ⊗ a124 ⊗ a014) →ₗ[k] k where
  toFun m := traceScalar k ((a045 ⊗ a034 ⊗ a023) ⊗ a012)
    (𝟙 _ ⊗≫ a045 ◁ m ⊗≫ (β_ a045 a234).hom ▷ (a124 ⊗ a014) ⊗≫
      a234 ◁ (β_ a045 a124).hom ▷ a014 ⊗≫ (a234 ⊗ a124) ◁ u0145 ⊗≫
      a234 ◁ (β_ a145 a124).inv ▷ a015 ⊗≫ a234 ◁ u1245 ▷ a015 ⊗≫ (a234 ⊗ a245) ◁ d0125 ⊗≫
      ((β_ a245 a234).inv ≫ u2345) ▷ (a025 ⊗ a012) ⊗≫ a345 ◁ d0235 ▷ a012 ⊗≫
      d0345 ▷ (a023 ⊗ a012) ⊗≫ 𝟙 _)
  map_add' a b := by simp [monoidalComp]
  map_smul' r a := by simp [monoidalComp]

variable (k) in
/-- The two simplices `01345` and `01235` contracted over `0135`, as a function of the composite
through `135`. -/
noncomputable def newPair : ((a145 ⊗ a134) ⊗ a123 ⟶ a345 ⊗ a235 ⊗ a125) →ₗ[k] k where
  toFun m := traceScalar k ((a045 ⊗ a034) ⊗ a023 ⊗ a012)
    (headMaps u0123 u0134 u0145 ≫ m ▷ a015 ≫ tailMaps d0125 d0235 d0345)
  map_add' a b := by simp
  map_smul' r a := by simp

/-- The contraction over `0245` is `oldPair` at the composite through `024`. -/
theorem sum_oldPair (E : Frame k (a045 ⊗ x) (a245 ⊗ a025) μ) (b : a034 ⊗ a023 ⟶ a234 ⊗ x)
    (c : x ⊗ a012 ⟶ a124 ⊗ a014) :
    ∑ m, fifteenJPos k b (E.vec m) u2345 d0235 d0345 *
        fifteenJPos k c u0145 u1245 d0125 (E.dual m) =
      oldPair k u0145 u1245 u2345 d0125 d0235 d0345 (through b c) := by
  set L : a045 ⊗ a034 ⊗ a023 ⟶ a234 ⊗ a045 ⊗ x :=
    a045 ◁ b ≫ (α_ a045 a234 x).inv ≫ (β_ a045 a234).hom ▷ x ≫ (α_ a234 a045 x).hom with hL
  set R : a234 ⊗ a245 ⊗ a025 ⟶ a045 ⊗ a034 ⊗ a023 :=
    (α_ a234 a245 a025).inv ≫ (β_ a245 a234).inv ▷ a025 ≫ u2345 ▷ a025 ≫
      (α_ a345 a235 a025).hom ≫ a345 ◁ d0235 ≫ (α_ a345 a035 a023).inv ≫ d0345 ▷ a023 ≫
      (α_ a045 a034 a023).hom with hR
  set B : (a045 ⊗ x) ⊗ a012 ⟶ (a245 ⊗ a025) ⊗ a012 :=
    (α_ a045 x a012).hom ≫ a045 ◁ c ≫ (α_ a045 a124 a014).inv ≫ (β_ a045 a124).hom ▷ a014 ≫
      (α_ a124 a045 a014).hom ≫ a124 ◁ u0145 ≫ (α_ a124 a145 a015).inv ≫
      (β_ a145 a124).inv ▷ a015 ≫ u1245 ▷ a015 ≫ (α_ a245 a125 a015).hom ≫
      a245 ◁ d0125 ≫ (α_ a245 a025 a012).inv with hB
  calc _ = ∑ m, traceScalar k _ (L ≫ a234 ◁ E.vec m ≫ R) *
        traceScalar k _ (B ≫ E.dual m ▷ a012) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        congr 1
        · rw [fifteenJPos, ← traceScalar_apply]
          simp [hL, hR]
        · rw [fifteenJPos, ← traceScalar_apply, ← traceScalar_conj (α_ a045 x a012)]
          simp [hB]
    _ = _ := by
        rw [sum_trace_glue]
        refine congrArg (traceScalar k _) ?_
        calc _ = 𝟙 _ ⊗≫ a045 ◁ b ▷ a012 ⊗≫
              ((β_ a045 a234).hom ▷ (x ⊗ a012) ≫ (a234 ⊗ a045) ◁ c) ⊗≫
              a234 ◁ (β_ a045 a124).hom ▷ a014 ⊗≫ (a234 ⊗ a124) ◁ u0145 ⊗≫
              a234 ◁ (β_ a145 a124).inv ▷ a015 ⊗≫ a234 ◁ u1245 ▷ a015 ⊗≫
              (a234 ⊗ a245) ◁ d0125 ⊗≫ ((β_ a245 a234).inv ≫ u2345) ▷ (a025 ⊗ a012) ⊗≫
              a345 ◁ d0235 ▷ a012 ⊗≫ d0345 ▷ (a023 ⊗ a012) ⊗≫ 𝟙 _ := by
              simp only [hL, hR, hB]; monoidal
          _ = _ := by rw [← whisker_exchange, through]; monoidal

/-- `oldPair` at the even composite of `01234` is `newPair` at that of `12345`. -/
theorem oldPair_evenMaps :
    oldPair k u0145 u1245 u2345 d0125 d0235 d0345 (evenMaps u0123 u0134 u1234) =
      newPair k u0123 u0134 u0145 d0125 d0235 d0345 (evenMaps u1234 u1245 u2345) := by
  let e : (a045 ⊗ a034) ⊗ a023 ⊗ a012 ≅ (a045 ⊗ a034 ⊗ a023) ⊗ a012 :=
    (α_ (a045 ⊗ a034) a023 a012).symm ≪≫ whiskerRightIso (α_ a045 a034 a023) a012
  simp only [oldPair, newPair, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← traceScalar_conj e]
  congr 1
  calc _ = (a045 ⊗ a034) ◁ u0123 ⊗≫ a045 ◁ (β_ a034 a123).hom ▷ a013 ⊗≫
        (a045 ⊗ a123) ◁ u0134 ⊗≫
        ((a045 ◁ ((β_ a134 a123).inv ≫ u1234)) ▷ a014 ≫
          (β_ a045 (a234 ⊗ a124)).hom ▷ a014 ≫ (α_ _ _ _).hom ≫ (a234 ⊗ a124) ◁ u0145 ≫
          (α_ _ _ _).inv ≫ (β_ a145 (a234 ⊗ a124)).inv ▷ a015) ⊗≫
        (β_ a145 a234).hom ▷ (a124 ⊗ a015) ⊗≫ a234 ◁ u1245 ▷ a015 ⊗≫
        ((a234 ⊗ a245) ◁ d0125 ≫ ((β_ a245 a234).inv ≫ u2345) ▷ (a025 ⊗ a012)) ⊗≫
        a345 ◁ d0235 ▷ a012 ⊗≫ d0345 ▷ (a023 ⊗ a012) ⊗≫ 𝟙 _ := by
        rw [BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_right_inv]
        simp [evenMaps, e, monoidalComp]
    _ = _ := by
        rw [slide_passage, whisker_exchange, evenMaps, headMaps, tailMaps]
        monoidal

/-- The contraction over `0135` is `newPair` at the composite through `135`. -/
theorem sum_newPair (E : Frame k (a035 ⊗ a013) (x ⊗ a015) μ) (f : a145 ⊗ a134 ⟶ a345 ⊗ x)
    (g : x ⊗ a123 ⟶ a235 ⊗ a125) :
    ∑ m, fifteenJPos k u0134 u0145 f (E.dual m) d0345 *
        fifteenJPos k u0123 (E.vec m) g d0125 d0235 =
      newPair k u0123 u0134 u0145 d0125 d0235 d0345 (through f g) := by
  set L : a035 ⊗ a023 ⊗ a012 ⟶ a123 ⊗ a035 ⊗ a013 :=
    a035 ◁ u0123 ≫ (α_ a035 a123 a013).inv ≫ (β_ a035 a123).hom ▷ a013 ≫
      (α_ a123 a035 a013).hom with hL
  set R : a123 ⊗ x ⊗ a015 ⟶ a035 ⊗ a023 ⊗ a012 :=
    (α_ a123 x a015).inv ≫ (β_ x a123).inv ▷ a015 ≫ g ▷ a015 ≫ (α_ a235 a125 a015).hom ≫
      a235 ◁ d0125 ≫ (α_ a235 a025 a012).inv ≫ d0235 ▷ a012 ≫ (α_ a035 a023 a012).hom with hR
  set D : a345 ⊗ a035 ⊗ a013 ⟶ a045 ⊗ a034 ⊗ a013 :=
    (α_ a345 a035 a013).inv ≫ d0345 ▷ a013 ≫ (α_ a045 a034 a013).hom with hD
  set K : a045 ⊗ a034 ⊗ a013 ⟶ a345 ⊗ x ⊗ a015 :=
    a045 ◁ u0134 ≫ (α_ a045 a134 a014).inv ≫ (β_ a045 a134).hom ▷ a014 ≫
      (α_ a134 a045 a014).hom ≫ a134 ◁ u0145 ≫ (α_ a134 a145 a015).inv ≫
      (β_ a145 a134).inv ▷ a015 ≫ f ▷ a015 ≫ (α_ a345 x a015).hom with hK
  calc _ = ∑ m, traceScalar k _ (L ≫ a123 ◁ E.vec m ≫ R) *
        traceScalar k _ (((β_ a345 (a035 ⊗ a013)).inv ≫ (D ≫ K) ≫
          (β_ a345 (x ⊗ a015)).hom) ≫ E.dual m ▷ a345) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [mul_comm]
        congr 1
        · rw [fifteenJPos, ← traceScalar_apply]
          simp [hL, hR]
        · rw [fifteenJPos, ← traceScalar_apply, Category.assoc, Category.assoc,
            ← BraidedCategory.braiding_naturality_right]
          rw [← traceScalar_conj (β_ a345 (a035 ⊗ a013))]
          simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
          rw [traceScalar_comp_comm D]
          simp [hD, hK]
    _ = traceScalar k _ (a345 ◁ L ≫ (α_ a345 a123 _).inv ≫ (β_ a345 a123).hom ▷ _ ≫
          (α_ a123 a345 _).hom ≫ a123 ◁ (D ≫ K) ≫ (α_ a123 a345 _).inv ≫
          (β_ a345 a123).inv ▷ _ ≫ (α_ a345 a123 _).hom ≫ a345 ◁ R) := by
        rw [sum_trace_glue, traceScalar_braiding_loop]
    _ = traceScalar k (a345 ⊗ a035 ⊗ a023 ⊗ a012)
          (((α_ a345 a035 (a023 ⊗ a012)).inv ≫ d0345 ▷ (a023 ⊗ a012)) ≫
          ((a045 ⊗ a034) ◁ u0123 ⊗≫ (β_ (a045 ⊗ a034) a123).hom ▷ a013 ⊗≫
            (a123 ⊗ a045) ◁ u0134 ⊗≫ a123 ◁ (β_ a045 a134).hom ▷ a014 ⊗≫
            (a123 ⊗ a134) ◁ u0145 ⊗≫ a123 ◁ (β_ a145 a134).inv ▷ a015 ⊗≫
            (β_ (a145 ⊗ a134) a123).inv ▷ a015 ⊗≫ f ▷ a123 ▷ a015 ⊗≫ a345 ◁ g ▷ a015 ⊗≫
            (a345 ⊗ a235) ◁ d0125 ⊗≫ a345 ◁ d0235 ▷ a012 ⊗≫ 𝟙 _)) := by
        congr 1
        calc _ = 𝟙 _ ⊗≫ (a345 ⊗ a035) ◁ u0123 ⊗≫
              ((β_ (a345 ⊗ a035) a123).hom ≫ a123 ◁ d0345) ▷ a013 ⊗≫
              (a123 ⊗ a045) ◁ u0134 ⊗≫ a123 ◁ (β_ a045 a134).hom ▷ a014 ⊗≫
              (a123 ⊗ a134) ◁ u0145 ⊗≫ a123 ◁ (β_ a145 a134).inv ▷ a015 ⊗≫
              (a123 ◁ f ≫ (β_ (a345 ⊗ x) a123).inv) ▷ a015 ⊗≫ a345 ◁ g ▷ a015 ⊗≫
              (a345 ⊗ a235) ◁ d0125 ⊗≫ a345 ◁ d0235 ▷ a012 ⊗≫ 𝟙 _ := by
              rw [BraidedCategory.braiding_tensor_left_hom,
                BraidedCategory.braiding_tensor_left_inv]
              simp only [hL, hR, hD, hK]; monoidal
          _ = 𝟙 _ ⊗≫ ((a345 ⊗ a035) ◁ u0123 ≫ d0345 ▷ (a123 ⊗ a013)) ⊗≫
              (β_ (a045 ⊗ a034) a123).hom ▷ a013 ⊗≫
              (a123 ⊗ a045) ◁ u0134 ⊗≫ a123 ◁ (β_ a045 a134).hom ▷ a014 ⊗≫
              (a123 ⊗ a134) ◁ u0145 ⊗≫ a123 ◁ (β_ a145 a134).inv ▷ a015 ⊗≫
              (β_ (a145 ⊗ a134) a123).inv ▷ a015 ⊗≫ f ▷ a123 ▷ a015 ⊗≫ a345 ◁ g ▷ a015 ⊗≫
              (a345 ⊗ a235) ◁ d0125 ⊗≫ a345 ◁ d0235 ▷ a012 ⊗≫ 𝟙 _ := by
              rw [← BraidedCategory.braiding_naturality_left,
                BraidedCategory.braiding_inv_naturality_right]
              monoidal
          _ = _ := by rw [whisker_exchange]; monoidal
    _ = _ := by
        rw [traceScalar_comp_comm]
        refine congrArg (traceScalar k _) ?_
        calc _ = (a045 ⊗ a034) ◁ u0123 ⊗≫ a045 ◁ (β_ a034 a123).hom ▷ a013 ⊗≫
              ((β_ a045 a123).hom ▷ (a034 ⊗ a013) ≫ (a123 ⊗ a045) ◁ u0134) ⊗≫
              a123 ◁ (β_ a045 a134).hom ▷ a014 ⊗≫ (a123 ⊗ a134) ◁ u0145 ⊗≫
              a123 ◁ (β_ a145 a134).inv ▷ a015 ⊗≫ (β_ a145 a123).inv ▷ (a134 ⊗ a015) ⊗≫
              a145 ◁ (β_ a134 a123).inv ▷ a015 ⊗≫ through f g ▷ a015 ⊗≫
              (a345 ⊗ a235) ◁ d0125 ⊗≫ a345 ◁ d0235 ▷ a012 ⊗≫
              d0345 ▷ (a023 ⊗ a012) := by
              rw [BraidedCategory.braiding_tensor_left_hom,
                BraidedCategory.braiding_tensor_left_inv, through]
              monoidal
          _ = _ := by
              rw [← whisker_exchange, headMaps, tailMaps,
                BraidedCategory.braiding_tensor_right_hom,
                BraidedCategory.braiding_tensor_right_inv]
              monoidal

variable {ι : Type i} [Fintype ι] [DecidableEq ι] {J : ι → C} {κ₁ κ₂ κ₃ : ι → Type*}
  [∀ x, Fintype (κ₁ x)] [∀ x, Fintype (κ₂ x)] [∀ x, Fintype (κ₃ x)]

/-- The simplices opposite to `1`, `3`, `5` contracted over their common faces. -/
theorem sum_three_old (hJ : IsCompleteSimpleFamily k J)
    (Eb : ∀ x, Frame k (a034 ⊗ a023) (a234 ⊗ J x) (κ₁ x))
    (Ee : ∀ x, Frame k (a045 ⊗ J x) (a245 ⊗ a025) (κ₂ x))
    (Ec : ∀ x, Frame k (J x ⊗ a012) (a124 ⊗ a014) (κ₃ x)) :
    ∑ x, qdim k (J x) * ∑ i, ∑ m, ∑ l,
        fifteenJPos k ((Eb x).vec i) ((Ee x).vec m) u2345 d0235 d0345 *
        fifteenJPos k ((Ec x).vec l) u0145 u1245 d0125 ((Ee x).dual m) *
        fifteenJPos k u0123 u0134 u1234 ((Ec x).dual l) ((Eb x).dual i) =
      oldPair k u0145 u1245 u2345 d0125 d0235 d0345 (evenMaps u0123 u0134 u1234) := by
  have h := congrArg (oldPair k u0145 u1245 u2345 d0125 d0235 d0345)
    (sum_trace_through_smul hJ Eb Ec (evenMaps u0123 u0134 u1234))
  simp only [map_sum, map_smul, smul_eq_mul, ← sum_oldPair (E := Ee _)] at h
  rw [← h]
  refine Finset.sum_congr rfl fun x _ => congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [Finset.sum_comm]
  simp only [fifteenJPos_eq_traceScalar u0123 u0134 u1234, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => mul_comm _ _

/-- The simplices opposite to `0`, `2`, `4` contracted over their common faces. -/
theorem sum_three_new (hJ : IsCompleteSimpleFamily k J)
    (E1345 : ∀ y, Frame k (a145 ⊗ a134) (a345 ⊗ J y) μ)
    (E0135 : ∀ y, Frame k (a035 ⊗ a013) (J y ⊗ a015) μ)
    (E1235 : ∀ y, Frame k (J y ⊗ a123) (a235 ⊗ a125) μ) :
    ∑ y, qdim k (J y) * ∑ i, ∑ m, ∑ l,
        fifteenJPos k u1234 u1245 u2345 ((E1235 y).dual l) ((E1345 y).dual i) *
        fifteenJPos k u0134 u0145 ((E1345 y).vec i) ((E0135 y).dual m) d0345 *
        fifteenJPos k u0123 ((E0135 y).vec m) ((E1235 y).vec l) d0125 d0235 =
      oldPair k u0145 u1245 u2345 d0125 d0235 d0345 (evenMaps u0123 u0134 u1234) := by
  have h := congrArg (newPair k u0123 u0134 u0145 d0125 d0235 d0345)
    (sum_trace_through_smul hJ E1345 E1235 (evenMaps u1234 u1245 u2345))
  simp only [map_sum, map_smul, smul_eq_mul, ← sum_newPair (E := E0135 _)] at h
  rw [oldPair_evenMaps, ← h]
  refine Finset.sum_congr rfl fun x _ => congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [Finset.sum_comm]
  simp only [fifteenJPos_eq_traceScalar u1234 u1245 u2345, Finset.mul_sum, mul_assoc]

/-- The simplices opposite to `1`, `3`, `5` and those opposite to `0`, `2`, `4` of a 5-simplex,
contracted over their common faces, agree. -/
theorem sum_three_three (hJ : IsCompleteSimpleFamily k J)
    (Eb : ∀ x, Frame k (a034 ⊗ a023) (a234 ⊗ J x) (κ₁ x))
    (Ee : ∀ x, Frame k (a045 ⊗ J x) (a245 ⊗ a025) (κ₂ x))
    (Ec : ∀ x, Frame k (J x ⊗ a012) (a124 ⊗ a014) (κ₃ x))
    (E1345 : ∀ y, Frame k (a145 ⊗ a134) (a345 ⊗ J y) μ)
    (E0135 : ∀ y, Frame k (a035 ⊗ a013) (J y ⊗ a015) μ)
    (E1235 : ∀ y, Frame k (J y ⊗ a123) (a235 ⊗ a125) μ) :
    ∑ x, qdim k (J x) * ∑ i, ∑ m, ∑ l,
        fifteenJPos k ((Eb x).vec i) ((Ee x).vec m) u2345 d0235 d0345 *
        fifteenJPos k ((Ec x).vec l) u0145 u1245 d0125 ((Ee x).dual m) *
        fifteenJPos k u0123 u0134 u1234 ((Ec x).dual l) ((Eb x).dual i) =
      ∑ y, qdim k (J y) * ∑ i, ∑ m, ∑ l,
        fifteenJPos k u1234 u1245 u2345 ((E1235 y).dual l) ((E1345 y).dual i) *
        fifteenJPos k u0134 u0145 ((E1345 y).vec i) ((E0135 y).dual m) d0345 *
        fifteenJPos k u0123 ((E0135 y).vec m) ((E1235 y).vec l) d0125 d0235 :=
  (sum_three_old u0123 u0134 u0145 u1234 u1245 u2345 d0125 d0235 d0345 hJ Eb Ee Ec).trans
    (sum_three_new u0123 u0134 u0145 u1234 u1245 u2345 d0125 d0235 d0345 hJ E1345 E0135 E1235).symm

end Six

end CraneYetter.Bridge
