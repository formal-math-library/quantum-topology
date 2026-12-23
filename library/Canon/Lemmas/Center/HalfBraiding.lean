/-
The free half-braiding on `⨁ᵢ X'ᵢ ⊗ V ⊗ Xᵢ`.
-/
import Canon.Lemmas.Center.Coend
import Mathlib.CategoryTheory.Monoidal.Center

/-!
# The half-braiding of the induced object

In the setting of `Canon.Lemmas.Center.Coend` the object `indObj X X' V = ⨁ᵢ X' i ⊗ V ⊗ X i`
carries a half-braiding `sigma U : indObj X X' V ⊗ U ⟶ U ⊗ indObj X X' V`, characterised by

`iota Z Z' ▷ U ≫ sigma U = (η_ U U' ▷ _) ⊗≫ U ◁ iota (Z ⊗ U) (U' ⊗ Z')`

for every object `Z` with right dual `Z'` (`iota_whiskerRight_sigma`). It is natural in `U`,
monoidal in `U`, and invertible as soon as `U` has a left dual. For a rigid category this gives
an object `induction X X' V h` of the Drinfeld centre `Center C`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Pivotal
open CategoryTheory.Semisimple

universe v u w

namespace CenterInduction

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Push

variable (V : C)

/-- Insert a coevaluation of `U` on the left of `(A' ⊗ V ⊗ Z) ⊗ T` and reassociate. -/
def pushR (U U' A' Z T : C) [ExactPairing U U'] :
    (A' ⊗ V ⊗ Z) ⊗ T ⟶ U ⊗ ((U' ⊗ A') ⊗ V ⊗ (Z ⊗ T)) :=
  𝟙 _ ⊗≫ η_ U U' ▷ ((A' ⊗ V ⊗ Z) ⊗ T) ⊗≫ 𝟙 _

/-- `pushR` is natural in the two outer objects. -/
theorem pushR_natural (U U' T : C) [ExactPairing U U'] {A' B' Z W : C} (a : A' ⟶ B')
    (b : Z ⟶ W) :
    dmap V a b ▷ T ≫ pushR V U U' B' W T = pushR V U U' A' Z T ≫ U ◁ dmap V (U' ◁ a) (b ▷ T) := by
  dsimp only [dmap, pushR]
  calc
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ ((a ▷ (V ⊗ Z) ≫ B' ◁ V ◁ b) ▷ T) ≫ η_ U U' ▷ ((B' ⊗ V ⊗ W) ⊗ T)) ⊗≫
          𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (η_ U U' ▷ ((A' ⊗ V ⊗ Z) ⊗ T) ≫
          (U ⊗ U') ◁ ((a ▷ (V ⊗ Z) ≫ B' ◁ V ◁ b) ▷ T)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = _ := by
      monoidal

/-- `pushR` is natural in the last object. -/
theorem pushR_natural_last (U U' A' Z : C) [ExactPairing U U'] {T T₂ : C} (g : T ⟶ T₂) :
    (A' ⊗ V ⊗ Z) ◁ g ≫ pushR V U U' A' Z T₂ =
      pushR V U U' A' Z T ≫ U ◁ dmap V (𝟙 (U' ⊗ A')) (Z ◁ g) := by
  dsimp only [dmap, pushR]
  calc
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ ((A' ⊗ V ⊗ Z) ◁ g) ≫ η_ U U' ▷ ((A' ⊗ V ⊗ Z) ⊗ T₂)) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (η_ U U' ▷ ((A' ⊗ V ⊗ Z) ⊗ T) ≫ (U ⊗ U') ◁ ((A' ⊗ V ⊗ Z) ◁ g)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = _ := by
      monoidal

/-- `pushR` is compatible with a morphism `g : U ⟶ W` of the inserted object and its mate. -/
theorem pushR_mate (U U' W W' A' Z T : C) [ExactPairing U U'] [ExactPairing W W'] (g : U ⟶ W) :
    pushR V W W' A' Z T ≫ W ◁ dmap V (rightMate U U' W W' g ▷ A') (𝟙 (Z ⊗ T)) =
      pushR V U U' A' Z T ≫ g ▷ ((U' ⊗ A') ⊗ V ⊗ (Z ⊗ T)) := by
  dsimp only [dmap, pushR]
  calc
    _ = 𝟙 _ ⊗≫ (η_ W W' ≫ W ◁ rightMate U U' W W' g) ▷ ((A' ⊗ V ⊗ Z) ⊗ T) ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [coevaluation_rightMate]; monoidal

/-- `pushR` for a tensor product `U ⊗ W`, with the tensor pairing, is the composite of `pushR`
for `U` and for `W`. -/
theorem pushR_tensor (U U' W W' A' Z : C) [ExactPairing U U'] [ExactPairing W W'] :
    pushR V (U ⊗ W) (W' ⊗ U') A' Z (U ⊗ W) ≫
        (U ⊗ W) ◁ dmap V (α_ W' U' A').hom (α_ Z U W).inv =
      (α_ (A' ⊗ V ⊗ Z) U W).inv ≫ pushR V U U' A' Z U ▷ W ≫
        (α_ U ((U' ⊗ A') ⊗ V ⊗ (Z ⊗ U)) W).hom ≫ U ◁ pushR V W W' (U' ⊗ A') (Z ⊗ U) W ≫
          (α_ U W _).inv := by
  dsimp only [dmap, pushR]
  rw [ExactPairing.tensor_coevaluation]
  monoidal

/-- Insert a coevaluation `𝟙 ⟶ U₀ ⊗ U` on the right of `T ⊗ (A' ⊗ V ⊗ Z)` and reassociate. -/
def pushL (U₀ U A' Z T : C) [ExactPairing U₀ U] :
    T ⊗ (A' ⊗ V ⊗ Z) ⟶ ((T ⊗ A') ⊗ V ⊗ (Z ⊗ U₀)) ⊗ U :=
  𝟙 _ ⊗≫ (T ⊗ (A' ⊗ V ⊗ Z)) ◁ η_ U₀ U ⊗≫ 𝟙 _

/-- `pushL` is natural in the two outer objects. -/
theorem pushL_natural (U₀ U T : C) [ExactPairing U₀ U] {A' B' Z W : C} (a : A' ⟶ B')
    (b : Z ⟶ W) :
    T ◁ dmap V a b ≫ pushL V U₀ U B' W T =
      pushL V U₀ U A' Z T ≫ dmap V (T ◁ a) (b ▷ U₀) ▷ U := by
  dsimp only [dmap, pushL]
  calc
    _ = 𝟙 _ ⊗≫ ((T ◁ (a ▷ (V ⊗ Z) ≫ B' ◁ V ◁ b)) ▷ 𝟙_ C ≫
          (T ⊗ (B' ⊗ V ⊗ W)) ◁ η_ U₀ U) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ ((T ⊗ (A' ⊗ V ⊗ Z)) ◁ η_ U₀ U ≫
          (T ◁ (a ▷ (V ⊗ Z) ≫ B' ◁ V ◁ b)) ▷ (U₀ ⊗ U)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = _ := by
      monoidal

/-- Inserting a coevaluation on the right and then one on the left, in the other order. -/
theorem pushL_pushR (U₀ U U' A' Z : C) [ExactPairing U₀ U] [ExactPairing U U'] :
    pushL V U₀ U A' Z U ≫ pushR V U U' (U ⊗ A') (Z ⊗ U₀) U =
      (𝟙 _ ⊗≫ η_ U U' ▷ (U ⊗ (A' ⊗ V ⊗ Z)) ⊗≫ 𝟙 _ :
          U ⊗ (A' ⊗ V ⊗ Z) ⟶ U ⊗ ((U' ⊗ (U ⊗ A')) ⊗ V ⊗ Z)) ≫
        U ◁ dmap V (𝟙 (U' ⊗ (U ⊗ A')))
          (𝟙 _ ⊗≫ Z ◁ η_ U₀ U ⊗≫ 𝟙 _ : Z ⟶ (Z ⊗ U₀) ⊗ U) := by
  dsimp only [dmap, pushL, pushR]
  calc
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ ((U ⊗ (A' ⊗ V ⊗ Z)) ◁ η_ U₀ U) ≫
          η_ U U' ▷ ((U ⊗ (A' ⊗ V ⊗ Z)) ⊗ (U₀ ⊗ U))) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (η_ U U' ▷ ((U ⊗ (A' ⊗ V ⊗ Z)) ⊗ 𝟙_ C) ≫
          (U ⊗ U') ◁ ((U ⊗ (A' ⊗ V ⊗ Z)) ◁ η_ U₀ U)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = _ := by
      monoidal

/-- Inserting a coevaluation on the left and then one on the right, in the other order. -/
theorem pushR_pushL (U₀ U U' A' Z : C) [ExactPairing U₀ U] [ExactPairing U U'] :
    pushR V U U' A' Z U ≫ pushL V U₀ U (U' ⊗ A') (Z ⊗ U) U =
      (𝟙 _ ⊗≫ ((A' ⊗ V ⊗ Z) ⊗ U) ◁ η_ U₀ U ⊗≫ 𝟙 _ :
          (A' ⊗ V ⊗ Z) ⊗ U ⟶ (A' ⊗ V ⊗ ((Z ⊗ U) ⊗ U₀)) ⊗ U) ≫
        dmap V (𝟙 _ ⊗≫ η_ U U' ▷ A' ⊗≫ 𝟙 _ : A' ⟶ U ⊗ (U' ⊗ A')) (𝟙 ((Z ⊗ U) ⊗ U₀)) ▷ U := by
  dsimp only [dmap, pushL, pushR]
  calc
    _ = 𝟙 _ ⊗≫ (η_ U U' ▷ (((A' ⊗ V ⊗ Z) ⊗ U) ⊗ 𝟙_ C) ≫
          (U ⊗ U') ◁ (((A' ⊗ V ⊗ Z) ⊗ U) ◁ η_ U₀ U)) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ (((A' ⊗ V ⊗ Z) ⊗ U) ◁ η_ U₀ U) ≫
          η_ U U' ▷ (((A' ⊗ V ⊗ Z) ⊗ U) ⊗ (U₀ ⊗ U))) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = _ := by
      monoidal

/-- A zigzag: inserting a coevaluation of `(U, U')` and evaluating it again is the identity. -/
theorem zigzag_left (U U' A' Z : C) [ExactPairing U U'] :
    (𝟙 _ ⊗≫ η_ U U' ▷ (U ⊗ (A' ⊗ V ⊗ Z)) ⊗≫ 𝟙 _ :
          U ⊗ (A' ⊗ V ⊗ Z) ⟶ U ⊗ ((U' ⊗ (U ⊗ A')) ⊗ V ⊗ Z)) ≫
        U ◁ dmap V (𝟙 _ ⊗≫ ε_ U U' ▷ A' ⊗≫ 𝟙 _ : U' ⊗ (U ⊗ A') ⟶ A') (𝟙 Z) = 𝟙 _ := by
  dsimp only [dmap]
  calc
    _ = 𝟙 _ ⊗≫ (η_ U U' ▷ U ⊗≫ U ◁ ε_ U U') ▷ (A' ⊗ V ⊗ Z) ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- A zigzag: inserting a coevaluation of `(U₀, U)` and evaluating it again is the identity. -/
theorem zigzag_right (U₀ U A' Z : C) [ExactPairing U₀ U] :
    (𝟙 _ ⊗≫ ((A' ⊗ V ⊗ Z) ⊗ U) ◁ η_ U₀ U ⊗≫ 𝟙 _ :
          (A' ⊗ V ⊗ Z) ⊗ U ⟶ (A' ⊗ V ⊗ ((Z ⊗ U) ⊗ U₀)) ⊗ U) ≫
        dmap V (𝟙 A') (𝟙 _ ⊗≫ Z ◁ ε_ U₀ U ⊗≫ 𝟙 _ : (Z ⊗ U) ⊗ U₀ ⟶ Z) ▷ U = 𝟙 _ := by
  dsimp only [dmap]
  calc
    _ = 𝟙 _ ⊗≫ (A' ⊗ V ⊗ Z) ◁ (U ◁ η_ U₀ U ⊗≫ ε_ U₀ U ▷ U) ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [ExactPairing.coevaluation_evaluation'']; monoidal

end Push

section MateCup

/-- The mate of the insertion of a coevaluation `𝟙 ⟶ U₀ ⊗ U` on the right of `Z` is the
evaluation of `(U, U')`. -/
theorem rightMate_coevaluation (U₀ U U' Z Z' : C) [ExactPairing U₀ U] [ExactPairing U U']
    [ExactPairing Z Z'] :
    rightMate Z Z' ((Z ⊗ U₀) ⊗ U) (U' ⊗ (U ⊗ Z'))
        (𝟙 _ ⊗≫ Z ◁ η_ U₀ U ⊗≫ 𝟙 _ : Z ⟶ (Z ⊗ U₀) ⊗ U) =
      (𝟙 _ ⊗≫ ε_ U U' ▷ Z' ⊗≫ 𝟙 _ : U' ⊗ (U ⊗ Z') ⟶ Z') := by
  symm
  apply eq_rightMate_of_evaluation
  simp only [ExactPairing.tensor_evaluation]
  symm
  calc
    _ = 𝟙 _ ⊗≫ U' ◁ U ◁ ((Z' ⊗ Z) ◁ η_ U₀ U ≫ ε_ Z Z' ▷ (U₀ ⊗ U)) ⊗≫
          U' ◁ ε_ U₀ U ▷ U ⊗≫ ε_ U U' := by
      monoidal
    _ = 𝟙 _ ⊗≫ U' ◁ U ◁ ε_ Z Z' ⊗≫ U' ◁ (U ◁ η_ U₀ U ⊗≫ ε_ U₀ U ▷ U) ⊗≫ ε_ U U' := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (U' ⊗ U) ◁ ε_ Z Z' ⊗≫ ε_ U U' := by
      rw [ExactPairing.coevaluation_evaluation'']; monoidal
    _ = 𝟙 _ ⊗≫ ((U' ⊗ U) ◁ ε_ Z Z' ≫ ε_ U U' ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [whisker_exchange]; monoidal

/-- The mate of the evaluation `U ⊗ U₀ ⟶ 𝟙` applied on the right of `Z ⊗ U ⊗ U₀` is the
insertion of the coevaluation of `(U, U')`. -/
theorem rightMate_evaluation' (U₀ U U' Z Z' : C) [ExactPairing U₀ U] [ExactPairing U U']
    [ExactPairing Z Z'] :
    rightMate ((Z ⊗ U) ⊗ U₀) (U ⊗ (U' ⊗ Z')) Z Z'
        (𝟙 _ ⊗≫ Z ◁ ε_ U₀ U ⊗≫ 𝟙 _ : (Z ⊗ U) ⊗ U₀ ⟶ Z) =
      (𝟙 _ ⊗≫ η_ U U' ▷ Z' ⊗≫ 𝟙 _ : Z' ⟶ U ⊗ (U' ⊗ Z')) := by
  symm
  apply eq_rightMate_of_coevaluation
  simp only [ExactPairing.tensor_coevaluation]
  symm
  calc
    _ = η_ Z Z' ⊗≫ Z ◁ η_ U U' ▷ Z' ⊗≫
          Z ◁ (U ◁ η_ U₀ U ⊗≫ ε_ U₀ U ▷ U) ▷ (U' ⊗ Z') ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [ExactPairing.coevaluation_evaluation'']; monoidal

end MateCup

section Sigma

variable [Preadditive C] [MonoidalPreadditive C]
variable {k : Type*} [Semiring k] [Linear k C] [MonoidalLinear k C]
variable {ι : Type w} [Fintype ι] {X : ι → C} (X' : ι → C) [∀ i, ExactPairing (X i) (X' i)]
variable (V : C) [HasBiproduct (summand X X' V)] (h : IsSplitSemisimple k X)

/-- The component on `Z' ⊗ V ⊗ Z` of the half-braiding with `U`: insert a coevaluation of `U`
and apply the canonical morphism of `Z ⊗ U`. -/
noncomputable def braidComp (U U' Z Z' : C) [ExactPairing U U'] [ExactPairing Z Z'] :
    (Z' ⊗ V ⊗ Z) ⊗ U ⟶ U ⊗ indObj X X' V :=
  pushR V U U' Z' Z U ≫ U ◁ iota X' V h (Z ⊗ U) (U' ⊗ Z')

omit [Fintype ι] in
/-- The components of the half-braiding are dinatural in `Z`. -/
theorem braidComp_dinatural (U U' Z Z' W W' : C) [ExactPairing U U'] [ExactPairing Z Z']
    [ExactPairing W W'] (f : Z ⟶ W) :
    dmap V (rightMate Z Z' W W' f) (𝟙 Z) ▷ U ≫ braidComp X' V h U U' Z Z' =
      dmap V (𝟙 W') f ▷ U ≫ braidComp X' V h U U' W W' := by
  rw [braidComp, braidComp, ← Category.assoc, ← Category.assoc, pushR_natural, pushR_natural,
    Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    ← MonoidalCategory.whiskerLeft_comp, id_whiskerRight, MonoidalCategory.whiskerLeft_id,
    ← rightMate_whiskerRight f U U', iota_dinatural]

/-- The half-braiding of `indObj X X' V` with an object `U` with right dual `U'`. -/
noncomputable def sigma (U U' : C) [ExactPairing U U'] :
    indObj X X' V ⊗ U ⟶ U ⊗ indObj X X' V :=
  ∑ i, prj X X' V i ▷ U ≫ braidComp X' V h U U' (X i) (X' i)

/-- The half-braiding restricted along a canonical morphism. -/
theorem iota_whiskerRight_sigma (U U' Z Z' : C) [ExactPairing U U'] [ExactPairing Z Z'] :
    iota X' V h Z Z' ▷ U ≫ sigma X' V h U U' = braidComp X' V h U U' Z Z' :=
  map_iota_desc X' V (tensorRight U) h (fun Z Z' _ => braidComp X' V h U U' Z Z')
    (fun Z Z' W W' _ _ f => braidComp_dinatural X' V h U U' Z Z' W W' f) Z Z'

/-- Two morphisms out of `indObj X X' V ⊗ U` that agree on all summands are equal. -/
theorem indObj_whiskerRight_hom_ext {U T : C} {f g : indObj X X' V ⊗ U ⟶ T}
    (hfg : ∀ i, iota X' V h (X i) (X' i) ▷ U ≫ f = iota X' V h (X i) (X' i) ▷ U ≫ g) :
    f = g :=
  map_indObj_hom_ext X' V (tensorRight U) fun i => by
    have := hfg i
    rwa [iota_family] at this

/-- Two morphisms out of `U ⊗ indObj X X' V` that agree on all summands are equal. -/
theorem indObj_whiskerLeft_hom_ext {U T : C} {f g : U ⊗ indObj X X' V ⟶ T}
    (hfg : ∀ i, U ◁ iota X' V h (X i) (X' i) ≫ f = U ◁ iota X' V h (X i) (X' i) ≫ g) :
    f = g :=
  map_indObj_hom_ext X' V (tensorLeft U) fun i => by
    have := hfg i
    rwa [iota_family] at this

omit [Fintype ι] in
/-- The components of the half-braiding are natural in `U`. -/
theorem braidComp_natural (U U' W W' Z Z' : C) [ExactPairing U U'] [ExactPairing W W']
    [ExactPairing Z Z'] (g : U ⟶ W) :
    (Z' ⊗ V ⊗ Z) ◁ g ≫ braidComp X' V h W W' Z Z' =
      braidComp X' V h U U' Z Z' ≫ g ▷ indObj X X' V := by
  rw [braidComp, braidComp, ← Category.assoc, pushR_natural_last, Category.assoc,
    Category.assoc, whisker_exchange, ← Category.assoc (pushR V U U' Z' Z U),
    ← pushR_mate V U U' W W' Z' Z U g, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    ← MonoidalCategory.whiskerLeft_comp, ← rightMate_whiskerLeft Z Z' g, iota_dinatural]

/-- The half-braiding is natural in `U`; in particular it does not depend on the right dual. -/
theorem sigma_natural (U U' W W' : C) [ExactPairing U U'] [ExactPairing W W'] (g : U ⟶ W) :
    indObj X X' V ◁ g ≫ sigma X' V h W W' = sigma X' V h U U' ≫ g ▷ indObj X X' V := by
  apply indObj_whiskerRight_hom_ext X' V h
  intro i
  rw [← Category.assoc, ← whisker_exchange, Category.assoc,
    iota_whiskerRight_sigma X' V h W W' (X i) (X' i), ← Category.assoc,
    iota_whiskerRight_sigma X' V h U U' (X i) (X' i),
    braidComp_natural X' V h U U' W W' (X i) (X' i) g]

omit [Fintype ι] in
/-- The canonical morphisms of `(Z ⊗ U) ⊗ W` and `Z ⊗ (U ⊗ W)` correspond under the
associators. -/
theorem iota_associator (Z Z' U U' W W' : C) [ExactPairing Z Z'] [ExactPairing U U']
    [ExactPairing W W'] :
    dmap V (α_ W' U' Z').hom (α_ Z U W).inv ≫ iota X' V h ((Z ⊗ U) ⊗ W) (W' ⊗ (U' ⊗ Z')) =
      iota X' V h (Z ⊗ (U ⊗ W)) ((W' ⊗ U') ⊗ Z') := by
  have key := iota_dinatural X' V h ((Z ⊗ U) ⊗ W) (W' ⊗ (U' ⊗ Z')) (Z ⊗ (U ⊗ W))
    ((W' ⊗ U') ⊗ Z') (α_ Z U W).hom
  rw [rightMate_associator_hom] at key
  calc
    _ = dmap V (𝟙 _) (α_ Z U W).inv ≫ dmap V (α_ W' U' Z').hom (𝟙 _) ≫
          iota X' V h ((Z ⊗ U) ⊗ W) (W' ⊗ (U' ⊗ Z')) := by
      rw [dmap_comp_assoc, Category.id_comp, Category.comp_id]
    _ = _ := by
      rw [key, dmap_comp_assoc, Category.id_comp, Iso.inv_hom_id, dmap_id, Category.id_comp]

/-- The half-braiding is monoidal in `U`, for the tensor pairing on `U ⊗ W`. -/
theorem sigma_tensor (U U' W W' : C) [ExactPairing U U'] [ExactPairing W W'] :
    sigma X' V h (U ⊗ W) (W' ⊗ U') =
      (α_ (indObj X X' V) U W).inv ≫ sigma X' V h U U' ▷ W ≫ (α_ U (indObj X X' V) W).hom ≫
        U ◁ sigma X' V h W W' ≫ (α_ U W (indObj X X' V)).inv := by
  apply indObj_whiskerRight_hom_ext X' V h
  intro i
  rw [iota_whiskerRight_sigma X' V h (U ⊗ W) (W' ⊗ U') (X i) (X' i)]
  symm
  calc
    _ = 𝟙 _ ⊗≫ (iota X' V h (X i) (X' i) ▷ U ≫ sigma X' V h U U') ▷ W ⊗≫
          U ◁ sigma X' V h W W' ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (pushR V U U' (X' i) (X i) U ≫ U ◁ iota X' V h (X i ⊗ U) (U' ⊗ X' i)) ▷ W ⊗≫
          U ◁ sigma X' V h W W' ⊗≫ 𝟙 _ := by
      rw [iota_whiskerRight_sigma X' V h U U' (X i) (X' i), braidComp]
    _ = 𝟙 _ ⊗≫ pushR V U U' (X' i) (X i) U ▷ W ⊗≫
          U ◁ (iota X' V h (X i ⊗ U) (U' ⊗ X' i) ▷ W ≫ sigma X' V h W W') ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ pushR V U U' (X' i) (X i) U ▷ W ⊗≫
          U ◁ (pushR V W W' (U' ⊗ X' i) (X i ⊗ U) W ≫
            W ◁ iota X' V h ((X i ⊗ U) ⊗ W) (W' ⊗ (U' ⊗ X' i))) ⊗≫ 𝟙 _ := by
      rw [iota_whiskerRight_sigma X' V h W W' (X i ⊗ U) (U' ⊗ X' i), braidComp]
    _ = ((α_ (X' i ⊗ V ⊗ X i) U W).inv ≫ pushR V U U' (X' i) (X i) U ▷ W ≫
          (α_ U ((U' ⊗ X' i) ⊗ V ⊗ (X i ⊗ U)) W).hom ≫
            U ◁ pushR V W W' (U' ⊗ X' i) (X i ⊗ U) W ≫ (α_ U W _).inv) ≫
          (U ⊗ W) ◁ iota X' V h ((X i ⊗ U) ⊗ W) (W' ⊗ (U' ⊗ X' i)) := by
      monoidal
    _ = _ := by
      rw [← pushR_tensor, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, iota_associator,
        braidComp]

/-- The component on `Z' ⊗ V ⊗ Z` of the inverse half-braiding with `U`, for a left dual `U₀`
of `U`: insert a coevaluation `𝟙 ⟶ U₀ ⊗ U` and apply the canonical morphism of `Z ⊗ U₀`. -/
noncomputable def braidInvComp (U₀ U Z Z' : C) [ExactPairing U₀ U] [ExactPairing Z Z'] :
    U ⊗ (Z' ⊗ V ⊗ Z) ⟶ indObj X X' V ⊗ U :=
  pushL V U₀ U Z' Z U ≫ iota X' V h (Z ⊗ U₀) (U ⊗ Z') ▷ U

omit [Fintype ι] in
/-- The components of the inverse half-braiding are dinatural in `Z`. -/
theorem braidInvComp_dinatural (U₀ U Z Z' W W' : C) [ExactPairing U₀ U] [ExactPairing Z Z']
    [ExactPairing W W'] (f : Z ⟶ W) :
    U ◁ dmap V (rightMate Z Z' W W' f) (𝟙 Z) ≫ braidInvComp X' V h U₀ U Z Z' =
      U ◁ dmap V (𝟙 W') f ≫ braidInvComp X' V h U₀ U W W' := by
  rw [braidInvComp, braidInvComp, ← Category.assoc, ← Category.assoc, pushL_natural,
    pushL_natural, Category.assoc, Category.assoc, ← comp_whiskerRight, ← comp_whiskerRight,
    id_whiskerRight, MonoidalCategory.whiskerLeft_id, ← rightMate_whiskerRight f U₀ U,
    iota_dinatural]

/-- The inverse of the half-braiding of `indObj X X' V` with `U`, for a left dual `U₀`
of `U`. -/
noncomputable def tau (U₀ U : C) [ExactPairing U₀ U] :
    U ⊗ indObj X X' V ⟶ indObj X X' V ⊗ U :=
  ∑ i, U ◁ prj X X' V i ≫ braidInvComp X' V h U₀ U (X i) (X' i)

/-- The inverse half-braiding restricted along a canonical morphism. -/
theorem whiskerLeft_iota_tau (U₀ U Z Z' : C) [ExactPairing U₀ U] [ExactPairing Z Z'] :
    U ◁ iota X' V h Z Z' ≫ tau X' V h U₀ U = braidInvComp X' V h U₀ U Z Z' :=
  map_iota_desc X' V (tensorLeft U) h (fun Z Z' _ => braidInvComp X' V h U₀ U Z Z')
    (fun Z Z' W W' _ _ f => braidInvComp_dinatural X' V h U₀ U Z Z' W W' f) Z Z'

/-- `tau` is a right inverse of `sigma`. -/
theorem tau_sigma (U₀ U U' : C) [ExactPairing U₀ U] [ExactPairing U U'] :
    tau X' V h U₀ U ≫ sigma X' V h U U' = 𝟙 (U ⊗ indObj X X' V) := by
  apply indObj_whiskerLeft_hom_ext X' V h
  intro i
  rw [← Category.assoc, whiskerLeft_iota_tau X' V h U₀ U (X i) (X' i), braidInvComp,
    Category.assoc, iota_whiskerRight_sigma X' V h U U' (X i ⊗ U₀) (U ⊗ X' i), braidComp,
    ← Category.assoc, pushL_pushR, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    ← iota_dinatural X' V h (X i) (X' i), rightMate_coevaluation,
    MonoidalCategory.whiskerLeft_comp, ← Category.assoc, zigzag_left, Category.id_comp,
    Category.comp_id]

/-- `tau` is a left inverse of `sigma`. -/
theorem sigma_tau (U₀ U U' : C) [ExactPairing U₀ U] [ExactPairing U U'] :
    sigma X' V h U U' ≫ tau X' V h U₀ U = 𝟙 (indObj X X' V ⊗ U) := by
  apply indObj_whiskerRight_hom_ext X' V h
  intro i
  rw [← Category.assoc, iota_whiskerRight_sigma X' V h U U' (X i) (X' i), braidComp,
    Category.assoc, whiskerLeft_iota_tau X' V h U₀ U (X i ⊗ U) (U' ⊗ X' i), braidInvComp,
    ← Category.assoc, pushR_pushL, Category.assoc, ← comp_whiskerRight,
    ← rightMate_evaluation' U₀ U U' (X i) (X' i),
    iota_dinatural X' V h ((X i ⊗ U) ⊗ U₀) (U ⊗ (U' ⊗ X' i)) (X i) (X' i),
    comp_whiskerRight, ← Category.assoc, zigzag_right, Category.id_comp, Category.comp_id]

end Sigma

end CenterInduction
