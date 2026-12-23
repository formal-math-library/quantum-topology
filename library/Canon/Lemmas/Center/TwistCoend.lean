/-
The two kinks of the half-braiding of the induced object, on the summands.
-/
import Canon.Lemmas.Center.HalfBraiding
import Canon.Lemmas.Pivotal.Trace

/-!
# The kinks of the half-braiding of `⨁ᵢ X'ᵢ ⊗ V ⊗ Xᵢ`

In the setting of `Canon.Lemmas.Center.HalfBraiding`, let `T = indObj X X' V` have a two-sided
dual `T'`. The half-braiding `sigma : T ⊗ T ⟶ T ⊗ T` and its inverse `tau` can be closed on one
strand: the left partial trace of `sigma` and the right partial trace of `tau` are endomorphisms
of `T` (kinks). This file computes them on the summands `X' j ⊗ V ⊗ X j`, in terms of the
canonical morphisms `iota` of the coend:

* `inj_leftPartialTrace_sigma`, `inj_rightPartialTrace_tau`: for any two-sided dual `D` of the
  summand, the kink restricted to the summand is a coevaluation of `D` followed by the canonical
  morphism of `X j ⊗ (X' j ⊗ V ⊗ X j)`, respectively of `X j ⊗ D`;
* `inj_leftPartialTrace_sigma_eq`, `inj_rightPartialTrace_tau_eq`: when the `X' j` and a dual
  `V'` of `V` are two-sided duals and `D` is the tensor dual `(X' j ⊗ V') ⊗ X j`, the kinks are
  a coevaluation of `V` (`insertLeft`, `insertRight`) followed by the canonical morphism of
  `V ⊗ X j`, respectively of `V' ⊗ X j`.

The only hypothesis on `T'` is that the two mates of the inclusion of the summand agree.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Pivotal
open CategoryTheory.Semisimple

universe v u w

namespace CenterInduction

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Push

variable (V : C)

/-- Insert the coevaluation `𝟙 ⟶ D ⊗ (A' ⊗ V ⊗ Z)` on the left of `A' ⊗ V ⊗ Z` and
reassociate. -/
def coevL (A' Z D : C) [ExactPairing D (A' ⊗ V ⊗ Z)] :
    A' ⊗ V ⊗ Z ⟶ (D ⊗ A') ⊗ V ⊗ (Z ⊗ (A' ⊗ V ⊗ Z)) :=
  𝟙 _ ⊗≫ η_ D (A' ⊗ V ⊗ Z) ▷ (A' ⊗ V ⊗ Z) ⊗≫ 𝟙 _

/-- Insert the coevaluation `𝟙 ⟶ (A' ⊗ V ⊗ Z) ⊗ D` on the right of `A' ⊗ V ⊗ Z` and
reassociate. -/
def coevR (A' Z D : C) [ExactPairing (A' ⊗ V ⊗ Z) D] :
    A' ⊗ V ⊗ Z ⟶ ((A' ⊗ V ⊗ Z) ⊗ A') ⊗ V ⊗ (Z ⊗ D) :=
  𝟙 _ ⊗≫ (A' ⊗ V ⊗ Z) ◁ η_ (A' ⊗ V ⊗ Z) D ⊗≫ 𝟙 _

/-- Closing on the left the strand of the inserted coevaluation of `pushR` leaves a coevaluation
of the other pairing: a zigzag. -/
theorem leftPartialTrace_pushR (A' Z D : C) [ExactPairing (A' ⊗ V ⊗ Z) D]
    [ExactPairing D (A' ⊗ V ⊗ Z)] :
    leftPartialTrace (A' ⊗ V ⊗ Z) D (pushR V (A' ⊗ V ⊗ Z) D A' Z (A' ⊗ V ⊗ Z)) =
      coevL V A' Z D := by
  dsimp only [leftPartialTrace, pushR, coevL]
  calc
    _ = 𝟙 _ ⊗≫ η_ D (A' ⊗ V ⊗ Z) ▷ (A' ⊗ V ⊗ Z) ⊗≫
          (D ◁ η_ (A' ⊗ V ⊗ Z) D ⊗≫ ε_ (A' ⊗ V ⊗ Z) D ▷ D) ▷
            ((A' ⊗ V ⊗ Z) ⊗ (A' ⊗ V ⊗ Z)) ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [ExactPairing.coevaluation_evaluation'']; monoidal

/-- Closing on the right the strand of the inserted coevaluation of `pushL` leaves a
coevaluation of the other pairing: a zigzag. -/
theorem rightPartialTrace_pushL (A' Z D : C) [ExactPairing (A' ⊗ V ⊗ Z) D]
    [ExactPairing D (A' ⊗ V ⊗ Z)] :
    rightPartialTrace (A' ⊗ V ⊗ Z) D (pushL V D (A' ⊗ V ⊗ Z) A' Z (A' ⊗ V ⊗ Z)) =
      coevR V A' Z D := by
  dsimp only [rightPartialTrace, pushL, coevR]
  calc
    _ = 𝟙 _ ⊗≫ (A' ⊗ V ⊗ Z) ◁ η_ (A' ⊗ V ⊗ Z) D ⊗≫
          ((A' ⊗ V ⊗ Z) ⊗ (A' ⊗ V ⊗ Z)) ◁
            (η_ D (A' ⊗ V ⊗ Z) ▷ D ⊗≫ D ◁ ε_ D (A' ⊗ V ⊗ Z)) ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'']; monoidal

end Push

section Slide

variable (A A' B B' : C)

/-- Close `A ⊗ A'` on the left of `W`, by the evaluation of the pairing `(A', A)`. -/
def capL (W : C) [ExactPairing A' A] : A ⊗ (A' ⊗ W) ⟶ W :=
  (α_ A A' W).inv ≫ ε_ A' A ▷ W ≫ (λ_ W).hom

/-- Insert the coevaluation of `(A, A')` on the right of `W'`. -/
def cupR (W' : C) [ExactPairing A A'] : W' ⟶ (W' ⊗ A) ⊗ A' :=
  (ρ_ W').inv ≫ W' ◁ η_ A A' ≫ (α_ W' A A').inv

/-- Insert the coevaluation of `(A, A')` on the left of `B' ⊗ A`. -/
def cupL [ExactPairing A A'] : B' ⊗ A ⟶ A ⊗ ((A' ⊗ B') ⊗ A) :=
  (λ_ (B' ⊗ A)).inv ≫ η_ A A' ▷ (B' ⊗ A) ≫ (α_ A A' (B' ⊗ A)).hom ≫ A ◁ (α_ A' B' A).inv

/-- Close `A ⊗ A'` on the right of `A' ⊗ B`, by the evaluation of the pairing `(A', A)`. -/
def capR [ExactPairing A' A] : (A' ⊗ B ⊗ A) ⊗ A' ⟶ A' ⊗ B :=
  (α_ A' (B ⊗ A) A').hom ≫ A' ◁ (α_ B A A').hom ≫ A' ◁ B ◁ ε_ A' A ≫ A' ◁ (ρ_ B).hom

/-- Insert the coevaluation `𝟙 ⟶ B' ⊗ B` on the left of `B` in `A' ⊗ B ⊗ A`. -/
def insertLeft [ExactPairing B' B] : A' ⊗ B ⊗ A ⟶ (A' ⊗ B') ⊗ B ⊗ (B ⊗ A) :=
  𝟙 _ ⊗≫ A' ◁ ((η_ B' B ▷ B) ▷ A) ⊗≫ 𝟙 _

/-- Insert the coevaluation `𝟙 ⟶ B ⊗ B'` on the right of `B` in `A' ⊗ B ⊗ A`. -/
def insertRight [ExactPairing B B'] : A' ⊗ B ⊗ A ⟶ (A' ⊗ B) ⊗ B ⊗ (B' ⊗ A) :=
  𝟙 _ ⊗≫ A' ◁ ((B ◁ η_ B B') ▷ A) ⊗≫ 𝟙 _

/-- Insert the coevaluation of the tensor pairing `(A' ⊗ B', B ⊗ A)` on the left of
`A' ⊗ B ⊗ A`. -/
def coevTensorL [ExactPairing A' A] [ExactPairing B' B] :
    A' ⊗ B ⊗ A ⟶ (A' ⊗ B') ⊗ B ⊗ (A ⊗ (A' ⊗ B ⊗ A)) :=
  𝟙 _ ⊗≫ η_ (A' ⊗ B') (B ⊗ A) ▷ (A' ⊗ B ⊗ A) ⊗≫ 𝟙 _

/-- Insert the coevaluation of the tensor pairing `(A' ⊗ B, B' ⊗ A)` on the right of
`A' ⊗ B ⊗ A`. -/
def coevTensorR [ExactPairing A' A] [ExactPairing B B'] :
    A' ⊗ B ⊗ A ⟶ ((A' ⊗ B ⊗ A) ⊗ A') ⊗ B ⊗ (B' ⊗ A) :=
  𝟙 _ ⊗≫ (A' ⊗ B ⊗ A) ◁ η_ (A' ⊗ B) (B' ⊗ A) ⊗≫ 𝟙 _

variable [ExactPairing A A'] [ExactPairing A' A]

/-- The mate of closing `A ⊗ A'` on the left of `W` is the insertion of the coevaluation of
`(A, A')` on the right of `W'`. -/
theorem rightMate_capL (W W' : C) [ExactPairing W W'] :
    rightMate (A ⊗ (A' ⊗ W)) ((W' ⊗ A) ⊗ A') W W' (capL A A' W) = cupR A A' W' := by
  symm
  apply eq_rightMate_of_evaluation
  simp only [ExactPairing.tensor_evaluation]
  dsimp only [capL, cupR]
  calc
    _ = 𝟙 _ ⊗≫ W' ◁ (η_ A A' ▷ A ⊗≫ A ◁ ε_ A A') ▷ (A' ⊗ W) ⊗≫
          W' ◁ ε_ A' A ▷ W ⊗≫ ε_ W W' := by
      monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'']; monoidal

variable [ExactPairing B B'] [ExactPairing B' B]

omit [ExactPairing B B'] in
/-- The coevaluation of the tensor pairing `((A' ⊗ B') ⊗ A, A' ⊗ B ⊗ A)`, inserted on the left,
is the coevaluation of `(A' ⊗ B', B ⊗ A)` followed by the insertion of the coevaluation of
`(A, A')`. -/
theorem coevL_eq :
    coevL B A' A ((A' ⊗ B') ⊗ A) =
      coevTensorL A A' B B' ≫ dmap B (cupR A A' (A' ⊗ B')) (𝟙 (A ⊗ (A' ⊗ B ⊗ A))) := by
  dsimp only [coevL, coevTensorL, cupR, dmap]
  rw [ExactPairing.tensor_coevaluation (X₁ := A' ⊗ B') (X₂ := A) (Y₁ := B ⊗ A) (Y₂ := A')]
  monoidal

omit [ExactPairing A A'] [ExactPairing B B'] in
/-- Inserting the coevaluation of `(A' ⊗ B', B ⊗ A)` on the left of `A' ⊗ B ⊗ A` and closing
`A ⊗ A'` leaves the coevaluation of `(B', B)` inserted on the left of `B`: a zigzag. -/
theorem coevTensorL_capL :
    coevTensorL A A' B B' ≫ dmap B (𝟙 (A' ⊗ B')) (capL A A' (B ⊗ A)) =
      insertLeft A A' B B' := by
  dsimp only [coevTensorL, capL, insertLeft, dmap]
  rw [ExactPairing.tensor_coevaluation (X₁ := A') (X₂ := B') (Y₁ := A) (Y₂ := B)]
  calc
    _ = 𝟙 _ ⊗≫ η_ A' A ▷ (A' ⊗ B ⊗ A) ⊗≫
          ((A' ◁ η_ B' B) ▷ ((A ⊗ A') ⊗ (B ⊗ A)) ≫
            (A' ⊗ (B' ⊗ B)) ◁ (ε_ A' A ▷ (B ⊗ A))) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ η_ A' A ▷ (A' ⊗ B ⊗ A) ⊗≫
          ((A' ⊗ 𝟙_ C) ◁ (ε_ A' A ▷ (B ⊗ A)) ≫
            (A' ◁ η_ B' B) ▷ (𝟙_ C ⊗ (B ⊗ A))) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (η_ A' A ▷ A' ⊗≫ A' ◁ ε_ A' A) ▷ (B ⊗ A) ⊗≫
          A' ◁ ((η_ B' B ▷ B) ▷ A) ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'']; monoidal

omit [ExactPairing B B'] in
/-- The mate of inserting the coevaluation of `(A, A')` on the left of `B' ⊗ A` is closing
`A ⊗ A'` on the right of `A' ⊗ B`. -/
theorem rightMate_cupL :
    rightMate (B' ⊗ A) (A' ⊗ B) (A ⊗ ((A' ⊗ B') ⊗ A)) ((A' ⊗ B ⊗ A) ⊗ A') (cupL A A' B') =
      capR A A' B := by
  symm
  apply eq_rightMate_of_evaluation
  simp only [ExactPairing.tensor_evaluation]
  dsimp only [cupL, capR]
  symm
  calc
    _ = 𝟙 _ ⊗≫ (A' ⊗ B ⊗ A) ◁ (A' ◁ η_ A A' ⊗≫ ε_ A A' ▷ A') ▷ (B' ⊗ A) ⊗≫
          (A' ⊗ B) ◁ ε_ A' A ▷ (B' ⊗ A) ⊗≫ A' ◁ ε_ B' B ▷ A ⊗≫ ε_ A A' := by
      monoidal
    _ = _ := by
      rw [ExactPairing.coevaluation_evaluation'']; monoidal

omit [ExactPairing B' B] in
/-- The coevaluation of the tensor pairing `(A' ⊗ B ⊗ A, (A' ⊗ B') ⊗ A)`, inserted on the
right, is the coevaluation of `(A' ⊗ B, B' ⊗ A)` followed by the insertion of the coevaluation
of `(A, A')`. -/
theorem coevR_eq :
    coevR B A' A ((A' ⊗ B') ⊗ A) =
      coevTensorR A A' B B' ≫ dmap B (𝟙 ((A' ⊗ B ⊗ A) ⊗ A')) (cupL A A' B') := by
  dsimp only [coevR, coevTensorR, cupL, dmap]
  rw [ExactPairing.tensor_coevaluation (X₁ := A') (X₂ := B ⊗ A) (Y₁ := A) (Y₂ := A' ⊗ B'),
    ExactPairing.tensor_coevaluation (X₁ := B) (X₂ := A) (Y₁ := B') (Y₂ := A'),
    ExactPairing.tensor_coevaluation (X₁ := A') (X₂ := B) (Y₁ := A) (Y₂ := B')]
  monoidal

omit [ExactPairing A A'] [ExactPairing B' B] in
/-- Inserting the coevaluation of `(A' ⊗ B, B' ⊗ A)` on the right of `A' ⊗ B ⊗ A` and closing
`A ⊗ A'` leaves the coevaluation of `(B, B')` inserted on the right of `B`: a zigzag. -/
theorem coevTensorR_capR :
    coevTensorR A A' B B' ≫ dmap B (capR A A' B) (𝟙 (B' ⊗ A)) = insertRight A A' B B' := by
  dsimp only [coevTensorR, capR, insertRight, dmap]
  rw [ExactPairing.tensor_coevaluation (X₁ := A') (X₂ := B) (Y₁ := A) (Y₂ := B')]
  calc
    _ = 𝟙 _ ⊗≫ (A' ⊗ B ⊗ A) ◁ η_ A' A ⊗≫
          (((A' ⊗ B) ⊗ (A ⊗ A')) ◁ (η_ B B' ▷ A) ≫
            ((A' ⊗ B) ◁ ε_ A' A) ▷ ((B ⊗ B') ⊗ A)) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (A' ⊗ B ⊗ A) ◁ η_ A' A ⊗≫
          (((A' ⊗ B) ◁ ε_ A' A) ▷ (𝟙_ C ⊗ A) ≫
            ((A' ⊗ B) ⊗ 𝟙_ C) ◁ (η_ B B' ▷ A)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (A' ⊗ B) ◁ (A ◁ η_ A' A ⊗≫ ε_ A' A ▷ A) ⊗≫
          A' ◁ ((B ◁ η_ B B') ▷ A) ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [ExactPairing.coevaluation_evaluation'']; monoidal

end Slide

section Kink

variable [Preadditive C] [MonoidalPreadditive C]
variable {k : Type*} [Semiring k] [Linear k C] [MonoidalLinear k C]
variable {ι : Type w} [Fintype ι] {X : ι → C} (X' : ι → C) [∀ i, ExactPairing (X i) (X' i)]
variable (V : C) [HasBiproduct (summand X X' V)] (h : IsSplitSemisimple k X)

/-- The inverse half-braiding is natural in `U`. -/
theorem tau_natural (U₀ U U' W₀ W W' : C) [ExactPairing U₀ U] [ExactPairing U U']
    [ExactPairing W₀ W] [ExactPairing W W'] (g : U ⟶ W) :
    g ▷ indObj X X' V ≫ tau X' V h W₀ W = tau X' V h U₀ U ≫ indObj X X' V ◁ g := by
  calc
    _ = (tau X' V h U₀ U ≫ sigma X' V h U U') ≫ g ▷ indObj X X' V ≫ tau X' V h W₀ W := by
      rw [tau_sigma, Category.id_comp]
    _ = tau X' V h U₀ U ≫ (indObj X X' V ◁ g ≫ sigma X' V h W W') ≫ tau X' V h W₀ W := by
      rw [sigma_natural X' V h U U' W W' g]
      simp only [Category.assoc]
    _ = _ := by
      rw [Category.assoc, sigma_tau, Category.comp_id]

variable (T' : C) [ExactPairing (indObj X X' V) T'] [ExactPairing T' (indObj X X' V)]

/-- The left kink of the half-braiding on a summand: for a two-sided dual `D` of the summand
`X' j ⊗ V ⊗ X j`, it is a coevaluation `𝟙 ⟶ D ⊗ (X' j ⊗ V ⊗ X j)` followed by the canonical
morphism of `X j ⊗ (X' j ⊗ V ⊗ X j)`. -/
theorem inj_leftPartialTrace_sigma (j : ι) (D : C) [ExactPairing (X' j ⊗ V ⊗ X j) D]
    [ExactPairing D (X' j ⊗ V ⊗ X j)]
    (hinj : MatesAgree (X' j ⊗ V ⊗ X j) D (indObj X X' V) T' (inj X X' V j)) :
    inj X X' V j ≫
        leftPartialTrace (indObj X X' V) T' (sigma X' V h (indObj X X' V) T') =
      coevL V (X' j) (X j) D ≫ iota X' V h (X j ⊗ (X' j ⊗ V ⊗ X j)) (D ⊗ X' j) := by
  rw [← leftPartialTrace_comp_left,
    sigma_natural X' V h (X' j ⊗ V ⊗ X j) D (indObj X X' V) T' (inj X X' V j),
    ← leftPartialTrace_cyclic (X' j ⊗ V ⊗ X j) D (indObj X X' V) T' (inj X X' V j) hinj,
    ← iota_family X' V h j, iota_whiskerRight_sigma, braidComp, leftPartialTrace_comp_right,
    leftPartialTrace_pushR]

/-- The right kink of the inverse half-braiding on a summand: for a two-sided dual `D` of the
summand `X' j ⊗ V ⊗ X j`, it is a coevaluation `𝟙 ⟶ (X' j ⊗ V ⊗ X j) ⊗ D` followed by the
canonical morphism of `X j ⊗ D`. -/
theorem inj_rightPartialTrace_tau (j : ι) (D : C) [ExactPairing (X' j ⊗ V ⊗ X j) D]
    [ExactPairing D (X' j ⊗ V ⊗ X j)]
    (hinj : MatesAgree (X' j ⊗ V ⊗ X j) D (indObj X X' V) T' (inj X X' V j)) :
    inj X X' V j ≫
        rightPartialTrace (indObj X X' V) T' (tau X' V h T' (indObj X X' V)) =
      coevR V (X' j) (X j) D ≫ iota X' V h (X j ⊗ D) ((X' j ⊗ V ⊗ X j) ⊗ X' j) := by
  rw [← rightPartialTrace_comp_left,
    tau_natural X' V h D (X' j ⊗ V ⊗ X j) D T' (indObj X X' V) T' (inj X X' V j),
    ← rightPartialTrace_cyclic (X' j ⊗ V ⊗ X j) D (indObj X X' V) T' (inj X X' V j) hinj,
    ← iota_family X' V h j, whiskerLeft_iota_tau, braidInvComp, rightPartialTrace_comp_right,
    rightPartialTrace_pushL]

end Kink

section TwoSided

variable [Preadditive C] [MonoidalPreadditive C]
variable {k : Type*} [Semiring k] [Linear k C] [MonoidalLinear k C]
variable {ι : Type w} [Fintype ι] {X : ι → C} (X' : ι → C) [∀ i, ExactPairing (X i) (X' i)]
  [∀ i, ExactPairing (X' i) (X i)]
variable (V V' : C) [ExactPairing V V'] [ExactPairing V' V]
variable [HasBiproduct (summand X X' V)] (h : IsSplitSemisimple k X)
variable (T' : C) [ExactPairing (indObj X X' V) T'] [ExactPairing T' (indObj X X' V)]

/-- The left kink of the half-braiding on a summand, for two-sided duals `X' j` and `V'` and
the tensor dual `(X' j ⊗ V') ⊗ X j` of the summand: insert the coevaluation `𝟙 ⟶ V' ⊗ V` on the
left of `V` and apply the canonical morphism of `V ⊗ X j`. -/
theorem inj_leftPartialTrace_sigma_eq (j : ι)
    (hinj : MatesAgree (X' j ⊗ V ⊗ X j) ((X' j ⊗ V') ⊗ X j) (indObj X X' V) T'
      (inj X X' V j)) :
    inj X X' V j ≫
        leftPartialTrace (indObj X X' V) T' (sigma X' V h (indObj X X' V) T') =
      insertLeft (X j) (X' j) V V' ≫ iota X' V h (V ⊗ X j) (X' j ⊗ V') := by
  have key := iota_dinatural X' V h (X j ⊗ (X' j ⊗ V ⊗ X j)) (((X' j ⊗ V') ⊗ X j) ⊗ X' j)
    (V ⊗ X j) (X' j ⊗ V') (capL (X j) (X' j) (V ⊗ X j))
  rw [rightMate_capL (X j) (X' j) (V ⊗ X j) (X' j ⊗ V')] at key
  rw [inj_leftPartialTrace_sigma X' V h T' j ((X' j ⊗ V') ⊗ X j) hinj,
    coevL_eq (X j) (X' j) V V', Category.assoc, key, ← Category.assoc,
    coevTensorL_capL (X j) (X' j) V V']

/-- The right kink of the inverse half-braiding on a summand, for two-sided duals `X' j` and
`V'` and the tensor dual `(X' j ⊗ V') ⊗ X j` of the summand: insert the coevaluation
`𝟙 ⟶ V ⊗ V'` on the right of `V` and apply the canonical morphism of `V' ⊗ X j`. -/
theorem inj_rightPartialTrace_tau_eq (j : ι)
    (hinj : MatesAgree (X' j ⊗ V ⊗ X j) ((X' j ⊗ V') ⊗ X j) (indObj X X' V) T'
      (inj X X' V j)) :
    inj X X' V j ≫
        rightPartialTrace (indObj X X' V) T' (tau X' V h T' (indObj X X' V)) =
      insertRight (X j) (X' j) V V' ≫ iota X' V h (V' ⊗ X j) (X' j ⊗ V) := by
  have key := iota_dinatural X' V h (V' ⊗ X j) (X' j ⊗ V) (X j ⊗ ((X' j ⊗ V') ⊗ X j))
    ((X' j ⊗ V ⊗ X j) ⊗ X' j) (cupL (X j) (X' j) V')
  rw [rightMate_cupL (X j) (X' j) V V'] at key
  rw [inj_rightPartialTrace_tau X' V h T' j ((X' j ⊗ V') ⊗ X j) hinj,
    coevR_eq (X j) (X' j) V V', Category.assoc, ← key, ← Category.assoc,
    coevTensorR_capR (X j) (X' j) V V']

end TwoSided

end CenterInduction
