/-
Nested and weighted exact pairings for the induction to the Drinfeld centre.
-/
import Canon.Lemmas.Center.Induction
import Canon.Lemmas.Pivotal.Linear
import Canon.Lemmas.SquaredNorm.Twist

/-!
# Pairings of the induced objects

In the setting of `Canon.Lemmas.Center.Coend`, let the members `X i` of the family have
two-sided duals `X' i` and let `V'` be a right dual of `V`. This file pairs
`indObj X X' V = ⨁ᵢ X' i ⊗ V ⊗ X i` with `indObj X X' V' = ⨁ᵢ X' i ⊗ V' ⊗ X i`.

* `capMid`, `capRed`, `capOut`: the pieces of a pairing of `A' ⊗ V' ⊗ Z` with `B' ⊗ V ⊗ W`
  built from a pairing of `Z` with `B'`, the evaluation of `V` and a pairing of `A'` with `W`;
  `pushR_pushR_capMid` moves an object `U` across such a pairing.
* `summandPairing`: the exact pairing of `Z' ⊗ V ⊗ Z` with `Z' ⊗ V' ⊗ Z` for a two-sided dual
  `Z'` of `Z`, with its mates (`rightMate_dmap`), double mates (`twist_dmap`) and the trace of
  the identity (`rightTrace_id_summand`).
* `biprodEv`, `biprodCoev`, `biprodPairing`: the exact pairing of two direct sums given by the
  pairings of the summands with weights; inclusions and projections are fixed by the double
  mate (`twist_biproduct_ι`, `twist_biproduct_π`) and the trace of the identity is the sum of
  the traces of the summands (`rightTrace_id_biproduct`).
* `twist_iota`, `twist_inductionUnit`: the canonical morphisms of the coend and the unit of
  the induction are fixed by the double mate; `rightTrace_id_indObj`: the trace of the identity
  of the induced object.

No pivotal structure is assumed: the two pairings of an object are unrelated.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Pivotal
open CategoryTheory.Semisimple

universe v u w

namespace CenterInduction

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Cap

variable (V V' : C) [ExactPairing V V']

/-- The pairing of `V' ⊗ Z` with `B' ⊗ V` obtained from a pairing `r` of `Z` with `B'` and the
evaluation of `V`. -/
def capCore {Z B' : C} (r : Z ⊗ B' ⟶ 𝟙_ C) : (V' ⊗ Z) ⊗ (B' ⊗ V) ⟶ 𝟙_ C :=
  𝟙 _ ⊗≫ V' ◁ r ▷ V ⊗≫ ε_ V V'

/-- Contract the four middle factors of `(A' ⊗ V' ⊗ Z) ⊗ (B' ⊗ V ⊗ W)` with a pairing `r` of
`Z` with `B'` and the evaluation of `V`. -/
def capMid (A' W : C) {Z B' : C} (r : Z ⊗ B' ⟶ 𝟙_ C) :
    (A' ⊗ V' ⊗ Z) ⊗ (B' ⊗ V ⊗ W) ⟶ A' ⊗ W :=
  𝟙 _ ⊗≫ A' ◁ capCore V V' r ▷ W ⊗≫ 𝟙 _

/-- `capMid` is natural in the two outer objects. -/
theorem capMid_natural_outer {A₁' A' W₁ W Z B' : C} (a : A₁' ⟶ A') (b' : W₁ ⟶ W)
    (r : Z ⊗ B' ⟶ 𝟙_ C) :
    (dmap V' a (𝟙 Z) ⊗ₘ dmap V (𝟙 B') b') ≫ capMid V V' A' W r =
      capMid V V' A₁' W₁ r ≫ (a ⊗ₘ b') := by
  rw [tensorHom_def, tensorHom_def]
  dsimp only [dmap, capMid]
  calc
    _ = 𝟙 _ ⊗≫ a ▷ (((V' ⊗ Z) ⊗ (B' ⊗ V)) ⊗ W₁) ⊗≫
          ((A' ⊗ ((V' ⊗ Z) ⊗ (B' ⊗ V))) ◁ b' ≫ (A' ◁ capCore V V' r) ▷ W) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (a ▷ ((V' ⊗ Z) ⊗ (B' ⊗ V)) ≫ A' ◁ capCore V V' r) ▷ W₁ ⊗≫
          (A' ⊗ 𝟙_ C) ◁ b' ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (A₁' ◁ capCore V V' r ≫ a ▷ 𝟙_ C) ▷ W₁ ⊗≫ (A' ⊗ 𝟙_ C) ◁ b' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
    _ = _ := by
      monoidal

/-- `capMid` is natural in the two inner objects. -/
theorem capMid_natural_inner {A' W Z₁ Z B₁' B' : C} (b : Z₁ ⟶ Z) (a' : B₁' ⟶ B')
    (r : Z ⊗ B' ⟶ 𝟙_ C) :
    (dmap V' (𝟙 A') b ⊗ₘ dmap V a' (𝟙 W)) ≫ capMid V V' A' W r =
      capMid V V' A' W ((b ⊗ₘ a') ≫ r) := by
  rw [tensorHom_def, tensorHom_def]
  dsimp only [dmap, capMid, capCore]
  monoidal

/-- `capMid` is natural in all four objects. -/
theorem capMid_natural {A₁' A' W₁ W Z₁ Z B₁' B' : C} (a : A₁' ⟶ A') (b : Z₁ ⟶ Z)
    (a' : B₁' ⟶ B') (b' : W₁ ⟶ W) (r : Z ⊗ B' ⟶ 𝟙_ C) :
    (dmap V' a b ⊗ₘ dmap V a' b') ≫ capMid V V' A' W r =
      capMid V V' A₁' W₁ ((b ⊗ₘ a') ≫ r) ≫ (a ⊗ₘ b') := by
  have h1 : dmap V' a b = dmap V' (𝟙 _) b ≫ dmap V' a (𝟙 _) := by
    rw [dmap_comp, Category.id_comp, Category.comp_id]
  have h2 : dmap V a' b' = dmap V a' (𝟙 _) ≫ dmap V (𝟙 _) b' := by
    rw [dmap_comp, Category.id_comp, Category.comp_id]
  rw [h1, h2, ← tensorHom_comp_tensorHom, Category.assoc, capMid_natural_outer,
    ← Category.assoc, capMid_natural_inner]

section Linear

variable [Preadditive C] [MonoidalPreadditive C]

/-- `capMid` of a zero pairing is zero. -/
@[simp]
theorem capMid_zero (A' W : C) {Z B' : C} : capMid V V' A' W (0 : Z ⊗ B' ⟶ 𝟙_ C) = 0 := by
  simp [capMid, capCore, monoidalComp]

variable {k : Type*} [Semiring k] [Linear k C] [MonoidalLinear k C]

/-- `capMid` commutes with scalars. -/
theorem capMid_smul (A' W : C) {Z B' : C} (c : k) (r : Z ⊗ B' ⟶ 𝟙_ C) :
    capMid V V' A' W (c • r) = c • capMid V V' A' W r := by
  simp [capMid, capCore, monoidalComp]

end Linear

end Cap

section Red

variable (U U' : C) [ExactPairing U U']

/-- Insert a coevaluation of `U` in the middle of a pairing of `Z ⊗ U` with `U' ⊗ B'`. -/
def capRed {Z B' : C} (m : (Z ⊗ U) ⊗ (U' ⊗ B') ⟶ 𝟙_ C) : Z ⊗ B' ⟶ 𝟙_ C :=
  𝟙 _ ⊗≫ Z ◁ η_ U U' ▷ B' ⊗≫ m

/-- Insert a coevaluation of `U` on the left of `(A' ⊗ W) ⊗ U` and apply a pairing of
`U' ⊗ A'` with `W ⊗ U`. -/
def capOut {A' W : C} (o : (U' ⊗ A') ⊗ (W ⊗ U) ⟶ 𝟙_ C) : (A' ⊗ W) ⊗ U ⟶ U ⊗ 𝟙_ C :=
  𝟙 _ ⊗≫ η_ U U' ▷ ((A' ⊗ W) ⊗ U) ⊗≫ U ◁ o

variable (V V' : C) [ExactPairing V V']

/-- Moving `U` across both factors of `(A' ⊗ V' ⊗ Z) ⊗ (B' ⊗ V ⊗ W)` by two coevaluations of
`U` and then contracting is the same as contracting first, with one coevaluation inserted in
the inner pairing and the other one in the outer pairing. -/
theorem pushR_pushR_capMid {A' Z B' W : C} (r : (Z ⊗ U) ⊗ (U' ⊗ B') ⟶ 𝟙_ C)
    (o : (U' ⊗ A') ⊗ (W ⊗ U) ⟶ 𝟙_ C) :
    (α_ (A' ⊗ V' ⊗ Z) (B' ⊗ V ⊗ W) U).hom ≫ (A' ⊗ V' ⊗ Z) ◁ pushR V U U' B' W U ≫
        (α_ (A' ⊗ V' ⊗ Z) U _).inv ≫ pushR V' U U' A' Z U ▷ _ ≫ (α_ U _ _).hom ≫
          U ◁ (capMid V V' (U' ⊗ A') (W ⊗ U) r ≫ o) =
      capMid V V' A' W (capRed U U' r) ▷ U ≫ capOut U U' o := by
  dsimp only [pushR, capMid]
  calc
    _ = 𝟙 _ ⊗≫ (A' ⊗ V' ⊗ Z) ◁ η_ U U' ▷ ((B' ⊗ V ⊗ W) ⊗ U) ⊗≫
          (η_ U U' ▷ (A' ⊗ ((V' ⊗ (Z ⊗ U)) ⊗ ((U' ⊗ B') ⊗ V)) ⊗ (W ⊗ U)) ≫
            (U ⊗ U') ◁ (A' ◁ capCore V V' r ▷ (W ⊗ U))) ⊗≫ U ◁ o := by
      monoidal
    _ = 𝟙 _ ⊗≫ (A' ⊗ V' ⊗ Z) ◁ η_ U U' ▷ ((B' ⊗ V ⊗ W) ⊗ U) ⊗≫
          (𝟙_ C ◁ (A' ◁ capCore V V' r ▷ (W ⊗ U)) ≫
            η_ U U' ▷ (A' ⊗ 𝟙_ C ⊗ (W ⊗ U))) ⊗≫ U ◁ o := by
      rw [whisker_exchange]
    _ = _ := by
      dsimp only [capOut, capRed, capCore]
      monoidal

/-- A zigzag: the outer pairing built from the evaluation of a tensor product is the evaluation
of the first factor. -/
theorem capOut_tensor_evaluation (X X' : C) [ExactPairing X X'] :
    capOut U U' (ε_ (X ⊗ U) (U' ⊗ X')) = ε_ X X' ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv := by
  dsimp only [capOut]
  rw [ExactPairing.tensor_evaluation]
  calc
    _ = 𝟙 _ ⊗≫ (η_ U U' ▷ ((X' ⊗ X) ⊗ U) ≫ (U ⊗ U') ◁ (ε_ X X' ▷ U)) ⊗≫ U ◁ ε_ U U' := by
      monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ (ε_ X X' ▷ U) ≫ η_ U U' ▷ (𝟙_ C ⊗ U)) ⊗≫ U ◁ ε_ U U' := by
      rw [whisker_exchange]
    _ = ε_ X X' ▷ U ⊗≫ (η_ U U' ▷ U ⊗≫ U ◁ ε_ U U') ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- Closing the pairing `(p ⊗ mate q) ≫ ε` with the coevaluations of `U` and of `S` gives the
right trace of `q ≫ p`. -/
theorem coevaluation_capRed (S S' L L' : C) [ExactPairing S S'] [ExactPairing L L']
    [ExactPairing L' L] (p : S ⊗ U ⟶ L) (q : L ⟶ S ⊗ U) :
    η_ S S' ≫ capRed U U' ((p ⊗ₘ rightMate L L' (S ⊗ U) (U' ⊗ S') q) ≫ ε_ L' L) =
      rightTrace L L' (q ≫ p) := by
  have h1 : η_ S S' ≫ capRed U U' ((p ⊗ₘ rightMate L L' (S ⊗ U) (U' ⊗ S') q) ≫ ε_ L' L) =
      (η_ (S ⊗ U) (U' ⊗ S') ≫ (S ⊗ U) ◁ rightMate L L' (S ⊗ U) (U' ⊗ S') q) ≫ p ▷ L' ≫
        ε_ L' L := by
    rw [tensorHom_def', ExactPairing.tensor_coevaluation]
    dsimp only [capRed]
    monoidal
  rw [h1, coevaluation_rightMate]
  dsimp only [rightTrace]
  simp

section Linear

variable [Preadditive C] [MonoidalPreadditive C]

/-- `capOut` is additive. -/
theorem capOut_add {A' W : C} (o o' : (U' ⊗ A') ⊗ (W ⊗ U) ⟶ 𝟙_ C) :
    capOut U U' (o + o') = capOut U U' o + capOut U U' o' := by
  simp [capOut, monoidalComp]

/-- `capOut` of a zero pairing is zero. -/
@[simp]
theorem capOut_zero {A' W : C} : capOut U U' (0 : (U' ⊗ A') ⊗ (W ⊗ U) ⟶ 𝟙_ C) = 0 := by
  simp [capOut, monoidalComp]

/-- `capOut` commutes with finite sums. -/
theorem capOut_sum {A' W : C} {J : Type*} (s : Finset J)
    (o : J → ((U' ⊗ A') ⊗ (W ⊗ U) ⟶ 𝟙_ C)) :
    capOut U U' (∑ j ∈ s, o j) = ∑ j ∈ s, capOut U U' (o j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, capOut_add, ih]

end Linear

end Red

section Summand

variable (V V' Z Z' : C) [ExactPairing V V'] [ExactPairing Z Z'] [ExactPairing Z' Z]

/-- The exact pairing of `Z' ⊗ V ⊗ Z` with `Z' ⊗ V' ⊗ Z`, for a two-sided dual `Z'` of `Z` and
a right dual `V'` of `V`: the three pairings are nested. -/
@[instance_reducible]
def summandPairing : ExactPairing (Z' ⊗ V ⊗ Z) (Z' ⊗ V' ⊗ Z) :=
  exactPairingCongrRight (α_ Z' V' Z).symm

attribute [local instance] summandPairing

/-- The evaluation of the nested pairing. -/
theorem summandPairing_evaluation :
    ε_ (Z' ⊗ V ⊗ Z) (Z' ⊗ V' ⊗ Z) = capMid V V' Z' Z (ε_ Z' Z) ≫ ε_ Z Z' := by
  change (α_ Z' V' Z).inv ▷ (Z' ⊗ V ⊗ Z) ≫ ε_ (Z' ⊗ V ⊗ Z) ((Z' ⊗ V') ⊗ Z) = _
  rw [ExactPairing.tensor_evaluation, ExactPairing.tensor_evaluation]
  dsimp only [capMid, capCore]
  monoidal

/-- The coevaluation of the nested pairing. -/
theorem summandPairing_coevaluation :
    η_ (Z' ⊗ V ⊗ Z) (Z' ⊗ V' ⊗ Z) =
      η_ Z' Z ⊗≫ Z' ◁ η_ V V' ▷ Z ⊗≫ Z' ◁ V ◁ η_ Z Z' ▷ V' ▷ Z ⊗≫ 𝟙 _ := by
  change η_ (Z' ⊗ V ⊗ Z) ((Z' ⊗ V') ⊗ Z) ≫ (Z' ⊗ V ⊗ Z) ◁ (α_ Z' V' Z).hom = _
  rw [ExactPairing.tensor_coevaluation, ExactPairing.tensor_coevaluation]
  monoidal

variable {V Z Z'} in
/-- The mate of `dmap V a b` for the nested pairings is `dmap V'` of the mates. -/
theorem rightMate_dmap {X X' : C} [ExactPairing X X'] [ExactPairing X' X] (a : Z' ⟶ X')
    (b : Z ⟶ X) :
    rightMate (Z' ⊗ V ⊗ Z) (Z' ⊗ V' ⊗ Z) (X' ⊗ V ⊗ X) (X' ⊗ V' ⊗ X) (dmap V a b) =
      dmap V' (rightMate Z Z' X X' b) (rightMate Z' Z X' X a) := by
  symm
  apply eq_rightMate_of_evaluation
  rw [summandPairing_evaluation, summandPairing_evaluation]
  have h1 : dmap V' (rightMate Z Z' X X' b) (rightMate Z' Z X' X a) ▷ (Z' ⊗ V ⊗ Z) =
      dmap V' (rightMate Z Z' X X' b) (rightMate Z' Z X' X a) ⊗ₘ dmap V (𝟙 Z') (𝟙 Z) := by
    rw [dmap_id, tensorHom_id]
  have h2 : (X' ⊗ V' ⊗ X) ◁ dmap V a b = dmap V' (𝟙 X') (𝟙 X) ⊗ₘ dmap V a b := by
    rw [dmap_id, id_tensorHom]
  rw [h1, h2, ← Category.assoc, ← Category.assoc, capMid_natural, capMid_natural,
    Category.assoc, Category.assoc, tensorHom_id, tensorHom_id, id_tensorHom, id_tensorHom,
    rightMate_evaluation, rightMate_evaluation]

end Summand

section Unit

attribute [local instance] summandPairing

/-- The mate of the insertion of unit objects around `V` is the removal of unit objects around
`V'`. -/
theorem rightMate_unitInsertion (V V' : C) [ExactPairing V V'] :
    rightMate V V' (𝟙_ C ⊗ V ⊗ 𝟙_ C) (𝟙_ C ⊗ V' ⊗ 𝟙_ C) ((λ_ V).inv ≫ 𝟙_ C ◁ (ρ_ V).inv) =
      𝟙_ C ◁ (ρ_ V').hom ≫ (λ_ V').hom := by
  symm
  apply eq_rightMate_of_evaluation
  rw [summandPairing_evaluation]
  have h : ε_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).hom := rfl
  rw [h]
  dsimp only [capMid, capCore]
  monoidal

/-- The mate of the removal of unit objects around `V` is the insertion of unit objects
around `V'`. -/
theorem rightMate_unitRemoval (V V' : C) [ExactPairing V V'] :
    rightMate (𝟙_ C ⊗ V ⊗ 𝟙_ C) (𝟙_ C ⊗ V' ⊗ 𝟙_ C) V V' (𝟙_ C ◁ (ρ_ V).hom ≫ (λ_ V).hom) =
      (λ_ V').inv ≫ 𝟙_ C ◁ (ρ_ V').inv := by
  symm
  apply eq_rightMate_of_evaluation
  rw [summandPairing_evaluation]
  have h : ε_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).hom := rfl
  rw [h]
  dsimp only [capMid, capCore]
  monoidal

end Unit

section Twist

variable (V V' : C) [ExactPairing V V'] [ExactPairing V' V]

attribute [local instance] summandPairing

/-- The double mate of `dmap V a b` for the nested pairings is `dmap V` of the double mates. -/
theorem twist_dmap {Z Z' X X' : C} [ExactPairing Z Z'] [ExactPairing Z' Z] [ExactPairing X X']
    [ExactPairing X' X] (a : Z' ⟶ X') (b : Z ⟶ X) :
    SquaredNorm.twist (Z' ⊗ V ⊗ Z) (Z' ⊗ V' ⊗ Z) (X' ⊗ V ⊗ X) (X' ⊗ V' ⊗ X) (dmap V a b) =
      dmap V (SquaredNorm.twist Z' Z X' X a) (SquaredNorm.twist Z Z' X X' b) := by
  dsimp only [SquaredNorm.twist]
  rw [rightMate_dmap, rightMate_dmap]

/-- The insertion of unit objects around `V` is fixed by the double mate. -/
theorem twist_unitInsertion :
    SquaredNorm.twist V V' (𝟙_ C ⊗ V ⊗ 𝟙_ C) (𝟙_ C ⊗ V' ⊗ 𝟙_ C)
        ((λ_ V).inv ≫ 𝟙_ C ◁ (ρ_ V).inv) = (λ_ V).inv ≫ 𝟙_ C ◁ (ρ_ V).inv := by
  dsimp only [SquaredNorm.twist]
  rw [rightMate_unitInsertion, rightMate_unitRemoval]

end Twist

section SummandTrace

variable [Preadditive C] [MonoidalPreadditive C] {k : Type*} [CommSemiring k] [Linear k C]
  [MonoidalLinear k C]

/-- A scalar placed inside a loop multiplies the right trace of the identity. -/
theorem coevaluation_smul_evaluation (A A' : C) [ExactPairing A A'] [ExactPairing A' A] (c : k) :
    η_ A A' ⊗≫ A ◁ (c • 𝟙 (𝟙_ C)) ▷ A' ⊗≫ ε_ A' A = c • rightTrace A A' (𝟙 A) := by
  have e : A ◁ (c • 𝟙 (𝟙_ C)) ▷ A' = c • 𝟙 _ := by simp
  rw [e]
  calc
    _ = c • (η_ A A' ⊗≫ 𝟙 (A ⊗ 𝟙_ C ⊗ A') ⊗≫ ε_ A' A) := by
      simp [monoidalComp]
    _ = _ := by
      congr 1
      dsimp only [rightTrace]
      monoidal

variable (V V' Z Z' : C) [ExactPairing V V'] [ExactPairing V' V] [ExactPairing Z Z']
  [ExactPairing Z' Z]

attribute [local instance] summandPairing

/-- The right trace of the identity of `Z' ⊗ V ⊗ Z`, for the nested pairings, is the product of
the left trace of the identity of `Z` and the right traces of the identities of `V` and `Z`. -/
theorem rightTrace_id_summand {dL dV dR : k} (hL : leftTrace Z Z' (𝟙 Z) = dL • 𝟙 _)
    (hV : rightTrace V V' (𝟙 V) = dV • 𝟙 _) (hR : rightTrace Z Z' (𝟙 Z) = dR • 𝟙 _) :
    rightTrace (Z' ⊗ V ⊗ Z) (Z' ⊗ V' ⊗ Z) (𝟙 _) = (dL * dV * dR) • 𝟙 _ := by
  have key : rightTrace (Z' ⊗ V ⊗ Z) (Z' ⊗ V' ⊗ Z) (𝟙 _) =
      η_ Z' Z ⊗≫ Z' ◁ (η_ V V' ⊗≫ V ◁ rightTrace Z Z' (𝟙 Z) ▷ V' ⊗≫ ε_ V' V) ▷ Z ⊗≫
        ε_ Z Z' := by
    dsimp only [rightTrace]
    rw [summandPairing_coevaluation, summandPairing_evaluation]
    dsimp only [capMid, capCore]
    monoidal
  have hL' : rightTrace Z' Z (𝟙 Z') = dL • 𝟙 _ := by
    rw [← hL]
    simp [rightTrace, leftTrace]
  rw [key, hR, coevaluation_smul_evaluation, hV, smul_smul, coevaluation_smul_evaluation, hL',
    smul_smul]
  congr 1
  ring

end SummandTrace

section Weighted

variable [Preadditive C] [MonoidalPreadditive C] {k : Type*} [Field k] [Linear k C]
  [MonoidalLinear k C]
variable {ι : Type w} [Fintype ι] (T T' : ι → C) [∀ l, ExactPairing (T l) (T' l)]
  [HasBiproduct T] [HasBiproduct T'] (w : ι → k)

/-- The weighted sum of the evaluations of the summands, a pairing of `⨁ T'` with `⨁ T`. -/
noncomputable def biprodEv : (⨁ T') ⊗ (⨁ T) ⟶ 𝟙_ C :=
  ∑ l, w l • ((biproduct.π T' l ⊗ₘ biproduct.π T l) ≫ ε_ (T l) (T' l))

/-- The sum of the coevaluations of the summands with the inverse weights. -/
noncomputable def biprodCoev : 𝟙_ C ⟶ (⨁ T) ⊗ (⨁ T') :=
  ∑ l, (w l)⁻¹ • (η_ (T l) (T' l) ≫ (biproduct.ι T l ⊗ₘ biproduct.ι T' l))

omit [MonoidalLinear k C] in
/-- The weighted evaluation on a pair of summands with the same index. -/
theorem ι_tensor_ι_biprodEv {A B : C} (l : ι) (f : A ⟶ T' l) (g : B ⟶ T l) :
    ((f ≫ biproduct.ι T' l) ⊗ₘ (g ≫ biproduct.ι T l)) ≫ biprodEv T T' w =
      w l • ((f ⊗ₘ g) ≫ ε_ (T l) (T' l)) := by
  classical
  rw [biprodEv, Preadditive.comp_sum, Finset.sum_eq_single l]
  · rw [Linear.comp_smul, ← Category.assoc, tensorHom_comp_tensorHom, Category.assoc,
      Category.assoc, biproduct.ι_π_self, biproduct.ι_π_self, Category.comp_id, Category.comp_id]
  · intro m _ hm
    rw [Linear.comp_smul, ← Category.assoc, tensorHom_comp_tensorHom, Category.assoc,
      biproduct.ι_π_ne _ (Ne.symm hm), comp_zero, MonoidalPreadditive.zero_tensor, zero_comp,
      smul_zero]
  · intro hl
    exact absurd (Finset.mem_univ l) hl

omit [MonoidalLinear k C] in
/-- The weighted evaluation vanishes on a pair of summands with different indices. -/
theorem ι_tensor_ι_biprodEv_ne {A B : C} {a b : ι} (hab : a ≠ b) (f : A ⟶ T' a) (g : B ⟶ T b) :
    ((f ≫ biproduct.ι T' a) ⊗ₘ (g ≫ biproduct.ι T b)) ≫ biprodEv T T' w = 0 := by
  classical
  rw [biprodEv, Preadditive.comp_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [Linear.comp_smul, ← Category.assoc, tensorHom_comp_tensorHom, Category.assoc,
    Category.assoc]
  by_cases hm : a = m
  · subst hm
    rw [biproduct.ι_π_ne _ hab.symm, comp_zero, MonoidalPreadditive.tensor_zero, zero_comp,
      smul_zero]
  · rw [biproduct.ι_π_ne _ hm, comp_zero, MonoidalPreadditive.zero_tensor, zero_comp, smul_zero]

omit [MonoidalLinear k C] in
/-- The weighted evaluation restricted to a summand of the second factor. -/
theorem whiskerLeft_ι_biprodEv (l : ι) :
    (⨁ T') ◁ biproduct.ι T l ≫ biprodEv T T' w =
      w l • (biproduct.π T' l ▷ T l ≫ ε_ (T l) (T' l)) := by
  classical
  rw [biprodEv, Preadditive.comp_sum, Finset.sum_eq_single l]
  · rw [Linear.comp_smul, ← Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp, biproduct.ι_π_self, tensorHom_id]
  · intro m _ hm
    rw [Linear.comp_smul, ← Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom,
      biproduct.ι_π_ne _ (Ne.symm hm), MonoidalPreadditive.tensor_zero, zero_comp, smul_zero]
  · intro hl
    exact absurd (Finset.mem_univ l) hl

omit [MonoidalLinear k C] in
/-- The weighted evaluation restricted to a summand of the first factor. -/
theorem ι_whiskerRight_biprodEv (l : ι) :
    biproduct.ι T' l ▷ (⨁ T) ≫ biprodEv T T' w =
      w l • (T' l ◁ biproduct.π T l ≫ ε_ (T l) (T' l)) := by
  classical
  rw [biprodEv, Preadditive.comp_sum, Finset.sum_eq_single l]
  · rw [Linear.comp_smul, ← Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom,
      Category.id_comp, biproduct.ι_π_self, id_tensorHom]
  · intro m _ hm
    rw [Linear.comp_smul, ← Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom,
      biproduct.ι_π_ne _ (Ne.symm hm), MonoidalPreadditive.zero_tensor, zero_comp, smul_zero]
  · intro hl
    exact absurd (Finset.mem_univ l) hl

omit [Fintype ι] in
/-- One term of the first zigzag identity of the weighted pairing. -/
theorem biprodCoev_biprodEv_term [DecidableEq ι] (l m : ι) :
    (η_ (T l) (T' l) ≫ (biproduct.ι T l ⊗ₘ biproduct.ι T' l)) ▷ (⨁ T) ≫ (α_ _ _ _).hom ≫
        (⨁ T) ◁ ((biproduct.π T' m ⊗ₘ biproduct.π T m) ≫ ε_ (T m) (T' m)) =
      if l = m then (λ_ (⨁ T)).hom ≫ biproduct.π T l ≫ biproduct.ι T l ≫ (ρ_ (⨁ T)).inv
      else 0 := by
  have h1 : (η_ (T l) (T' l) ≫ (biproduct.ι T l ⊗ₘ biproduct.ι T' l)) ▷ (⨁ T) ≫
      (α_ _ _ _).hom ≫ (⨁ T) ◁ ((biproduct.π T' m ⊗ₘ biproduct.π T m) ≫ ε_ (T m) (T' m)) =
      𝟙 _ ⊗≫ η_ (T l) (T' l) ▷ (⨁ T) ⊗≫ biproduct.ι T l ▷ (T' l ⊗ (⨁ T)) ⊗≫
        (⨁ T) ◁ ((biproduct.ι T' l ≫ biproduct.π T' m) ▷ (⨁ T)) ⊗≫
          (⨁ T) ◁ (T' m ◁ biproduct.π T m ≫ ε_ (T m) (T' m)) ⊗≫ 𝟙 _ := by
    rw [tensorHom_def, tensorHom_def]
    monoidal
  rw [h1]
  by_cases h : l = m
  · subst h
    rw [if_pos rfl, biproduct.ι_π_self]
    calc
      _ = 𝟙 _ ⊗≫ η_ (T l) (T' l) ▷ (⨁ T) ⊗≫ (biproduct.ι T l ▷ (T' l ⊗ (⨁ T)) ≫
            (⨁ T) ◁ (T' l ◁ biproduct.π T l ≫ ε_ (T l) (T' l))) ⊗≫ 𝟙 _ := by
        monoidal
      _ = 𝟙 _ ⊗≫ η_ (T l) (T' l) ▷ (⨁ T) ⊗≫ (T l ◁ (T' l ◁ biproduct.π T l ≫ ε_ (T l) (T' l)) ≫
            biproduct.ι T l ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
      _ = 𝟙 _ ⊗≫ (η_ (T l) (T' l) ▷ (⨁ T) ≫ (T l ⊗ T' l) ◁ biproduct.π T l) ⊗≫
            T l ◁ ε_ (T l) (T' l) ⊗≫ biproduct.ι T l ⊗≫ 𝟙 _ := by
        monoidal
      _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ biproduct.π T l ≫ η_ (T l) (T' l) ▷ T l) ⊗≫
            T l ◁ ε_ (T l) (T' l) ⊗≫ biproduct.ι T l ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
      _ = 𝟙 _ ⊗≫ biproduct.π T l ⊗≫ (η_ (T l) (T' l) ▷ T l ⊗≫ T l ◁ ε_ (T l) (T' l)) ⊗≫
            biproduct.ι T l ⊗≫ 𝟙 _ := by
        monoidal
      _ = _ := by
        rw [ExactPairing.evaluation_coevaluation'']; monoidal
  · rw [if_neg h, biproduct.ι_π_ne _ h]
    simp [monoidalComp]

omit [Fintype ι] in
/-- One term of the second zigzag identity of the weighted pairing. -/
theorem biprodEv_biprodCoev_term [DecidableEq ι] (l m : ι) :
    (⨁ T') ◁ (η_ (T l) (T' l) ≫ (biproduct.ι T l ⊗ₘ biproduct.ι T' l)) ≫ (α_ _ _ _).inv ≫
        ((biproduct.π T' m ⊗ₘ biproduct.π T m) ≫ ε_ (T m) (T' m)) ▷ (⨁ T') =
      if l = m then (ρ_ (⨁ T')).hom ≫ biproduct.π T' l ≫ biproduct.ι T' l ≫ (λ_ (⨁ T')).inv
      else 0 := by
  have h1 : (⨁ T') ◁ (η_ (T l) (T' l) ≫ (biproduct.ι T l ⊗ₘ biproduct.ι T' l)) ≫
      (α_ _ _ _).inv ≫ ((biproduct.π T' m ⊗ₘ biproduct.π T m) ≫ ε_ (T m) (T' m)) ▷ (⨁ T') =
      𝟙 _ ⊗≫ (⨁ T') ◁ η_ (T l) (T' l) ⊗≫ ((⨁ T') ⊗ T l) ◁ biproduct.ι T' l ⊗≫
        (⨁ T') ◁ (biproduct.ι T l ≫ biproduct.π T m) ▷ (⨁ T') ⊗≫
          (biproduct.π T' m ▷ T m ≫ ε_ (T m) (T' m)) ▷ (⨁ T') ⊗≫ 𝟙 _ := by
    rw [tensorHom_def', tensorHom_def']
    monoidal
  rw [h1]
  by_cases h : l = m
  · subst h
    rw [if_pos rfl, biproduct.ι_π_self]
    calc
      _ = 𝟙 _ ⊗≫ (⨁ T') ◁ η_ (T l) (T' l) ⊗≫ (((⨁ T') ⊗ T l) ◁ biproduct.ι T' l ≫
            (biproduct.π T' l ▷ T l ≫ ε_ (T l) (T' l)) ▷ (⨁ T')) ⊗≫ 𝟙 _ := by
        monoidal
      _ = 𝟙 _ ⊗≫ (⨁ T') ◁ η_ (T l) (T' l) ⊗≫ ((biproduct.π T' l ▷ T l ≫ ε_ (T l) (T' l)) ▷ T' l ≫
            𝟙_ C ◁ biproduct.ι T' l) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
      _ = 𝟙 _ ⊗≫ ((⨁ T') ◁ η_ (T l) (T' l) ≫ biproduct.π T' l ▷ (T l ⊗ T' l)) ⊗≫
            ε_ (T l) (T' l) ▷ T' l ⊗≫ biproduct.ι T' l ⊗≫ 𝟙 _ := by
        monoidal
      _ = 𝟙 _ ⊗≫ (biproduct.π T' l ▷ 𝟙_ C ≫ T' l ◁ η_ (T l) (T' l)) ⊗≫
            ε_ (T l) (T' l) ▷ T' l ⊗≫ biproduct.ι T' l ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
      _ = 𝟙 _ ⊗≫ biproduct.π T' l ⊗≫ (T' l ◁ η_ (T l) (T' l) ⊗≫ ε_ (T l) (T' l) ▷ T' l) ⊗≫
            biproduct.ι T' l ⊗≫ 𝟙 _ := by
        monoidal
      _ = _ := by
        rw [ExactPairing.coevaluation_evaluation'']; monoidal
  · rw [if_neg h, biproduct.ι_π_ne _ h]
    simp [monoidalComp]

/-- The first zigzag identity of the weighted pairing. -/
theorem biprodCoev_biprodEv (hw : ∀ l, w l ≠ 0) :
    biprodCoev T T' w ▷ (⨁ T) ≫ (α_ _ _ _).hom ≫ (⨁ T) ◁ biprodEv T T' w =
      (λ_ (⨁ T)).hom ≫ (ρ_ (⨁ T)).inv := by
  classical
  have key : ∀ l, ((w l)⁻¹ • (η_ (T l) (T' l) ≫ (biproduct.ι T l ⊗ₘ biproduct.ι T' l))) ▷ (⨁ T) ≫
      (α_ _ _ _).hom ≫ (⨁ T) ◁ biprodEv T T' w =
      (λ_ (⨁ T)).hom ≫ biproduct.π T l ≫ biproduct.ι T l ≫ (ρ_ (⨁ T)).inv := by
    intro l
    rw [biprodEv, whiskerLeft_sum, Preadditive.comp_sum, Preadditive.comp_sum,
      Finset.sum_eq_single l]
    · rw [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
        Linear.comp_smul, Linear.comp_smul, smul_smul, biprodCoev_biprodEv_term, if_pos rfl,
        inv_mul_cancel₀ (hw l), one_smul]
    · intro m _ hm
      rw [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
        Linear.comp_smul, Linear.comp_smul, smul_smul, biprodCoev_biprodEv_term,
        if_neg (Ne.symm hm), smul_zero]
    · intro hl
      exact absurd (Finset.mem_univ l) hl
  rw [biprodCoev, sum_whiskerRight, Preadditive.sum_comp, Finset.sum_congr rfl fun l _ => key l]
  simp only [← Category.assoc]
  rw [← Preadditive.sum_comp]
  simp only [Category.assoc]
  rw [← Preadditive.comp_sum, IsBilimit.total (biproduct.isBilimit T), Category.comp_id]

/-- The second zigzag identity of the weighted pairing. -/
theorem biprodEv_biprodCoev (hw : ∀ l, w l ≠ 0) :
    (⨁ T') ◁ biprodCoev T T' w ≫ (α_ _ _ _).inv ≫ biprodEv T T' w ▷ (⨁ T') =
      (ρ_ (⨁ T')).hom ≫ (λ_ (⨁ T')).inv := by
  classical
  have key : ∀ l, (⨁ T') ◁ ((w l)⁻¹ • (η_ (T l) (T' l) ≫
      (biproduct.ι T l ⊗ₘ biproduct.ι T' l))) ≫ (α_ _ _ _).inv ≫ biprodEv T T' w ▷ (⨁ T') =
      (ρ_ (⨁ T')).hom ≫ biproduct.π T' l ≫ biproduct.ι T' l ≫ (λ_ (⨁ T')).inv := by
    intro l
    rw [biprodEv, sum_whiskerRight, Preadditive.comp_sum, Preadditive.comp_sum,
      Finset.sum_eq_single l]
    · rw [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
        Linear.comp_smul, Linear.comp_smul, smul_smul, biprodEv_biprodCoev_term, if_pos rfl,
        inv_mul_cancel₀ (hw l), one_smul]
    · intro m _ hm
      rw [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
        Linear.comp_smul, Linear.comp_smul, smul_smul, biprodEv_biprodCoev_term,
        if_neg (Ne.symm hm), smul_zero]
    · intro hl
      exact absurd (Finset.mem_univ l) hl
  rw [biprodCoev, whiskerLeft_sum, Preadditive.sum_comp, Finset.sum_congr rfl fun l _ => key l]
  simp only [← Category.assoc]
  rw [← Preadditive.sum_comp]
  simp only [Category.assoc]
  rw [← Preadditive.comp_sum, IsBilimit.total (biproduct.isBilimit T'), Category.comp_id]

/-- The exact pairing of `⨁ T` with `⨁ T'` given by the weighted sums of the pairings of the
summands, for nonzero weights. -/
@[instance_reducible]
noncomputable def biprodPairing (hw : ∀ l, w l ≠ 0) : ExactPairing (⨁ T) (⨁ T') where
  coevaluation' := biprodCoev T T' w
  evaluation' := biprodEv T T' w
  coevaluation_evaluation' := biprodEv_biprodCoev T T' w hw
  evaluation_coevaluation' := biprodCoev_biprodEv T T' w hw

section Mate

variable [ExactPairing (⨁ T) (⨁ T')] (hε : ε_ (⨁ T) (⨁ T') = biprodEv T T' w)

include hε

/-- For a pairing of `⨁ T` with `⨁ T'` whose evaluation is the weighted one, the mate of the
inclusion of a summand is the weighted projection. -/
theorem rightMate_biproduct_ι (l : ι) :
    rightMate (T l) (T' l) (⨁ T) (⨁ T') (biproduct.ι T l) = w l • biproduct.π T' l := by
  symm
  apply eq_rightMate_of_evaluation
  rw [hε, whiskerLeft_ι_biprodEv, MonoidalLinear.smul_whiskerRight, Linear.smul_comp]

/-- For a pairing of `⨁ T` with `⨁ T'` whose evaluation is the weighted one, the mate of the
projection to a summand is the inclusion with the inverse weight. -/
theorem rightMate_biproduct_π (l : ι) (hw : w l ≠ 0) :
    rightMate (⨁ T) (⨁ T') (T l) (T' l) (biproduct.π T l) = (w l)⁻¹ • biproduct.ι T' l := by
  symm
  apply eq_rightMate_of_evaluation
  rw [hε, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, ι_whiskerRight_biprodEv,
    smul_smul, inv_mul_cancel₀ hw, one_smul]

end Mate

section Twist

variable [∀ l, ExactPairing (T' l) (T l)] [ExactPairing (⨁ T) (⨁ T')] [ExactPairing (⨁ T') (⨁ T)]
  (hε : ε_ (⨁ T) (⨁ T') = biprodEv T T' w) (hε' : ε_ (⨁ T') (⨁ T) = biprodEv T' T w)

include hε hε'

/-- The inclusion of a summand is fixed by the double mate, for two-sided pairings with the
weighted evaluations. -/
theorem twist_biproduct_ι (l : ι) (hw : w l ≠ 0) :
    SquaredNorm.twist (T l) (T' l) (⨁ T) (⨁ T') (biproduct.ι T l) = biproduct.ι T l := by
  dsimp only [SquaredNorm.twist]
  rw [rightMate_biproduct_ι T T' w hε, rightMate_smul, rightMate_biproduct_π T' T w hε' l hw,
    smul_smul, mul_inv_cancel₀ hw, one_smul]

/-- The projection to a summand is fixed by the double mate, for two-sided pairings with the
weighted evaluations. -/
theorem twist_biproduct_π (l : ι) (hw : w l ≠ 0) :
    SquaredNorm.twist (⨁ T) (⨁ T') (T l) (T' l) (biproduct.π T l) = biproduct.π T l := by
  dsimp only [SquaredNorm.twist]
  rw [rightMate_biproduct_π T T' w hε l hw, rightMate_smul, rightMate_biproduct_ι T' T w hε',
    smul_smul, inv_mul_cancel₀ hw, one_smul]

/-- The right trace of the identity of `⨁ T`, for two-sided pairings with the weighted
evaluations, is the sum of the right traces of the identities of the summands. -/
theorem rightTrace_id_biproduct (hw : ∀ l, w l ≠ 0) :
    rightTrace (⨁ T) (⨁ T') (𝟙 _) = ∑ l, rightTrace (T l) (T' l) (𝟙 _) := by
  conv_lhs => rw [← IsBilimit.total (biproduct.isBilimit T)]
  rw [rightTrace_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [SquaredNorm.rightTrace_comp (T l) (T' l) (⨁ T) (⨁ T') (biproduct.ι T l) (biproduct.π T l),
    twist_biproduct_π T T' w hε hε' l (hw l), biproduct.ι_π_self]

end Twist

end Weighted

section InductionTwist

variable [Preadditive C] [MonoidalPreadditive C] {k : Type*} [Field k] [Linear k C]
  [MonoidalLinear k C]
variable {ι : Type w} [Fintype ι] {X : ι → C} (X' : ι → C) [∀ i, ExactPairing (X i) (X' i)]
  [∀ i, ExactPairing (X' i) (X i)]

/-- The decomposition obtained from a decomposition of an object with a two-sided dual by
applying the double mate to all inclusions and projections. -/
def twistedDecomposition {Z : C} (D : Decomposition X Z) (Z' : C) [ExactPairing Z Z']
    [ExactPairing Z' Z] : Decomposition X Z where
  n := D.n
  idx := D.idx
  ι j := SquaredNorm.twist (X (D.idx j)) (X' (D.idx j)) Z Z' (D.ι j)
  π j := SquaredNorm.twist Z Z' (X (D.idx j)) (X' (D.idx j)) (D.π j)
  ι_π j := by
    rw [← SquaredNorm.twist_comp, D.ι_π, SquaredNorm.twist_id]
  ι_π_ne j j' hj := by
    rw [← SquaredNorm.twist_comp, D.ι_π_ne j j' hj, SquaredNorm.twist_zero]
  total := by
    have h : ∀ j, SquaredNorm.twist Z Z' (X (D.idx j)) (X' (D.idx j)) (D.π j) ≫
        SquaredNorm.twist (X (D.idx j)) (X' (D.idx j)) Z Z' (D.ι j) =
        SquaredNorm.twist Z Z' Z Z' (D.π j ≫ D.ι j) := fun j =>
      (SquaredNorm.twist_comp Z Z' (X (D.idx j)) (X' (D.idx j)) Z Z' (D.π j) (D.ι j)).symm
    rw [Finset.sum_congr rfl fun j _ => h j, ← SquaredNorm.twist_sum, D.total,
      SquaredNorm.twist_id]

variable (V V' : C) [ExactPairing V V'] [ExactPairing V' V] [HasBiproduct (summand X X' V)]
  [HasBiproduct (summand X X' V')] (h : IsSplitSemisimple k X) (w : ι → k)

attribute [local instance] summandPairing

variable [ExactPairing (indObj X X' V) (indObj X X' V')]
  [ExactPairing (indObj X X' V') (indObj X X' V)]
  (hε : ε_ (indObj X X' V) (indObj X X' V') = biprodEv (summand X X' V) (summand X X' V') w)
  (hε' : ε_ (indObj X X' V') (indObj X X' V) = biprodEv (summand X X' V') (summand X X' V) w)
  (hw : ∀ l, w l ≠ 0)

include hε hε' hw

/-- The canonical morphism of the coend attached to an object with a two-sided dual is fixed
by the double mate, for two-sided pairings of the induced objects with the weighted
evaluations. -/
theorem twist_iota (Z Z' : C) [ExactPairing Z Z'] [ExactPairing Z' Z] :
    SquaredNorm.twist (Z' ⊗ V ⊗ Z) (Z' ⊗ V' ⊗ Z) (indObj X X' V) (indObj X X' V')
      (iota X' V h Z Z') = iota X' V h Z Z' := by
  obtain ⟨D⟩ := h.decomp Z
  conv_lhs => rw [iota_eq_iotaOf X' V h D]
  conv_rhs => rw [iota_eq_iotaOf X' V h (twistedDecomposition X' D Z')]
  unfold iotaOf
  rw [SquaredNorm.twist_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [SquaredNorm.twist_comp (Z' ⊗ V ⊗ Z) (Z' ⊗ V' ⊗ Z) (X' (D.idx j) ⊗ V ⊗ X (D.idx j))
    (X' (D.idx j) ⊗ V' ⊗ X (D.idx j)) (indObj X X' V) (indObj X X' V'), twist_dmap,
    twist_biproduct_ι (summand X X' V) (summand X X' V') w hε hε' (D.idx j) (hw _)]
  rfl

/-- The unit of the induction is fixed by the double mate, for two-sided pairings of the
induced objects with the weighted evaluations. -/
theorem twist_inductionUnit :
    SquaredNorm.twist V V' (indObj X X' V) (indObj X X' V') (inductionUnit X' V h) =
      inductionUnit X' V h := by
  unfold inductionUnit
  rw [← Category.assoc, SquaredNorm.twist_comp V V' (𝟙_ C ⊗ V ⊗ 𝟙_ C) (𝟙_ C ⊗ V' ⊗ 𝟙_ C)
    (indObj X X' V) (indObj X X' V'), twist_unitInsertion,
    twist_iota X' V V' h w hε hε' hw (𝟙_ C) (𝟙_ C)]

omit h in
/-- The right trace of the identity of the induced object, for two-sided pairings with the
weighted evaluations: the right dimension of `V` times the sum of the products of the left and
right dimensions of the members of the family. -/
theorem rightTrace_id_indObj (dL dR : ι → k) (dV : k)
    (hL : ∀ l, leftTrace (X l) (X' l) (𝟙 _) = dL l • 𝟙 _)
    (hR : ∀ l, rightTrace (X l) (X' l) (𝟙 _) = dR l • 𝟙 _)
    (hV : rightTrace V V' (𝟙 V) = dV • 𝟙 _) :
    rightTrace (indObj X X' V) (indObj X X' V') (𝟙 _) = (dV * ∑ l, dL l * dR l) • 𝟙 _ := by
  rw [rightTrace_id_biproduct (summand X X' V) (summand X X' V') w hε hε' hw,
    Finset.sum_congr rfl fun l _ => rightTrace_id_summand V V' (X l) (X' l) (hL l) hV (hR l),
    ← Finset.sum_smul]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

end InductionTwist

end CenterInduction
