/-
The dual of an induced object of the Drinfeld centre.
-/
import Canon.Lemmas.Center.InductionPairing
import Canon.Lemmas.DrinfeldCenter.Dual
import Canon.Lemmas.DrinfeldCenter.Forget

/-!
# The dual of an induced object

Let `X` be a finite split semisimple family of a rigid linear monoidal category `C`
(`CenterInduction.IsSplitSemisimple`) whose members have two-sided duals `X' i` and nonzero
right dimensions `dR i`: the right trace of the identity of `X i` is `dR i`. For a right dual
`V'` of `V` this file shows that the induction of `V'` to the Drinfeld centre is a right dual of
the induction of `V`. No pivotal structure is assumed.

* `pairing_eq_zero`, `pairing_eq_smul`, `capRed_tensorHom_rightMate`: pairings of a member of
  the family with the dual of a member are multiples of the evaluation, and the multiple is
  read off from a right trace.
* `crossPair`: the object `U` moved across a pair of summands; `crossPair_dmap_inj` and its
  variants evaluate it on the elementary morphisms of which the canonical morphisms of the
  coend are sums.
* `sigma_sigma_biprodEv`: the weighted evaluation `biprodEv` of `⨁ᵢ X' i ⊗ V' ⊗ X i` with
  `⨁ᵢ X' i ⊗ V ⊗ X i`, with weights `(dR i)⁻¹`, commutes with the half-braidings `sigma`.
* `eq_rotate_of_evaluation_comm`, `coevaluation_comm_of_evaluation_comm`: a family that
  commutes with the evaluation of a pairing is the bent inverse half-braiding, so it commutes
  with the coevaluation.
* `inductionCenter`, `inductionEvaluation`, `inductionCoevaluation`, `inductionPairing`: the
  induction as an object of `TensorCat.DrinfeldCenter C`, and the exact pairing of the
  inductions of `V` and `V'` in the centre.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Pivotal
open CategoryTheory.Semisimple

universe v u w

namespace CenterInduction

open TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Forms

variable [Preadditive C] [MonoidalPreadditive C] {k : Type*} [Field k] [Linear k C]
  [MonoidalLinear k C]

/-- Two scalars that act in the same way on the identity of the unit object act in the same way
on every morphism. -/
theorem smul_eq_smul_of_unit {a b : k} (hab : a • 𝟙 (𝟙_ C) = b • 𝟙 (𝟙_ C)) {A B : C}
    (f : A ⟶ B) : a • f = b • f := by
  have hA : a • 𝟙 A = b • 𝟙 A := by
    have := congrArg (fun t => (λ_ A).inv ≫ t ▷ A ≫ (λ_ A).hom) hab
    simpa using this
  calc a • f = (a • 𝟙 A) ≫ f := by rw [Linear.smul_comp, Category.id_comp]
    _ = (b • 𝟙 A) ≫ f := by rw [hA]
    _ = b • f := by rw [Linear.smul_comp, Category.id_comp]

omit [Preadditive C] [MonoidalPreadditive C] in
/-- A pairing of `A` with `B'` is the evaluation of a left dual pair `(B', B)` composed with a
morphism `A ⟶ B`. -/
theorem exists_whiskerRight_comp_evaluation {A B B' : C} [ExactPairing B' B]
    (m : A ⊗ B' ⟶ 𝟙_ C) : ∃ f : A ⟶ B, m = f ▷ B' ≫ ε_ B' B := by
  refine ⟨(ρ_ A).inv ≫ A ◁ η_ B' B ≫ (α_ A B' B).inv ≫ m ▷ B ≫ (λ_ B).hom, ?_⟩
  calc m = 𝟙 _ ⊗≫ m ▷ 𝟙_ C ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ A ◁ (η_ B' B ▷ B' ⊗≫ B' ◁ ε_ B' B) ⊗≫ m ⊗≫ 𝟙 _ := by
      rw [ExactPairing.evaluation_coevaluation'']; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ η_ B' B ▷ B' ⊗≫ ((A ⊗ B') ◁ ε_ B' B ≫ m ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ A ◁ η_ B' B ▷ B' ⊗≫ (m ▷ (B ⊗ B') ≫ 𝟙_ C ◁ ε_ B' B) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = _ := by monoidal

variable {ι : Type w} {X : ι → C} (X' : ι → C) [∀ i, ExactPairing (X' i) (X i)]
  (h : IsSplitSemisimple k X)

include h

omit [MonoidalLinear k C] in
/-- There is no nonzero pairing of a member of the family with the dual of another member. -/
theorem pairing_eq_zero {i j : ι} (hij : i ≠ j) (m : X i ⊗ X' j ⟶ 𝟙_ C) : m = 0 := by
  obtain ⟨f, rfl⟩ := exists_whiskerRight_comp_evaluation (B := X j) m
  rw [h.orth.eq_zero hij f, MonoidalPreadditive.zero_whiskerRight, zero_comp]

/-- Every pairing of a member of the family with its dual is a multiple of the evaluation. -/
theorem pairing_eq_smul (i : ι) (m : X i ⊗ X' i ⟶ 𝟙_ C) : ∃ c : k, m = c • ε_ (X' i) (X i) := by
  obtain ⟨f, rfl⟩ := exists_whiskerRight_comp_evaluation (B := X i) m
  obtain ⟨c, rfl⟩ := h.scalar i f
  exact ⟨c, by rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, id_whiskerRight,
    Category.id_comp]⟩

variable [∀ i, ExactPairing (X i) (X' i)] (dR : ι → k)
  (hR : ∀ l, rightTrace (X l) (X' l) (𝟙 _) = dR l • 𝟙 _) (hdR : ∀ l, dR l ≠ 0)

include hR hdR

/-- The pairing of `X i` with its dual obtained from `p : X i ⊗ U ⟶ X l` and the mate of
`q : X l ⟶ X i ⊗ U` by inserting a coevaluation of `U`, when `q ≫ p` is the scalar `e`: it is
the evaluation times `e` and the quotient of the right dimensions of `X l` and `X i`. -/
theorem capRed_tensorHom_rightMate (U U' : C) [ExactPairing U U'] (i l : ι) (p : X i ⊗ U ⟶ X l)
    (q : X l ⟶ X i ⊗ U) (e : k) (hqp : q ≫ p = e • 𝟙 _) :
    capRed U U' ((p ⊗ₘ rightMate (X l) (X' l) (X i ⊗ U) (U' ⊗ X' i) q) ≫ ε_ (X' l) (X l)) =
      (e * dR l * (dR i)⁻¹) • ε_ (X' i) (X i) := by
  obtain ⟨c, hc⟩ := pairing_eq_smul X' h i
    (capRed U U' ((p ⊗ₘ rightMate (X l) (X' l) (X i ⊗ U) (U' ⊗ X' i) q) ≫ ε_ (X' l) (X l)))
  have key := coevaluation_capRed U U' (X i) (X' i) (X l) (X' l) p q
  have hi : η_ (X i) (X' i) ≫ ε_ (X' i) (X i) = dR i • 𝟙 _ := by
    rw [← hR i]; simp [rightTrace]
  rw [hc, Linear.comp_smul, hi, hqp, rightTrace_smul, hR l, smul_smul, smul_smul] at key
  rw [hc]
  have h2 := smul_eq_smul_of_unit key (ε_ (X' i) (X i))
  calc c • ε_ (X' i) (X i) = (dR i)⁻¹ • (c * dR i) • ε_ (X' i) (X i) := by
        rw [smul_smul, ← mul_assoc, mul_comm _ c, mul_assoc, inv_mul_cancel₀ (hdR i), mul_one]
    _ = _ := by rw [h2, smul_smul]; congr 1; ring

end Forms

section Cross

variable (V V' : C) (U U' : C) [ExactPairing U U']

/-- Move `U` across both factors of `(A' ⊗ V' ⊗ Z) ⊗ (B' ⊗ V ⊗ W)` by two coevaluations of `U`
and then apply a morphism `m`. -/
def crossPair {A' Z B' W T : C}
    (m : ((U' ⊗ A') ⊗ V' ⊗ (Z ⊗ U)) ⊗ ((U' ⊗ B') ⊗ V ⊗ (W ⊗ U)) ⟶ T) :
    ((A' ⊗ V' ⊗ Z) ⊗ (B' ⊗ V ⊗ W)) ⊗ U ⟶ U ⊗ T :=
  (α_ (A' ⊗ V' ⊗ Z) (B' ⊗ V ⊗ W) U).hom ≫ (A' ⊗ V' ⊗ Z) ◁ pushR V U U' B' W U ≫
    (α_ (A' ⊗ V' ⊗ Z) U _).inv ≫ pushR V' U U' A' Z U ▷ _ ≫ (α_ U _ _).hom ≫ U ◁ m

variable [Preadditive C] [MonoidalPreadditive C]

/-- `crossPair` of zero is zero. -/
@[simp]
theorem crossPair_zero {A' Z B' W T : C} :
    crossPair V V' U U' (0 : ((U' ⊗ A') ⊗ V' ⊗ (Z ⊗ U)) ⊗ ((U' ⊗ B') ⊗ V ⊗ (W ⊗ U)) ⟶ T) = 0 := by
  simp [crossPair]

/-- `crossPair` is additive. -/
theorem crossPair_add {A' Z B' W T : C}
    (m m' : ((U' ⊗ A') ⊗ V' ⊗ (Z ⊗ U)) ⊗ ((U' ⊗ B') ⊗ V ⊗ (W ⊗ U)) ⟶ T) :
    crossPair V V' U U' (m + m') = crossPair V V' U U' m + crossPair V V' U U' m' := by
  simp [crossPair]

/-- `crossPair` commutes with finite sums. -/
theorem crossPair_sum {A' Z B' W T : C} {J : Type*} (s : Finset J)
    (m : J → (((U' ⊗ A') ⊗ V' ⊗ (Z ⊗ U)) ⊗ ((U' ⊗ B') ⊗ V ⊗ (W ⊗ U)) ⟶ T)) :
    crossPair V V' U U' (∑ j ∈ s, m j) = ∑ j ∈ s, crossPair V V' U U' (m j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, crossPair_add, ih]

variable {k : Type*} [Semiring k] [Linear k C] [MonoidalLinear k C]

/-- `crossPair` commutes with scalars. -/
theorem crossPair_smul {A' Z B' W T : C} (c : k)
    (m : ((U' ⊗ A') ⊗ V' ⊗ (Z ⊗ U)) ⊗ ((U' ⊗ B') ⊗ V ⊗ (W ⊗ U)) ⟶ T) :
    crossPair V V' U U' (c • m) = c • crossPair V V' U U' m := by
  simp [crossPair]

end Cross

section Central

variable [Preadditive C] [MonoidalPreadditive C] {k : Type*} [Field k] [Linear k C]
  [MonoidalLinear k C]
variable {ι : Type w} [Fintype ι] {X : ι → C} (X' : ι → C) [∀ i, ExactPairing (X i) (X' i)]
  [∀ i, ExactPairing (X' i) (X i)]
variable (V V' : C) [ExactPairing V V'] [HasBiproduct (summand X X' V)]
  [HasBiproduct (summand X X' V')]

attribute [local instance] summandPairing

omit [MonoidalLinear k C] in
/-- The weighted evaluation on a pair of elementary morphisms into summands with the same
index. -/
theorem dmap_inj_tensor_biprodEv (w : ι → k) {Z' Z W' W : C} (l : ι) (a : Z' ⟶ X' l)
    (b : Z ⟶ X l) (a' : W' ⟶ X' l) (b' : W ⟶ X l) :
    ((dmap V' a b ≫ inj X X' V' l) ⊗ₘ (dmap V a' b' ≫ inj X X' V l)) ≫
        biprodEv (summand X X' V) (summand X X' V') w =
      w l • (capMid V V' Z' W ((b ⊗ₘ a') ≫ ε_ (X' l) (X l)) ≫ (a ⊗ₘ b') ≫ ε_ (X l) (X' l)) := by
  rw [ι_tensor_ι_biprodEv (summand X X' V) (summand X X' V') w l, summandPairing_evaluation,
    ← Category.assoc, capMid_natural, Category.assoc]

variable (U U' : C) [ExactPairing U U']

/-- Moving `U` across the weighted evaluation of a pair of elementary morphisms into summands
with the same index. -/
theorem crossPair_dmap_inj (w : ι → k) (i j l : ι) (a : U' ⊗ X' i ⟶ X' l) (p : X i ⊗ U ⟶ X l)
    (a' : U' ⊗ X' j ⟶ X' l) (b' : X j ⊗ U ⟶ X l) :
    crossPair V V' U U' (((dmap V' a p ≫ inj X X' V' l) ⊗ₘ (dmap V a' b' ≫ inj X X' V l)) ≫
        biprodEv (summand X X' V) (summand X X' V') w) =
      w l • (capMid V V' (X' i) (X j) (capRed U U' ((p ⊗ₘ a') ≫ ε_ (X' l) (X l))) ▷ U ≫
        capOut U U' ((a ⊗ₘ b') ≫ ε_ (X l) (X' l))) := by
  rw [dmap_inj_tensor_biprodEv, crossPair_smul]
  congr 1
  exact pushR_pushR_capMid U U' V V' _ _

variable (h : IsSplitSemisimple k X)

include h in
/-- Moving `U` across the weighted evaluation of a pair of elementary morphisms that start in
summands with different indices gives zero. -/
theorem crossPair_dmap_inj_of_ne (w : ι → k) {i j : ι} (hij : i ≠ j) (l₁ l₂ : ι)
    (a : U' ⊗ X' i ⟶ X' l₁) (p : X i ⊗ U ⟶ X l₁) (a' : U' ⊗ X' j ⟶ X' l₂)
    (b' : X j ⊗ U ⟶ X l₂) :
    crossPair V V' U U' (((dmap V' a p ≫ inj X X' V' l₁) ⊗ₘ (dmap V a' b' ≫ inj X X' V l₂)) ≫
        biprodEv (summand X X' V) (summand X X' V') w) = 0 := by
  by_cases hl : l₁ = l₂
  · subst hl
    rw [crossPair_dmap_inj, pairing_eq_zero X' h hij (capRed U U' _), capMid_zero,
      MonoidalPreadditive.zero_whiskerRight, zero_comp, smul_zero]
  · rw [ι_tensor_ι_biprodEv_ne (summand X X' V) (summand X X' V') w hl, crossPair_zero]

variable (dR : ι → k) (hR : ∀ l, rightTrace (X l) (X' l) (𝟙 _) = dR l • 𝟙 _)
  (hdR : ∀ l, dR l ≠ 0)

include h hR hdR

/-- Moving `U` across the weighted evaluation of the elementary morphisms built from `p` and
from the mate of `q` gives zero when `q ≫ p = 0`. -/
theorem crossPair_dmap_inj_of_comp_eq_zero (w : ι → k) (i l₁ l₂ : ι) (a : U' ⊗ X' i ⟶ X' l₁)
    (p : X i ⊗ U ⟶ X l₁) (q : X l₂ ⟶ X i ⊗ U) (b' : X i ⊗ U ⟶ X l₂) (hqp : q ≫ p = 0) :
    crossPair V V' U U' (((dmap V' a p ≫ inj X X' V' l₁) ⊗ₘ
        (dmap V (rightMate (X l₂) (X' l₂) (X i ⊗ U) (U' ⊗ X' i) q) b' ≫ inj X X' V l₂)) ≫
          biprodEv (summand X X' V) (summand X X' V') w) = 0 := by
  by_cases hl : l₁ = l₂
  · subst hl
    rw [crossPair_dmap_inj, capRed_tensorHom_rightMate X' h dR hR hdR U U' i l₁ p q 0
      (by rw [hqp, zero_smul]), zero_mul, zero_mul, zero_smul, capMid_zero,
      MonoidalPreadditive.zero_whiskerRight, zero_comp, smul_zero]
  · rw [ι_tensor_ι_biprodEv_ne (summand X X' V) (summand X X' V') w hl, crossPair_zero]

/-- Moving `U` across the weighted evaluation of the elementary morphisms built from `p` and
from the mate of `q` when `q ≫ p = 𝟙`. -/
theorem crossPair_dmap_inj_of_comp_eq_id (w : ι → k) (i l : ι) (a : U' ⊗ X' i ⟶ X' l)
    (p : X i ⊗ U ⟶ X l) (q : X l ⟶ X i ⊗ U) (b' : X i ⊗ U ⟶ X l) (hqp : q ≫ p = 𝟙 _) :
    crossPair V V' U U' (((dmap V' a p ≫ inj X X' V' l) ⊗ₘ
        (dmap V (rightMate (X l) (X' l) (X i ⊗ U) (U' ⊗ X' i) q) b' ≫ inj X X' V l)) ≫
          biprodEv (summand X X' V) (summand X X' V') w) =
      (w l * dR l * (dR i)⁻¹) • (capMid V V' (X' i) (X i) (ε_ (X' i) (X i)) ▷ U ≫
        capOut U U' ((a ⊗ₘ b') ≫ ε_ (X l) (X' l))) := by
  rw [crossPair_dmap_inj, capRed_tensorHom_rightMate X' h dR hR hdR U U' i l p q 1
    (by rw [hqp, one_smul]), one_mul, capMid_smul, MonoidalLinear.smul_whiskerRight,
    Linear.smul_comp, smul_smul, mul_assoc]

end Central

section Evaluation

variable [Preadditive C] [MonoidalPreadditive C] {k : Type*} [Field k] [Linear k C]
  [MonoidalLinear k C]
variable {ι : Type w} [Fintype ι] {X : ι → C} (X' : ι → C) [∀ i, ExactPairing (X i) (X' i)]
  [∀ i, ExactPairing (X' i) (X i)]
variable (V V' : C) [ExactPairing V V'] [HasBiproduct (summand X X' V)]
  [HasBiproduct (summand X X' V')]

omit [∀ i, ExactPairing (X i) (X' i)] [∀ i, ExactPairing (X' i) (X i)] [ExactPairing V V']
  [Field k] [Linear k C] [MonoidalLinear k C] in
/-- Two morphisms out of `(indObj X X' V' ⊗ indObj X X' V) ⊗ U` that agree on all pairs of
summands are equal. -/
theorem indObj_tensor_indObj_hom_ext {U T : C}
    {f g : (indObj X X' V' ⊗ indObj X X' V) ⊗ U ⟶ T}
    (hfg : ∀ i j, (inj X X' V' i ⊗ₘ inj X X' V j) ▷ U ≫ f =
      (inj X X' V' i ⊗ₘ inj X X' V j) ▷ U ≫ g) : f = g := by
  refine map_indObj_hom_ext X' V (tensorLeft (indObj X X' V') ⋙ tensorRight U) fun j => ?_
  refine map_indObj_hom_ext X' V' (tensorRight (summand X X' V j) ⋙ tensorRight U) fun i => ?_
  have := hfg i j
  rw [tensorHom_def, comp_whiskerRight, Category.assoc, Category.assoc] at this
  exact this

variable (h : IsSplitSemisimple k X) (U U' : C) [ExactPairing U U']

omit [∀ i, ExactPairing (X' i) (X i)] [ExactPairing V V'] in
/-- The half-braidings of the two induced objects, restricted to a pair of summands: `U` moves
across both summands and the canonical morphisms of `X i ⊗ U` and `X j ⊗ U` appear. -/
theorem inj_tensor_inj_sigma_sigma {T : C} (i j : ι) (m : indObj X X' V' ⊗ indObj X X' V ⟶ T) :
    (inj X X' V' i ⊗ₘ inj X X' V j) ▷ U ≫ (α_ (indObj X X' V') (indObj X X' V) U).hom ≫
        indObj X X' V' ◁ sigma X' V h U U' ≫ (α_ (indObj X X' V') U (indObj X X' V)).inv ≫
          sigma X' V' h U U' ▷ indObj X X' V ≫ (α_ U (indObj X X' V') (indObj X X' V)).hom ≫
            U ◁ m =
      crossPair V V' U U' ((iota X' V' h (X i ⊗ U) (U' ⊗ X' i) ⊗ₘ
        iota X' V h (X j ⊗ U) (U' ⊗ X' j)) ≫ m) := by
  have f1 : inj X X' V j ▷ U ≫ sigma X' V h U U' =
      pushR V U U' (X' j) (X j) U ≫ U ◁ iota X' V h (X j ⊗ U) (U' ⊗ X' j) := by
    rw [← iota_family X' V h j, iota_whiskerRight_sigma, braidComp]
  have f2 : inj X X' V' i ▷ U ≫ sigma X' V' h U U' =
      pushR V' U U' (X' i) (X i) U ≫ U ◁ iota X' V' h (X i ⊗ U) (U' ⊗ X' i) := by
    rw [← iota_family X' V' h i, iota_whiskerRight_sigma, braidComp]
  dsimp only [crossPair]
  rw [tensorHom_def', tensorHom_def']
  calc
    _ = (α_ _ _ U).hom ≫ summand X X' V' i ◁ (inj X X' V j ▷ U) ≫
          (inj X X' V' i ▷ (indObj X X' V ⊗ U) ≫ indObj X X' V' ◁ sigma X' V h U U') ≫
            (α_ _ U _).inv ≫ sigma X' V' h U U' ▷ indObj X X' V ≫ (α_ U _ _).hom ≫ U ◁ m := by
      monoidal
    _ = (α_ _ _ U).hom ≫ summand X X' V' i ◁ (inj X X' V j ▷ U ≫ sigma X' V h U U') ≫
          (α_ _ U _).inv ≫ (inj X X' V' i ▷ U ≫ sigma X' V' h U U') ▷ indObj X X' V ≫
            (α_ U _ _).hom ≫ U ◁ m := by
      rw [← whisker_exchange]; monoidal
    _ = (α_ _ _ U).hom ≫ summand X X' V' i ◁ pushR V U U' (X' j) (X j) U ≫ (α_ _ U _).inv ≫
          ((summand X X' V' i ⊗ U) ◁ iota X' V h (X j ⊗ U) (U' ⊗ X' j) ≫
            pushR V' U U' (X' i) (X i) U ▷ indObj X X' V) ≫
              (U ◁ iota X' V' h (X i ⊗ U) (U' ⊗ X' i)) ▷ indObj X X' V ≫
                (α_ U _ _).hom ≫ U ◁ m := by
      rw [f1, f2]; monoidal
    _ = _ := by
      rw [whisker_exchange]; monoidal

variable (dR : ι → k) (hR : ∀ l, rightTrace (X l) (X' l) (𝟙 _) = dR l • 𝟙 _)
  (hdR : ∀ l, dR l ≠ 0)

attribute [local instance] summandPairing

include hR hdR in
/-- **The evaluation of the induced objects is central.** The weighted evaluation of
`⨁ᵢ X' i ⊗ V' ⊗ X i` with `⨁ᵢ X' i ⊗ V ⊗ X i`, the `i`-th weight being the inverse of the right
dimension of `X i`, commutes with the half-braidings `sigma` of the two induced objects. -/
theorem sigma_sigma_biprodEv :
    (α_ (indObj X X' V') (indObj X X' V) U).hom ≫ indObj X X' V' ◁ sigma X' V h U U' ≫
        (α_ (indObj X X' V') U (indObj X X' V)).inv ≫ sigma X' V' h U U' ▷ indObj X X' V ≫
          (α_ U (indObj X X' V') (indObj X X' V)).hom ≫
            U ◁ biprodEv (summand X X' V) (summand X X' V') (fun l => (dR l)⁻¹) =
      biprodEv (summand X X' V) (summand X X' V') (fun l => (dR l)⁻¹) ▷ U ≫ (λ_ U).hom ≫
        (ρ_ U).inv := by
  classical
  apply indObj_tensor_indObj_hom_ext X' V V'
  intro i j
  rw [inj_tensor_inj_sigma_sigma X' V V' h U U' i j, ← comp_whiskerRight_assoc]
  by_cases hij : i = j
  · subst hij
    obtain ⟨D⟩ := h.decomp (X i ⊗ U)
    have hs : ∀ s, crossPair V V' U U'
        (((dmap V' (rightMate (X (D.idx s)) (X' (D.idx s)) (X i ⊗ U) (U' ⊗ X' i) (D.ι s)) (D.π s) ≫
          inj X X' V' (D.idx s)) ⊗ₘ
            ∑ t, dmap V (rightMate (X (D.idx t)) (X' (D.idx t)) (X i ⊗ U) (U' ⊗ X' i) (D.ι t))
              (D.π t) ≫ inj X X' V (D.idx t)) ≫
          biprodEv (summand X X' V) (summand X X' V') (fun l => (dR l)⁻¹)) =
        (dR i)⁻¹ • (capMid V V' (X' i) (X i) (ε_ (X' i) (X i)) ▷ U ≫
          capOut U U' ((U' ⊗ X' i) ◁ (D.π s ≫ D.ι s) ≫ ε_ (X i ⊗ U) (U' ⊗ X' i))) := by
      intro s
      rw [tensor_sum, Preadditive.sum_comp, crossPair_sum, Finset.sum_eq_single s]
      · rw [crossPair_dmap_inj_of_comp_eq_id X' V V' U U' h dR hR hdR _ i (D.idx s) _ (D.π s)
          (D.ι s) (D.π s) (D.ι_π s), inv_mul_cancel₀ (hdR _), one_mul, tensorHom_def',
          Category.assoc, rightMate_evaluation, ← Category.assoc,
          ← MonoidalCategory.whiskerLeft_comp]
      · intro t _ hts
        exact crossPair_dmap_inj_of_comp_eq_zero X' V V' U U' h dR hR hdR _ i _ _ _ (D.π s)
          (D.ι t) (D.π t) (D.ι_π_ne t s hts)
      · intro hs
        exact absurd (Finset.mem_univ s) hs
    have hr : (inj X X' V' i ⊗ₘ inj X X' V i) ≫
        biprodEv (summand X X' V) (summand X X' V') (fun l => (dR l)⁻¹) =
          (dR i)⁻¹ • (capMid V V' (X' i) (X i) (ε_ (X' i) (X i)) ≫ ε_ (X i) (X' i)) := by
      have := ι_tensor_ι_biprodEv (summand X X' V) (summand X X' V') (fun l => (dR l)⁻¹) i
        (𝟙 _) (𝟙 _)
      rw [Category.id_comp, Category.id_comp, tensorHom_id, id_whiskerRight, Category.id_comp,
        summandPairing_evaluation] at this
      exact this
    rw [iota_eq_iotaOf X' V' h D, iota_eq_iotaOf X' V h D]
    unfold iotaOf
    rw [sum_tensor, Preadditive.sum_comp, crossPair_sum, Finset.sum_congr rfl fun s _ => hs s,
      ← Finset.smul_sum, ← Preadditive.comp_sum, ← capOut_sum, ← Preadditive.sum_comp,
      ← whiskerLeft_sum, D.total, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      capOut_tensor_evaluation, hr, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      comp_whiskerRight, Category.assoc]
  · obtain ⟨D⟩ := h.decomp (X i ⊗ U)
    obtain ⟨E⟩ := h.decomp (X j ⊗ U)
    have hz : crossPair V V' U U' ((iotaOf X' V' D (U' ⊗ X' i) ⊗ₘ iotaOf X' V E (U' ⊗ X' j)) ≫
        biprodEv (summand X X' V) (summand X X' V') (fun l => (dR l)⁻¹)) = 0 := by
      unfold iotaOf
      rw [sum_tensor, Preadditive.sum_comp, crossPair_sum]
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [tensor_sum, Preadditive.sum_comp, crossPair_sum]
      refine Finset.sum_eq_zero fun t _ => ?_
      exact crossPair_dmap_inj_of_ne X' V V' U U' h _ hij _ _ _ _ _ _
    have hr : (inj X X' V' i ⊗ₘ inj X X' V j) ≫
        biprodEv (summand X X' V) (summand X X' V') (fun l => (dR l)⁻¹) = 0 := by
      have := ι_tensor_ι_biprodEv_ne (summand X X' V) (summand X X' V') (fun l => (dR l)⁻¹) hij
        (𝟙 _) (𝟙 _)
      rwa [Category.id_comp, Category.id_comp] at this
    rw [iota_eq_iotaOf X' V' h D, iota_eq_iotaOf X' V h E, hz, hr,
      MonoidalPreadditive.zero_whiskerRight, zero_comp]

end Evaluation

section Rotate

open ExactPairing

/-- A morphism `g : B ⊗ U ⟶ U ⊗ B` which, together with a half-braiding of `A`, commutes with
the evaluation of a pairing of `A` with `B` is the inverse half-braiding of `A` bent along the
pairing. -/
theorem eq_rotate_of_evaluation_comm {A B : C} [ExactPairing A B] (b : HalfBraiding A) (U : C)
    (g : B ⊗ U ⟶ U ⊗ B)
    (hg : (α_ B A U).hom ≫ B ◁ (b.β U).hom ≫ (α_ B U A).inv ≫ g ▷ A ≫ (α_ U B A).hom ≫
      U ◁ ε_ A B = ε_ A B ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv) :
    g = rotate A B (b.β U).inv := by
  have star : g ▷ A ≫ (α_ U B A).hom ≫ U ◁ ε_ A B =
      (α_ B U A).hom ≫ B ◁ (b.β U).inv ≫ (α_ B A U).inv ≫ ε_ A B ▷ U ≫ (λ_ U).hom ≫
        (ρ_ U).inv := by
    rw [← hg]
    simp
  rw [rotate_eq]
  calc g = 𝟙 _ ⊗≫ g ⊗≫ U ◁ (B ◁ η_ A B ⊗≫ ε_ A B ▷ B) ⊗≫ 𝟙 _ := by
        rw [coevaluation_evaluation'']; monoidal
    _ = 𝟙 _ ⊗≫ (g ▷ 𝟙_ C ≫ (U ⊗ B) ◁ η_ A B) ⊗≫ U ◁ ε_ A B ▷ B ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((B ⊗ U) ◁ η_ A B ≫ g ▷ (A ⊗ B)) ⊗≫ U ◁ ε_ A B ▷ B ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (B ⊗ U) ◁ η_ A B ⊗≫ (g ▷ A ≫ (α_ U B A).hom ≫ U ◁ ε_ A B) ▷ B ⊗≫ 𝟙 _ := by
        monoidal
    _ = _ := by rw [star]; monoidal

/-- If a morphism `g : B ⊗ U ⟶ U ⊗ B` and a half-braiding of `A` commute with the evaluation of
a pairing of `A` with `B`, they commute with its coevaluation. -/
theorem coevaluation_comm_of_evaluation_comm {A B : C} [ExactPairing A B] (b : HalfBraiding A)
    (U : C) (g : B ⊗ U ⟶ U ⊗ B)
    (hg : (α_ B A U).hom ≫ B ◁ (b.β U).hom ≫ (α_ B U A).inv ≫ g ▷ A ≫ (α_ U B A).hom ≫
      U ◁ ε_ A B = ε_ A B ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv) :
    η_ A B ▷ U ≫ (α_ A B U).hom ≫ A ◁ g ≫ (α_ A U B).inv ≫ (b.β U).hom ▷ B ≫
        (α_ U A B).hom = ((λ_ U).hom ≫ (ρ_ U).inv) ≫ U ◁ η_ A B := by
  rw [eq_rotate_of_evaluation_comm b U g hg]
  exact HalfBraiding.coevaluation_comm b B U

end Rotate

section CenterPairing

variable [Preadditive C] [MonoidalPreadditive C] {k : Type*} [Field k] [Linear k C]
  [MonoidalLinear k C]
variable {ι : Type w} [Fintype ι] {X : ι → C} (X' : ι → C) [∀ i, ExactPairing (X i) (X' i)]
  [∀ i, ExactPairing (X' i) (X i)]
variable (V V' : C) [ExactPairing V V'] [HasBiproduct (summand X X' V)]
  [HasBiproduct (summand X X' V')]
variable (h : IsSplitSemisimple k X) [RigidCategory C]
variable (dR : ι → k) (hR : ∀ l, rightTrace (X l) (X' l) (𝟙 _) = dR l • 𝟙 _)
  (hdR : ∀ l, dR l ≠ 0)

attribute [local instance] summandPairing

omit [∀ i, ExactPairing (X' i) (X i)] [ExactPairing V V'] [HasBiproduct (summand X X' V')] in
/-- The induction of `V` as an object of the Drinfeld centre. -/
noncomputable abbrev inductionCenter : DrinfeldCenter C :=
  induction X' V h

include hR hdR in
/-- The weighted evaluation commutes with the half-braidings of the inductions. -/
theorem biprodEv_comm (U : C) :
    biprodEv (summand X X' V) (summand X X' V') (fun l => (dR l)⁻¹) ▷ U ≫
        (DrinfeldCenter.halfBraiding (𝟙_ (DrinfeldCenter C)) U).hom =
      (DrinfeldCenter.halfBraiding (inductionCenter X' V' h ⊗ inductionCenter X' V h) U).hom ≫
        U ◁ biprodEv (summand X X' V) (summand X X' V') (fun l => (dR l)⁻¹) := by
  change biprodEv (summand X X' V) (summand X X' V') (fun l => (dR l)⁻¹) ▷ U ≫ (λ_ U).hom ≫
      (ρ_ U).inv =
    ((α_ (indObj X X' V') (indObj X X' V) U).hom ≫ indObj X X' V' ◁ sigma X' V h U Uᘁ ≫
      (α_ (indObj X X' V') U (indObj X X' V)).inv ≫ sigma X' V' h U Uᘁ ▷ indObj X X' V ≫
        (α_ U (indObj X X' V') (indObj X X' V)).hom) ≫
      U ◁ biprodEv (summand X X' V) (summand X X' V') (fun l => (dR l)⁻¹)
  simp only [Category.assoc]
  exact (sigma_sigma_biprodEv X' V V' h U Uᘁ dR hR hdR).symm

include hR hdR in
/-- The weighted coevaluation commutes with the half-braidings of the inductions. -/
theorem biprodCoev_comm (U : C) :
    biprodCoev (summand X X' V) (summand X X' V') (fun l => (dR l)⁻¹) ▷ U ≫
        (DrinfeldCenter.halfBraiding (inductionCenter X' V h ⊗ inductionCenter X' V' h) U).hom =
      (DrinfeldCenter.halfBraiding (𝟙_ (DrinfeldCenter C)) U).hom ≫
        U ◁ biprodCoev (summand X X' V) (summand X X' V') (fun l => (dR l)⁻¹) := by
  let _ : ExactPairing (indObj X X' V) (indObj X X' V') :=
    biprodPairing (summand X X' V) (summand X X' V') (fun l => (dR l)⁻¹)
      (fun l => inv_ne_zero (hdR l))
  have key := coevaluation_comm_of_evaluation_comm (A := indObj X X' V) (B := indObj X X' V')
    (induction X' V h).2 U (sigma X' V' h U Uᘁ)
    (sigma_sigma_biprodEv X' V V' h U Uᘁ dR hR hdR)
  change biprodCoev (summand X X' V) (summand X X' V') (fun l => (dR l)⁻¹) ▷ U ≫
      (α_ (indObj X X' V) (indObj X X' V') U).hom ≫ indObj X X' V ◁ sigma X' V' h U Uᘁ ≫
        (α_ (indObj X X' V) U (indObj X X' V')).inv ≫ sigma X' V h U Uᘁ ▷ indObj X X' V' ≫
          (α_ U (indObj X X' V) (indObj X X' V')).hom =
    ((λ_ U).hom ≫ (ρ_ U).inv) ≫
      U ◁ biprodCoev (summand X X' V) (summand X X' V') (fun l => (dR l)⁻¹)
  exact key

/-- The evaluation of the inductions of `V'` and `V`, a morphism of the Drinfeld centre: the
weighted evaluation `biprodEv`, the `i`-th weight being the inverse of the right dimension of
`X i`. -/
noncomputable def inductionEvaluation :
    inductionCenter X' V' h ⊗ inductionCenter X' V h ⟶ 𝟙_ (DrinfeldCenter C) :=
  DrinfeldCenter.homMk (biprodEv (summand X X' V) (summand X X' V') (fun l => (dR l)⁻¹))
    (biprodEv_comm X' V V' h dR hR hdR)

/-- The coevaluation of the inductions of `V` and `V'`, a morphism of the Drinfeld centre: the
weighted coevaluation `biprodCoev`. -/
noncomputable def inductionCoevaluation :
    𝟙_ (DrinfeldCenter C) ⟶ inductionCenter X' V h ⊗ inductionCenter X' V' h :=
  DrinfeldCenter.homMk (biprodCoev (summand X X' V) (summand X X' V') (fun l => (dR l)⁻¹))
    (biprodCoev_comm X' V V' h dR hR hdR)

/-- **The dual of an induced object.** The induction of a right dual `V'` of `V` is a right
dual of the induction of `V` in the Drinfeld centre; the evaluation and the coevaluation are
the weighted ones, the `i`-th weight being the inverse of the right dimension of `X i`. -/
@[instance_reducible]
noncomputable def inductionPairing :
    ExactPairing (inductionCenter X' V h) (inductionCenter X' V' h) where
  coevaluation' := inductionCoevaluation X' V V' h dR hR hdR
  evaluation' := inductionEvaluation X' V V' h dR hR hdR
  coevaluation_evaluation' := DrinfeldCenter.hom_ext (by
    simp only [Functor.map_comp, DrinfeldCenter.forget_map_whiskerLeft,
      DrinfeldCenter.forget_map_whiskerRight, DrinfeldCenter.forget_map_associator_inv,
      DrinfeldCenter.forget_map_rightUnitor_hom, DrinfeldCenter.forget_map_leftUnitor_inv]
    exact biprodEv_biprodCoev (summand X X' V) (summand X X' V') _
      (fun l => inv_ne_zero (hdR l)))
  evaluation_coevaluation' := DrinfeldCenter.hom_ext (by
    simp only [Functor.map_comp, DrinfeldCenter.forget_map_whiskerLeft,
      DrinfeldCenter.forget_map_whiskerRight, DrinfeldCenter.forget_map_associator_hom,
      DrinfeldCenter.forget_map_leftUnitor_hom, DrinfeldCenter.forget_map_rightUnitor_inv]
    exact biprodCoev_biprodEv (summand X X' V) (summand X X' V') _
      (fun l => inv_ne_zero (hdR l)))

end CenterPairing

end CenterInduction
