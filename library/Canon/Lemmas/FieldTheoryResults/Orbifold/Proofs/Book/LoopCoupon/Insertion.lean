/-
Coupons inserted beside the slots of a row, with loops round the slots.
-/
import Canon.Lemmas.LatticeConjectures.Skein.CenterAlgebra.KirbyRing
import Canon.Lemmas.TensorCat.ModularRep

/-!
# Coupons inserted beside slots

A row is an object `X` followed by slots coloured by objects `a j`.  An insertion creates beside
each slot a pair of auxiliary strands coloured `a' j`, puts a loop coloured `b j` round the slot
and the first of them, and applies a coupon `h` to `X` and the second ones, the slots staying
where they are.

In a modular category the sum of the insertions over the loop colours, weighted by the
dimensions, is the coupon when the colours `a'` are those of the slots and zero otherwise.  So
every family of operators, one for each simple colouring of the slots, is a single linear
combination of insertions.

## Main definitions

* `FieldTheoryResults.Orbifold.slotsObj`: the product of the objects at the slots.
* `FieldTheoryResults.Orbifold.insertSlot`, `FieldTheoryResults.Orbifold.insertSlots`: the insertions.

## Main results

* `FieldTheoryResults.Orbifold.sum_insertSlots_self`, `FieldTheoryResults.Orbifold.sum_insertSlots_eq_zero`: the
  weighted sum over the loop colours.
* `FieldTheoryResults.Orbifold.eq_sum_insertSlots`: every family is a combination of insertions.
-/

open CategoryTheory MonoidalCategory TensorCat

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The product of the objects at the slots, nested to the right. -/
@[reducible]
def slotsObj : ∀ {n : ℕ}, (Fin n → C) → C
  | 0, _ => 𝟙_ C
  | _ + 1, a => a 0 ⊗ slotsObj fun j => a j.succ

section Past

variable [BraidedCategory C] {X W : C}

/-- An endomorphism of `X ⊗ W` acting past `P`, which `X` crosses there and back. -/
def pastObj (P : C) (h : X ⊗ W ⟶ X ⊗ W) : X ⊗ (P ⊗ W) ⟶ X ⊗ (P ⊗ W) :=
  (α_ X P W).inv ≫ (β_ X P).hom ▷ W ≫ (α_ P X W).hom ≫ P ◁ h ≫ (α_ P X W).inv ≫
    (β_ X P).inv ▷ W ≫ (α_ X P W).hom

/-- Acting past is natural in the object that is passed. -/
theorem pastObj_naturality {P Q : C} (f : P ⟶ Q) (h : X ⊗ W ⟶ X ⊗ W) :
    X ◁ (f ▷ W) ≫ pastObj Q h = pastObj P h ≫ X ◁ (f ▷ W) := by
  simp only [pastObj, Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    BraidedCategory.braiding_naturality_right, comp_whiskerRight_assoc,
    associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
    BraidedCategory.braiding_inv_naturality_left, comp_whiskerRight_assoc,
    associator_naturality_middle]

/-- Past the unit nothing changes. -/
theorem pastObj_unit (h : X ⊗ W ⟶ X ⊗ W) :
    pastObj (𝟙_ C) h = X ◁ (λ_ W).hom ≫ h ≫ X ◁ (λ_ W).inv := by
  simp [pastObj]

end Past

section Insert

variable [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)

/-- A pair `a'ᘁ`, `a'` created to the right of `a`, with a loop coloured `b` round `a` and the
first of the pair. -/
def encirclePair (b a a' : C) : a ⟶ (a ⊗ (a'ᘁ : C)) ⊗ a' :=
  (ρ_ a).inv ≫ a ◁ @ExactPairing.coevaluation C _ _ (a'ᘁ : C) a' (twistedPairing θ a') ≫
    (α_ a (a'ᘁ : C) a').inv ≫
    @Pivotal.encircle C _ _ _ b (bᘁ : C) _ (twistedPairing θ b) (a ⊗ (a'ᘁ : C)) ▷ a'

/-- The pair to the right of `a` closed. -/
def closePair (a a' : C) : (a ⊗ (a'ᘁ : C)) ⊗ a' ⟶ a :=
  (α_ a (a'ᘁ : C) a').hom ≫ a ◁ ε_ a' (a'ᘁ : C) ≫ (ρ_ a).hom

/-- **The insertion at the first slot**: the pair and the loop, the coupon `h` past the slot and
the encircled strand, and the pair closed. -/
def insertSlot (b a a' : C) {X Y : C} (h : X ⊗ (a' ⊗ Y) ⟶ X ⊗ (a' ⊗ Y)) :
    X ⊗ (a ⊗ Y) ⟶ X ⊗ (a ⊗ Y) :=
  X ◁ (encirclePair θ b a a' ▷ Y ≫ (α_ (a ⊗ (a'ᘁ : C)) a' Y).hom) ≫
    pastObj (a ⊗ (a'ᘁ : C)) h ≫
    X ◁ ((α_ (a ⊗ (a'ᘁ : C)) a' Y).inv ≫ closePair a a' ▷ Y)

/-- **The insertion at all slots**: at the first one, of the insertion at the others beside the
auxiliary strand of the first. -/
def insertSlots : ∀ {n : ℕ}, (Fin n → C) → ∀ (a a' : Fin n → C) {X : C},
    (X ⊗ slotsObj a' ⟶ X ⊗ slotsObj a') → (X ⊗ slotsObj a ⟶ X ⊗ slotsObj a)
  | 0, _, _, _, _, h => h
  | _ + 1, b, a, a', X, h =>
    insertSlot θ (b 0) (a 0) (a' 0) (Y := slotsObj fun j => a j.succ)
      ((α_ X (a' 0) (slotsObj fun j => a j.succ)).inv ≫
        insertSlots (fun j => b j.succ) (fun j => a j.succ) (fun j => a' j.succ)
          ((α_ X (a' 0) (slotsObj fun j => a' j.succ)).hom ≫ h ≫
            (α_ X (a' 0) (slotsObj fun j => a' j.succ)).inv) ≫
        (α_ X (a' 0) (slotsObj fun j => a j.succ)).hom)

end Insert

section Sum

variable {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] [RightRigidCategory C]
  (θ : 𝟭 C ≅ 𝟭 C)

/-- The insertion at a slot is linear in the coupon. -/
theorem insertSlot_sum (b a a' : C) {X Y : C} {ι : Type*} (s : Finset ι) (c : ι → k)
    (h : ι → (X ⊗ (a' ⊗ Y) ⟶ X ⊗ (a' ⊗ Y))) :
    insertSlot θ b a a' (∑ i ∈ s, c i • h i) = ∑ i ∈ s, c i • insertSlot θ b a a' (h i) := by
  simp only [insertSlot, pastObj, Preadditive.comp_sum, Preadditive.sum_comp, whiskerLeft_sum,
    MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.smul_comp]

variable [IsAlgClosed k] [Fintype (SimpleClass C)] {θ}

/-- **The weighted loops at a slot of the auxiliary colour** leave the coupon, times `dim C`
over the dimension of the colour. -/
theorem sum_insertSlot_self (hθ : IsModular k θ) (a : C) [Simple a] {X Y : C}
    (h : X ⊗ (a ⊗ Y) ⟶ X ⊗ (a ⊗ Y)) :
    ∑ b : SimpleClass C, ribbonScalarDim k θ b.out • insertSlot θ b.out a a h =
      (premodularDim k θ / ribbonScalarDim k θ a) • h := by
  let _ := twistedPairing θ a
  have hcut : (ρ_ a).inv ≫ a ◁ η_ (aᘁ : C) a ≫ (α_ a (aᘁ : C) a).inv ≫
      (ε_ (aᘁ : C) a ≫ η_ a (aᘁ : C)) ▷ a = (λ_ a).inv ≫ η_ a (aᘁ : C) ▷ a := by
    rw [comp_whiskerRight, ExactPairing.coevaluation_evaluation_assoc]
    simp
  have hpair : ∑ b : SimpleClass C, ribbonScalarDim k θ b.out • encirclePair θ b.out a a =
      (premodularDim k θ / ribbonScalarDim k θ a) • ((λ_ a).inv ≫ η_ a (aᘁ : C) ▷ a) := by
    simp only [encirclePair, ← Linear.comp_smul, ← MonoidalLinear.smul_whiskerRight,
      ← Preadditive.comp_sum, ← sum_whiskerRight]
    rw [LatticeConjectures.Skein.sum_smul_encircle_tensor_rightDual hθ a]
    simp only [MonoidalLinear.smul_whiskerRight, Linear.comp_smul]
    exact congrArg _ hcut
  have hend : (λ_ (a ⊗ Y)).inv ≫ η_ a (aᘁ : C) ▷ (a ⊗ Y) ≫
      (α_ (a ⊗ (aᘁ : C)) a Y).inv ≫ closePair a a ▷ Y = 𝟙 _ := by
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, closePair,
      ExactPairing.evaluation_coevaluation_assoc]
    simp
  have hsum : ∑ b : SimpleClass C, ribbonScalarDim k θ b.out • insertSlot θ b.out a a h =
      X ◁ ((∑ b : SimpleClass C, ribbonScalarDim k θ b.out • encirclePair θ b.out a a) ▷ Y ≫
          (α_ (a ⊗ (aᘁ : C)) a Y).hom) ≫
        pastObj (a ⊗ (aᘁ : C)) h ≫ X ◁ ((α_ _ _ _).inv ≫ closePair a a ▷ Y) := by
    simp only [insertSlot, sum_whiskerRight, MonoidalLinear.smul_whiskerRight,
      Preadditive.sum_comp, Linear.smul_comp, whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul]
  rw [hsum, hpair]
  simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, MonoidalLinear.whiskerLeft_smul]
  congr 1
  rw [show ((λ_ a).inv ≫ η_ a (aᘁ : C) ▷ a) ▷ Y ≫ (α_ _ a Y).hom =
      (λ_ (a ⊗ Y)).inv ≫ η_ a (aᘁ : C) ▷ (a ⊗ Y) by simp,
    whiskerLeft_comp, Category.assoc, reassoc_of% pastObj_naturality, pastObj_unit]
  simp only [Category.assoc, ← whiskerLeft_comp, hend, whiskerLeft_id, Category.comp_id,
    whiskerLeft_inv_hom_assoc]

/-- **The weighted loops kill other auxiliary colours.** -/
theorem sum_insertSlot_eq_zero (hθ : IsModular k θ) (a a' : C) [Simple a] [Simple a']
    (haa : IsEmpty (a ≅ a')) {X Y : C} (h : X ⊗ (a' ⊗ Y) ⟶ X ⊗ (a' ⊗ Y)) :
    ∑ b : SimpleClass C, ribbonScalarDim k θ b.out • insertSlot θ b.out a a' h = 0 := by
  have hpair : ∑ b : SimpleClass C, ribbonScalarDim k θ b.out • encirclePair θ b.out a a' = 0 := by
    simp only [encirclePair, ← Linear.comp_smul, ← MonoidalLinear.smul_whiskerRight,
      ← Preadditive.comp_sum, ← sum_whiskerRight]
    rw [LatticeConjectures.Skein.sum_smul_encircle_tensor_rightDual_eq_zero hθ a a' haa]
    simp
  have hsum : ∑ b : SimpleClass C, ribbonScalarDim k θ b.out • insertSlot θ b.out a a' h =
      X ◁ ((∑ b : SimpleClass C, ribbonScalarDim k θ b.out • encirclePair θ b.out a a') ▷ Y ≫
          (α_ (a ⊗ (a'ᘁ : C)) a' Y).hom) ≫
        pastObj (a ⊗ (a'ᘁ : C)) h ≫ X ◁ ((α_ _ _ _).inv ≫ closePair a a' ▷ Y) := by
    simp only [insertSlot, sum_whiskerRight, MonoidalLinear.smul_whiskerRight,
      Preadditive.sum_comp, Linear.smul_comp, whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul]
  rw [hsum, hpair]
  simp

/-! ### All slots -/

omit [IsAlgClosed k] [Fintype (SimpleClass C)] in
/-- The insertion at all slots is linear in the coupon. -/
theorem insertSlots_sum (θ : 𝟭 C ≅ 𝟭 C) {ι : Type*} (s : Finset ι) (c : ι → k) :
    ∀ {n : ℕ} (b a a' : Fin n → C) {X : C} (h : ι → (X ⊗ slotsObj a' ⟶ X ⊗ slotsObj a')),
      insertSlots θ b a a' (∑ i ∈ s, c i • h i) = ∑ i ∈ s, c i • insertSlots θ b a a' (h i)
  | 0, _, _, _, _, _ => rfl
  | n + 1, b, a, a', X, h => by
    simp only [insertSlots, Preadditive.comp_sum, Preadditive.sum_comp, Linear.comp_smul,
      Linear.smul_comp]
    rw [insertSlots_sum θ s c]
    simp only [Preadditive.comp_sum, Preadditive.sum_comp, Linear.comp_smul, Linear.smul_comp]
    rw [insertSlot_sum]

omit [IsAlgClosed k] in
/-- The weighted sum over all colours of the loops, the first slot split off. -/
theorem sum_insertSlots_succ {n : ℕ} (a a' : Fin (n + 1) → C) {X : C}
    (h : X ⊗ slotsObj a' ⟶ X ⊗ slotsObj a') :
    ∑ b : Fin (n + 1) → SimpleClass C, (∏ j, ribbonScalarDim k θ (b j).out) •
        insertSlots θ (fun j => (b j).out) a a' h =
      ∑ b₀ : SimpleClass C, ribbonScalarDim k θ b₀.out •
        insertSlot θ b₀.out (a 0) (a' 0) (Y := slotsObj fun j => a j.succ)
          ((α_ X (a' 0) (slotsObj fun j => a j.succ)).inv ≫
            (∑ b : Fin n → SimpleClass C, (∏ j, ribbonScalarDim k θ (b j).out) •
              insertSlots θ (fun j => (b j).out) (fun j => a j.succ) (fun j => a' j.succ)
                ((α_ X (a' 0) (slotsObj fun j => a' j.succ)).hom ≫ h ≫
                  (α_ X (a' 0) (slotsObj fun j => a' j.succ)).inv)) ≫
            (α_ X (a' 0) (slotsObj fun j => a j.succ)).hom) := by
  simp only [Preadditive.comp_sum, Preadditive.sum_comp, Linear.comp_smul, Linear.smul_comp,
    insertSlot_sum, Finset.smul_sum, smul_smul]
  rw [← (Fin.consEquiv fun _ => SimpleClass C).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b₀ _ => Finset.sum_congr rfl fun b _ => ?_
  simp [Fin.prod_univ_succ, insertSlots]

/-- **The weighted loops at all slots with the colours of the slots** leave the coupon. -/
theorem sum_insertSlots_self (hθ : IsModular k θ) :
    ∀ {n : ℕ} (a : Fin n → C) [∀ j, Simple (a j)] {X : C}
      (h : X ⊗ slotsObj a ⟶ X ⊗ slotsObj a),
      ∑ b : Fin n → SimpleClass C, (∏ j, ribbonScalarDim k θ (b j).out) •
          insertSlots θ (fun j => (b j).out) a a h =
        (∏ j, premodularDim k θ / ribbonScalarDim k θ (a j)) • h
  | 0, _, _, _, _ => by simp [insertSlots]
  | n + 1, a, _, X, h => by
    rw [sum_insertSlots_succ, sum_insertSlots_self hθ fun j => a j.succ]
    rw [Linear.smul_comp, Linear.comp_smul, Category.assoc, Category.assoc]
    simp only [Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    rw [sum_insertSlot_self hθ, smul_smul, Fin.prod_univ_succ]

/-- **The weighted loops at all slots kill other colours.** -/
theorem sum_insertSlots_eq_zero (hθ : IsModular k θ) :
    ∀ {n : ℕ} (a a' : Fin n → C) [∀ j, Simple (a j)] [∀ j, Simple (a' j)],
      (∃ j, IsEmpty (a j ≅ a' j)) → ∀ {X : C} (h : X ⊗ slotsObj a' ⟶ X ⊗ slotsObj a'),
      ∑ b : Fin n → SimpleClass C, (∏ j, ribbonScalarDim k θ (b j).out) •
          insertSlots θ (fun j => (b j).out) a a' h = 0
  | 0, _, _, _, _, ⟨j, _⟩, _, _ => j.elim0
  | n + 1, a, a', _, _, ⟨j, hj⟩, X, h => by
    rw [sum_insertSlots_succ]
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
    · exact sum_insertSlot_eq_zero hθ _ _ hj _
    · rw [sum_insertSlots_eq_zero hθ (fun j => a j.succ) (fun j => a' j.succ) ⟨i, hj⟩]
      simp [insertSlot, pastObj]

/-- **Every family of operators is a combination of insertions.**  For pairwise non-isomorphic
simple objects `S i` and an operator `F a` for each colouring `a` of the slots by them, one
combination of insertions, with coefficients and coupons independent of `col`, is `F col` at
every colouring `col`. -/
theorem eq_sum_insertSlots (hθ : IsModular k θ) {ι : Type*} [Fintype ι] (S : ι → C)
    [∀ i, Simple (S i)] (hS : ∀ i j, i ≠ j → IsEmpty (S i ≅ S j)) {n : ℕ} {X : C}
    (F : ∀ a : Fin n → ι, X ⊗ slotsObj (S ∘ a) ⟶ X ⊗ slotsObj (S ∘ a)) (col : Fin n → ι) :
    F col = ∑ a : Fin n → ι, ∑ b : Fin n → SimpleClass C,
      ((∏ j, ribbonScalarDim k θ (S (a j)) / premodularDim k θ) *
        ∏ j, ribbonScalarDim k θ (b j).out) •
          insertSlots θ (fun j => (b j).out) (S ∘ col) (S ∘ a) (F a) := by
  classical
  have := hθ.1.1
  obtain ⟨_, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have : ∀ (a : Fin n → ι) j, Simple ((S ∘ a) j) := fun a j => inferInstanceAs (Simple (S (a j)))
  simp only [mul_smul, ← Finset.smul_sum]
  rw [Finset.sum_eq_single col]
  · rw [sum_insertSlots_self hθ, smul_smul, ← Finset.prod_mul_distrib,
      Finset.prod_eq_one fun j _ => ?_, one_smul]
    rw [Function.comp_apply, div_mul_div_cancel₀ (hθ.isUnit_premodularDim k).ne_zero,
      div_self (ribbonScalarDim_ne_zero k θ (S (col j)))]
  · intro a _ ha
    obtain ⟨j, hj⟩ := Function.ne_iff.1 ha
    rw [sum_insertSlots_eq_zero hθ _ _ ⟨j, hS _ _ (Ne.symm hj)⟩, smul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

end Sum

end FieldTheoryResults.Orbifold

end
