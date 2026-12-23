/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.RowTree

/-!
# A row with given morphisms at its gaps

The tree of a row depends linearly on the tree at each of its gaps.  So a row whose gaps are
combinations of trees is the combination, with the products of the coefficients, of the rows with
one of the trees at each gap.

## Main definitions

* `FieldTheoryResults.CouponRows.slotsWith`, `FieldTheoryResults.CouponRows.rowWith`: rows with given gaps.

## Main results

* `FieldTheoryResults.CouponRows.slotsMap_eq_slotsWith`, `FieldTheoryResults.CouponRows.rowVector_eq_rowWith`: the
  rows.
* `FieldTheoryResults.CouponRows.slotsWith_sum`, `FieldTheoryResults.CouponRows.rowWith_sum`: linearity.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CenterInduction TensorCat
  TensorCat.Grading.GCentre StateSum

universe u u₁ v₁ w

noncomputable section

namespace FieldTheoryResults.CouponRows

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} {J : Type*} (S S' : J → C)
  (D : ∀ j, TraceDual tr (S j) (S' j)) {I₀ : Type*}
  (B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)) (B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b))

/-- The morphisms at the gap after a slit. -/
abbrev GapHom (x : RowSlot J I₀) :=
  S x.upRight ⟶ (S x.nextUp ⊗ S x.nextLow) ⊗ S' x.cut

/-- The tree of a slit in front of the morphism `g` at the gap after it. -/
def slotWith (hi lo up down : J) (x : RowSlot J I₀) (g : GapHom S S' x) :
    S up ⊗ S down ⟶ (S x.nextUp ⊗ S x.nextLow) ⊗ cutBlock S S' hi lo x.cut :=
  (node (vec012 S S' D B B' x.upRight up hi (x.state 0)) g (𝟙 (S hi)) ⊗ₘ
    vec021 S S' D B B' lo x.cut down (x.state 1)) ⊗≫
    𝟙 ((S x.nextUp ⊗ S x.nextLow) ⊗ cutBlock S S' hi lo x.cut)

variable [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] {G : Type w}
  [Group G] [DecidableEq G] {γ : Grading G C} {n : G → ℕ} {R : ∀ g, Fin (n g) → C}
  (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)] {deg : J → G}
  (hS : ∀ j, γ.component (deg j) (S j))

/-- **The tree of a part of a row** with the morphisms `g` at the gaps after its slits. -/
def slotsWith : ∀ (ts : List (G × J × J)) (x : ℕ → RowSlot J I₀)
    (_ : ∀ i : Fin ts.length, GapHom S S' (x i)) {X : C}
    (_ : ∀ u d, S u ⊗ S d ⟶ X) (up down : J), S up ⊗ S down ⟶ slotsObj S S' R ts X
  | [], _, _, _, e, up, down => e up down
  | t :: ts, x, g, _, e, up, down =>
    slotWith S S' D B B' t.2.1 t.2.2 up down (x 0) (g ⟨0, ts.length.succ_pos⟩) ≫
      (slotsWith ts (fun i => x (i + 1)) (fun i => g i.succ) e (x 0).nextUp (x 0).nextLow ⊗ₘ
        cutIota S S' D hR hS t (x 0).cut)

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The tree of a part of a row has the trees of its gaps. -/
theorem slotsMap_eq_slotsWith : ∀ (ts : List (G × J × J)) (x : ℕ → RowSlot J I₀) {X : C}
    (e : ∀ u d, S u ⊗ S d ⟶ X) (up down : J),
    slotsMap S S' D B B' hR hS ts x e up down =
      slotsWith S S' D B B' hR hS ts x (fun i => gapMap S S' D B B' (x i).upRight (x i).across
        (x i).cut (x i).nextUp (x i).nextLow ((x i).state 2) ((x i).state 3)) e up down
  | [], _, _, _, _, _ => rfl
  | t :: ts, x, _, e, up, down => by
    simp only [slotsMap, slotsMap_eq_slotsWith ts]
    rfl

omit [RightRigidCategory C] in
/-- A slit is linear in the gap after it. -/
theorem slotWith_sum {ι : Type*} (s : Finset ι) (hi lo up down : J) (x : RowSlot J I₀)
    (c : ι → k) (g : ι → GapHom S S' x) :
    slotWith S S' D B B' hi lo up down x (∑ a ∈ s, c a • g a) =
      ∑ a ∈ s, c a • slotWith S S' D B B' hi lo up down x (g a) := by
  simp only [slotWith, node_sum_left, node_smul_left, MonoidalCategory.tensorHom_def,
    sum_whiskerRight, MonoidalLinear.smul_whiskerRight, Preadditive.sum_comp, Linear.smul_comp,
    monoidalComp]

omit [RightRigidCategory C] in
/-- A composite with a tensor product is bilinear. -/
theorem sum_smul_comp_tensorHom {α β : Type*} {P P' Q Y T : C} (s : Finset α) (s' : Finset β)
    (a : α → k) (b : β → k) (F : α → (P ⟶ P' ⊗ Q)) (f : β → (P' ⟶ Y)) (h : Q ⟶ T) :
    (∑ i ∈ s, a i • F i) ≫ ((∑ j ∈ s', b j • f j) ⊗ₘ h) =
      ∑ p ∈ s ×ˢ s', (a p.1 * b p.2) • (F p.1 ≫ (f p.2 ⊗ₘ h)) := by
  simp only [MonoidalCategory.tensorHom_def, sum_whiskerRight, MonoidalLinear.smul_whiskerRight,
    Preadditive.sum_comp, Linear.smul_comp, Preadditive.comp_sum, Linear.comp_smul,
    Finset.smul_sum, smul_smul, Finset.sum_product]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    congrArg (· • _) (mul_comm _ _)

/-- **A part of a row is linear in each of its gaps.** -/
theorem slotsWith_sum {ι : Type*} : ∀ (ts : List (G × J × J)) (x : ℕ → RowSlot J I₀)
    (A : Fin ts.length → Finset ι) (c : Fin ts.length → ι → k)
    (g : ∀ i : Fin ts.length, ι → GapHom S S' (x i)) {X : C}
    (e : ∀ u d, S u ⊗ S d ⟶ X) (up down : J),
    slotsWith S S' D B B' hR hS ts x (fun i => ∑ a ∈ A i, c i a • g i a) e up down =
      ∑ f ∈ Fintype.piFinset A, (∏ i, c i (f i)) •
        slotsWith S S' D B B' hR hS ts x (fun i => g i (f i)) e up down
  | [], x, A, c, g, X, e, up, down => by simp [slotsWith]; exact (one_smul k _).symm
  | t :: ts, x, A, c, g, X, e, up, down => by
    classical
    rw [slotsWith, slotWith_sum, slotsWith_sum ts]
    refine (sum_smul_comp_tensorHom _ _ _ _ _ _ _).trans ?_
    refine (Finset.sum_bij (fun p _ => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_)
    · intro p hp
      rw [Finset.mem_product, Fintype.mem_piFinset] at hp
      exact Fintype.mem_piFinset.2 (Fin.cases hp.1 hp.2)
    · rintro ⟨a, f⟩ _ ⟨a', f'⟩ _ h
      obtain ⟨rfl, rfl⟩ := Fin.cons_inj.1 h
      rfl
    · intro f hf
      rw [Fintype.mem_piFinset] at hf
      exact ⟨(f 0, Fin.tail f),
        Finset.mem_product.2 ⟨hf 0, Fintype.mem_piFinset.2 fun i => hf i.succ⟩,
        Fin.cons_self_tail f⟩
    · rintro ⟨a, f⟩ _
      exact congrArg (· • _)
        (Fin.prod_univ_succ fun i => c i (Fin.cons (α := fun _ => ι) a f i)).symm

/-- **A row** with the morphism `g₀` at its first gap and `g` at the gaps after its slits. -/
def rowWith [DecidableEq J] (r : RimLabels J) (ts : List (G × J × J)) (x : RowLabels J I₀)
    (g₀ : S r.topLeft ⟶ (S x.firstUp ⊗ S x.firstDown) ⊗ S' x.firstLow)
    (g : ∀ i : Fin ts.length, GapHom S S' (x.slot i)) :
    S r.topLeft ⟶
      slotsObj S S' R ts ((S r.topRight ⊗ S r.rightSide) ⊗ S r.bottomRight) ⊗
        (S' r.bottomLeft ⊗ S' r.leftSide) :=
  g₀ ≫
    (slotsWith S S' D B B' hR hS ts x.slot g (rowEnd S S' D B B' r (x.state 3)) x.firstUp
        x.firstDown ⊗ₘ
      vec210 S S' D B B' r.leftSide x.firstLow r.bottomLeft (x.state 2))

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The vector of a row has the trees of its gaps. -/
theorem rowVector_eq_rowWith [DecidableEq J] (r : RimLabels J) (ts : List (G × J × J))
    (x : RowLabels J I₀) :
    rowVector S S' D B B' hR hS r ts x =
      rowWith S S' D B B' hR hS r ts x
        (gapMap S S' D B B' r.topLeft x.firstAcross x.firstLow x.firstUp x.firstDown
          (x.state 0) (x.state 1))
        fun i => gapMap S S' D B B' (x.slot i).upRight (x.slot i).across (x.slot i).cut
          (x.slot i).nextUp (x.slot i).nextLow ((x.slot i).state 2) ((x.slot i).state 3) := by
  rw [rowVector, slotsMap_eq_slotsWith, rowWith]

/-- **A row is linear in each of its gaps.** -/
theorem rowWith_sum [DecidableEq J] {ι : Type*} (r : RimLabels J) (ts : List (G × J × J))
    (x : RowLabels J I₀) (A₀ : Finset ι) (c₀ : ι → k)
    (g₀ : ι → (S r.topLeft ⟶ (S x.firstUp ⊗ S x.firstDown) ⊗ S' x.firstLow))
    (A : Fin ts.length → Finset ι) (c : Fin ts.length → ι → k)
    (g : ∀ i : Fin ts.length, ι → GapHom S S' (x.slot i)) :
    rowWith S S' D B B' hR hS r ts x (∑ a ∈ A₀, c₀ a • g₀ a)
        (fun i => ∑ a ∈ A i, c i a • g i a) =
      ∑ p ∈ A₀ ×ˢ Fintype.piFinset A, (c₀ p.1 * ∏ i, c i (p.2 i)) •
        rowWith S S' D B B' hR hS r ts x (g₀ p.1) fun i => g i (p.2 i) := by
  rw [rowWith, slotsWith_sum]
  exact sum_smul_comp_tensorHom _ _ _ _ _ _ _

end FieldTheoryResults.CouponRows

end
