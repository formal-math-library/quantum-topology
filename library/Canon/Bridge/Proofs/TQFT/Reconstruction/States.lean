/-
States, contractions and their values.
-/
import Canon.Bridge.Proofs.TQFT.Reconstruction.Cups
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# States, contractions and their values

The states of a family of colours are the morphisms from the unit to its product.  Two states
have a product on the disjoint union, a morphism to the unit cuts off a part of a state, and a
value of the endomorphisms of the unit which is positive for a reversal gives the states a
positive hermitian form.

## Main definitions

* `TensorReconstruction.State`, `TensorReconstruction.mulState`, `TensorReconstruction.cutLeft`,
  `TensorReconstruction.Seed`, `TensorReconstruction.Seed.pair`.

## Main results

* `TensorReconstruction.splice`, `TensorReconstruction.Seed.eq_zero_of_null`.
-/

open CategoryTheory MonoidalCategory
open scoped ComplexConjugate

noncomputable section

namespace TensorReconstruction

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- Capping two copies brought together by the middle interchange caps the adjacent ones. -/
theorem braid_middle_cap {A D E : C} (e : D ⊗ D ⟶ 𝟙_ C) :
    (β_ A D).hom ▷ (D ⊗ E) ≫ tensorμ D A D E ≫ e ▷ (A ⊗ E) ≫ (λ_ (A ⊗ E)).hom =
      (α_ A D (D ⊗ E)).hom ≫ A ◁ ((α_ D D E).inv ≫ e ▷ E ≫ (λ_ E).hom) := by
  have h : (β_ A (D ⊗ D)).hom ≫ e ▷ A = A ◁ e ≫ (β_ A (𝟙_ C)).hom :=
    (BraidedCategory.braiding_naturality_right A e).symm
  calc _ = 𝟙 _ ⊗≫ ((β_ A (D ⊗ D)).hom ≫ e ▷ A) ▷ E ⊗≫ 𝟙 _ := by
        rw [BraidedCategory.braiding_tensor_right_hom]
        simp only [tensorμ]
        monoidal
    _ = _ := by
        rw [h, braiding_tensorUnit_right]
        monoidal

/-- Two morphisms out of the unit joined by a cap. -/
theorem splice {A D E : C} (e : D ⊗ D ⟶ 𝟙_ C) (x : 𝟙_ C ⟶ A ⊗ D) (y : 𝟙_ C ⟶ D ⊗ E) :
    (λ_ (𝟙_ C)).inv ≫ (x ⊗ₘ y) ≫ (β_ A D).hom ▷ (D ⊗ E) ≫ tensorμ D A D E ≫
        e ▷ (A ⊗ E) ≫ (λ_ (A ⊗ E)).hom =
      x ≫ A ◁ ((ρ_ D).inv ≫ D ◁ y ≫ (α_ D D E).inv ≫ e ▷ E ≫ (λ_ E).hom) := by
  rw [braid_middle_cap, tensorHom_def]
  monoidal

variable {G : Type} (X : G → C) {L L' L'' M M' : Type} [Fintype L] [Fintype L'] [Fintype L'']
  [Fintype M] [Fintype M']

/-- A state of a family of colours. -/
abbrev State (c : L → G) : Type v := 𝟙_ C ⟶ prodObj X c

variable {X}

/-- The product of two states. -/
def mulState {c : L → G} {c' : L' → G} (x : State X c) (y : State X c') :
    State X (Sum.elim c c') :=
  (λ_ (𝟙_ C)).inv ≫ (x ⊗ₘ y) ≫ (mulIso c c').hom

/-- A box maps a product of states to the product of their images. -/
theorem mulState_box {c : L → G} {c' : L' → G} {d : M → G} {d' : M' → G} (x : State X c)
    (y : State X c') (f : prodObj X c ⟶ prodObj X d) (g : prodObj X c' ⟶ prodObj X d') :
    mulState x y ≫ box f g = mulState (x ≫ f) (y ≫ g) := by
  simp [mulState, box, tensorHom_comp_tensorHom_assoc]

/-- Relabelling a product of states relabels its factors. -/
theorem mulState_relabel {c : L → G} {c' : L' → G} {d : M → G} {d' : M' → G} (x : State X c)
    (y : State X c') (σ : L ≃ M) (τ : L' ≃ M') (h : ∀ l, d (σ l) = c l)
    (h' : ∀ l, d' (τ l) = c' l)
    (hs : ∀ l, Sum.elim d d' (σ.sumCongr τ l) = Sum.elim c c' l) :
    mulState x y ≫ (relabel (σ.sumCongr τ) hs).hom =
      mulState (x ≫ (relabel σ h).hom) (y ≫ (relabel τ h').hom) := by
  rw [← box_relabel σ τ h h' hs, mulState_box]

/-- The product of states commutes up to exchanging the two sets of colours. -/
theorem mulState_comm {c : L → G} {c' : L' → G} (x : State X c) (y : State X c')
    (h : ∀ l, Sum.elim c' c (Equiv.sumComm L L' l) = Sum.elim c c' l) :
    mulState x y ≫ (relabel (Equiv.sumComm L L') h).hom = mulState y x := by
  rw [mulState, Category.assoc, Category.assoc, ← mulIso_comm c c' h,
    BraidedCategory.braiding_naturality_assoc, braiding_tensorUnit_left, mulState]
  simp [unitors_inv_equal, unitors_equal]

/-- The product of states is associative up to rebracketing the sets of colours. -/
theorem mulState_assoc {c : L → G} {c' : L' → G} {c'' : L'' → G} (x : State X c) (y : State X c')
    (z : State X c'')
    (h : ∀ l, Sum.elim c (Sum.elim c' c'') (Equiv.sumAssoc L L' L'' l) =
      Sum.elim (Sum.elim c c') c'' l) :
    mulState (mulState x y) z ≫ (relabel (Equiv.sumAssoc L L' L'') h).hom =
      mulState x (mulState y z) := by
  have e₁ : mulState x y ⊗ₘ z =
      ((λ_ (𝟙_ C)).inv ▷ 𝟙_ C) ≫ ((x ⊗ₘ y) ⊗ₘ z) ≫ (mulIso c c').hom ▷ _ := by
    rw [mulState, ← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom]
    simp
  have e₂ : x ⊗ₘ mulState y z =
      (𝟙_ C ◁ (λ_ (𝟙_ C)).inv) ≫ (x ⊗ₘ (y ⊗ₘ z)) ≫ _ ◁ (mulIso c' c'').hom := by
    rw [mulState, ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom]
    simp
  have hu : (λ_ (𝟙_ C)).inv ▷ 𝟙_ C ≫ (α_ _ _ _).hom = 𝟙_ C ◁ (λ_ (𝟙_ C)).inv := by
    monoidal
  rw [mulState.eq_def (mulState x y) z, mulState.eq_def x (mulState y z), e₁, e₂]
  simp only [Category.assoc]
  rw [mulIso_assoc c c' c'' h, associator_naturality_assoc, reassoc_of% hu]

/-- The state of no colours. -/
def emptyState [IsEmpty L] (c : L → G) : State X c := (emptyIso c).inv

/-- The state of no colours is a unit for the product. -/
theorem mulState_emptyState [IsEmpty L] {c : L → G} {c' : L' → G} (x : State X c')
    (h : ∀ l, c' (Equiv.emptySum L L' l) = Sum.elim c c' l) :
    mulState (emptyState c) x ≫ (relabel (Equiv.emptySum L L') h).hom = x := by
  rw [mulState, Category.assoc, Category.assoc, mulIso_emptyLeft c c' h, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, emptyState, Iso.inv_hom_id, Category.comp_id, id_tensorHom,
    leftUnitor_naturality, Iso.inv_hom_id_assoc]

/-- A morphism to the unit cuts off the first part of a family. -/
def cutLeft {c : L → G} {c' : L' → G} (a : prodObj X c ⟶ 𝟙_ C) :
    prodObj X (Sum.elim c c') ⟶ prodObj X c' :=
  (mulIso c c').inv ≫ a ▷ prodObj X c' ≫ (λ_ _).hom

/-- Cutting off the first factor of a product leaves its number times the second. -/
theorem mulState_cutLeft {c : L → G} {c' : L' → G} (x : State X c) (y : State X c')
    (a : prodObj X c ⟶ 𝟙_ C) : mulState x y ≫ cutLeft a = (x ≫ a) ≫ y := by
  rw [mulState, cutLeft, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, Category.comp_id, tensorHom_def, Category.assoc,
    leftUnitor_naturality, ← Category.assoc, ← Category.assoc]
  congr 1
  rw [unitors_inv_equal, ← rightUnitor_inv_naturality, Category.assoc, unitors_equal,
    Iso.inv_hom_id, Category.comp_id]

/-- Cutting off commutes with a further factor. -/
theorem mulState_assoc_cutLeft {c : L → G} {c' : L' → G} {c'' : L'' → G}
    (x : State X (Sum.elim c c')) (z : State X c'') (a : prodObj X c ⟶ 𝟙_ C)
    (h : ∀ l, Sum.elim c (Sum.elim c' c'') (Equiv.sumAssoc L L' L'' l) =
      Sum.elim (Sum.elim c c') c'' l) :
    (mulState x z ≫ (relabel (Equiv.sumAssoc L L' L'') h).hom) ≫ cutLeft a =
      mulState (x ≫ cutLeft a) z := by
  have h' : (mulIso (Sum.elim c c') c'').hom ≫ (relabel (Equiv.sumAssoc L L' L'') h).hom ≫
      cutLeft a = (cutLeft a ▷ _) ≫ (mulIso c' c'').hom := by
    rw [← cancel_epi ((mulIso c c').hom ▷ prodObj X c''), reassoc_of% (mulIso_assoc c c' c'' h),
      cutLeft, cutLeft, Iso.hom_inv_id_assoc, comp_whiskerRight, comp_whiskerRight,
      Category.assoc, Category.assoc, hom_inv_whiskerRight_assoc, whisker_exchange_assoc,
      leftUnitor_naturality]
    monoidal
  simp only [mulState, Category.assoc]
  rw [h', ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]

section Reversal

variable (R : Reversal C)

/-- The reversal of a product first cuts off the reversal of the first factor. -/
theorem Reversal.dag_mulState {c : L → G} {c' : L' → G} (x : State X c) (y : State X c') :
    R.dag (mulState x y) = cutLeft (R.dag x) ≫ R.dag y := by
  rw [mulState, R.dag_comp, R.dag_comp, R.dag_tensor,
    show R.dag (mulIso c c').hom = (mulIso c c').inv from R.isUnitary_mulIso c c',
    Reversal.IsUnitary.dag_inv (R.dag_leftUnitor _), cutLeft]
  simp only [Category.assoc, tensorHom_def, leftUnitor_naturality]

end Reversal

/-- A value of the endomorphisms of the unit with a reversal and self-dual colours. -/
structure Seed {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
    {G : Type} (X : G → C) extends Reversal C where
  /-- The cup of a colour. -/
  cup : ∀ g, 𝟙_ C ⟶ X g ⊗ X g
  isCup_cup : ∀ g, toReversal.IsCup (cup g)
  /-- The value. -/
  value : (𝟙_ C ⟶ 𝟙_ C) → ℂ
  value_id : value (𝟙 _) = 1
  value_comp : ∀ f g, value (f ≫ g) = value f * value g
  value_dag : ∀ f, value (dag f) = conj (value f)
  /-- The dimensions of the colours. -/
  dim : G → ℕ
  value_loop : ∀ g, value (cup g ≫ dag (cup g)) = dim g
  re_nonneg : ∀ (A : C) (t : ℕ) (x : Fin t → (𝟙_ C ⟶ A)) (z : Fin t → ℂ),
    0 ≤ (∑ i, ∑ j, z i * conj (z j) * value (x i ≫ dag (x j))).re

namespace Seed

variable (S : Seed X) {A : C}

/-- The form on states. -/
def pair (x y : 𝟙_ C ⟶ A) : ℂ := S.value (x ≫ S.dag y)

/-- The form of the states is hermitian. -/
theorem conj_pair (x y : 𝟙_ C ⟶ A) : conj (S.pair x y) = S.pair y x := by
  rw [pair, ← S.value_dag, S.dag_comp, S.dag_dag, pair]

/-- The form is multiplicative on products of states. -/
theorem pair_mulState {c : L → G} {c' : L' → G} (x x' : State X c) (y y' : State X c') :
    S.pair (mulState x y) (mulState x' y') = S.pair x x' * S.pair y y' := by
  rw [pair, Reversal.dag_mulState, ← Category.assoc, mulState_cutLeft]
  rw [Category.assoc (x ≫ S.dag x'), S.value_comp, pair, pair]

/-- Relabelling preserves the form. -/
theorem pair_relabel {c : L → G} {d : M → G} (σ : L ≃ M) (h : ∀ l, d (σ l) = c l)
    (x y : State X c) :
    S.pair (x ≫ (relabel σ h).hom) (y ≫ (relabel σ h).hom) = S.pair x y := by
  rw [pair, pair, S.dag_comp, Reversal.dag_relabel, Category.assoc, Iso.hom_inv_id_assoc]

/-- A null combination pairs to zero with every morphism out of the unit. -/
theorem eq_zero_of_null {ι : Type*} [Fintype ι] (w : ι → (𝟙_ C ⟶ A)) (z : ι → ℂ)
    (h : ∑ i, ∑ j, z i * conj (z j) * S.pair (w i) (w j) = 0) (x : 𝟙_ C ⟶ A) :
    ∑ i, z i * S.pair (w i) x = 0 := by
  let e := Fintype.equivFin ι
  set B := ∑ i, z i * S.pair (w i) x
  set q := S.pair x x
  have hq : ∀ s : ℂ, 0 ≤ (s * conj s * q + s * conj B + conj s * B).re := fun s => by
    have h0 := S.re_nonneg A _ (Fin.cons x (w ∘ e.symm)) (Fin.cons s (z ∘ e.symm))
    rw [Fin.sum_univ_succ] at h0
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.sum_univ_succ, Finset.sum_add_distrib,
      Function.comp_apply] at h0
    rw [e.symm.sum_comp (fun i => s * conj (z i) * S.value (x ≫ S.dag (w i))),
      e.symm.sum_comp (fun i => z i * conj s * S.value (w i ≫ S.dag x)),
      e.symm.sum_comp (fun i =>
          ∑ j, z i * conj (z (e.symm j)) * S.value (w i ≫ S.dag (w (e.symm j)))),
      Finset.sum_congr rfl fun i _ => e.symm.sum_comp
        (fun j => z i * conj (z j) * S.value (w i ≫ S.dag (w j)))] at h0
    simp only [← pair.eq_def, h, add_zero] at h0
    refine h0.trans_eq (congrArg Complex.re (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_))
    · rw [map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul, S.conj_pair, mul_assoc]
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
  have hre : ∀ r : ℝ, 0 ≤ r * r * Complex.normSq B * q.re - 2 * r * Complex.normSq B := fun r => by
    have := hq (-(r : ℂ) * B)
    simp [Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.mul_im] at this ⊢
    linarith
  by_contra hB
  have hN : 0 < Complex.normSq B := Complex.normSq_pos.2 hB
  have hpos : 0 < |q.re| + 1 := by positivity
  have h1 := hre (|q.re| + 1)⁻¹
  set r := (|q.re| + 1)⁻¹ with hr
  have hr0 : 0 < r := inv_pos.2 hpos
  have hr1 : r * q.re < 1 := by
    rw [hr, inv_mul_lt_iff₀ hpos]
    linarith [le_abs_self q.re]
  nlinarith [mul_pos hr0 hN, mul_lt_mul_of_pos_left hr1 (mul_pos hr0 hN)]

end Seed

end TensorReconstruction
