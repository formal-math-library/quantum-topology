/-
Morphisms into a product of two bimodules after which the actions agree.
-/
import Canon.Lemmas.DefectTQFT.BimodulesOverPair.Product

/-!
# Cobalanced morphisms

The copairing of a commutative Frobenius algebra is invariant under the braiding.  Hence the
average of two commuting actions is the projection onto the part on which they agree: it fixes
every morphism into that part, and the actions agree on its image.  If two pairs of actions are
adjoint for a pairing, so are the averages.

* `DefectTQFT.copairing_braiding`: the invariance.
* `DefectTQFT.pairProjector_cobalanced_right`: on the image of the idempotent of a product the
  two actions of `B` agree.
* `DefectTQFT.comp_pairProjector`: it fixes the morphisms with that property.
* `DefectTQFT.averageLeft_pairing`, `DefectTQFT.averageRight_pairing`: adjoint averages.
-/

universe v u

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]

section Average

variable {A : E} [FrobeniusObj A] [IsCommMonObj A]

/-- The copairing of a commutative Frobenius algebra is invariant under the braiding. -/
@[reassoc]
theorem copairing_braiding : (η[A] ≫ Δ[A]) ≫ (β_ A A).hom = η[A] ≫ Δ[A] := by
  have hr : (λ_ A).inv ≫ (η[A] ≫ Δ[A]) ▷ A ≫ (α_ A A A).hom ≫ A ◁ (μ[A] ≫ ε[A]) ≫
      (ρ_ A).hom = 𝟙 A := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
      reassoc_of% (copairing_mul_right (A := A)), ComonObj.comul_counit_assoc, Iso.inv_hom_id]
  have key : ∀ x : 𝟙_ E ⟶ A ⊗ A, x = (η[A] ≫ Δ[A]) ≫ A ◁ ((ρ_ A).inv ≫ A ◁ x ≫
      (α_ A A A).inv ≫ (μ[A] ≫ ε[A]) ▷ A ≫ (λ_ A).hom) := by
    intro x
    symm
    calc _ = 𝟙 _ ⊗≫ ((η[A] ≫ Δ[A]) ▷ 𝟙_ E ≫ (A ⊗ A) ◁ x) ⊗≫ A ◁ (μ[A] ≫ ε[A]) ▷ A ⊗≫ 𝟙 _ := by
          monoidal
      _ = x ≫ ((λ_ A).inv ≫ (η[A] ≫ Δ[A]) ▷ A ≫ (α_ A A A).hom ≫ A ◁ (μ[A] ≫ ε[A]) ≫
            (ρ_ A).hom) ▷ A := by
          rw [← whisker_exchange]; monoidal
      _ = x := by rw [hr, id_whiskerRight, Category.comp_id]
  have h₁ : A ◁ (β_ A A).hom ≫ (α_ A A A).inv ≫ (μ[A] ≫ ε[A]) ▷ A =
      (α_ A A A).inv ≫ (β_ A A).inv ▷ A ≫ (α_ A A A).hom ≫ A ◁ (μ[A] ≫ ε[A]) ≫
        (β_ A (𝟙_ E)).hom := by
    rw [braiding_naturality_right, braiding_tensor_right_hom]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc,
      Iso.inv_hom_id_assoc]
  have h₂ : A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ (β_ A A).inv ▷ A ≫ (α_ A A A).hom =
      (ρ_ A).hom ≫ (λ_ A).inv ≫ (η[A] ≫ Δ[A]) ▷ A ≫ (α_ A A A).hom ≫ A ◁ (β_ A A).hom := by
    have h := braiding_naturality_left (η[A] ≫ Δ[A]) A
    rw [braiding_tensor_left_hom, braiding_tensorUnit_left, Category.assoc] at h
    rw [← cancel_epi ((λ_ A).hom ≫ (ρ_ A).inv), Category.assoc, ← reassoc_of% h]
    simp
  rw [key ((η[A] ≫ Δ[A]) ≫ (β_ A A).hom)]
  conv_rhs => rw [← Category.comp_id (η[A] ≫ Δ[A]), ← MonoidalCategory.whiskerLeft_id]
  congr 2
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, reassoc_of% h₁, reassoc_of% h₂,
    ← whiskerLeft_comp_assoc A (β_ A A).hom, IsCommMonObj.mul_comm_assoc,
    MonoidalCategory.whiskerLeft_comp, Category.assoc,
    reassoc_of% (copairing_mul_right (A := A)), braiding_tensorUnit_right]
  simp

variable {X W : E} {l₁ l₂ : A ⊗ X ⟶ X} {r₁ r₂ : X ⊗ A ⟶ X}

omit [BraidedCategory E] [IsCommMonObj A] in
/-- Averaging fixes a morphism after which the left actions agree. -/
theorem comp_averageLeft (hA : Δ[A] ≫ μ[A] = 𝟙 A) (one₁ : η[A] ▷ X ≫ l₁ = (λ_ X).hom)
    (mul₁ : μ[A] ▷ X ≫ l₁ = (α_ A A X).hom ≫ A ◁ l₁ ≫ l₁) (q : W ⟶ X)
    (hq : A ◁ q ≫ l₁ = A ◁ q ≫ l₂) : q ≫ averageLeft l₁ l₂ = q := by
  have e : (λ_ X).inv ≫ (η[A] ≫ Δ[A]) ▷ X ≫ (α_ A A X).hom ≫ A ◁ l₁ ≫ l₁ = 𝟙 X := by
    rw [← mul₁, ← comp_whiskerRight_assoc, copairing_mul hA, one₁, Iso.inv_hom_id]
  conv_rhs => rw [← Category.comp_id q, ← e]
  simp only [averageLeft]
  rw [leftUnitor_inv_naturality_assoc, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
    whisker_exchange_assoc, associator_naturality_right_assoc, associator_naturality_right_assoc,
    ← whiskerLeft_comp_assoc A (A ◁ q) l₁, hq, whiskerLeft_comp_assoc]

omit [BraidedCategory E] [IsCommMonObj A] in
/-- Averaging fixes a morphism after which the right actions agree. -/
theorem comp_averageRight (hA : Δ[A] ≫ μ[A] = 𝟙 A) (one₂ : X ◁ η[A] ≫ r₂ = (ρ_ X).hom)
    (mul₂ : X ◁ μ[A] ≫ r₂ = (α_ X A A).inv ≫ r₂ ▷ A ≫ r₂) (q : W ⟶ X)
    (hq : q ▷ A ≫ r₁ = q ▷ A ≫ r₂) : q ≫ averageRight r₁ r₂ = q := by
  have e : (ρ_ X).inv ≫ X ◁ (η[A] ≫ Δ[A]) ≫ (α_ X A A).inv ≫ r₂ ▷ A ≫ r₂ = 𝟙 X := by
    rw [← mul₂, ← whiskerLeft_comp_assoc, copairing_mul hA, one₂, Iso.inv_hom_id]
  conv_rhs => rw [← Category.comp_id q, ← e]
  simp only [averageRight]
  rw [rightUnitor_inv_naturality_assoc, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
    ← whisker_exchange_assoc, associator_inv_naturality_left_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc (q ▷ A) r₁, hq,
    comp_whiskerRight_assoc]

/-- Acting by the first action after averaging gives the comultiplication. -/
theorem averageRight_comp_first
    (mul₁ : X ◁ μ[A] ≫ r₁ = (α_ X A A).inv ≫ r₁ ▷ A ≫ r₁)
    (comm : r₂ ▷ A ≫ r₁ = (α_ X A A).hom ≫ X ◁ (β_ A A).hom ≫ (α_ X A A).inv ≫ r₁ ▷ A ≫ r₂) :
    averageRight r₁ r₂ ▷ A ≫ r₁ = X ◁ Δ[A] ≫ (α_ X A A).inv ≫ r₁ ▷ A ≫ r₂ := by
  have h' : r₁ ▷ A ≫ r₁ = (α_ X A A).hom ≫ X ◁ μ[A] ≫ r₁ := by rw [mul₁, Iso.hom_inv_id_assoc]
  conv_rhs => rw [← copairing_mul_braiding (A := A)]
  simp only [averageRight, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [comm, associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc (r₁ ▷ A) r₁, h']
  simp only [comp_whiskerRight, Category.assoc]
  monoidal

variable {V : E} {d₁ d₂ : A ⊗ V ⟶ V} {s₁ s₂ : V ⊗ A ⟶ V}

/-- Averages of adjoint pairs of left actions are adjoint. -/
theorem averageLeft_pairing {Z : E} (κ : V ⊗ X ⟶ Z)
    (h₁ : d₁ ▷ X ≫ κ = (β_ A V).hom ▷ X ≫ (α_ V A X).hom ≫ V ◁ l₂ ≫ κ)
    (h₂ : d₂ ▷ X ≫ κ = (β_ A V).hom ▷ X ≫ (α_ V A X).hom ≫ V ◁ l₁ ≫ κ) :
    averageLeft d₁ d₂ ▷ X ≫ κ = V ◁ averageLeft l₁ l₂ ≫ κ := by
  calc _ = 𝟙 _ ⊗≫ (η[A] ≫ Δ[A]) ▷ V ▷ X ⊗≫ (A ◁ d₂) ▷ X ⊗≫ (d₁ ▷ X ≫ κ) := by
        simp only [averageLeft]; monoidal
    _ = 𝟙 _ ⊗≫ (η[A] ≫ Δ[A]) ▷ V ▷ X ⊗≫ ((A ◁ d₂) ≫ (β_ A V).hom) ▷ X ⊗≫ V ◁ l₂ ≫ κ := by
        rw [h₁]; monoidal
    _ = 𝟙 _ ⊗≫ ((η[A] ≫ Δ[A]) ≫ (β_ A A).hom) ▷ V ▷ X ⊗≫ (A ◁ (β_ A V).hom) ▷ X ⊗≫
        (d₂ ▷ (A ⊗ X) ≫ V ◁ l₂) ⊗≫ κ := by
        rw [braiding_naturality_right, braiding_tensor_right_hom]; monoidal
    _ = 𝟙 _ ⊗≫ (η[A] ≫ Δ[A]) ▷ V ▷ X ⊗≫ (A ◁ (β_ A V).hom) ▷ X ⊗≫
        (A ⊗ V) ◁ l₂ ⊗≫ (d₂ ▷ X ≫ κ) := by
        rw [copairing_braiding, ← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (η[A] ≫ Δ[A]) ▷ V ▷ X ⊗≫ (A ◁ (β_ A V).hom) ▷ X ⊗≫
        ((A ⊗ V) ◁ l₂ ≫ (β_ A V).hom ▷ X) ⊗≫ V ◁ l₁ ≫ κ := by
        rw [h₂]; monoidal
    _ = 𝟙 _ ⊗≫ ((η[A] ≫ Δ[A]) ▷ V ≫ (β_ (A ⊗ A) V).hom) ▷ X ⊗≫ V ◁ A ◁ l₂ ⊗≫ V ◁ l₁ ≫ κ := by
        rw [whisker_exchange, braiding_tensor_left_hom]; monoidal
    _ = _ := by
        rw [braiding_naturality_left, braiding_tensorUnit_left]; simp only [averageLeft]; monoidal

/-- Averages of adjoint pairs of right actions are adjoint. -/
theorem averageRight_pairing {Z : E} (κ : V ⊗ X ⟶ Z)
    (h₁ : s₁ ▷ X ≫ κ = (α_ V A X).hom ≫ V ◁ ((β_ X A).inv ≫ r₂) ≫ κ)
    (h₂ : s₂ ▷ X ≫ κ = (α_ V A X).hom ≫ V ◁ ((β_ X A).inv ≫ r₁) ≫ κ) :
    averageRight s₁ s₂ ▷ X ≫ κ = V ◁ averageRight r₁ r₂ ≫ κ := by
  have hc : (η[A] ≫ Δ[A]) ≫ (β_ A A).inv = η[A] ≫ Δ[A] := by
    conv_lhs => rw [← copairing_braiding]
    simp
  calc _ = 𝟙 _ ⊗≫ (V ◁ (η[A] ≫ Δ[A])) ▷ X ⊗≫ (s₁ ▷ A) ▷ X ⊗≫ (s₂ ▷ X ≫ κ) := by
        simp only [averageRight]; monoidal
    _ = 𝟙 _ ⊗≫ (V ◁ (η[A] ≫ Δ[A])) ▷ X ⊗≫ (s₁ ▷ (A ⊗ X) ≫ V ◁ ((β_ X A).inv ≫ r₁)) ⊗≫ κ := by
        rw [h₂]; monoidal
    _ = 𝟙 _ ⊗≫ (V ◁ (η[A] ≫ Δ[A])) ▷ X ⊗≫ (V ⊗ A) ◁ ((β_ X A).inv ≫ r₁) ⊗≫
        (s₁ ▷ X ≫ κ) := by
        rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (V ◁ (η[A] ≫ Δ[A])) ▷ X ⊗≫ V ◁ A ◁ (β_ X A).inv ⊗≫
        V ◁ (A ◁ r₁ ≫ (β_ X A).inv) ⊗≫ V ◁ r₂ ≫ κ := by
        rw [h₁]; monoidal
    _ = 𝟙 _ ⊗≫ V ◁ (((η[A] ≫ Δ[A]) ▷ X) ≫ (β_ X (A ⊗ A)).inv) ⊗≫ V ◁ X ◁ (β_ A A).inv ⊗≫
        V ◁ r₁ ▷ A ⊗≫ V ◁ r₂ ≫ κ := by
        rw [braiding_inv_naturality_right, braiding_tensor_left_inv, braiding_tensor_right_inv]
        monoidal
    _ = 𝟙 _ ⊗≫ V ◁ X ◁ ((η[A] ≫ Δ[A]) ≫ (β_ A A).inv) ⊗≫ V ◁ r₁ ▷ A ⊗≫ V ◁ r₂ ≫ κ := by
        rw [braiding_inv_naturality_left, braiding_inv_tensorUnit_right]; monoidal
    _ = _ := by
        rw [hc]; simp only [averageRight]; monoidal

end Average

variable {A B : E} [FrobeniusObj A] [FrobeniusObj B] [IsCommMonObj A] [IsCommMonObj B]
  (X Y : Bimod (Mon.mk A) (Mon.mk B))

omit [IsCommMonObj A] in
/-- On the image of the idempotent the two actions of `B` agree. -/
theorem pairProjector_cobalanced_right :
    pairProjector X Y ▷ B ≫ pairRightFst X Y = pairProjector X Y ▷ B ≫ pairRightSnd X Y := by
  have h₃ := (averageRight_comp_first (r₁ := pairRightFst X Y) (r₂ := pairRightSnd X Y)
    (pairRightFst_mul X Y) (pairRight_comm X Y)).trans
      (averageRight_comp_second (pairRightSnd_mul X Y)).symm
  simp only [pairProjector, comp_whiskerRight, Category.assoc]
  rw [h₃]

omit [IsCommMonObj A] [IsCommMonObj B] in
/-- The idempotent fixes a morphism after which the actions agree. -/
theorem comp_pairProjector (hA : Δ[A] ≫ μ[A] = 𝟙 A) (hB : Δ[B] ≫ μ[B] = 𝟙 B) {W : E}
    (q : W ⟶ X.X ⊗ Y.X) (hl : A ◁ q ≫ pairLeftFst X Y = A ◁ q ≫ pairLeftSnd X Y)
    (hr : q ▷ B ≫ pairRightFst X Y = q ▷ B ≫ pairRightSnd X Y) :
    q ≫ pairProjector X Y = q := by
  rw [pairProjector, reassoc_of% (comp_averageLeft hA (pairLeftFst_one X Y) (pairLeftFst_mul X Y)
      q hl), comp_averageRight hB (pairRightSnd_one X Y) (pairRightSnd_mul X Y) q hr]

end DefectTQFT
