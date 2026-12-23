/-
Axioms of BP Hopf algebras that follow from the others.
-/
import Canon.Lemmas.HandleCalculus.BPHopf.LastAxiom
import Canon.Lemmas.CategoryTheory.Monoidal.AntipodeInverse

/-!
# Redundant axioms of BP Hopf algebras

Three of the axioms of a BP Hopf algebra follow from the others, besides `(r9)`.  By `(r5)` the
counit changes under the ribbon morphism by a scalar, which `(r6)` and `(r7)` make equal to its
square.  The axiom `(r8)` at the unit gives `(r6)`; at the integral element, with the integral form
on the first factor, it shows that `λ(Λ₁) Λ₂` is the unit.  As `a ↦ Λ₁ λ(Λ₂ a)` is the inverse of
the antipode, the antipode then fixes the integral form.

## Main results

* `CategoryTheory.BPHopfObj.antipode_integral_of_axioms`: `(i5)` follows from the others.
* `CategoryTheory.BPHopfObj.copairing_eq_of_axioms`: `(r6)` follows from `(r8)`.
* `CategoryTheory.BPHopfObj.ribbon_counit_of_axioms`: `(r4)` follows from `(r5)`–`(r7)`.
-/

universe v u

open CategoryTheory MonoidalCategory BraidedCategory
open scoped MonObj ComonObj HopfObj

namespace CategoryTheory.BPHopfObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {X : C}

/-- A form on the first strand of the monodromy of `u` after the inverse crossing of `p`. -/
theorem contract_monodromy [MonObj X] (p u : 𝟙_ C ⟶ X ⊗ X) (l : X ⟶ 𝟙_ C) :
    p ≫ (β_ X X).inv ≫ monodromy u ≫ l ▷ X ≫ (λ_ X).hom =
      u ≫ ((λ_ X).inv ≫ p ▷ X ≫ (α_ X X X).hom ≫ X ◁ (μ[X] ≫ l) ≫ (ρ_ X).hom) ▷ X ≫
        (β_ X X).inv ≫ μ[X] := by
  symm
  have hn := braiding_inv_naturality_right X ((α_ X X X).inv ≫ (μ[X] ≫ l) ▷ X ≫ (λ_ X).hom)
  rw [braiding_tensor_left_inv] at hn
  calc _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ u ≫ p ▷ (X ⊗ X)) ⊗≫
        X ◁ ((α_ X X X).inv ≫ (μ[X] ≫ l) ▷ X ≫ (λ_ X).hom) ≫ (β_ X X).inv ≫ μ[X] := by
        monoidal
    _ = p ⊗≫ ((X ⊗ X) ◁ u ≫ (β_ X X).inv ▷ (X ⊗ X)) ⊗≫ X ◁ (β_ (X ⊗ X) X).inv ⊗≫
        (μ[X] ≫ l) ▷ (X ⊗ X) ⊗≫ μ[X] := by
        rw [whisker_exchange, reassoc_of% hn]
        monoidal
    _ = p ⊗≫ (β_ X X).inv ⊗≫ X ◁ (X ◁ u ≫ (β_ (X ⊗ X) X).inv) ⊗≫
        (μ[X] ≫ l) ▷ (X ⊗ X) ⊗≫ μ[X] := by
        rw [whisker_exchange]
        monoidal
    _ = p ⊗≫ (β_ X X).inv ⊗≫ (X ◁ u) ▷ X ⊗≫ ((μ[X] ≫ l) ▷ (X ⊗ X) ≫ 𝟙_ C ◁ μ[X]) ⊗≫ 𝟙 _ := by
        rw [braiding_inv_naturality_right, braiding_inv_tensorUnit_left]
        monoidal
    _ = _ := by
        rw [← whisker_exchange, monodromy, insertCopairing, tensorHom_def']
        monoidal

open HandleCalculus.BP in
/-- A morphism that passes products on both sides acts on both strands of the monodromy through the
copairing. -/
theorem monodromy_tensor [MonObj X] {q : X ⟶ X} (h : q ▷ X ≫ μ[X] = μ[X] ≫ q)
    (h' : X ◁ q ≫ μ[X] = μ[X] ≫ q) (w : 𝟙_ C ⟶ X ⊗ X) :
    monodromy w ≫ (q ⊗ₘ q) = monodromy (w ≫ (q ⊗ₘ q)) := by
  rw [monodromy_eq, monodromy_eq, elemMul_tensor_right h', comp_mulLeft, comp_mulLeft,
    Category.assoc, elemMul_tensor_left h]

variable [HopfObj X] {l : X ⟶ 𝟙_ C} {L : 𝟙_ C ⟶ X} {v : X ≅ X} {w : 𝟙_ C ⟶ X ⊗ X}

open HandleCalculus.BP in
/-- **Axiom `(i5)` follows from the others.** -/
theorem antipode_integral_of_axioms (i1 : Δ[X] ≫ X ◁ l ≫ (ρ_ X).hom = l ≫ η[X])
    (i2 : (λ_ X).inv ≫ L ▷ X ≫ μ[X] = ε[X] ≫ L) (i3 : L ≫ l = 𝟙 (𝟙_ C))
    (r3 : v.hom ≫ 𝒮[X] = 𝒮[X] ≫ v.hom) (r4 : v.hom ≫ ε[X] = ε[X])
    (r5 : v.hom ▷ X ≫ μ[X] = μ[X] ≫ v.hom)
    (r6 : w = η[X] ≫ v.inv ≫ Δ[X] ≫ (v.hom ⊗ₘ v.hom))
    (r8 : v.inv ≫ Δ[X] = Δ[X] ≫ (β_ X X).inv ≫ monodromy w ≫ (v.inv ⊗ₘ v.inv)) :
    𝒮[X] ≫ l = l := by
  let T := (λ_ X).inv ≫ L ▷ X ≫ Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ (μ[X] ≫ l) ≫ (ρ_ X).hom
  have hT' : T ≫ 𝒮[X] = 𝟙 X := AntipodeInverse.slice_antipode i1 i2 i3
  have hT : 𝒮[X] ≫ T = 𝟙 X := by
    have := AntipodeInverse.isIso_antipode i1 i2 i3
    rw [← cancel_mono 𝒮[X], Category.assoc, hT', Category.comp_id, Category.id_comp]
  have r5' := mul_ribbon hT' r3 r5
  have q5 : v.inv ▷ X ≫ μ[X] = μ[X] ≫ v.inv := by
    rw [Iso.eq_comp_inv, Category.assoc, ← r5, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
      id_whiskerRight, Category.id_comp]
  have q5' : X ◁ v.inv ≫ μ[X] = μ[X] ≫ v.inv := by
    rw [Iso.eq_comp_inv, Category.assoc, ← r5', ← whiskerLeft_comp_assoc, Iso.inv_hom_id,
      whiskerLeft_id, Category.id_comp]
  have q4 : v.inv ≫ ε[X] = ε[X] := by rw [Iso.inv_comp_eq, r4]
  have hL : L ≫ v.inv = L := by
    have e := congrArg (η[X] ≫ · ≫ v.inv) i2
    simp only [Category.assoc] at e
    rw [← q5', ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc, i2,
      BimonObj.one_counit_assoc, reassoc_of% q4, BimonObj.one_counit_assoc] at e
    exact e.symm
  have hw : w ≫ (v.inv ⊗ₘ v.inv) = η[X] ≫ v.inv ≫ Δ[X] := by
    rw [r6]
    simp only [Category.assoc, tensorHom_comp_tensorHom, Iso.hom_inv_id, id_tensorHom_id,
      Category.comp_id]
  rw [monodromy_tensor q5 q5', hw] at r8
  have ha : L ≫ Δ[X] ≫ l ▷ X ≫ (λ_ X).hom = η[X] := by
    have e := contract_monodromy (L ≫ Δ[X]) (η[X] ≫ v.inv ≫ Δ[X]) l
    have hTe : (λ_ X).inv ≫ (L ≫ Δ[X]) ▷ X ≫ (α_ X X X).hom ≫ X ◁ (μ[X] ≫ l) ≫ (ρ_ X).hom = T := by
      simp only [T, comp_whiskerRight, Category.assoc]
    rw [hTe] at e
    simp only [Category.assoc] at e
    have hop := comulOp_antipodeInv' hT hT'
    rw [comulOp, Category.assoc] at hop
    rw [← reassoc_of% r8, reassoc_of% hL] at e
    rw [e, braiding_inv_naturality_left_assoc, hop, reassoc_of% q4, BimonObj.one_counit_assoc]
  have hl : T ≫ l = l := by
    calc T ≫ l = (λ_ X).inv ≫ (L ≫ Δ[X]) ▷ X ⊗≫ (X ◁ (μ[X] ≫ l) ≫ l ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
          simp only [T, Category.assoc, comp_whiskerRight]
          monoidal
      _ = (λ_ X).inv ≫ (L ≫ Δ[X] ≫ l ▷ X ≫ (λ_ X).hom) ▷ X ≫ μ[X] ≫ l := by
          rw [whisker_exchange]
          monoidal
      _ = l := by rw [ha, MonObj.one_mul_assoc, Iso.inv_hom_id_assoc]
  calc 𝒮[X] ≫ l = 𝒮[X] ≫ T ≫ l := by rw [hl]
    _ = l := by rw [reassoc_of% hT]

open HandleCalculus.BP in
/-- **Axiom `(r6)` follows from `(r8)`.** -/
theorem copairing_eq_of_axioms
    (r8 : v.inv ≫ Δ[X] = Δ[X] ≫ (β_ X X).inv ≫ monodromy w ≫ (v.inv ⊗ₘ v.inv)) :
    w = η[X] ≫ v.inv ≫ Δ[X] ≫ (v.hom ⊗ₘ v.hom) := by
  have h : η[X] ≫ comulOp X = (λ_ (𝟙_ C)).inv ≫ (η[X] ⊗ₘ η[X]) := by
    rw [comulOp, BimonObj.one_comul_assoc, MonObj.tensorObj.one_def, Category.assoc,
      braiding_inv_naturality, braiding_inv_tensorUnit_left]
    simp [← unitors_equal]
  rw [← comulOp_monodromy r8, reassoc_of% h, monodromy_eq, tensorHom_def, Category.assoc,
    whiskerLeft_elemMul, whiskerRight_elemMul, one_inl, one_elemMul, reassoc_of% one_inr,
    comp_mulLeft, elemMul_one]
  simp [← unitors_equal]

open HandleCalculus.BP in
/-- **Axiom `(r4)` follows from `(r5)`, `(r6)` and `(r7)`.** -/
theorem ribbon_counit_of_axioms (r5 : v.hom ▷ X ≫ μ[X] = μ[X] ≫ v.hom)
    (r6 : w = η[X] ≫ v.inv ≫ Δ[X] ≫ (v.hom ⊗ₘ v.hom))
    (r7 : w ≫ X ◁ Δ[X] = w ≫ insertCopairing w ≫ μ[X] ▷ (X ⊗ X)) :
    v.hom ≫ ε[X] = ε[X] := by
  obtain ⟨c, hc⟩ : ∃ c, c = η[X] ≫ v.hom ≫ ε[X] := ⟨_, rfl⟩
  -- the counit changes by a scalar
  have hv : v.hom ≫ ε[X] = ε[X] ≫ c := by
    calc v.hom ≫ ε[X] = (λ_ X).inv ≫ η[X] ▷ X ≫ v.hom ▷ X ≫ μ[X] ≫ ε[X] := by
          rw [reassoc_of% r5, MonObj.one_mul_assoc, Iso.inv_hom_id_assoc]
      _ = (λ_ X).inv ≫ (c ⊗ₘ ε[X]) ≫ (λ_ (𝟙_ C)).hom := by
          rw [BimonObj.mul_counit, hc]
          simp [tensorHom_def]
      _ = _ := by
          rw [tensorHom_def', Category.assoc, ← leftUnitor_inv_naturality_assoc, unitors_equal,
            rightUnitor_naturality, ← unitors_equal, Iso.inv_hom_id_assoc]
  -- the copairing is multiplied by that scalar
  have hw : w ≫ X ◁ ε[X] ≫ (ρ_ X).hom = c ≫ η[X] := by
    have e : (v.hom ⊗ₘ v.hom) ≫ X ◁ ε[X] = X ◁ ε[X] ≫ (v.hom ⊗ₘ c) := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hv,
        Category.comp_id, Category.id_comp]
    rw [r6]
    simp only [Category.assoc]
    rw [reassoc_of% e, ComonObj.comul_counit_assoc, tensorHom_def, Category.assoc,
      ← rightUnitor_inv_naturality_assoc, Iso.inv_hom_id_assoc, rightUnitor_inv_naturality_assoc,
      ← whisker_exchange_assoc, rightUnitor_naturality, ← unitors_equal,
      leftUnitor_naturality_assoc, unitors_equal, Iso.inv_hom_id_assoc]
  have hw' : w = c ≫ w := by
    calc w = (w ≫ X ◁ Δ[X]) ≫ X ◁ (X ◁ ε[X] ≫ (ρ_ X).hom) := by
          rw [Category.assoc, ← whiskerLeft_comp, ComonObj.comul_counit_assoc, Iso.inv_hom_id,
            whiskerLeft_id, Category.comp_id]
      _ = w ⊗≫ (((ρ_ X).inv ≫ X ◁ w ≫ (α_ X X X).inv ≫ μ[X] ▷ X) ▷ X ≫ (X ⊗ X) ◁ ε[X]) ⊗≫ 𝟙 _ := by
          rw [r7, insertCopairing]
          monoidal
      _ = (w ≫ X ◁ ε[X] ≫ (ρ_ X).hom) ≫ (ρ_ X).inv ≫ X ◁ w ≫ (α_ X X X).inv ≫ μ[X] ▷ X := by
          rw [← whisker_exchange]
          monoidal
      _ = c ⊗≫ (η[X] ▷ 𝟙_ C ≫ X ◁ w) ⊗≫ μ[X] ▷ X := by
          rw [hw]
          monoidal
      _ = c ≫ w ≫ (λ_ (X ⊗ X)).inv ≫ (α_ (𝟙_ C) X X).inv ≫ (η[X] ▷ X ≫ μ[X]) ▷ X := by
          rw [← whisker_exchange]
          monoidal
      _ = c ≫ w := by
          rw [MonObj.one_mul]
          monoidal
  have h := congrArg (· ≫ (v.inv ⊗ₘ v.inv) ≫ X ◁ ε[X] ≫ (ρ_ X).hom ≫ v.hom ≫ ε[X]) hw'
  rw [r6] at h
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id, id_tensorHom_id,
    Category.id_comp, ComonObj.comul_counit_assoc, Iso.inv_hom_id_assoc, BimonObj.one_counit,
    Category.comp_id] at h
  rw [hv, ← h, Category.comp_id]

end CategoryTheory.BPHopfObj
