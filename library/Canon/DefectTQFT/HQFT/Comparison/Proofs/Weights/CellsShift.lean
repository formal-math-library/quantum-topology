/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Weights.CollarFactor

/-!
# The cuts of cells and the moves of a row

The weight of a morphism of slits at cells vanishes unless every cut has the degree of its slit.
The degrees inside cells with states are those of their sides, so a moved row is covered at a moved
end when the moved degrees of the sides are.

## Main results

* `FieldTheoryResults.CouponWeights.slotsFactor_eq_zero_of_cut`: cuts of other degrees.
* `FieldTheoryResults.CouponWeights.isCellsCovered_moved`: a moved row of cells with states.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CenterInduction TensorCat TensorNetwork
  TensorCat.Grading.GCentre StateSum FieldTheoryResults.CouponRows
open DefectTQFT DefectTQFT.SurgeryHQFT FieldTheoryResults.SurgeryHQFT

universe u u₁ v₁ w'

noncomputable section

namespace FieldTheoryResults.CouponWeights

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} {G : Type w'} [Group G] [DecidableEq G]
  {γ : Grading G C} {n : G → ℕ} {R : ∀ g, Fin (n g) → C}
  (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)]
  {J : Type*} [Fintype J] [DecidableEq J] {S S' : J → C} (D : ∀ j, TraceDual tr (S j) (S' j))
  {deg : J → G} {I₀ : Type*} {B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)}
  {B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b)} (hS : ∀ j, γ.component (deg j) (S j))

omit [Fintype J] [DecidableEq J] [MonoidalLinear k C] [PivotalCategoryB C] in
/-- Cells with a cut of another degree have a zero vector. -/
theorem cellsVector_eq_zero_of_cut : ∀ (ts : List (G × J × J)) (v : J) (l : List (Cell J I₀))
    {X : C} (e : ∀ j, S j ⟶ X), ¬ List.Forall₂ (fun t y => deg y.cut = t.1) ts l →
      cellsVector S S' D B B' hR hS ts v l e = 0
  | [], _, [], _, _, h => absurd List.Forall₂.nil h
  | [], _, _ :: _, _, _, _ => rfl
  | _ :: _, _, [], _, _, _ => rfl
  | t :: ts, v, y :: l, X, e, h => by
    change cellVector S S' D B B' hR hS t v y ≫ _ = 0
    by_cases h₀ : deg y.cut = t.1
    · rw [cellsVector_eq_zero_of_cut ts y.side l e fun hl => h (List.Forall₂.cons h₀ hl),
        MonoidalPreadditive.zero_whiskerRight]
      exact comp_zero
    · rw [show cellVector S S' D B B' hR hS t v y = 0 by
        simp [cellVector, cutIota, h₀, monoidalComp]]
      exact zero_comp

omit [DecidableEq J] [MonoidalLinear k C] [PivotalCategoryB C] in
/-- Cells with a cut of another degree have a zero covector. -/
theorem cellsCovector_eq_zero_of_cut : ∀ (ts : List (G × J × J)) (v : J) (l : List (Cell J I₀))
    {X : C} (e : ∀ j, X ⟶ S j), ¬ List.Forall₂ (fun t y => deg y.cut = t.1) ts l →
      cellsCovector S S' D B B' hR hS ts v l e = 0
  | [], _, [], _, _, h => absurd List.Forall₂.nil h
  | [], _, _ :: _, _, _, _ => rfl
  | _ :: _, _, [], _, _, _ => rfl
  | t :: ts, v, y :: l, X, e, h => by
    change _ ≫ cellCovector S S' D B B' hR hS t v y = 0
    by_cases h₀ : deg y.cut = t.1
    · rw [cellsCovector_eq_zero_of_cut ts y.side l e fun hl => h (List.Forall₂.cons h₀ hl),
        MonoidalPreadditive.zero_whiskerRight]
      exact zero_comp
    · rw [show cellCovector S S' D B B' hR hS t v y = 0 by
        simp [cellCovector, cutPi, h₀, monoidalComp]]
      exact comp_zero

omit [MonoidalLinear k C] [PivotalCategoryB C] in
/-- **The weight of a morphism of slits vanishes at a cut of another degree.** -/
theorem slotsFactor_eq_zero_of_cut {ts us : List (G × J × J)}
    (m : slotsObj S S' R ts (𝟙_ C) ⟶ slotsObj S S' R us (𝟙_ C)) (v t' : J)
    (l y : List (Cell J I₀))
    (h : ¬ List.Forall₂ (fun t x => deg x.cut = t.1) ts l ∨
      ¬ List.Forall₂ (fun t x => deg x.cut = t.1) us y) :
    slotsFactor hR D B B' hS m v t' l y = 0 := by
  rcases h with h | h
  · simp [slotsFactor, cellsVector_eq_zero_of_cut hR D hS ts v l _ h]
  · simp [slotsFactor, cellsCovector_eq_zero_of_cut hR D hS us v y _ h]

variable [DecidableEq I₀] {st : J → J → J → Finset I₀} (hst : IsStateBases S B B' tr st)

include hS hst in
omit [Fintype J] [DecidableEq J] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [DecidableEq G] in
/-- **A row of cells with states moved by `b` is covered at its end moved by `a` and `b`**, if the
so moved degrees of the labels of the cells are. -/
theorem isCellsCovered_moved {a b : G} {p : J → Prop}
    (hp : ∀ j, p j → Graded.Covers γ deg S (a * deg j) ∧ Graded.Covers γ deg S (deg j * b) ∧
      Graded.Covers γ deg S (a * deg j * b)) (t' : J) :
    ∀ (ts : List (G × J × J)) (v : J) (l : List (Cell J I₀)), IsStateCells deg st t' ts v l →
      p v → (∀ y ∈ l, p y.upLeft ∧ p y.downLeft ∧ p y.upRight ∧ p y.cut ∧ p y.side) →
      IsCellsCovered S γ deg (ts.map fun t => (t.1 * b, t.2)) (a * deg t' * b) ∧
        cellsDegree deg (ts.map fun t => (t.1 * b, t.2)) (a * deg t' * b) = a * deg v * b
  | [], v, [], h, _, _ => ⟨trivial, by rw [show v = t' from h]; rfl⟩
  | [], _, _ :: _, h, _, _ => h.elim
  | _ :: _, _, [], h, _, _ => h.elim
  | t :: ts, v, y :: l, h, hv, hl => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := deg_of_isStateCell S B B' hS hst h.1
    obtain ⟨pu, pd, pr, pc, ps⟩ := hl y List.mem_cons_self
    obtain ⟨ih, e⟩ := isCellsCovered_moved hp t' ts y.side l h.2 ps fun z hz =>
      hl z (List.mem_cons_of_mem _ hz)
    have eR : cellsDegree deg (ts.map fun t => (t.1 * b, t.2)) (a * deg t' * b) * (t.1 * b)⁻¹ =
        a * deg y.upRight := by
      rw [e, ← h.1.1, h₄]
      group
    have eU : a * deg y.upRight * deg t.2.1 = a * deg y.upLeft := by rw [mul_assoc, ← h₂]
    have eD : (deg t.2.2)⁻¹ * (t.1 * b) = deg y.downLeft * b := by
      rw [← h.1.1, h₃]
      group
    have eV : cellsDegree deg ((t :: ts).map fun t => (t.1 * b, t.2)) (a * deg t' * b) =
        a * deg v * b := by
      simp only [List.map_cons, cellsDegree, eR, eU, eD, h₁]
      group
    refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, ih⟩, eV⟩
    · show Graded.Covers γ deg S (t.1 * b)
      rw [← h.1.1]
      exact (hp _ pc).2.1
    · rw [eR]
      exact (hp _ pr).1
    · show Graded.Covers γ deg S (_ * (t.1 * b)⁻¹ * deg t.2.1)
      rw [eR, eU]
      exact (hp _ pu).1
    · show Graded.Covers γ deg S ((deg t.2.2)⁻¹ * (t.1 * b))
      rw [eD]
      exact (hp _ pd).2.1
    · rw [show ((t.1 * b, t.2) :: ts.map fun t => (t.1 * b, t.2)) =
        (t :: ts).map fun t => (t.1 * b, t.2) from rfl, eV]
      exact (hp _ hv).2.2

end FieldTheoryResults.CouponWeights

end
