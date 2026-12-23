/-
Three simple objects with the Ising fusion rules, placed at the empty diagram, the one-box
diagram and the row of two boxes, decompose tensor products with the middle one along any
relation that has the neighbours of these three diagrams.
-/
import Canon.Lemmas.BoxRule.SimpleBiproduct
import Canon.Lemmas.BoxRule.YoungDiagram
import Mathlib.CategoryTheory.Monoidal.Category

/-!
# The Ising fusion rules on three Young diagrams

* `YoungDiagram.colLen_le_one_and_rowLen_le_two_iff`: the diagrams with at most one row and at
  most two columns are the empty diagram, the one-box diagram and the row of two boxes.
* `YoungDiagram.oneBox_row_two_iff`: the diagrams one box away from the row of two boxes.
* `TubaWenzl.ising_rule`: three simple objects `P`, `σ`, `Q` with `P ⊗ σ ≅ σ`, `Q ⊗ σ ≅ σ` and
  `σ ⊗ σ ≅ P ⊕ Q`, placed at these three diagrams, are simple, exhaust the simple objects
  without repetition, and the tensor product of each with `σ` is the biproduct of its
  neighbours among the three.
-/

namespace YoungDiagram

/-- The diagrams with at most one row and at most two columns are the empty diagram, the
one-box diagram and the row of two boxes. -/
theorem colLen_le_one_and_rowLen_le_two_iff (μ : YoungDiagram) :
    μ.colLen 0 ≤ 1 ∧ μ.rowLen 0 ≤ 2 ↔
      μ = ⊥ ∨ μ = ofRowLens [1] (by decide) ∨ μ = ofRowLens [2] (by decide) := by
  constructor
  · rintro ⟨hc, hr⟩
    have h := eq_hrow_of_colLen_le_one hc
    generalize μ.rowLen 0 = a at h hr
    subst h
    interval_cases a
    · exact Or.inl hrow_zero
    · exact Or.inr (Or.inl hrow_one)
    · exact Or.inr (Or.inr (ofRowLens_singleton 2 _).symm)
  · rintro (rfl | rfl | rfl)
    · rw [← hrow_zero, rowLen_hrow]
      exact ⟨colLen_hrow_le 0, by omega⟩
    · rw [← hrow_one, rowLen_hrow]
      exact ⟨colLen_hrow_le 1, by omega⟩
    · rw [ofRowLens_singleton 2, rowLen_hrow]
      exact ⟨colLen_hrow_le 2, le_rfl⟩

/-- The diagrams one box away from the row of two boxes: the row of three boxes, the hook with
three boxes and the one-box diagram. -/
theorem oneBox_row_two_iff (ν : YoungDiagram) :
    ((ofRowLens [2] (by decide) ≤ ν ∧ ν.card = (ofRowLens [2] (by decide)).card + 1) ∨
      (ν ≤ ofRowLens [2] (by decide) ∧ (ofRowLens [2] (by decide)).card = ν.card + 1)) ↔
    ν = ofRowLens [3] (by decide) ∨ ν = ofRowLens [2, 1] (by decide) ∨
      ν = ofRowLens [1] (by decide) := by
  have h := oneBox_hrow_succ_iff 1 ν
  rw [← ofRowLens_singleton (1 + 1) (by decide), ← ofRowLens_singleton (1 + 2) (by decide),
    hrow_one] at h
  exact h

end YoungDiagram

namespace TubaWenzl

open YoungDiagram CategoryTheory MonoidalCategory Limits

universe v u

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [MonoidalCategory C]

/-- Let `P`, `Q`, `σ` be simple objects, `P` not isomorphic to `Q`, such that every simple
object is isomorphic to one of the three, `P ⊗ σ ≅ σ`, `Q ⊗ σ ≅ σ` and `σ ⊗ σ` is a direct sum
of `P` and `Q`. Let `S` consist of the empty diagram, the one-box diagram and the row of two
boxes, and let `R` be a relation under which the empty diagram has the one-box diagram as only
neighbour, the one-box diagram has the empty diagram and the row and the column of two boxes,
and the row of two boxes has the row of three boxes, the hook and the one-box diagram. Then
every family with `P` at the empty diagram, `σ` at the one-box diagram and `Q` at the row of
two boxes has simple members on `S`, every simple object is isomorphic to exactly one of them,
and the tensor product of each with `σ` is the biproduct of its neighbours in `S`. -/
theorem ising_rule {P Q σ : C} [Simple P] [Simple Q] [Simple σ] (hPQ : IsEmpty (P ≅ Q))
    (hall : ∀ Y : C, Simple Y → Nonempty (Y ≅ P) ∨ Nonempty (Y ≅ Q) ∨ Nonempty (Y ≅ σ))
    (hPσ : Nonempty (P ⊗ σ ≅ σ)) (hQσ : Nonempty (Q ⊗ σ ≅ σ))
    (hσσ : (∃ b : BinaryBicone P Q, Nonempty b.IsBilimit ∧ Nonempty (σ ⊗ σ ≅ b.pt)) ∨
      ∃ b : BinaryBicone Q P, Nonempty b.IsBilimit ∧ Nonempty (σ ⊗ σ ≅ b.pt))
    {S : Set YoungDiagram} {R : YoungDiagram → YoungDiagram → Prop}
    (hS : ∀ μ, μ ∈ S ↔ μ = ⊥ ∨ μ = ofRowLens [1] (by decide) ∨ μ = ofRowLens [2] (by decide))
    (hR0 : ∀ ν, R ⊥ ν ↔ ν = ofRowLens [1] (by decide))
    (hR1 : ∀ ν, R (ofRowLens [1] (by decide)) ν ↔
      ν = ⊥ ∨ ν = ofRowLens [2] (by decide) ∨ ν = ofRowLens [1, 1] (by decide))
    (hR2 : ∀ ν, R (ofRowLens [2] (by decide)) ν ↔
      ν = ofRowLens [3] (by decide) ∨ ν = ofRowLens [2, 1] (by decide) ∨
        ν = ofRowLens [1] (by decide))
    {X : YoungDiagram → C} (hX0 : X ⊥ = P) (hX1 : X (ofRowLens [1] (by decide)) = σ)
    (hX2 : X (ofRowLens [2] (by decide)) = Q) :
    (∀ μ ∈ S, Simple (X μ)) ∧ (∀ Z : C, Simple Z → ∃! μ, μ ∈ S ∧ Nonempty (Z ≅ X μ)) ∧
      ∀ μ ∈ S, ∃ _ : HasBiproduct fun ν : {ν // ν ∈ S ∧ R μ ν} => X ν,
        Nonempty (X μ ⊗ X (ofRowLens [1] (by decide)) ≅
          ⨁ fun ν : {ν // ν ∈ S ∧ R μ ν} => X ν) := by
  obtain ⟨ePσ⟩ := hPσ
  obtain ⟨eQσ⟩ := hQσ
  have hmem0 : (⊥ : YoungDiagram) ∈ S := (hS _).mpr (Or.inl rfl)
  have hmem1 : ofRowLens [1] (by decide) ∈ S := (hS _).mpr (Or.inr (Or.inl rfl))
  have hmem2 : ofRowLens [2] (by decide) ∈ S := (hS _).mpr (Or.inr (Or.inr rfl))
  have hσsq : IsEmpty (σ ≅ σ ⊗ σ) := by
    rcases hσσ with ⟨b, -, ⟨e⟩⟩ | ⟨b, -, ⟨e⟩⟩
    · exact ⟨fun f => (Simple.isEmpty_iso_binaryBicone_pt (Z := σ) b).false (f ≪≫ e)⟩
    · exact ⟨fun f => (Simple.isEmpty_iso_binaryBicone_pt (Z := σ) b).false (f ≪≫ e)⟩
  have hσP : IsEmpty (σ ≅ P) :=
    ⟨fun e => hσsq.false (ePσ.symm ≪≫ whiskerRightIso e.symm σ)⟩
  have hσQ : IsEmpty (σ ≅ Q) :=
    ⟨fun e => hσsq.false (eQσ.symm ≪≫ whiskerRightIso e.symm σ)⟩
  have hne02 : (⊥ : YoungDiagram) ≠ ofRowLens [2] (by decide) := ne_of_cells_ne (by decide)
  have e0 : X ⊥ ≅ P := eqToIso hX0
  have e1 : X (ofRowLens [1] (by decide)) ≅ σ := eqToIso hX1
  have e2 : X (ofRowLens [2] (by decide)) ≅ Q := eqToIso hX2
  have hinj : ∀ μ ∈ S, ∀ ν ∈ S, Nonempty (X μ ≅ X ν) → μ = ν := by
    rintro μ hμ ν hν ⟨f⟩
    rcases (hS μ).mp hμ with rfl | rfl | rfl <;> rcases (hS ν).mp hν with rfl | rfl | rfl
    · rfl
    · exact (hσP.false (e1.symm ≪≫ f.symm ≪≫ e0)).elim
    · exact (hPQ.false (e0.symm ≪≫ f ≪≫ e2)).elim
    · exact (hσP.false (e1.symm ≪≫ f ≪≫ e0)).elim
    · rfl
    · exact (hσQ.false (e1.symm ≪≫ f ≪≫ e2)).elim
    · exact (hPQ.false (e0.symm ≪≫ f.symm ≪≫ e2)).elim
    · exact (hσQ.false (e1.symm ≪≫ f.symm ≪≫ e2)).elim
    · rfl
  have hnot : ∀ {ν : YoungDiagram}, ν ∈ S → ν ≠ ofRowLens [1, 1] (by decide) ∧
      ν ≠ ofRowLens [3] (by decide) ∧ ν ≠ ofRowLens [2, 1] (by decide) := by
    intro ν hν
    rcases (hS ν).mp hν with rfl | rfl | rfl <;>
      exact ⟨ne_of_cells_ne (by decide), ne_of_cells_ne (by decide), ne_of_cells_ne (by decide)⟩
  refine ⟨fun μ hμ => ?_, fun Z hZ => ?_, fun μ hμ => ?_⟩
  · rcases (hS μ).mp hμ with rfl | rfl | rfl
    · rw [hX0]; infer_instance
    · rw [hX1]; infer_instance
    · rw [hX2]; infer_instance
  · have huniq : ∀ μ ∈ S, Nonempty (Z ≅ X μ) → ∀ ν, ν ∈ S ∧ Nonempty (Z ≅ X ν) → ν = μ :=
      fun μ hμ ⟨f⟩ ν ⟨hν, ⟨g⟩⟩ => hinj ν hν μ hμ ⟨g.symm ≪≫ f⟩
    rcases hall Z hZ with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · exact ⟨⊥, ⟨hmem0, ⟨e ≪≫ e0.symm⟩⟩, huniq _ hmem0 ⟨e ≪≫ e0.symm⟩⟩
    · exact ⟨_, ⟨hmem2, ⟨e ≪≫ e2.symm⟩⟩, huniq _ hmem2 ⟨e ≪≫ e2.symm⟩⟩
    · exact ⟨_, ⟨hmem1, ⟨e ≪≫ e1.symm⟩⟩, huniq _ hmem1 ⟨e ≪≫ e1.symm⟩⟩
  · rcases (hS μ).mp hμ with rfl | rfl | rfl
    · exact exists_iso_biproduct_of_forall_eq _
        ⟨ofRowLens [1] (by decide), hmem1, (hR0 _).mpr rfl⟩
        (fun j => Subtype.ext ((hR0 _).mp j.2.2)) hX1 ((e0 ⊗ᵢ e1) ≪≫ ePσ)
    · have hJ : ∀ j : {ν // ν ∈ S ∧ R (ofRowLens [1] (by decide)) ν},
          j.1 = ⊥ ∨ j.1 = ofRowLens [2] (by decide) := fun j => by
        rcases (hR1 _).mp j.2.2 with hj | hj | hj
        · exact Or.inl hj
        · exact Or.inr hj
        · exact absurd hj (hnot j.2.1).1
      rcases hσσ with ⟨b, ⟨hb⟩, ⟨eσσ⟩⟩ | ⟨b, ⟨hb⟩, ⟨eσσ⟩⟩
      · exact exists_iso_biproduct_of_forall_eq_or _
          (a := ⟨⊥, hmem0, (hR1 _).mpr (Or.inl rfl)⟩)
          (b := ⟨ofRowLens [2] (by decide), hmem2, (hR1 _).mpr (Or.inr (Or.inl rfl))⟩)
          (fun hab => hne02 (congrArg Subtype.val hab))
          (fun j => (hJ j).imp Subtype.ext Subtype.ext) hX0 hX2 b hb ((e1 ⊗ᵢ e1) ≪≫ eσσ)
      · exact exists_iso_biproduct_of_forall_eq_or _
          (a := ⟨ofRowLens [2] (by decide), hmem2, (hR1 _).mpr (Or.inr (Or.inl rfl))⟩)
          (b := ⟨⊥, hmem0, (hR1 _).mpr (Or.inl rfl)⟩)
          (fun hab => hne02 (congrArg Subtype.val hab).symm)
          (fun j => (hJ j).symm.imp Subtype.ext Subtype.ext) hX2 hX0 b hb
          ((e1 ⊗ᵢ e1) ≪≫ eσσ)
    · refine exists_iso_biproduct_of_forall_eq _
        ⟨ofRowLens [1] (by decide), hmem1, (hR2 _).mpr (Or.inr (Or.inr rfl))⟩
        (fun j => Subtype.ext ?_) hX1 ((e2 ⊗ᵢ e1) ≪≫ eQσ)
      rcases (hR2 _).mp j.2.2 with hj | hj | hj
      · exact absurd hj (hnot j.2.1).2.1
      · exact absurd hj (hnot j.2.1).2.2
      · exact hj

end TubaWenzl
