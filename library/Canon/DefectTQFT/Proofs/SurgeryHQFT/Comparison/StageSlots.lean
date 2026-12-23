/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.BookStages
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.BookRowLabels
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.CrossInverse
import Canon.Lemmas.StateSum.RowLetter

/-!
# The slits of the stages of an open book

A strand with the leg `h` and the component `c` is a slit cut in the degree `h⁻¹`, with the two
labels of `c`.  When these have the degrees `(d c)⁻¹` and `1` the induced object of the slit has
the inverse of the degree of the strand, and a crossing of strands is the opposite letter on
slits.  So the slits of the stages of an open book follow the letters of its word, and at the two
ends they are those of the presentation.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.strandSlot`: the slit of a strand.

## Main results

* `Stages.map_strandSlot_crossRow`: crossings are letters.
* `Presentation.rowSlots_stageEdge_succ`, `Presentation.wordLetters_rowSlots`: the slits follow
  the letters.
* `Presentation.rowSlots_stageEdge_zero`, `Presentation.rowSlots_stageEdge_length`: the ends.
* `Presentation.slotDegree_rowSlots`: their degrees.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CenterInduction TensorCat StateSum
open scoped Manifold ContDiff

universe u u₁ v₁ w' v'

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

open BookPage Stages
open ReshetikhinTuraev (Component)
open TensorCat.Grading.GCentre (duals)

namespace Stages

variable {G : Type w'} {ι : Type} {I : Type*}

/-- **The slit of a strand**: cut in the inverse of the degree of the leg, with the two labels of
the component, the upper first. -/
def strandSlot [Inv G] (σ : ι × Bool → I) (s : G × ι) : G × I × I :=
  (s.1⁻¹, σ (s.2, true), σ (s.2, false))

variable [Group G] {d : ι → G} {deg : I → G} {σ : ι × Bool → I}

/-- The slit of a strand has the inverse of the degree of the strand. -/
theorem slotDegree_strandSlot (h₁ : ∀ c, deg (σ (c, false)) = 1)
    (h₂ : ∀ c, deg (σ (c, true)) = (d c)⁻¹) (s : G × ι) :
    slotDegree deg (strandSlot σ s) = (strandDegree d s)⁻¹ := by
  simp [slotDegree, strandSlot, strandDegree, h₁, h₂, mul_assoc]

/-- **A crossing of strands is the opposite letter on their slits.** -/
theorem map_strandSlot_crossRow (h₁ : ∀ c, deg (σ (c, false)) = 1)
    (h₂ : ∀ c, deg (σ (c, true)) = (d c)⁻¹) : ∀ (i : ℕ) (e : Bool) (r : List (G × ι)),
    (crossRow d i e r).map (strandSlot σ) = letterRow deg i (!e) (r.map (strandSlot σ))
  | 0, true, [] => rfl
  | 0, false, [] => rfl
  | 0, true, [_] => rfl
  | 0, false, [_] => rfl
  | 0, true, a :: b :: r => by
    simp only [crossRow, List.map_cons, Bool.not_true, letterRow,
      slotDegree_strandSlot h₁ h₂]
    simp [strandSlot]
  | 0, false, a :: b :: r => by
    simp only [crossRow, List.map_cons, Bool.not_false, letterRow,
      slotDegree_strandSlot h₁ h₂]
    simp [strandSlot]
  | _ + 1, _, [] => rfl
  | i + 1, e, a :: r => congrArg (strandSlot σ a :: ·) (map_strandSlot_crossRow h₁ h₂ i e r)

variable (deg) in
/-- The slits after one more letter. -/
theorem wordLetters_concat {n : ℕ} (a : Fin (n - 1) × Bool) :
    ∀ (w : List (Fin (n - 1) × Bool)) (ts : List (G × I × I)),
      wordLetters deg (w ++ [a]) ts = letterRow deg a.1.val a.2 (wordLetters deg w ts)
  | [], _ => rfl
  | b :: w, ts => wordLetters_concat a w (letterRow deg b.1.val b.2 ts)

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [RightRigidCategory C]
  {γ : Grading G C} {n : G → ℕ}
  {R : ∀ g, Fin (n g) → C} (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)] {S S' : I → C}
  {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} (D : ∀ j, TraceDual tr (S j) (S' j))
  (hS : ∀ j, γ.component (deg j) (S j))

include hR D hS in
/-- **The degree of the objects of some slits**: that of their end times the inverse of the
product of the degrees of their strands. -/
theorem component_slotsObj_strandSlot (h₁ : ∀ c, deg (σ (c, false)) = 1)
    (h₂ : ∀ c, deg (σ (c, true)) = (d c)⁻¹) {g : G} {X : C} (hX : γ.component g X) :
    ∀ r : List (G × ι), γ.component (g * ((r.map (strandDegree d)).prod)⁻¹)
      (slotsObj S S' R (r.map (strandSlot σ)) X)
  | [] => by simpa [slotsObj] using hX
  | s :: r => by
    have h := γ.tensor_mem (component_slotsObj_strandSlot h₁ h₂ hX r)
      (component_cutObj deg hR D hS (strandSlot σ s))
    rw [slotDegree_strandSlot h₁ h₂, mul_assoc, ← mul_inv_rev] at h
    rw [List.map_cons, List.map_cons, List.prod_cons]
    exact h

end Stages

namespace Presentation

variable {n : ℕ} {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {M : Type} [TopologicalSpace M] [T2Space M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold J ∞ M]
  {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : Component w → G}
  {o : Manifold.Orientation J M} {g : C(M, X)} (P : Presentation φ w t d o g)
  {C : Fin (bookLayering w).flips → Set (page n)} {h : ℕ → page n → ℝ}
  (hh : IsHeights (fun k => (bookLayering w).quad k '' innerSquare) C h) {ρ : PathDegree M G}
  (hρ : P.IsRowLabelled ρ t d) {I : Type*} {deg : I → G} (σ : Component w × Bool → I)
  (h₁ : ∀ c, deg (σ (c, false)) = 1) (h₂ : ∀ c, deg (σ (c, true)) = (d c)⁻¹)

/-- The side of a stage from the bottom to a right end, run backwards, inverts the leg. -/
theorem stageEdge_cut {j : ℕ} (hρ : P.IsRowLabelled ρ t d) (hj : j ≤ (bookWord w).length)
    (l : Fin n) : P.stageEdge hh ρ j (.inl (l, false)) 2 0 =
      (blockOf (stageLab w j) (P.stageEdge hh ρ j) l).leg⁻¹ := by
  have htr : ∀ a b c : Fin 3, P.stageEdge hh ρ j (.inl (l, false)) a c =
      P.stageEdge hh ρ j (.inl (l, false)) a b * P.stageEdge hh ρ j (.inl (l, false)) b c :=
    fun a b c => Layering.stageDegree_trans ((bookLayering w).withHeights hh) P.isBookMap_bookMap ρ
      (letterStart_le hj) _ a b c
  rw [← (P.isEdgeDegree_stageEdge hh hρ hj).slot_leg l]
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← htr]
  exact right_eq_mul.1 (htr 2 2 2)

include hρ in
/-- The slits of a stage are those of the strands at its legs. -/
theorem rowSlots_stageEdge {j : ℕ} (hj : j ≤ (bookWord w).length) :
    rowSlots (P.stageEdge hh ρ j) (slitPair (stageLab w j) σ) =
      (legs (rowOf (stageLab w j) (P.stageEdge hh ρ j)).blocks).map (strandSlot σ) := by
  simp only [rowSlots, legs, rowOf, List.map_ofFn]
  exact congrArg _ (funext fun l => Prod.ext (P.stageEdge_cut hh hρ hj l) rfl)

include hρ in
/-- **The strands at the legs follow the crossings**, those opposite to the letters. -/
theorem legs_stageEdge_succ {j : ℕ} (hj : j < (bookWord w).length) :
    legs (rowOf (stageLab w (j + 1)) (P.stageEdge hh ρ (j + 1))).blocks =
      crossRow d (bookWord w)[j].1.val (!(bookWord w)[j].2)
        (legs (rowOf (stageLab w j) (P.stageEdge hh ρ j)).blocks) := by
  have h := (P.cross_stageEdge hh hρ hj).2
  cases hb : (bookWord w)[j].2 <;> rw [hb] at h <;> simp only [IsCrossing] at h
  · rw [h]
    exact legs_crossBlocks _ _ _ _
  · rw [h]
    exact ((congrArg (crossRow d _ false) (legs_crossBlocks _ _ _ _)).trans
      (crossRow_crossRow_not d _ true _)).symm

include hρ h₁ h₂ in
/-- **The slits after a letter are those of the letter.** -/
theorem rowSlots_stageEdge_succ {j : ℕ} (hj : j < (bookWord w).length) :
    rowSlots (P.stageEdge hh ρ (j + 1)) (slitPair (stageLab w (j + 1)) σ) =
      letterRow deg (bookWord w)[j].1.val (bookWord w)[j].2
        (rowSlots (P.stageEdge hh ρ j) (slitPair (stageLab w j) σ)) := by
  rw [P.rowSlots_stageEdge hh hρ σ hj, P.rowSlots_stageEdge hh hρ σ hj.le,
    P.legs_stageEdge_succ hh hρ hj, map_strandSlot_crossRow h₁ h₂, Bool.not_not]

include hρ in
/-- **Before the first letter the slits are those of the presentation.** -/
theorem rowSlots_stageEdge_zero :
    rowSlots (P.stageEdge hh ρ 0) (slitPair (stageLab w 0) σ) =
      List.ofFn fun l => ((t l)⁻¹, slitPair (Component.mk w) σ l) := by
  rw [P.rowSlots_stageEdge hh hρ σ (Nat.zero_le _), P.stageEdge_zero hh ρ, (stageLab_ends w).1,
    P.legs_bookRow hh hρ, slotRow, List.map_ofFn]
  rfl

include hρ in
/-- **After the last letter the slits are again those of the presentation.** -/
theorem rowSlots_stageEdge_length :
    rowSlots (P.stageEdge hh ρ (bookWord w).length)
        (slitPair (stageLab w (bookWord w).length) σ) =
      List.ofFn fun l => ((t l)⁻¹, slitPair (Component.mk w) σ l) := by
  rw [← P.rowSlots_stageEdge_zero hh hρ σ, P.stageEdge_length hh ρ, P.stageEdge_zero hh ρ,
    (stageLab_ends w).1, (stageLab_ends w).2]

include hρ h₁ h₂ in
/-- **The slits of a stage are those after its letters.** -/
theorem wordLetters_rowSlots : ∀ {j : ℕ}, j ≤ (bookWord w).length →
    wordLetters deg ((bookWord w).take j)
        (rowSlots (P.stageEdge hh ρ 0) (slitPair (stageLab w 0) σ)) =
      rowSlots (P.stageEdge hh ρ j) (slitPair (stageLab w j) σ)
  | 0, _ => rfl
  | j + 1, hj => by
    rw [List.take_succ_eq_append_getElem hj, wordLetters_concat,
      wordLetters_rowSlots (Nat.le_of_succ_le hj), P.rowSlots_stageEdge_succ hh hρ σ h₁ h₂ hj]

include hρ h₁ h₂ in
/-- **The slit at a slot of a stage has the inverse of the degree of the strand at its leg.** -/
theorem slotDegree_rowSlots {j : ℕ} (hj : j ≤ (bookWord w).length) (l : Fin n) :
    slotDegree deg (P.stageEdge hh ρ j (.inl (l, false)) 2 0, slitPair (stageLab w j) σ l) =
      (strandDegree d ((blockOf (stageLab w j) (P.stageEdge hh ρ j) l).leg, stageLab w j l))⁻¹ := by
  rw [P.stageEdge_cut hh hρ hj l]
  exact slotDegree_strandSlot h₁ h₂ (_, _)

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [RightRigidCategory C]
  {γ : Grading G C} {N : G → ℕ}
  {R : ∀ g, Fin (N g) → C} (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)] {S S' : I → C}
  {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} (D : ∀ j, TraceDual tr (S j) (S' j))
  (hS : ∀ j, γ.component (deg j) (S j))

include hρ h₁ h₂ hR D hS in
/-- **The degree of the objects of the slits of a stage.** -/
theorem component_slotsObj_rowSlots {j : ℕ} (hj : j ≤ (bookWord w).length) {g : G} {Y : C}
    (hY : γ.component g Y) :
    γ.component
      (g * (((legs (rowOf (stageLab w j) (P.stageEdge hh ρ j)).blocks).map
        (strandDegree d)).prod)⁻¹)
      (slotsObj S S' R (rowSlots (P.stageEdge hh ρ j) (slitPair (stageLab w j) σ)) Y) := by
  rw [P.rowSlots_stageEdge hh hρ σ hj]
  exact component_slotsObj_strandSlot hR D hS h₁ h₂ hY _

end Presentation

end DefectTQFT.SurgeryHQFT.OpenBook

end
