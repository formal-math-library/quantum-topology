/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.BookLetterRow
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.BookRowKernels
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.RowsSetting
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.StageSlots
import Canon.Lemmas.StateSum.RowWord

/-!
# The sum over the colourings of the rows of an open book as a trace

When the operator of the excursions at rest is the identity on the colourings of the row and the
operator of every letter carries the tree of its window to the trees after it, the closed sum over
the colourings of the rows of an open book is the trace of the morphism of the word of the book on
the morphisms into the sides of the row.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Presentation.sum_rowColourings_eq_trace`: the trace.
-/

open Set Function CategoryTheory CategoryTheory.Limits MonoidalCategory CenterInduction TensorCat
  TensorCat.Grading.GCentre StateSum
open scoped Manifold ContDiff

universe w' v' u u₁ v₁

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Presentation

open Stages
open ReshetikhinTuraev (Component)

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G] [DecidableEq G]
  {φ : FundamentalGroup.Concat X x ≃* G} {M : Type} [TopologicalSpace M] [T2Space M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {Jm : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold Jm ∞ M]
  {m : ℕ} {w : List (Fin (m - 1) × Bool)} {t : Fin m → G} {d : Component w → G}
  {o : Manifold.Orientation Jm M} {g : C(M, X)} (P : Presentation φ w t d o g)
  {Cs : Fin (bookLayering w).flips → Set (page m)} {h : ℕ → page m → ℝ}
  (hh : IsHeights (fun k => (bookLayering w).quad k '' innerSquare) Cs h) {ρ : PathDegree M G}
  (hρ : P.IsRowLabelled ρ t d)
  {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k}
  {γ : Grading G C} {J : Type*} [Fintype J] [DecidableEq J] {S S' : J → C} {deg : J → G}
  (D : ∀ j, TraceDual tr (S j) (S' j)) (hS : Graded.IsLabelFamily k γ deg S)
  {n : G → ℕ} {R : ∀ g, Fin (n g) → C} (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)]
  {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
  (Bv : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)) (Bv' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b))
  {st : J → J → J → Finset I₀} (hst : IsStateBases S Bv Bv' tr st)
  (gp gn : TetWeights k J I₀) (col : G → Finset J) (dim : J → k)
  (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
  (hsep : ∀ {X Y : C} (y y' : Y ⟶ X),
    (∀ g : X ⟶ Y, tr X (g ≫ y) = tr X (g ≫ y')) → y = y')
  (hinv : ∀ j, Graded.Covers γ deg S (deg j)⁻¹)
  (r : Fin 6 → J) (σ : Component w × Bool → J)
  (h₁ : ∀ c, deg (σ (c, false)) = 1) (h₂ : ∀ c, deg (σ (c, true)) = (d c)⁻¹)

omit [DecidableEq G] [T2Space M] [DecidableEq J] [Fintype J] in
/-- The slits of a row from the position of a letter on. -/
theorem drop_bookSlots {j : ℕ} (a : Fin (m - 1)) :
    ∃ (t₁ t₂ : G × J × J) (rest : List (G × J × J)),
      (P.bookSlots hh ρ σ j).drop a = t₁ :: t₂ :: rest ∧
        t₁.2 = slitPair (stageLab w j) σ ⟨a, by omega⟩ ∧
        t₂.2 = slitPair (stageLab w j) σ ⟨a + 1, by omega⟩ := by
  have hlen : (P.bookSlots hh ρ σ j).length = m := List.length_ofFn
  refine ⟨_, _, _, (List.drop_eq_getElem_cons (by omega)).trans
    (congrArg _ (List.drop_eq_getElem_cons (by omega))), ?_, ?_⟩ <;>
    simp [bookSlots, rowSlots]

include hρ h₁ h₂ hst hcyc hsep hinv in
/-- **The closed sum over the colourings of the rows is the trace of the word of the book.** -/
theorem sum_rowColourings_eq_trace [Nonempty J] [Nonempty I₀]
    (hcov : IsRowCovered deg (rowRim r) γ S (P.bookSlots hh ρ σ 0))
    (hA : ∀ j ≤ (bookWord w).length, ∀ τ ∈ P.rowColourings hh ρ col st (Sum.elim r σ) j,
      rowColouring (rowRim r) (slitPair (stageLab w j) σ) (readLabels τ) = τ ∧
        IsRowLabels deg st (rowRim r) (P.bookSlots hh ρ σ j) (readLabels τ))
    (x₀ : RowSlot J I₀)
    (he : ∀ y ∈ rowSet deg st (rowRim r) (P.bookSlots hh ρ σ 0) x₀,
      rowColouring (rowRim r) (slitPair (stageLab w 0) σ) (y.labels x₀) ∈
          P.rowColourings hh ρ col st (Sum.elim r σ) 0 ∧
        rowVector S S' D Bv Bv' hR hS.mem (rowRim r) (P.bookSlots hh ρ σ 0)
            (readLabels (rowColouring (rowRim r) (slitPair (stageLab w 0) σ) (y.labels x₀))) =
          rowVector S S' D Bv Bv' hR hS.mem (rowRim r) (P.bookSlots hh ρ σ 0) (y.labels x₀))
    (hinj : Set.InjOn (fun y => rowColouring (rowRim r) (slitPair (stageLab w 0) σ)
        (RowIndex.labels x₀ y))
      (rowSet deg st (rowRim r) (P.bookSlots hh ρ σ 0) x₀ :
        Set (RowIndex J I₀ (P.bookSlots hh ρ σ 0).length)))
    (hsurj : ∀ τ ∈ P.rowColourings hh ρ col st (Sum.elim r σ) 0,
      ∃ y ∈ rowSet deg st (rowRim r) (P.bookSlots hh ρ σ 0) x₀,
        rowColouring (rowRim r) (slitPair (stageLab w 0) σ) (y.labels x₀) = τ)
    (hend : P.rowColourings hh ρ col st (Sum.elim r σ) (bookWord w).length =
      P.rowColourings hh ρ col st (Sum.elim r σ) 0)
    (hrest : ∀ τ ∈ P.rowColourings hh ρ col st (Sum.elim r σ) 0,
      ∀ F : (Index m → (Fin 3 → J) × I₀) → k,
        ∑ τ' ∈ P.rowColourings hh ρ col st (Sum.elim r σ) 0,
          P.restKernel hh ρ gp gn col st dim (Sum.elim r σ) τ τ' * F τ' = F τ)
    (hfalse : ∀ j (hj : j < (bookWord w).length), (bookWord w)[j].2 = false →
      ∀ τ ∈ P.rowColourings hh ρ col st (Sum.elim r σ) j, ∀ W,
        W = startWindow ((readLabels τ).topAt (r 0) (bookWord w)[j].1)
          ((readLabels τ).shift (bookWord w)[j].1).firstLow
          (slitPair (stageLab w j) σ ⟨(bookWord w)[j].1, by omega⟩)
          (slitPair (stageLab w j) σ ⟨(bookWord w)[j].1 + 1, by omega⟩)
          ((readLabels τ).shift (bookWord w)[j].1) →
        ∀ (Y : C) (f : W.1.sides S S' ⟶ Y)
          (F : (Index m → (Fin 3 → J) × I₀) → (S W.1.pt ⟶ Y)),
          (∀ p : (Fin 9 → J) × (Fin 10 → I₀),
            F (windowRowColours (bookWord w)[j].1 (windowEndColours W.1 p.1 p.2) τ) =
              windowTree9 S S' D Bv Bv' W.1 p.1 p.2 ≫ f) →
          ∑ τ' ∈ P.rowColourings hh ρ col st (Sum.elim r σ) (j + 1),
            P.letterKernel hh ρ gp gn col st dim (Sum.elim r σ) j τ τ' • F τ' =
              windowTree0 S S' D Bv Bv' W.1 W.2.1 W.2.2 ≫ f)
    (htrue : ∀ j (hj : j < (bookWord w).length), (bookWord w)[j].2 = true →
      ∀ τ ∈ P.rowColourings hh ρ col st (Sum.elim r σ) j, ∀ W,
        W = endWindow ((readLabels τ).topAt (r 0) (bookWord w)[j].1)
          ((readLabels τ).shift (bookWord w)[j].1).firstLow
          (slitPair (stageLab w j) σ ⟨(bookWord w)[j].1, by omega⟩)
          (slitPair (stageLab w j) σ ⟨(bookWord w)[j].1 + 1, by omega⟩)
          ((readLabels τ).shift (bookWord w)[j].1) →
        ∀ (Y : C) (f : W.1.sides S S' ⟶ Y)
          (F : (Index m → (Fin 3 → J) × I₀) → (S W.1.pt ⟶ Y)),
          (∀ p : (Fin 9 → J) × (Fin 10 → I₀),
            F (windowRowColours (bookWord w)[j].1 (windowStartColours W.1 p.1 p.2) τ) =
              windowTree0 S S' D Bv Bv' W.1 p.1 p.2 ≫ f) →
          ∑ τ' ∈ P.rowColourings hh ρ col st (Sum.elim r σ) (j + 1),
            P.letterKernel hh ρ gp gn col st dim (Sum.elim r σ) j τ τ' • F τ' =
              windowTree9 S S' D Bv Bv' W.1 W.2.1 W.2.2 ≫ f)
    (hw : wordLetters deg (bookWord w) (P.bookSlots hh ρ σ 0) = P.bookSlots hh ρ σ 0) :
    ∑ τ ∈ P.rowColourings hh ρ col st (Sum.elim r σ) 0,
        ∑ τ' ∈ P.rowColourings hh ρ col st (Sum.elim r σ) 0,
          P.restKernel hh ρ gp gn col st dim (Sum.elim r σ) τ τ' *
            stepSum (P.rowColourings hh ρ col st (Sum.elim r σ))
              (P.letterKernel hh ρ gp gn col st dim (Sum.elim r σ)) 0 (bookWord w).length τ' τ =
      LinearMap.trace k _ (Linear.rightComp k (S (r 0))
        ((wordMap deg hR D hS.mem (bookWord w) (P.bookSlots hh ρ σ 0)
            ((S (r 5) ⊗ S (r 4)) ⊗ S (r 3)) ≫
          eqToHom (congrArg (fun q => slotsObj S S' R q ((S (r 5) ⊗ S (r 4)) ⊗ S (r 3))) hw)) ▷
          (S' (r 2) ⊗ S' (r 1)))) := by
  classical
  rw [Finset.sum_congr rfl fun τ hτ => hrest τ hτ fun τ' =>
    stepSum (P.rowColourings hh ρ col st (Sum.elim r σ))
      (P.letterKernel hh ρ gp gn col st dim (Sum.elim r σ)) 0 (bookWord w).length τ' τ]
  refine (trace_rightComp_wordMap D hR Bv Bv' (rowRim r)
    (P.rowColourings hh ρ col st (Sum.elim r σ))
    (P.letterKernel hh ρ gp gn col st dim (Sum.elim r σ)) readLabels hS hst hcyc hinv
    (bookWord w) (P.bookSlots hh ρ σ 0) hw hcov x₀
    (fun y => rowColouring (rowRim r) (slitPair (stageLab w 0) σ) (RowIndex.labels x₀ y))
    he hinj hsurj hend fun j hj τ hτ => ?_).symm
  obtain ⟨-, hσ⟩ := hA j hj.le τ hτ
  have hslots := P.wordLetters_rowSlots hh hρ σ h₁ h₂ hj.le
  rw [hslots]
  have hsucc : letterRow deg (bookWord w)[j].1.val (bookWord w)[j].2 (P.bookSlots hh ρ σ j) =
      P.bookSlots hh ρ σ (j + 1) :=
    (P.rowSlots_stageEdge_succ hh hρ σ h₁ h₂ hj).symm
  have hs := fun τ' (hτ' : τ' ∈ P.rowColourings hh ρ col st (Sum.elim r σ) (j + 1)) =>
    hA (j + 1) hj τ' hτ'
  rw [← hsucc] at hs
  obtain ⟨t₁, t₂, rest, hts, ht₁, ht₂⟩ := P.drop_bookSlots hh (ρ := ρ) σ (j := j)
    (bookWord w)[j].1
  cases hb : (bookWord w)[j].2
  · rw [hb] at hs
    exact rowVector_letterMap_false D hS hR Bv Bv' st hst (rowRim r) _ _ _ _ τ _ _ hcyc hsep
      (by omega) (by omega) hts List.length_ofFn ht₁ ht₂ hσ hs rfl
      (hfalse j hj hb τ hτ _ rfl)
  · rw [hb] at hs
    exact rowVector_letterMap_true D hS hR Bv Bv' st hst (rowRim r) _ _ _ _ τ _ _ hcyc hsep
      (by omega) (by omega) hts List.length_ofFn ht₁ ht₂ hσ hs rfl
      (htrue j hj hb τ hτ _ rfl)

end DefectTQFT.SurgeryHQFT.OpenBook.Presentation

end
