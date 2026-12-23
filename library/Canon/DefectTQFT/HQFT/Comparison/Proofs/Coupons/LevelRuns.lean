/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Coupons.JoinedRows
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Coupons.TurnedSums
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.TurnedRuns
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rows.MiddleTrace

/-!
# The trace of a word and coupons on joined turned rows

The trace of a word followed by coupons is the sum over two turned rows that agree away from the
coupons of the entries of the coupons times the runs between the turns.

## Main results

* `FieldTheoryResults.BookStages.trace_rightComp_word_coupons_joined`: the trace.
-/

open Set Function CategoryTheory CategoryTheory.Limits MonoidalCategory CenterInduction TensorCat
  TensorCat.Grading.GCentre StateSum TensorNetwork
open DefectTQFT DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
open DefectTQFT.BookPage (IsEdgeDegree rimOf)
open TetraSystem
open FieldTheoryResults.CouponRows
open FieldTheoryResults.CutBook (turnedColouring gapBack gapTurn)
open FieldTheoryResults.SurgeryHQFT

universe w' u u₁ v₁

noncomputable section

namespace FieldTheoryResults.BookStages

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {G : Type w'} [Group G] [DecidableEq G]
  {δ : ℕ → Fin (4 * (n + 1)) → Fin 3 → Fin 3 → G} {T : Fin (bookFlips w).length → Fin 4 → Fin 4 → G}
  (hδ : IsFlipDegrees w δ T) (ht : ∀ i a b c, δ 0 i a c = δ 0 i a b * δ 0 i b c) {d : Fin n → G}
  (h₀ : IsEdgeDegree d id fun y => δ 0 (number n y)) {J : Type*} [Fintype J] [DecidableEq J]
  {deg : J → G} {col : G → Finset J}
  (hcol : ∀ g, col g = Finset.univ.filter fun j => deg j = g) {β : Fin 6 → J}
  (hβ : ∀ p, deg (β p) = (rimDegree (rimOf fun y => δ 0 (number n y)) p)⁻¹)
  {σ : Fin n × Bool → J} (h₁ : ∀ c, deg (σ (c, false)) = 1)
  (h₂ : ∀ c, deg (σ (c, true)) = (d c)⁻¹)
  {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} {γ : Grading G C}
  {N : G → ℕ} {R : ∀ g, Fin (N g) → C} (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)] {S S' : J → C}
  (D : ∀ j, TraceDual tr (S j) (S' j)) (hS : Graded.IsLabelFamily k γ deg S)
  {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
  {B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)} {B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b)}
  {st : J → J → J → Finset I₀} {ι : Type} (hi lo : ι → J) {M : ℕ}
  (inputs outputs : Fin M → List (G × ι)) (shift : Fin M → G)
  (mc : ∀ c, slotsObj S S' R (dualRow hi lo ((outputs c).map (moveLabel (shift c)))) (𝟙_ C) ⟶
    slotsObj S S' R (dualRow hi lo ((inputs c).map (moveLabel (shift c)))) (𝟙_ C))

variable (hdeg : ∀ a b c, ∀ i ∈ st a b c, deg b = deg a * deg c)
  (hst : IsStateBases S B B' tr st)
  (hzero : ∀ a b c i, i ∉ st a b c → B a b c i = 0 ∧ B' a b c i = 0)
  (hinv : ∀ j, Graded.Covers γ deg S (deg j)⁻¹)
  (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
  (hsep : ∀ {X Y : C} (y y' : Y ⟶ X),
    (∀ g : X ⟶ Y, tr X (g ≫ y) = tr X (g ≫ y')) → y = y')
  (hdim : ∀ j, tr (S j) (𝟙 (S j)) ≠ 0)
  {H : G → Prop} (hc : HQFTRows.CornerCompleteOn (tr := tr) S S' D B B' col H)
  (hH : ∀ q a b, H (T q a b))
  (hu : ∀ W ∈ staticWalks n, ∀ f ∈ W, ∀ a : Fin (bookFlips w).length,
    HQFTRows.IsUndoneAt f
      (categoryLabelModel tr S B B' (isDualPair_of_isStateBases S hst hzero)).gp
      (categoryLabelModel tr S B B' (isDualPair_of_isStateBases S hst hzero)).gn
      col st (fun j => tr (S j) (𝟙 (S j))) (T a))

include hδ ht h₀ hcol hβ h₁ h₂ hdeg hinv hcyc hsep hdim hc hH hu

open scoped Classical in
/-- **The trace of a word followed by coupons on joined turned rows.** -/
theorem trace_rightComp_word_coupons_joined (size first : Fin M → ℕ)
    (hle : ∀ c, first c + size c ≤ n) (hin : ∀ c, (inputs c).length = size c)
    (hout : ∀ c, (outputs c).length = size c) (segs : List (Fin M ⊕ (G × ι)))
    (hperm : (segs.filterMap Sum.getLeft?).Perm (List.finRange M))
    (hfirst : ∀ (i : Fin segs.length) c, segs.get i = .inl c → segStart size segs i = first c)
    (htot : segStart size segs segs.length = n)
    (hcov : IsLevelCovered inputs outputs shift deg S γ hi lo segs (rowRim β))
    (hts : dualRow hi lo (layerTop inputs shift segs) =
      rowSlots (fun y => δ 0 (number n y)) (slitPair id σ))
    {hl' : Fin n → J × J}
    (hts' : (dualRow hi lo (layerBottom outputs shift segs)).map (fun t => t.2) = List.ofFn hl')
    (hfree : ∀ l : Fin n, (∀ c, ¬ (first c ≤ l ∧ (l : ℕ) < first c + size c)) →
      slitPair id σ l = hl' l)
    (hw : wordLetters deg w (dualRow hi lo (layerTop inputs shift segs)) =
      dualRow hi lo (layerBottom outputs shift segs)) (x₀ : RowSlot J I₀) :
    LinearMap.trace k _ (Linear.rightComp k (S (β 0))
      ((wordMap deg hR D hS.mem w (dualRow hi lo (layerTop inputs shift segs))
          ((S (β 5) ⊗ S (β 4)) ⊗ S (β 3)) ≫
        eqToHom (congrArg (fun q => slotsObj S S' R q ((S (β 5) ⊗ S (β 4)) ⊗ S (β 3))) hw) ≫
        segsMap hi lo inputs outputs shift mc segs ((S (β 5) ⊗ S (β 4)) ⊗ S (β 3))) ▷
          (S' (β 2) ⊗ S' (β 1)))) =
      ∑ q ∈ turnedSet deg st (rowRim β) (dualRow hi lo (layerTop inputs shift segs)) x₀,
        ∑ q' ∈ turnedSet deg st (rowRim β) (dualRow hi lo (layerBottom outputs shift segs)) x₀,
          (if IsJoined size first
              (turnedColouring (n := n) (rowRim β) (slitPair id σ) (q.labels x₀))
              (turnedColouring (n := n) (rowRim β) hl' (q'.labels x₀)) then
            ∏ c, segMatrix S S' D B B' hR hS.mem hi lo inputs outputs shift mc c
              (gapSide (turnedColouring (n := n) (rowRim β) hl' (q'.labels x₀))
                ⟨first c, Nat.lt_succ_of_le (le_of_add_le_left (hle c))⟩)
              (gapSide (turnedColouring (n := n) (rowRim β) hl' (q'.labels x₀))
                ⟨first c + size c, Nat.lt_succ_of_le (hle c)⟩)
              (couponCells size first hle
                (turnedColouring (rowRim β) hl' (q'.labels x₀)) c)
              (couponCells size first hle
                (turnedColouring (rowRim β) (slitPair id σ) (q.labels x₀)) c)
          else 0) *
            ∑ x ∈ rowSet deg st (rowRim β) (dualRow hi lo (layerTop inputs shift segs)) x₀,
              ∑ y ∈ freeColourings w δ col st (Sum.elim β σ) (bookFlips w).length,
                gapsKernel (gapBack
                    (categoryLabelModel tr S B B' (isDualPair_of_isStateBases S hst hzero)).gn
                    fun j => tr (S j) (𝟙 (S j))) (rowRim β) q x *
                  stepSum (freeColourings w δ col st (Sum.elim β σ))
                    (freeStep w
                      (categoryLabelModel tr S B B' (isDualPair_of_isStateBases S hst hzero)).gp
                      (categoryLabelModel tr S B B' (isDualPair_of_isStateBases S hst hzero)).gn
                      fun j => tr (S j) (𝟙 (S j)))
                    0 (bookFlips w).length
                    (rowColouring (rowRim β) (slitPair id σ) (x.labels x₀) ∘ (number n).symm) y *
                  gapsKernel (gapTurn
                    (categoryLabelModel tr S B B' (isDualPair_of_isStateBases S hst hzero)).gp
                    fun j => tr (S j) (𝟙 (S j))) (rowRim β)
                    (labelsIndex (dualRow hi lo (layerBottom outputs shift segs)).length
                      (readLabels (y ∘ rowPlace w (bookWord w).length))) q' := by
  classical
  set ts := dualRow hi lo (layerTop inputs shift segs)
  set ts' := dualRow hi lo (layerBottom outputs shift segs)
  have hB := isDualPair_of_isStateBases S hst hzero
  have hlen : ts.length = n := (congrArg List.length hts).trans List.length_ofFn
  have hlen' : ts'.length = n := by simpa using congrArg List.length hts'
  have hend : rowSlots (rowDegree w δ (bookWord w).length)
      (slitPair (slotName w (bookWord w).length) σ) = ts' := by
    rw [← wordLetters_rowDegree hδ ht h₀ σ h₁ h₂ le_rfl, List.take_length, ← hts]
    exact (wordLetters_bookWord deg w ts).trans hw
  have hindex : ∀ y ∈ freeColourings w δ col st (Sum.elim β σ) (bookFlips w).length,
      labelsIndex ts'.length (readLabels (y ∘ rowPlace w (bookWord w).length)) ∈
        rowSet deg st (rowRim β) ts' x₀ := fun y hy => by
    set z := readLabels (y ∘ rowPlace w (bookWord w).length)
    have hmem : y ∘ rowPlace w (bookWord w).length ∈
        freeRows w δ col st (Sum.elim β σ) (bookWord w).length := by
      rw [mem_freeRows, comp_assoc, Equiv.self_comp_symm, comp_id, letterStart_length]
      exact hy
    have hz := (readLabels_freeRows (deg := deg) hcol le_rfl hmem).2
    refine (mem_rowSet deg st (rowRim β) ts' x₀ _).2 ?_
    rw [← hend] at hlen' ⊢
    rw [hlen']
    set hlast := slitPair (slotName w (bookWord w).length) σ
    obtain ⟨hs, hcut, hdown⟩ :=
      (FieldTheoryResults.SurgeryHQFT.isRowLabels_iff deg st (rowRim β) hlast _ z).1 hz
    have e := FieldTheoryResults.CutBook.rowColouring_labelsIndex (rowRim β) hlast x₀ z
    refine (FieldTheoryResults.SurgeryHQFT.isRowLabels_iff deg st (rowRim β) hlast _ _).2
      ⟨fun i => by rw [e]; exact hs i, fun l => ?_, ?_⟩
    · simpa [labelsIndex, RowIndex.labels, slotsOfFin] using hcut l
    · refine Eq.trans ?_ hdown
      simpa [rowColouring, gapColours] using
        congrFun (congrArg Prod.fst (congrFun e (.inr (.inl (Fin.last n, false))))) 2
  refine (trace_rightComp_word_coupons_flips hδ ht h₀ hcol hβ h₁ h₂ hR D hS hi lo inputs outputs
    shift mc hdeg hst hzero hinv hcyc hsep hdim hc hH hu segs hcov hts hw x₀).trans ?_
  refine (sum_stepSum_couponKernel S B B' hB hzero hS inputs outputs
    (segMatrix S S' D B B' hR hS.mem hi lo inputs outputs shift mc) segs _
    (fun y => labelsIndex ts'.length (readLabels (y ∘ rowPlace w (bookWord w).length))) hindex
    fun x y => stepSum (freeColourings w δ col st (Sum.elim β σ))
      (freeStep w (categoryLabelModel tr S B B' hB).gp (categoryLabelModel tr S B B' hB).gn
        fun j => tr (S j) (𝟙 (S j)))
      0 (bookFlips w).length
      (rowColouring (rowRim β) (slitPair id σ) (x.labels x₀) ∘ (number n).symm) y).trans ?_
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => ?_
  rw [levelKernel_eq_joined size first hle
    (segMatrix S S' D B B' hR hS.mem hi lo inputs outputs shift mc) inputs outputs hin hout segs
    hperm hfirst htot hlen' hlen (rowRim β) hl' (slitPair id σ) hfree x₀ q' q]
  rfl

end FieldTheoryResults.BookStages

end
