/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Coupons.RowsValue
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rows.FreeRows

/-!
# The trace of a word followed by coupons as runs through the flips of a book

When degrees follow the flips of the book from those of the row above the word, the trace of the
word followed by a level of coupons on rows is the sum, over the rows above it and the free
colourings after the last flip, of the runs through all flips times the weight of the coupons at
the labels read off the last row.

## Main definitions

* `FieldTheoryResults.BookStages.labelsIndex`: the index of labels of a row.

## Main results

* `FieldTheoryResults.BookStages.trace_rightComp_word_coupons_flips`: the trace.
-/

open Set Function CategoryTheory CategoryTheory.Limits MonoidalCategory CenterInduction TensorCat
  TensorCat.Grading.GCentre StateSum TensorNetwork
open DefectTQFT DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
open DefectTQFT.BookPage (IsEdgeDegree rimOf)
open TetraSystem
open FieldTheoryResults.CouponRows (couponKernel segMatrix IsLevelCovered isDualPair_of_isStateBases
  trace_rightComp_word_coupons)
open FieldTheoryResults.SurgeryHQFT

universe w' u u₁ v₁

noncomputable section

namespace FieldTheoryResults.BookStages

/-- **The index of labels of a row** of a given length. -/
def labelsIndex {I I₀ : Type*} (N : ℕ) (z : RowLabels I I₀) : RowIndex I I₀ N :=
  (((z.firstLow, z.firstAcross), z.firstUp, z.firstDown), z.state, fun l => z.slot l)

/-- The vector of a row sees only the index of its length. -/
theorem rowVector_labelsIndex {G : Type w'} [Group G] [DecidableEq G] {k : Type u} [Field k]
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
    [RightRigidCategory C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k}
    {γ : Grading G C} {N : G → ℕ} {R : ∀ g, Fin (N g) → C}
    (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
    [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)] {J I₀ : Type*} [DecidableEq J]
    {S S' : J → C}
    (D : ∀ j, TraceDual tr (S j) (S' j)) {deg : J → G} (hS : Graded.IsLabelFamily k γ deg S)
    {B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)}
    {B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b)} (r : RimLabels J) (ts : List (G × J × J))
    (z : RowLabels J I₀) (x₀ : RowSlot J I₀) :
    rowVector S S' D B B' hR hS.mem r ts z =
      rowVector S S' D B B' hR hS.mem r ts ((labelsIndex ts.length z).labels x₀) := by
  unfold rowVector
  simp only [labelsIndex, RowIndex.labels]
  congr 2
  refine congrFun₂ (slotsMap_congr_slots D hS hR _ _ _ _ _ (fun l hl => ?_) _) _ _
  simp [slotsOfFin, hl]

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

/-- **The trace of a word followed by coupons is a sum of runs through the flips of the book.** -/
theorem trace_rightComp_word_coupons_flips (segs : List (Fin M ⊕ (G × ι)))
    (hcov : IsLevelCovered inputs outputs shift deg S γ hi lo segs (rowRim β))
    (hts : dualRow hi lo (layerTop inputs shift segs) =
      rowSlots (fun y => δ 0 (number n y)) (slitPair id σ))
    (hw : wordLetters deg w (dualRow hi lo (layerTop inputs shift segs)) =
      dualRow hi lo (layerBottom outputs shift segs)) (x₀ : RowSlot J I₀) :
    LinearMap.trace k _ (Linear.rightComp k (S (β 0))
      ((wordMap deg hR D hS.mem w (dualRow hi lo (layerTop inputs shift segs))
          ((S (β 5) ⊗ S (β 4)) ⊗ S (β 3)) ≫
        eqToHom (congrArg (fun q => slotsObj S S' R q ((S (β 5) ⊗ S (β 4)) ⊗ S (β 3))) hw) ≫
        segsMap hi lo inputs outputs shift mc segs ((S (β 5) ⊗ S (β 4)) ⊗ S (β 3))) ▷
          (S' (β 2) ⊗ S' (β 1)))) =
      ∑ x ∈ rowSet deg st (rowRim β) (dualRow hi lo (layerTop inputs shift segs)) x₀,
        ∑ y ∈ freeColourings w δ col st (Sum.elim β σ) (bookFlips w).length,
          stepSum (freeColourings w δ col st (Sum.elim β σ))
              (freeStep w (categoryLabelModel tr S B B' (isDualPair_of_isStateBases S hst hzero)).gp
                (categoryLabelModel tr S B B' (isDualPair_of_isStateBases S hst hzero)).gn
                fun j => tr (S j) (𝟙 (S j)))
              0 (bookFlips w).length
              (rowColouring (rowRim β) (slitPair id σ) (x.labels x₀) ∘ (number n).symm) y *
            couponKernel S B B' deg (isDualPair_of_isStateBases S hst hzero) inputs outputs
              (segMatrix S S' D B B' hR hS.mem hi lo inputs outputs shift mc) segs (rowRim β)
              (labelsIndex (dualRow hi lo (layerBottom outputs shift segs)).length
                (readLabels (y ∘ rowPlace w (bookWord w).length))) x := by
  set lab := Sum.elim β σ
  have hB := isDualPair_of_isStateBases S hst hzero
  have hzero' : rowSlots (rowDegree w δ 0) (slitPair (slotName w 0) σ) =
      rowSlots (fun y => δ 0 (number n y)) (slitPair id σ) := by
    rw [rowDegree_zero hδ, show slotName w 0 = id by funext m; simp [slotName]]
  have hlen : (dualRow hi lo (layerTop inputs shift segs)).length = n :=
    (congrArg List.length hts).trans List.length_ofFn
  have he : ∀ x ∈ rowSet deg st (rowRim β) (dualRow hi lo (layerTop inputs shift segs)) x₀,
      rowColouring (rowRim β) (slitPair id σ) (RowIndex.labels x₀ x) ∈
          freeRows w δ col st lab 0 ∧
        rowVector S S' D B B' hR hS.mem (rowRim β) (dualRow hi lo (layerTop inputs shift segs))
            (readLabels (rowColouring (rowRim β) (slitPair (n := n) id σ) (x.labels x₀))) =
          rowVector S S' D B B' hR hS.mem (rowRim β) (dualRow hi lo (layerTop inputs shift segs))
            (x.labels x₀) := fun x hx => by
    constructor
    · have h := rowColouring_mem_freeRows hδ ht h₀ hcol hβ h₁ h₂ (Nat.zero_le _) hdeg
        ((congrArg (fun q => IsRowLabels deg st (rowRim β) q (x.labels x₀))
          (hts.trans hzero'.symm)).mp ((mem_rowSet ..).1 hx))
      rwa [show slotName w 0 = id by funext m; simp [slotName]] at h
    · obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ :=
        readLabels_rowColouring (rowRim β) (slitPair (n := n) id σ) (x.labels x₀)
      unfold rowVector
      rw [e₁, e₂, e₃, e₄, e₅]
      congr 2
      exact congrFun₂ (slotsMap_congr_slots D hS hR _ _ _ _ _
        (fun l hl => e₆ l (hlen ▸ hl)) _) _ _
  refine (trace_rightComp_word_coupons S S' hR D hi lo inputs outputs shift hS mc hst hzero hinv
    hcyc hsep hdim segs β hcov w hw (freeRows w δ col st lab)
    (letterSteps w δ col st lab (categoryLabelModel tr S B B' hB).gp
      (categoryLabelModel tr S B B' hB).gn fun j => tr (S j) (𝟙 (S j)))
    readLabels x₀ (fun τ => labelsIndex _ (readLabels τ))
    (fun τ _ => rowVector_labelsIndex hR D hS (rowRim β) _ _ _)
    (fun x => rowColouring (rowRim β) (slitPair id σ) (x.labels x₀)) he fun j hj x hx => ?_).trans
    (Finset.sum_congr rfl fun x hx => ?_)
  · rw [hts]
    exact rowVector_letterSteps hδ ht h₀ hcol h₁ h₂ D hS hR hst hB hzero hcyc hsep hc hH hj hx
  · refine Eq.trans ?_ (sum_stepSum_bookFlips (gp := (categoryLabelModel tr S B B' hB).gp)
      (gn := (categoryLabelModel tr S B B' hB).gn) (dim := fun j => tr (S j) (𝟙 (S j)))
      hδ hdim hu (he x hx).1 _).symm
    refine Finset.sum_congr rfl fun τ _ => congrArg _ ?_
    simp [comp_assoc]

end FieldTheoryResults.BookStages

end
