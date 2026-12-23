/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Coupons.RowDegrees
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Coupons.RowZero
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Coupons.TurnedCells
import Canon.Lemmas.StateSum.RowWord

/-!
# A word followed by a level of coupons on rows

Turning all gaps, letting every coupon act on the cells below it and turning back carries the rows
below a level of coupons to those above.  So the trace of a word followed by a level of coupons on
the morphisms into the sides of a row is the sum, over the rows above the level and the colourings
at the end of the word, of the sum over runs times this coefficient.

## Main definitions

* `FieldTheoryResults.CouponRows.couponKernel`: the coefficient of a level of coupons.

## Main results

* `FieldTheoryResults.CouponRows.rowVector_segsMap`: a level of coupons on rows.
* `FieldTheoryResults.CouponRows.trace_rightComp_wordMap_segsMap`: the trace.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CenterInduction TensorCat
  TensorCat.Grading.GCentre StateSum TensorNetwork FieldTheoryResults.SurgeryHQFT
open DefectTQFT DefectTQFT.SurgeryHQFT

universe u u₁ v₁ w

noncomputable section

namespace FieldTheoryResults.CouponRows

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} {J : Type*} [Fintype J]
  [DecidableEq J] (S S' : J → C)
  (D : ∀ j, TraceDual tr (S j) (S' j)) {I₀ : Type*} [Fintype I₀]
  (B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)) (B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b))
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  {G : Type w} [Group G] [DecidableEq G] {γ : Grading G C} {n : G → ℕ} {R : ∀ g, Fin (n g) → C}
  (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)] {deg : J → G}
  (hB : ∀ a b c : J, IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c))
  {ι : Type} (hi lo : ι → J) {M : ℕ} (inputs outputs : Fin M → List (G × ι)) (shift : Fin M → G)

variable (deg) in
/-- **The coefficient of a level of coupons between a row below it and one above it**: the weights
of turning all gaps below, of the coupons and of turning back all gaps above. -/
def couponKernel (W : Fin M → J → J → List (Cell J I₀) → List (Cell J I₀) → k)
    (segs : List (Fin M ⊕ (G × ι))) (r : RimLabels J) {a b : ℕ} (y : RowIndex J I₀ a)
    (x : RowIndex J I₀ b) : k :=
  ∑ q : RowIndex J I₀ a, ∑ q' : RowIndex J I₀ b,
    gapsKernel (turnAt S B B' deg hB) r y q *
      levelKernel (segsKernel inputs outputs W segs) q q' *
      gapsKernel (turnBackAt S B B' deg hB) r q' x

variable (hL : Graded.IsLabelFamily k γ deg S)
  (mc : ∀ c, slotsObj S S' R (dualRow hi lo ((outputs c).map (moveLabel (shift c)))) (𝟙_ C) ⟶
    slotsObj S S' R (dualRow hi lo ((inputs c).map (moveLabel (shift c)))) (𝟙_ C))
  (hinv : ∀ j, Graded.Covers γ deg S (deg j)⁻¹)
  (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
  (hsep : ∀ {X Y : C} (y y' : Y ⟶ X),
    (∀ g : X ⟶ Y, tr X (g ≫ y) = tr X (g ≫ y')) → y = y')
  {P : Fin M → G → Prop} (W : Fin M → J → J → List (Cell J I₀) → List (Cell J I₀) → k)
  [DecidableEq I₀] {st : J → J → J → Finset I₀}
  (hzero : ∀ a b c i, i ∉ st a b c → B a b c i = 0 ∧ B' a b c i = 0)

include hinv hcyc hsep hzero in
/-- **A level of coupons on rows.** -/
theorem rowVector_segsMap
    (hW : IsSegMatrix S S' D B B' hR hL.mem hi lo inputs outputs shift mc P W)
    (segs : List (Fin M ⊕ (G × ι))) (r : RimLabels J)
    (hP : SegsAdmissible deg hi lo outputs shift P segs
      (deg r.topRight * deg r.rightSide * deg r.bottomRight))
    (hlow : ∀ ts', ts' <:+ dualRow hi lo (layerBottom outputs shift segs) →
      Graded.Covers γ deg S
        (cellsDegree deg ts' (deg r.topRight * deg r.rightSide * deg r.bottomRight)))
    (hup : IsRowCovered deg r γ S (dualRow hi lo (layerTop inputs shift segs))) (x₀ : RowSlot J I₀)
    (y : RowIndex J I₀ (dualRow hi lo (layerBottom outputs shift segs)).length) :
    rowVector S S' D B B' hR hL.mem r (dualRow hi lo (layerBottom outputs shift segs))
          (y.labels x₀) ≫
        segsMap hi lo inputs outputs shift mc segs
          ((S r.topRight ⊗ S r.rightSide) ⊗ S r.bottomRight) ▷ (S' r.bottomLeft ⊗ S' r.leftSide) =
      ∑ x ∈ rowSet deg st r (dualRow hi lo (layerTop inputs shift segs)) x₀,
        couponKernel S B B' deg hB inputs outputs W segs r y x •
          rowVector S S' D B B' hR hL.mem r (dualRow hi lo (layerTop inputs shift segs))
            (x.labels x₀) := by
  rw [rowVector_eq_sum_turnedRow_of_covered S S' D B B' hR hL.mem hL hinv hB hcyc hsep r _ hlow
    x₀ y]
  simp only [Preadditive.sum_comp, Linear.smul_comp,
    turnedRow_segsMap S S' D B B' hR hL.mem hi lo inputs outputs shift mc hL hinv W hW segs r hP,
    turnedRow_eq_sum_rowVector_of_covered S S' D B B' hR hL.mem hL hinv hB hcyc hsep r _ hup,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_congr rfl fun q _ => Finset.sum_comm, Finset.sum_comm,
    ← Finset.sum_subset (Finset.subset_univ
      (rowSet deg st r (dualRow hi lo (layerTop inputs shift segs)) x₀)) fun x _ hx => ?_]
  · refine Finset.sum_congr rfl fun x _ => ?_
    simp only [couponKernel, Finset.sum_smul, mul_assoc]
  · rw [mem_rowSet] at hx
    refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun q' _ => ?_
    rw [rowVector_eq_zero S S' D B B' hR hL.mem hzero r _ _ hx]
    exact smul_zero _

variable (r : RimLabels J) {X : Type*} (A : ℕ → Finset X) (K : ℕ → X → X → k)
  (read : X → RowLabels J I₀)

include hinv hcyc in
/-- **The trace of a word followed by a morphism** that carries the rows at its end to rows at its
start. -/
theorem trace_rightComp_wordMap_comp (hst : IsStateBases S B B' tr st) {m : ℕ}
    (l : List (Fin (m - 1) × Bool)) (ts ts' : List (G × J × J))
    (hw : wordLetters deg l ts = ts') (hcov : IsRowCovered deg r γ S ts) (x₀ : RowSlot J I₀)
    (f : slotsObj S S' R ts' ((S r.topRight ⊗ S r.rightSide) ⊗ S r.bottomRight) ⟶
      slotsObj S S' R ts ((S r.topRight ⊗ S r.rightSide) ⊗ S r.bottomRight))
    (L : X → RowIndex J I₀ ts.length → k)
    (hf : ∀ y ∈ A l.length,
      rowVector S S' D B B' hR hL.mem r ts' (read y) ≫ f ▷ (S' r.bottomLeft ⊗ S' r.leftSide) =
        ∑ x ∈ rowSet deg st r ts x₀,
          L y x • rowVector S S' D B B' hR hL.mem r ts (x.labels x₀))
    (e : RowIndex J I₀ ts.length → X)
    (he : ∀ x ∈ rowSet deg st r ts x₀, e x ∈ A 0 ∧
      rowVector S S' D B B' hR hL.mem r ts (read (e x)) =
        rowVector S S' D B B' hR hL.mem r ts (x.labels x₀))
    (h : ∀ j (hj : j < l.length), ∀ x ∈ A j,
      rowVector S S' D B B' hR hL.mem r (wordLetters deg (l.take j) ts) (read x) ≫
          letterMap deg hR D hL.mem (l[j].1 : ℕ) l[j].2 (wordLetters deg (l.take j) ts) _ ▷
            (S' r.bottomLeft ⊗ S' r.leftSide) =
        ∑ y ∈ A (j + 1), K j x y •
          rowVector S S' D B B' hR hL.mem r
            (letterRow deg (l[j].1 : ℕ) l[j].2 (wordLetters deg (l.take j) ts)) (read y)) :
    LinearMap.trace k _ (Linear.rightComp k (S r.topLeft)
      ((wordMap deg hR D hL.mem l ts ((S r.topRight ⊗ S r.rightSide) ⊗ S r.bottomRight) ≫
        eqToHom (congrArg (fun q => slotsObj S S' R q
          ((S r.topRight ⊗ S r.rightSide) ⊗ S r.bottomRight)) hw) ≫ f) ▷
        (S' r.bottomLeft ⊗ S' r.leftSide))) =
      ∑ x ∈ rowSet deg st r ts x₀, ∑ y ∈ A l.length, stepSum A K 0 l.length (e x) y * L y x := by
  subst hw
  rw [trace_rightComp_rowVector D hL hR hst hcyc hinv r ts hcov x₀ _
    (fun x z => ∑ y ∈ A l.length, stepSum A K 0 l.length (e x) y * L y z) fun x hx => ?_]
  rw [← (he x hx).2, eqToHom_refl, Category.id_comp, comp_whiskerRight, ← Category.assoc,
    rowVector_wordMap D hL.mem hR B B' r A K read l 0 ts
      (fun j hj => by simpa only [Nat.zero_add] using h j hj) (e x) (he x hx).1,
    Nat.zero_add, Preadditive.sum_comp]
  simp only [Linear.smul_comp]
  rw [Finset.sum_congr rfl fun y hy => by rw [hf y hy, Finset.smul_sum], Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ => by simp only [smul_smul, Finset.sum_smul]

include hinv hcyc hsep hzero in
/-- **The trace of a word followed by a level of coupons.** -/
theorem trace_rightComp_wordMap_segsMap (hst : IsStateBases S B B' tr st)
    (hW : IsSegMatrix S S' D B B' hR hL.mem hi lo inputs outputs shift mc P W)
    (segs : List (Fin M ⊕ (G × ι)))
    (hP : SegsAdmissible deg hi lo outputs shift P segs
      (deg r.topRight * deg r.rightSide * deg r.bottomRight))
    (hlow : ∀ ts', ts' <:+ dualRow hi lo (layerBottom outputs shift segs) →
      Graded.Covers γ deg S
        (cellsDegree deg ts' (deg r.topRight * deg r.rightSide * deg r.bottomRight)))
    (hup : IsRowCovered deg r γ S (dualRow hi lo (layerTop inputs shift segs))) {m : ℕ}
    (l : List (Fin (m - 1) × Bool))
    (hw : wordLetters deg l (dualRow hi lo (layerTop inputs shift segs)) =
      dualRow hi lo (layerBottom outputs shift segs)) (x₀ : RowSlot J I₀)
    (index : X → RowIndex J I₀ (dualRow hi lo (layerBottom outputs shift segs)).length)
    (hindex : ∀ y ∈ A l.length,
      rowVector S S' D B B' hR hL.mem r (dualRow hi lo (layerBottom outputs shift segs)) (read y) =
        rowVector S S' D B B' hR hL.mem r (dualRow hi lo (layerBottom outputs shift segs))
          ((index y).labels x₀))
    (e : RowIndex J I₀ (dualRow hi lo (layerTop inputs shift segs)).length → X)
    (he : ∀ x ∈ rowSet deg st r (dualRow hi lo (layerTop inputs shift segs)) x₀, e x ∈ A 0 ∧
      rowVector S S' D B B' hR hL.mem r (dualRow hi lo (layerTop inputs shift segs)) (read (e x)) =
        rowVector S S' D B B' hR hL.mem r (dualRow hi lo (layerTop inputs shift segs))
          (x.labels x₀))
    (h : ∀ j (hj : j < l.length), ∀ x ∈ A j,
      rowVector S S' D B B' hR hL.mem r
            (wordLetters deg (l.take j) (dualRow hi lo (layerTop inputs shift segs))) (read x) ≫
          letterMap deg hR D hL.mem (l[j].1 : ℕ) l[j].2
              (wordLetters deg (l.take j) (dualRow hi lo (layerTop inputs shift segs))) _ ▷
            (S' r.bottomLeft ⊗ S' r.leftSide) =
        ∑ y ∈ A (j + 1), K j x y •
          rowVector S S' D B B' hR hL.mem r (letterRow deg (l[j].1 : ℕ) l[j].2
            (wordLetters deg (l.take j) (dualRow hi lo (layerTop inputs shift segs)))) (read y)) :
    LinearMap.trace k _ (Linear.rightComp k (S r.topLeft)
      ((wordMap deg hR D hL.mem l (dualRow hi lo (layerTop inputs shift segs))
          ((S r.topRight ⊗ S r.rightSide) ⊗ S r.bottomRight) ≫
        eqToHom (congrArg (fun q => slotsObj S S' R q
          ((S r.topRight ⊗ S r.rightSide) ⊗ S r.bottomRight)) hw) ≫
        segsMap hi lo inputs outputs shift mc segs
          ((S r.topRight ⊗ S r.rightSide) ⊗ S r.bottomRight)) ▷
        (S' r.bottomLeft ⊗ S' r.leftSide))) =
      ∑ x ∈ rowSet deg st r (dualRow hi lo (layerTop inputs shift segs)) x₀,
        ∑ y ∈ A l.length, stepSum A K 0 l.length (e x) y *
          couponKernel S B B' deg hB inputs outputs W segs r (index y) x :=
  trace_rightComp_wordMap_comp S S' D B B' hR hL hinv hcyc r A K read hst l _ _ hw hup x₀ _
    (fun y x => couponKernel S B B' deg hB inputs outputs W segs r (index y) x)
    (fun y hy => by
      rw [hindex y hy]
      exact rowVector_segsMap S S' D B B' hR hB hi lo inputs outputs shift hL mc hinv hcyc hsep W
        hzero hW segs r hP hlow hup x₀ (index y))
    e he h

end FieldTheoryResults.CouponRows

end
