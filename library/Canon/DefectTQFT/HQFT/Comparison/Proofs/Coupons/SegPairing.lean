/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Coupons.CellCovectors

/-!
# The weight of a coupon on cells

Paired by the trace with the covectors of the cells above it, the action of a coupon on the cells
below it gives its weight.  By completeness of cells these are the entries of its matrix, when
multiplied by the dimensions of the sides inside the cells above.

## Main definitions

* `FieldTheoryResults.CouponRows.segPairing`: the weight of a coupon.
* `FieldTheoryResults.CouponRows.segMatrix`: its matrix.

## Main results

* `FieldTheoryResults.CouponRows.isSegMatrix_segMatrix`: it is the matrix of the coupon.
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
  (hS : ∀ j, γ.component (deg j) (S j))
  {ι : Type} (hi lo : ι → J) {M : ℕ} (inputs outputs : Fin M → List (G × ι)) (shift : Fin M → G)
  (mc : ∀ c, slotsObj S S' R (dualRow hi lo ((outputs c).map (moveLabel (shift c)))) (𝟙_ C) ⟶
    slotsObj S S' R (dualRow hi lo ((inputs c).map (moveLabel (shift c)))) (𝟙_ C))

/-- **The weight of the coupon `c`** at the cells `l` below it and `l'` above it, between the sides
`v` and `t'`. -/
def segPairing (c : Fin M) (v t' : J) (l l' : List (Cell J I₀)) : k :=
  tr (S v) (segWeight k hi lo inputs outputs shift mc c v t'
      (cellsVector S S' D B B' hR hS (dualRow hi lo ((outputs c).map (moveLabel (shift c)))) v l
        (endTo S t')) ≫
    cellsCovector S S' D B B' hR hS (dualRow hi lo ((inputs c).map (moveLabel (shift c)))) v l'
      (fromSide S t'))

/-- **The matrix of the coupon `c`**: its weight times the dimensions of the sides inside the cells
above it. -/
def segMatrix (c : Fin M) (v t' : J) (l l' : List (Cell J I₀)) : k :=
  cellsDims tr S v l' * (tr (S v) (𝟙 _))⁻¹ *
    segPairing S S' D B B' hR hS hi lo inputs outputs shift mc c v t' l l'

/-- The weights of the coupons are the entries of their matrices, at sides after them whose cells
above have covered degrees. -/
theorem isSegMatrix_segMatrix (hL : Graded.IsLabelFamily k γ deg S)
    (hinv : ∀ j, Graded.Covers γ deg S (deg j)⁻¹)
    (hB : ∀ a b c : J, IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c))
    (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
    (hdim : ∀ j, tr (S j) (𝟙 (S j)) ≠ 0) :
    IsSegMatrix S S' D B B' hR hS hi lo inputs outputs shift mc
      (fun c g => IsCellsCovered S γ deg
        (dualRow hi lo ((inputs c).map (moveLabel (shift c)))) g)
      (segMatrix S S' D B B' hR hS hi lo inputs outputs shift mc) := by
  intro c v t' hc l _
  simp only [segMatrix, segPairing]
  set ts := dualRow hi lo ((inputs c).map (moveLabel (shift c)))
  have hlen : ts.length = (inputs c).length := by simp [ts]
  generalize segWeight k hi lo inputs outputs shift mc c v t'
      (cellsVector S S' D B B' hR hS (dualRow hi lo ((outputs c).map (moveLabel (shift c)))) v l
        (endTo S t')) = f
  change S v ⟶ slotsObj S S' R ts (S t') at f
  conv_lhs =>
    rw [← Category.comp_id f,
      ← sum_cellsCovector_comp_cellsVector S S' D B B' hR hS hL hinv hB hcyc ts t' hc, hlen]
  simp only [Preadditive.comp_sum]
  rw [Finset.sum_eq_single v (fun v' _ hv => Finset.sum_eq_zero fun l' _ => ?_) (by simp)]
  · refine Finset.sum_congr rfl fun l' _ => ?_
    obtain ⟨a, ha⟩ := hL.exists_smul_id_eq v
      (f ≫ cellsCovector S S' D B B' hR hS ts v l' (fromSide S t'))
    rw [Linear.comp_smul, ← Category.assoc, ← ha, map_smul, smul_eq_mul, Linear.smul_comp,
      Category.id_comp, smul_smul]
    refine congrArg (· • _) ?_
    field_simp [hdim v]
  · rw [Linear.comp_smul, ← Category.assoc, hL.eq_zero v v' (Ne.symm hv)
      (f ≫ cellsCovector S S' D B B' hR hS ts v' l' (fromSide S t')), zero_comp, smul_zero]

end FieldTheoryResults.CouponRows

end
