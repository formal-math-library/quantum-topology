/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Weights.Weighting
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.FlipCoupon

/-!
# The weighted coupons of the flips of a letter

One unit of `ψ` at each of the two diagonals of a flip makes its coupon a weighted vertex when the
diagonals are `02` and `13`, the coupon of a turned flip when they are `03` and `12`, and `α` or
`ᾱ` between the weights of the two sheets of the first line when they are `01` and `23`.

## Main definitions

* `FieldTheoryResults.Orbifold.windowCoupons`: the coupons of the flips in the picture of a letter.

## Main results

* `FieldTheoryResults.Orbifold.datumCoupon_plain`, `datumCoupon_side`, `datumCoupon_cross`: the three cases.
* `FieldTheoryResults.Orbifold.letterCoupons_pageFlips`: the letters.
* `FieldTheoryResults.Orbifold.restCoupons_pageFlips`: the excursions at the two corners.
-/

open CategoryTheory MonoidalCategory
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SurgeryHQFT
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Stages
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (letterPlace)

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- **`ψ` at `02` and `13`**: the weighted vertex. -/
theorem datumCoupon_plain (p : Bool) :
    datumCoupon D p (edgeExponent 0 2 1 + edgeExponent 1 3 1) =
      bif p then D.vertexBar else D.vertex := by
  have hlow : lowRow (reversedExponent (edgeExponent 0 2 1 + edgeExponent 1 3 1)) =
      Row.single 1 0 1 := by
    simp [lowRow, reversedExponent, edgeExponent]
  have hhigh : highRow (reversedExponent (edgeExponent 0 2 1 + edgeExponent 1 3 1)) =
      Row.single 1 0 1 := by
    simp [highRow, reversedExponent, edgeExponent, Row.single_zero]
  obtain ⟨-, -, -, -, r13, r02⟩ := edge_moves D (if p then -1 else 1) 1
  have e₁ := orientedCoupon_move D r13.symm 0 (Row.single 1 0 1)
  have e₂ := orientedCoupon_move D r02.symm (Row.single 0 2 1) 0
  simp only [zero_add, add_zero] at e₁ e₂
  rw [datumCoupon, couponLabel, hlow, hhigh, e₁, e₂]
  cases p <;>
    simp [orientedCoupon, weightedCoupon, rowWeight_single_zero, regionWeight,
      SpecialOrbifoldDatum.vertex, SpecialOrbifoldDatum.vertexBar]

/-- **`ψ` at `03` and `12`**: the coupon of a turned flip. -/
theorem datumCoupon_side (p : Bool) :
    datumCoupon D p (edgeExponent 0 3 1 + edgeExponent 1 2 1) =
      bif p then sideVertexBar D else sideVertex D := by
  have hlow : lowRow (reversedExponent (edgeExponent 0 3 1 + edgeExponent 1 2 1)) = 0 := by
    simp [lowRow, reversedExponent, edgeExponent, Row.single_zero]
  have hhigh : highRow (reversedExponent (edgeExponent 0 3 1 + edgeExponent 1 2 1)) =
      Row.single 0 0 1 + Row.single 1 2 1 := by
    simp [highRow, reversedExponent, edgeExponent, Row.single_zero]
  obtain ⟨-, -, r12, -, -, -⟩ := edge_moves D (if p then -1 else 1) 1
  have e₁ := orientedCoupon_move D r12.symm 0 (Row.single 0 0 1)
  simp only [zero_add, add_zero] at e₁
  rw [datumCoupon, couponLabel, hlow, hhigh, e₁]
  have hz : ∀ a b : D.T ≅ D.T, a.hom ≫ b.hom = b.hom ≫ a.hom → b.hom ≫ a.hom ≫ b.inv = a.hom :=
    fun a b h => by rw [← Category.assoc, ← h, Category.assoc, b.hom_inv_id, Category.comp_id]
  cases p
  · simp only [orientedCoupon, weightedCoupon, rowWeight_single_zero, rowWeight_single_one,
      regionWeight, Bool.false_eq_true, if_false, if_true, cond_false, pow_one, sideVertex,
      SpecialOrbifoldDatum.vertex, Matrix.cons_val_zero, Matrix.cons_val_one, Category.assoc]
    rw [show (D.sheetWeight 1).hom ▷ D.T ≫ D.alpha ≫ (D.sheetWeight 0).hom ▷ D.T ≫
        (turnWeight D).hom ▷ D.T = D.T ◁ D.leftWeight.hom ≫ D.alpha ≫ D.leftWeight.hom ▷ D.T by
      rw [← reassoc_of% (D.sheetWeight_comp 1 D.contraction_alpha), ← comp_whiskerRight,
        turnWeight, Iso.trans_hom, Iso.symm_hom,
        hz D.leftWeight (D.sheetWeight 0) (D.leftWeight_sheetWeight 0)]]
    simp [turnWeight, End.of]
  · have h13 : D.alphaBar ≫ (D.sheetWeight 1).hom ▷ D.T =
        D.alphaBar ≫ D.T ◁ D.leftWeight.hom := by
      rw [show D.alphaBar = D.alphaBar ≫ contraction (D.actAt 1) D.bimodule.actLeft from
        D.alphaBar_contraction.symm, Category.assoc, Category.assoc]
      exact congrArg _ (contraction_actRightBy (D.actAt_mul 1) D.bimodule.mul_actLeft
        D.isCentralEnd_psi)
    simp only [orientedCoupon, weightedCoupon, rowWeight_single_zero, rowWeight_single_one,
      regionWeight, show ((-1 : ℤˣ) = 1) = False from eq_false (by decide), if_false, if_true,
      cond_true, pow_one, sideVertexBar, SpecialOrbifoldDatum.vertexBar, Matrix.cons_val_zero,
      Matrix.cons_val_one, Category.assoc]
    rw [← comp_whiskerRight_assoc, turnWeight, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, reassoc_of% h13, ← MonoidalCategory.whiskerLeft_comp,
      Iso.trans_inv, Iso.symm_inv, hz (D.sheetWeight 0) D.leftWeight
        (D.leftWeight_sheetWeight 0).symm]

/-- **`ψ` at `01` and `23`**: `α` or `ᾱ` between the weights of the two sheets of the first
line. -/
theorem datumCoupon_cross (p : Bool) :
    datumCoupon D p (edgeExponent 0 1 1 + edgeExponent 2 3 1) =
      bif p then (D.sheetWeight 1).hom ▷ D.T ≫ D.alphaBar ≫ (D.sheetWeight 0).hom ▷ D.T
      else (D.sheetWeight 0).hom ▷ D.T ≫ D.alpha ≫ (D.sheetWeight 1).hom ▷ D.T := by
  have hlow : lowRow (reversedExponent (edgeExponent 0 1 1 + edgeExponent 2 3 1)) = 0 := by
    simp [lowRow, reversedExponent, edgeExponent, Row.single_zero]
  have hhigh : highRow (reversedExponent (edgeExponent 0 1 1 + edgeExponent 2 3 1)) =
      Row.single 0 2 1 + Row.single 1 1 1 := by
    simp [highRow, reversedExponent, edgeExponent, Row.single_zero]
  obtain ⟨-, r01, -, -, -, -⟩ := edge_moves D (if p then -1 else 1) 1
  have e₁ := orientedCoupon_move D r01.symm 0 (Row.single 0 2 1)
  simp only [zero_add, add_zero] at e₁
  rw [datumCoupon, couponLabel, hlow, hhigh, e₁]
  cases p <;> simp [orientedCoupon, weightedCoupon, rowWeight_single_zero, regionWeight]

/-- **The weighted coupons of the flips in the picture of a letter**, by their numbers. -/
def windowCoupons : Bool → Fin 9 → (D.T ⊗ D.T ⟶ D.T ⊗ D.T)
  | false => ![(D.sheetWeight 1).hom ▷ D.T ≫ D.alphaBar ≫ (D.sheetWeight 0).hom ▷ D.T,
      (D.sheetWeight 1).hom ▷ D.T ≫ D.alphaBar ≫ (D.sheetWeight 0).hom ▷ D.T,
      sideVertex D, sideVertex D, sideVertex D, D.vertex, sideVertexBar D, D.vertex,
      sideVertexBar D]
  | true => ![(D.sheetWeight 0).hom ▷ D.T ≫ D.alpha ≫ (D.sheetWeight 1).hom ▷ D.T,
      (D.sheetWeight 0).hom ▷ D.T ≫ D.alpha ≫ (D.sheetWeight 1).hom ▷ D.T,
      sideVertexBar D, sideVertexBar D, sideVertexBar D, D.vertexBar, sideVertex D, D.vertexBar,
      sideVertex D]

/-- The kinds of the diagonals and the signs of the flips of a window, by their numbers. -/
theorem windowFlips_kind : ∀ (b : Bool) (q : Fin 9),
    let f := (windowFlips b)[(letterPlace b q).val]'(letterPlace_lt b q)
    f.positive = ((q == 0 || q == 1 || q == 6 || q == 8) ^^ b) ∧
      ∀ i j, pageExponent f.order i j =
        (if q = 0 ∨ q = 1 then edgeExponent 0 1 1 + edgeExponent 2 3 1
        else if q = 5 ∨ q = 7 then edgeExponent 0 2 1 + edgeExponent 1 3 1
        else edgeExponent 0 3 1 + edgeExponent 1 2 1) i j := by
  decide +kernel

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}

/-- **The coupons of a letter.** -/
theorem letterCoupons_pageFlips {j : ℕ} (hj : j < (bookWord w).length) :
    letterCoupons (pageFlips D w) hj = windowCoupons D (bookWord w)[j].2 := by
  funext q
  have hget : (bookFlips w)[letterStart n j + (letterPlace (bookWord w)[j].2 q).val]'
      (Presentation.letterFlip_lt hj _) = _ :=
    getElem_bookFlips hj (letterPlace (bookWord w)[j].2 q).isLt (Presentation.letterFlip_lt hj _)
  simp only [letterCoupons, pageFlips, Fin.getElem_fin, hget, letterFlips, Flip.map,
    List.getElem_map]
  obtain ⟨hp, hk⟩ := windowFlips_kind (bookWord w)[j].2 q
  rw [hp, funext fun i => funext fun l => hk i l]
  generalize (bookWord w)[j].2 = b
  cases b <;> fin_cases q <;>
    simp [windowCoupons, datumCoupon_plain, datumCoupon_side, datumCoupon_cross]

/-- **The coupons of the excursions at the corners.** -/
theorem restCoupons_pageFlips {n : ℕ} {w : List (Fin (n + 2 - 1) × Bool)} :
    restCoupons (pageFlips D w) 0 = sideVertexBar D ∧
      restCoupons (pageFlips D w) 1 = sideVertex D ∧
      restCoupons (pageFlips D w) 2 = sideVertexBar D ∧
      restCoupons (pageFlips D w) 3 = sideVertex D := by
  have hL : bookFlips w = [cornerLeft (n + 2), (cornerLeft (n + 2)).back,
      cornerRight (n + 2), (cornerRight (n + 2)).back] ++ wordFlips (bookWord w) := rfl
  have e : ∀ (m : ℕ) (_ : m < 4) (f : Flip (Model.Vertex (n + 2)) (4 * (n + 2 + 1))),
      (bookFlips w)[m]? = some f →
      restCoupons (pageFlips D w) m = datumCoupon D f.positive (pageExponent f.order) :=
    fun m _ f hf => by
      obtain ⟨hm, hget⟩ := List.getElem?_eq_some_iff.1 hf
      simp only [restCoupons, dif_pos hm, pageFlips, Fin.getElem_fin, hget]
  have hk : ∀ ρ ∈ [(cornerLeft (n + 2)).order, (cornerLeft (n + 2)).back.order,
      (cornerRight (n + 2)).order, (cornerRight (n + 2)).back.order],
      pageExponent ρ = edgeExponent 0 3 1 + edgeExponent 1 2 1 := by
    intro ρ hρ
    funext i j
    revert i j
    simp only [cornerLeft, cornerRight, quadFlip, Flip.back, List.mem_cons, List.not_mem_nil,
      or_false] at hρ
    rcases hρ with rfl | rfl | rfl | rfl <;> decide
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    rw [e _ (by omega) _ (by rw [hL]; rfl), hk _ (by simp), datumCoupon_side]
    rfl

end FieldTheoryResults.Orbifold

end
