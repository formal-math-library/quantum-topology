/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.MoveBall
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.Branches

/-!
# The relation of the two drawings of a ball

For a pattern with two places the products over the edges of the two stars are the dimension of
the colour of the edge of the pattern and one.  Front pictures with common ends whose slab values
from the bottom to the top differ by a scalar have values that differ by this scalar.

## Main results

* `DefectTQFT.SurgeryHQFT.prod_edgesOn_pair`, `DefectTQFT.SurgeryHQFT.prod_edgesOn_compl_pair`:
  the two products.
* `RibbonGraphB.Diagram.presentedVal_smul_of_slabValues`: the relation of the values.
-/

open CategoryTheory MonoidalCategory Set Autonomous
open TangleB.RibbonCat (signedObj)

universe w' v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT

variable {M : Type*} [CommMonoid M] (f : Fin 5 × Fin 5 → M)

/-- Only the edge of two places contains both. -/
theorem prod_edgesOn_pair {a b : Fin 5} (h : a < b) : ∏ x ∈ edgesOn {a, b}, f x = f (a, b) := by
  rw [show edgesOn {a, b} = {(a, b)} by revert a b; decide, Finset.prod_singleton]

/-- No edge contains three places. -/
theorem prod_edgesOn_compl_pair {a b : Fin 5} (h : a < b) :
    ∏ x ∈ edgesOn ({a, b} : Finset (Fin 5))ᶜ, f x = 1 := by
  rw [show edgesOn ({a, b} : Finset (Fin 5))ᶜ = ∅ by revert a b; decide, Finset.prod_empty]

end DefectTQFT.SurgeryHQFT

namespace RibbonGraphB.Diagram

variable {k : Type w'} [Semiring k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [BraidedCategory C]
  {θ : 𝟭 C ≅ 𝟭 C}

/-- What the value of a front picture needs of its windows and levels. -/
structure IsLevelled {A B : Boundary C} (D : Diagram A B) (W : Finset (ℝ × ℝ)) (L : Set ℝ) :
    Prop where
  front : D.IsFrontPicture
  framedToViewer : D.IsFramedToViewer
  double : ∀ r r', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
    (D.strand r s).2 = (D.strand r' s').2 → (r, s) ≠ (r', s') →
      ∃ w ∈ W, (D.strand r s).2.2 ∈ Ioo w.1 w.2
  finite : L.Finite
  subset : L ⊆ Ioo 0 1
  off_window : ∀ z ∈ L, ∀ w ∈ W, z ∉ Icc w.1 w.2
  regular : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ∈ L → (deriv (D.strand r) s).2.2 ≠ 0
  off_coupon : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∉ L

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- A front picture with a row of branches at each level has its windows and levels. -/
theorem isLevelled_of_rows {A B : Boundary C} {D : Diagram A B} {W : Finset (ℝ × ℝ)}
    {L : Finset ℝ} (hD : D.IsFrontPicture) (hframe : D.IsFramedToViewer)
    (hdouble : ∀ r r', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      (D.strand r s).2 = (D.strand r' s').2 → (r, s) ≠ (r', s') →
        ∃ w ∈ W, (D.strand r s).2.2 ∈ Ioo w.1 w.2)
    (hsub : ↑L ⊆ Ioo (0 : ℝ) 1) (hwindow : ∀ z ∈ L, ∀ w ∈ W, z ∉ Icc w.1 w.2)
    (hrow : ∀ z ∈ L, ∃ n, ∃ γ : Fin n → D.Branch, D.IsRowOf z γ)
    (hcoupon : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∉ L) : D.IsLevelled W ↑L where
  front := hD
  framedToViewer := hframe
  double := hdouble
  finite := L.finite_toSet
  subset := hsub
  off_window := hwindow
  regular r s hs hz := by
    obtain ⟨n, γ, hγ⟩ := hrow _ hz
    exact hγ.deriv_height_ne_zero r s hs rfl
  off_coupon := hcoupon

/-- **The values of two front pictures with common ends** differ by the scalar by which their
slab values from the bottom to the top differ, between the same words. -/
theorem presentedVal_smul_of_slabValues (hθ : TensorCat.IsRibbon θ) {A B : Boundary C}
    (hA : A.IsCentred) (hB : B.IsCentred) {D D' : Diagram A B} {W W' : Finset (ℝ × ℝ)}
    {L L' : Set ℝ} (hD : D.IsLevelled W L) (hD' : D'.IsLevelled W' L')
    {P Q : D.Row} {P' Q' : D'.Row} (hP : P.height = 0) (hQ : Q.height = 1) (hP' : P'.height = 0)
    (hQ' : Q'.height = 1) {u w : List (C × Bool)} (eu : P.word = u) (ew : Q.word = w)
    (eu' : P'.word = u) (ew' : Q'.word = w) {f f' : listObj signedObj u ⟶ listObj signedObj w}
    (hf : HasSlabValue hθ D W L P Q
      ((castIso signedObj eu).hom ≫ f ≫ (castIso signedObj ew).inv))
    (hf' : HasSlabValue hθ D' W' L' P' Q'
      ((castIso signedObj eu').hom ≫ f' ≫ (castIso signedObj ew').inv))
    {x : k} (h : f' = x • f) :
    D'.presentedVal hθ hA hB = x • D.presentedVal hθ hA hB := by
  obtain ⟨eA, eB, h₁⟩ := presentedVal_eq_of_hasSlabValue hD.front hA hB hD.framedToViewer
    hD.double hD.finite hD.subset hD.off_window hD.regular hD.off_coupon hP hQ hf
  obtain ⟨eA', eB', h₂⟩ := presentedVal_eq_of_hasSlabValue hD'.front hA hB hD'.framedToViewer
    hD'.double hD'.finite hD'.subset hD'.off_window hD'.regular hD'.off_coupon hP' hQ' hf'
  rw [h₁, h₂, h]
  simp [castIso_inv, castIso_hom_trans_assoc]

end RibbonGraphB.Diagram

end
