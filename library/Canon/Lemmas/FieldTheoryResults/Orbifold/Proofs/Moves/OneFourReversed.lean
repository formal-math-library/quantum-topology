/-
The move that exchanges the tetrahedra around the edge `03`.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Moves.OneFour

/-!
# The move of the pattern `{1, 4}` in the reversed order

In the reversed order of five vertices the three tetrahedra around the edge `14` are those around
`03`.  The identities follow from those of `14` by the inverse laws of the vertices.

## Main results

* `FieldTheoryResults.Orbifold.alpha_oneFour_reversed`, `alpha_oneFour_reversed_opposite`: the identities,
  with `ψ²` on the inner edge.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory BraidedCategory DefectTQFT DefectTQFT.SpecialOrbifoldDatum

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- **The move `{1, 4}` reversed**: `α` twice and `ᾱ`, with `ψ²` on the inner edge, are `ᾱ` and
`α`. -/
theorem alpha_oneFour_reversed :
    (α_ D.T D.T D.T).inv ≫ (D.alpha ≫ D.T ◁ D.weightLeft) ▷ D.T ≫ (α_ D.T D.T D.T).hom ≫
        D.T ◁ D.alpha ≫ (α_ D.T D.T D.T).inv ≫ D.alphaBar ▷ D.T ≫ (α_ D.T D.T D.T).hom =
      D.T ◁ D.alphaBar ≫ (α_ D.T D.T D.T).inv ≫ D.alpha ▷ D.T ≫ (α_ D.T D.T D.T).hom ≫
        D.T ◁ (β_ D.T D.T).inv := by
  let a := (α_ D.T D.T D.T).hom
  let a' := (α_ D.T D.T D.T).inv
  let l := D.bimodule.actLeft
  let w := D.weightLeft
  let q := D.weightLeftInv
  let C1 := contraction (D.actAt 1) l
  have hC1 : C1 ≫ D.alpha = D.alpha := D.contraction_alpha
  have hout : D.alpha ≫ D.T ◁ w ≫ D.alphaBar = C1 ≫ D.T ◁ q := D.alpha_alphaBar
  have hw : D.weightAt 1 ▷ D.T ≫ D.alpha = D.T ◁ w ≫ D.alpha := sheetWeight_sheetWeight_alpha D
  have hslide : C1 ▷ D.T ≫ a ≫ D.T ◁ D.alphaBar =
      a ≫ D.T ◁ D.alphaBar ≫ a' ≫ C1 ▷ D.T ≫ a := by
    have hl : l ▷ D.T ≫ D.alphaBar =
        (α_ D.A D.T D.T).hom ≫ D.A ◁ D.alphaBar ≫ actFirstLeft l D.T := by
      rw [← D.alphaBar_left]; simp [l, actFirstLeft]
    rw [DefectTQFT.whiskerLeft_contraction (D.actAt 1) (l' := actFirstLeft l D.T) hl,
      contraction_actFirstLeft]
  have hq : q ▷ D.T ≫ D.alphaBar = D.alphaBar ≫ q ▷ D.T := by
    simp only [q, weightLeftInv_eq]
    exact alphaBar_edge_ad D _
  have hqw : q ≫ w = 𝟙 D.T := D.weightLeftInv_weightLeft
  have h := congrArg (fun z => a' ≫ (D.alpha ≫ D.T ◁ w) ▷ D.T ≫ a ≫ z ≫ D.T ◁ (β_ D.T D.T).inv)
    (alpha_oneFour D)
  calc
    _ = a' ≫ (D.alpha ≫ D.T ◁ w ≫ D.alphaBar) ▷ D.T ≫ a ≫ D.T ◁ D.alphaBar ≫ a' ≫
        (D.weightAt 1 ▷ D.T ≫ D.alpha) ▷ D.T ≫ a ≫ D.T ◁ (β_ D.T D.T).inv := by
      simp only [a, a', w] at h ⊢
      simpa using h.symm
    _ = a' ≫ C1 ▷ D.T ≫ a ≫ D.T ◁ (q ▷ D.T ≫ D.alphaBar) ≫ a' ≫
        (D.T ◁ w ≫ D.alpha) ▷ D.T ≫ a ≫ D.T ◁ (β_ D.T D.T).inv := by
      rw [hout, hw]
      simp [a, a']
    _ = a' ≫ C1 ▷ D.T ≫ a ≫ D.T ◁ D.alphaBar ≫ a' ≫
        (D.T ◁ (q ≫ w) ≫ D.alpha) ▷ D.T ≫ a ≫ D.T ◁ (β_ D.T D.T).inv := by
      rw [hq]; simp [a, a']
    _ = _ := by
      rw [hqw, MonoidalCategory.whiskerLeft_id, Category.id_comp, reassoc_of% hslide]
      simp only [a, a', Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
      rw [← comp_whiskerRight_assoc, hC1]

/-- **The move `{1, 4}` reversed** with the signs changed. -/
theorem alpha_oneFour_reversed_opposite :
    (α_ D.T D.T D.T).inv ≫ D.alpha ▷ D.T ≫ (α_ D.T D.T D.T).hom ≫ D.T ◁ D.alphaBar ≫
        (α_ D.T D.T D.T).inv ≫ (D.T ◁ D.weightLeft ≫ D.alphaBar) ▷ D.T ≫
        (α_ D.T D.T D.T).hom =
      D.T ◁ (β_ D.T D.T).hom ≫ (α_ D.T D.T D.T).inv ≫ D.alphaBar ▷ D.T ≫
        (α_ D.T D.T D.T).hom ≫ D.T ◁ D.alpha := by
  let a := (α_ D.T D.T D.T).hom
  let a' := (α_ D.T D.T D.T).inv
  let l := D.bimodule.actLeft
  let w := D.weightLeft
  let C1 := contraction (D.actAt 1) l
  have hbar : D.alphaBar ≫ C1 = D.alphaBar := D.alphaBar_contraction
  have hslide : C1 ▷ D.T ≫ a ≫ D.T ◁ D.alpha = a ≫ D.T ◁ D.alpha ≫ a' ≫ C1 ▷ D.T ≫ a :=
    contraction_whiskerLeft_crossing (isCrossing_alpha D)
  have hout : D.weightAt 1 ▷ D.T ≫ D.alpha ≫ D.T ◁ w ≫ D.alphaBar = C1 := by
    have e : D.alpha ≫ D.T ◁ w ≫ D.alphaBar = C1 ≫ D.T ◁ D.weightLeftInv := D.alpha_alphaBar
    have e' : D.weightAt 1 ▷ D.T ≫ C1 = C1 ≫ D.T ◁ w := by
      simp only [C1, l, w]
      rw [weightAt_eq, (contraction_isBalanced (D.actAt_mul 1) D.bimodule.mul_actLeft).actRightBy_eq,
        ← weightLeft_eq, whiskerLeft_comp_contraction D D.actLeft_weightLeft]
    rw [e, reassoc_of% e', ← MonoidalCategory.whiskerLeft_comp, weightLeft_weightLeftInv,
      MonoidalCategory.whiskerLeft_id, Category.comp_id]
  have h := congrArg
    (fun z => D.T ◁ (β_ D.T D.T).hom ≫ z ≫ a' ≫ (D.T ◁ w ≫ D.alphaBar) ▷ D.T ≫ a)
    (alpha_oneFour_opposite D)
  calc
    _ = D.T ◁ (β_ D.T D.T).hom ≫ a' ≫ D.alphaBar ▷ D.T ≫ a ≫ D.T ◁ D.alpha ≫ a' ≫
        (D.weightAt 1 ▷ D.T ≫ D.alpha ≫ D.T ◁ w ≫ D.alphaBar) ▷ D.T ≫ a := by
      simp only [a, a', w] at h ⊢
      simpa using h.symm
    _ = D.T ◁ (β_ D.T D.T).hom ≫ a' ≫ D.alphaBar ▷ D.T ≫ C1 ▷ D.T ≫ a ≫ D.T ◁ D.alpha := by
      rw [hout, hslide]
    _ = _ := by rw [← comp_whiskerRight_assoc, hbar]

end FieldTheoryResults.Orbifold

end
