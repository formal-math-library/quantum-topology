/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.FlipCoupon
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Vertices

/-!
# The coupons of flips whose pair is crossed

When the pair of a flip is turned about a crossing its diagonals are `01` and `23`: the coupon has
the vertex `α` or `ᾱ` with the weights of the two sheets exchanged.  Three pentagons on three
lines hold of these coupons, the turned ones and the plain ones.

## Main definitions

* `FieldTheoryResults.Orbifold.crossVertex`, `crossVertexBar`: the coupons of crossed flips.
* `FieldTheoryResults.Orbifold.cancelVertex`: the coupon that undoes `sideVertexBar` when both are crossed.

## Main results

* `FieldTheoryResults.Orbifold.cross_mixed`, `cross_pair_first`, `cross_pentagon`: the three pentagons.
-/

open CategoryTheory MonoidalCategory BraidedCategory DefectTQFT DefectTQFT.SpecialOrbifoldDatum

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

section Lines

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {T : C}

/-- What happens on the first of three lines passes a coupon on the last two. -/
@[reassoc]
theorem whiskerFirst_onLast (g : T ⟶ T) (f : T ⊗ T ⟶ T ⊗ T) :
    g ▷ T ▷ T ≫ onLast f = onLast f ≫ g ▷ T ▷ T := by
  simp only [onLast, Category.assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, associator_inv_naturality_left]

/-- What happens on the last of three lines passes a coupon on the first two. -/
@[reassoc]
theorem onLast_whiskerLast (g : T ⟶ T) (f : T ⊗ T ⟶ T ⊗ T) :
    onLast (T ◁ g) ≫ f ▷ T = f ▷ T ≫ onLast (T ◁ g) := by
  have e : onLast (T ◁ g) = (T ⊗ T) ◁ g := by simp only [onLast]; monoidal
  rw [e, whisker_exchange]

end Lines

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- **The coupon of a crossed flip of negative sign**: `α` with `ψ` on `01` and `23`. -/
def crossVertex : D.T ⊗ D.T ⟶ D.T ⊗ D.T :=
  (D.sheetWeight 0).hom ▷ D.T ≫ D.alpha ≫ (D.sheetWeight 1).hom ▷ D.T

/-- **The coupon of a crossed flip of positive sign**: `ᾱ` with `ψ` on `01` and `23`. -/
def crossVertexBar : D.T ⊗ D.T ⟶ D.T ⊗ D.T :=
  (D.sheetWeight 1).hom ▷ D.T ≫ D.alphaBar ≫ (D.sheetWeight 0).hom ▷ D.T

/-- The coupon that cancels a turned positive flip when both are crossed. -/
def cancelVertex : D.T ⊗ D.T ⟶ D.T ⊗ D.T :=
  (D.leftWeight.inv ≫ (D.sheetWeight 0).hom ≫ (D.sheetWeight 0).hom) ▷ D.T ≫
    D.T ◁ ((D.sheetWeight 0).inv ≫ (D.sheetWeight 1).hom ≫ (D.sheetWeight 1).hom) ≫ D.alpha

/-- The coupon of a turned negative flip without inverse weights. -/
theorem sideVertex_eq_alpha :
    sideVertex D = D.T ◁ (D.sheetWeight 0).hom ≫ D.alpha ≫ D.leftWeight.hom ▷ D.T := by
  have e : (D.sheetWeight 1).hom ▷ D.T ≫ D.alpha = D.T ◁ D.leftWeight.hom ≫ D.alpha :=
    alpha_edge_bd D D.psi.hom
  simp only [sideVertex, SpecialOrbifoldDatum.vertex, turnWeight, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% e, ← MonoidalCategory.whiskerLeft_comp_assoc D.T D.leftWeight.inv,
    Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    ← comp_whiskerRight, ← Category.assoc (D.sheetWeight 0).hom, ← D.leftWeight_sheetWeight 0,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The coupon of a turned positive flip without inverse weights. -/
theorem sideVertexBar_eq_alpha :
    sideVertexBar D = D.T ◁ (D.sheetWeight 1).hom ≫ D.alphaBar ≫ D.leftWeight.hom ▷ D.T := by
  have e : D.alphaBar ≫ (D.sheetWeight 1).hom ▷ D.T = D.alphaBar ≫ D.T ◁ D.leftWeight.hom :=
    alphaBar_edge_bd D D.isCentralEnd_psi
  have hl : D.leftWeight.hom ▷ D.T ≫ D.alphaBar = D.alphaBar ≫ D.leftWeight.hom ▷ D.T :=
    alphaBar_edge_ad D D.psi.hom
  have hm : D.T ◁ (D.sheetWeight 1).hom ≫ D.alphaBar = D.alphaBar ≫ D.T ◁ (D.sheetWeight 0).hom :=
    alphaBar_edge_bc D D.psi.hom
  simp only [sideVertexBar, SpecialOrbifoldDatum.vertexBar, turnWeight, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    comp_whiskerRight]
  rw [← comp_whiskerRight_assoc (D.sheetWeight 0).inv, Iso.inv_hom_id, id_whiskerRight,
    Category.id_comp, reassoc_of% hl, reassoc_of% hm, ← MonoidalCategory.whiskerLeft_comp,
    whisker_exchange, ← comp_whiskerRight_assoc D.leftWeight.hom, D.leftWeight_sheetWeight 1,
    comp_whiskerRight_assoc, reassoc_of% e, ← whisker_exchange,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← Category.assoc D.leftWeight.hom,
    D.leftWeight_sheetWeight 0, Category.assoc, Iso.hom_inv_id, Category.comp_id, whisker_exchange]

/-- Two crossed flips against a turned and a plain one: the pentagon with its sheets mixed. -/
theorem cross_mixed :
    crossVertex D ▷ D.T ≫ onLast (sideVertex D) ≫ D.vertexBar ▷ D.T =
      onLast (crossVertexBar D) ≫ crossVertex D ▷ D.T ≫ onLast (β_ D.T D.T).inv := by
  let T := D.T
  let a := D.alpha
  let ab := D.alphaBar
  let s₀ := (D.sheetWeight 0).hom
  let s₁ := (D.sheetWeight 1).hom
  let bi := (β_ T T).inv
  let vb := D.vertexBar
  have a2 : T ◁ s₀ ≫ a = a ≫ T ◁ s₁ := alpha_edge_bc D D.psi.hom
  have a3 : T ◁ s₁ ≫ a = a ≫ s₁ ▷ T := alpha_edge_cd D D.psi.hom
  have b1 : T ◁ s₀ ≫ ab = ab ≫ s₀ ▷ T := alphaBar_edge_ab D D.psi.hom
  have b3 : s₁ ▷ T ≫ ab = ab ≫ T ◁ s₁ := alphaBar_edge_cd D D.psi.hom
  have hs : s₀ ≫ s₁ = s₁ ≫ s₀ := sheetWeight_comm D 0 1
  have hv : s₁ ▷ T ≫ vb = vb ≫ T ◁ s₁ := by
    simp only [vb, SpecialOrbifoldDatum.vertexBar, Category.assoc]
    rw [← comp_whiskerRight_assoc, ← hs, comp_whiskerRight_assoc, reassoc_of% b3, whisker_exchange]
  have hv' : T ◁ D.leftWeight.hom ≫ vb = s₀ ▷ T ≫ vb := (sheetFirst_vertexBar_below D).symm
  have key : a ▷ T ≫ s₀ ▷ T ▷ T ≫ onLast a ≫ vb ▷ T =
      onLast ab ≫ onLast (s₁ ▷ T) ≫ a ▷ T ≫ onLast bi := by
    rw [← cancel_epi ((T ◁ (D.sheetWeight 0).hom) ▷ T),
      ← cancel_epi ((D.sheetWeight 1).hom ▷ T ▷ T),
      ← cancel_mono ((D.sheetWeight 0).hom ▷ T ▷ T)]
    have hp : D.vertex ▷ T ≫ onLast D.vertex ≫ vb ▷ T =
        onLast vb ≫ D.vertex ▷ T ≫ onLast bi := (vertex_mixed D).symm
    have hf : T ◁ s₀ ≫ vb = vb ≫ s₀ ▷ T := sheetFirst_vertexBar D
    simp only [Category.assoc]
    refine Eq.trans ?_ (hp.trans ?_)
    · symm
      calc
        _ = 𝟙 _ ⊗≫ s₁ ▷ T ▷ T ⊗≫ a ▷ T ⊗≫ (s₀ ▷ T ▷ T ≫ onLast (s₁ ▷ T)) ⊗≫ onLast a ⊗≫
            onLast (s₀ ▷ T) ⊗≫ vb ▷ T ⊗≫ 𝟙 _ := by
          simp only [SpecialOrbifoldDatum.vertex, onLast, a, s₀, s₁, T]; monoidal
        _ = 𝟙 _ ⊗≫ s₁ ▷ T ▷ T ⊗≫ (a ≫ T ◁ s₁) ▷ T ⊗≫ (s₀ ▷ T ▷ T ≫ onLast a) ⊗≫
            (T ◁ s₀ ≫ vb) ▷ T ⊗≫ 𝟙 _ := by
          rw [whiskerFirst_onLast]; simp only [onLast]; monoidal
        _ = _ := by rw [← a2, hf]; simp only [onLast, s₀, s₁, T]; monoidal
    · calc
        _ = 𝟙 _ ⊗≫ onLast (s₀ ▷ T) ⊗≫ (onLast (ab ≫ s₁ ▷ T) ≫ s₁ ▷ T ▷ T) ⊗≫
            a ▷ T ⊗≫ (s₀ ▷ T ▷ T ≫ onLast bi) ⊗≫ 𝟙 _ := by
          simp only [SpecialOrbifoldDatum.vertex, SpecialOrbifoldDatum.vertexBar, onLast, a, ab, s₀,
            s₁, vb, T]
          monoidal
        _ = 𝟙 _ ⊗≫ (onLast (s₀ ▷ T) ≫ s₁ ▷ T ▷ T) ⊗≫ onLast (ab ≫ s₁ ▷ T) ⊗≫
            a ▷ T ⊗≫ onLast bi ⊗≫ s₀ ▷ T ▷ T ⊗≫ 𝟙 _ := by
          rw [← whiskerFirst_onLast, whiskerFirst_onLast s₀]; monoidal
        _ = _ := by rw [← whiskerFirst_onLast]; simp only [onLast, s₀, s₁, T]; monoidal
  calc
    _ = 𝟙 _ ⊗≫ (s₀ ▷ T ≫ a) ▷ T ⊗≫ (s₁ ▷ T ▷ T ≫ onLast (T ◁ s₀ ≫ a)) ⊗≫
        (T ◁ D.leftWeight.hom ≫ vb) ▷ T ⊗≫ 𝟙 _ := by
      simp only [crossVertex, sideVertex_eq_alpha, onLast, a, s₀, s₁, T, vb]; monoidal
    _ = 𝟙 _ ⊗≫ s₀ ▷ T ▷ T ⊗≫ (a ▷ T ≫ onLast (T ◁ s₀)) ⊗≫
        onLast a ⊗≫ (s₁ ≫ s₀) ▷ T ▷ T ⊗≫ vb ▷ T ⊗≫ 𝟙 _ := by
      rw [hv', whiskerFirst_onLast]; simp only [onLast]; monoidal
    _ = 𝟙 _ ⊗≫ s₀ ▷ T ▷ T ⊗≫ onLast (T ◁ s₀) ⊗≫ a ▷ T ⊗≫
        (onLast a ≫ s₀ ▷ T ▷ T) ⊗≫ (s₁ ▷ T ≫ vb) ▷ T ⊗≫ 𝟙 _ := by
      rw [← onLast_whiskerLast, ← hs]; simp only [onLast]; monoidal
    _ = 𝟙 _ ⊗≫ s₀ ▷ T ▷ T ⊗≫ onLast (T ◁ s₀) ⊗≫
        (a ▷ T ≫ s₀ ▷ T ▷ T ≫ onLast a ≫ vb ▷ T) ⊗≫ (T ◁ s₁) ▷ T ⊗≫ 𝟙 _ := by
      rw [← whiskerFirst_onLast, hv]; simp only [onLast]; monoidal
    _ = 𝟙 _ ⊗≫ s₀ ▷ T ▷ T ⊗≫ onLast (T ◁ s₀ ≫ ab ≫ s₁ ▷ T) ⊗≫ a ▷ T ⊗≫
        (onLast bi ≫ onLast (s₁ ▷ T)) ⊗≫ 𝟙 _ := by
      rw [key]; simp only [onLast]; monoidal
    _ = 𝟙 _ ⊗≫ s₀ ▷ T ▷ T ⊗≫ onLast (ab ≫ (s₀ ≫ s₁) ▷ T) ⊗≫ a ▷ T ⊗≫
        (onLast bi ≫ onLast (s₁ ▷ T)) ⊗≫ 𝟙 _ := by
      rw [reassoc_of% b1, comp_whiskerRight]
    _ = 𝟙 _ ⊗≫ s₀ ▷ T ▷ T ⊗≫ onLast (ab ≫ (s₀ ≫ s₁) ▷ T) ⊗≫ (a ▷ T ≫ onLast (T ◁ s₁)) ⊗≫
        onLast bi ⊗≫ 𝟙 _ := by
      rw [onLast_comp, show bi ≫ s₁ ▷ T = T ◁ s₁ ≫ bi from
        (braiding_inv_naturality_right T s₁).symm]
      simp only [onLast]; monoidal
    _ = 𝟙 _ ⊗≫ s₀ ▷ T ▷ T ⊗≫ onLast (ab ≫ ((s₀ ≫ s₁) ▷ T ≫ T ◁ s₁)) ⊗≫ a ▷ T ⊗≫
        onLast bi ⊗≫ 𝟙 _ := by
      rw [← onLast_whiskerLast]; simp only [onLast]; monoidal
    _ = 𝟙 _ ⊗≫ (s₀ ▷ T ▷ T ≫ onLast (s₁ ▷ T ≫ ab ≫ s₀ ▷ T)) ⊗≫ (T ◁ s₁ ≫ a) ▷ T ⊗≫
        onLast bi ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, reassoc_of% b3]; simp only [onLast]; monoidal
    _ = 𝟙 _ ⊗≫ onLast (crossVertexBar D) ⊗≫ s₀ ▷ T ▷ T ⊗≫ a ▷ T ⊗≫
        (s₁ ▷ T ▷ T ≫ onLast bi) ⊗≫ 𝟙 _ := by
      rw [a3, whiskerFirst_onLast]; simp only [crossVertexBar, onLast, s₀, s₁, ab, T]; monoidal
    _ = _ := by
      simp only [crossVertex, onLast, s₀, s₁, a, bi, T]; monoidal

/-- A crossed and a turned flip against two about a passage: two vertices back. -/
theorem cross_pair_first :
    crossVertex D ▷ D.T ≫ onLast (sideVertexBar D) ≫ D.vertexBar ▷ D.T =
      onLast (β_ D.T D.T).hom ≫ D.vertexBar ▷ D.T ≫ onLast (crossVertex D) := by
  let T := D.T
  let a := D.alpha
  let ab := D.alphaBar
  let vb := D.vertexBar
  let l := D.leftWeight.hom
  let s₀ := (D.sheetWeight 0).hom
  let s₁ := (D.sheetWeight 1).hom
  let b := (β_ T T).hom
  have a1 : s₀ ▷ T ≫ a = a ≫ T ◁ s₀ := alpha_edge_ab D D.psi.hom
  have a5 : a ≫ s₀ ▷ T = a ≫ T ◁ l := alpha_edge_ac D D.isCentralEnd_psi
  have b2 : T ◁ s₁ ≫ ab = ab ≫ T ◁ s₀ := alphaBar_edge_bc D D.psi.hom
  have bl : l ▷ T ≫ ab = ab ≫ l ▷ T := alphaBar_edge_ad D D.psi.hom
  have b3 : s₁ ▷ T ≫ ab = ab ≫ T ◁ s₁ := alphaBar_edge_cd D D.psi.hom
  have hs : s₀ ≫ s₁ = s₁ ≫ s₀ := sheetWeight_comm D 0 1
  have hv : s₁ ▷ T ≫ vb = vb ≫ T ◁ s₁ := by
    simp only [vb, SpecialOrbifoldDatum.vertexBar, Category.assoc]
    rw [← comp_whiskerRight_assoc, ← hs, comp_whiskerRight_assoc, reassoc_of% b3, whisker_exchange]
  have key : s₀ ▷ T ▷ T ≫ a ▷ T ≫ s₀ ▷ T ▷ T ≫ onLast ab ≫ vb ▷ T =
      onLast b ≫ vb ▷ T ≫ onLast a := by
    rw [← cancel_epi ((D.sheetWeight 1).hom ▷ T ▷ T),
      ← cancel_mono ((T ◁ (D.sheetWeight 0).hom) ▷ T)]
    have hp : D.vertex ▷ T ≫ onLast vb ≫ vb ▷ T = onLast b ≫ vb ▷ T ≫ onLast D.vertex :=
      vertexBar_pair_first D
    have hf : T ◁ s₁ ≫ vb = vb ≫ T ◁ s₀ := sheetSecond_vertexBar D
    simp only [Category.assoc]
    refine Eq.trans ?_ (hp.trans ?_)
    · symm
      calc
        _ = 𝟙 _ ⊗≫ s₁ ▷ T ▷ T ⊗≫ a ▷ T ⊗≫ (s₀ ▷ T ▷ T ≫ onLast (s₀ ▷ T)) ⊗≫ onLast ab ⊗≫
            onLast (s₁ ▷ T) ⊗≫ vb ▷ T ⊗≫ 𝟙 _ := by
          simp only [SpecialOrbifoldDatum.vertex, SpecialOrbifoldDatum.vertexBar, onLast, a, ab, vb,
            s₀, s₁, T]
          monoidal
        _ = 𝟙 _ ⊗≫ s₁ ▷ T ▷ T ⊗≫ (a ≫ T ◁ s₀) ▷ T ⊗≫ (s₀ ▷ T ▷ T ≫ onLast ab) ⊗≫
            (T ◁ s₁ ≫ vb) ▷ T ⊗≫ 𝟙 _ := by
          rw [whiskerFirst_onLast]; simp only [onLast]; monoidal
        _ = _ := by rw [← a1, hf]; simp only [onLast, s₀, s₁, T]; monoidal
    · calc
        _ = 𝟙 _ ⊗≫ onLast b ⊗≫ (vb ≫ T ◁ s₁) ▷ T ⊗≫ onLast (a ≫ s₀ ▷ T) ⊗≫ 𝟙 _ := by
          simp only [SpecialOrbifoldDatum.vertex, onLast, a, s₀, s₁, T]; monoidal
        _ = 𝟙 _ ⊗≫ (onLast b ≫ s₁ ▷ T ▷ T) ⊗≫ vb ▷ T ⊗≫ onLast (a ≫ s₀ ▷ T) ⊗≫ 𝟙 _ := by
          rw [← hv]; monoidal
        _ = _ := by rw [← whiskerFirst_onLast]; simp only [onLast, s₀, s₁, T]; monoidal
  calc
    _ = 𝟙 _ ⊗≫ (s₀ ▷ T ≫ a) ▷ T ⊗≫ (s₁ ▷ T ▷ T ≫ onLast (T ◁ s₁ ≫ ab ≫ l ▷ T)) ⊗≫
        vb ▷ T ⊗≫ 𝟙 _ := by
      simp only [crossVertex, sideVertexBar_eq_alpha, onLast, a, ab, vb, s₀, s₁, l, T]; monoidal
    _ = 𝟙 _ ⊗≫ (s₀ ▷ T ≫ a) ▷ T ⊗≫ (onLast (l ▷ T ≫ ab ≫ T ◁ s₀) ≫ s₁ ▷ T ▷ T) ⊗≫
        vb ▷ T ⊗≫ 𝟙 _ := by
      rw [whiskerFirst_onLast, reassoc_of% b2, whisker_exchange, ← reassoc_of% bl]
    _ = 𝟙 _ ⊗≫ s₀ ▷ T ▷ T ⊗≫ (a ≫ T ◁ l) ▷ T ⊗≫ onLast ab ⊗≫ onLast (T ◁ s₀) ⊗≫
        (s₁ ▷ T ≫ vb) ▷ T ⊗≫ 𝟙 _ := by
      simp only [onLast]; monoidal
    _ = 𝟙 _ ⊗≫ s₀ ▷ T ▷ T ⊗≫ a ▷ T ⊗≫ s₀ ▷ T ▷ T ⊗≫ onLast ab ⊗≫
        (onLast (T ◁ s₀) ≫ vb ▷ T) ⊗≫ (T ◁ s₁) ▷ T ⊗≫ 𝟙 _ := by
      rw [← a5, hv]; monoidal
    _ = 𝟙 _ ⊗≫ (s₀ ▷ T ▷ T ≫ a ▷ T ≫ s₀ ▷ T ▷ T ≫ onLast ab ≫ vb ▷ T) ⊗≫
        onLast (T ◁ s₀ ≫ s₁ ▷ T) ⊗≫ 𝟙 _ := by
      rw [onLast_whiskerLast]; simp only [onLast]; monoidal
    _ = 𝟙 _ ⊗≫ onLast b ⊗≫ vb ▷ T ⊗≫ onLast ((a ≫ T ◁ s₀) ≫ s₁ ▷ T) ⊗≫ 𝟙 _ := by
      rw [key]; simp only [onLast]; monoidal
    _ = _ := by rw [← a1]; simp only [crossVertex, onLast, a, vb, b, s₀, s₁, T]; monoidal

/-- The pentagon with a crossed flip undone by the coupon that cancels. -/
theorem cross_pentagon :
    onLast (crossVertexBar D) ≫ cancelVertex D ▷ D.T ≫ onLast (β_ D.T D.T).inv ≫
        sideVertex D ▷ D.T =
      crossVertex D ▷ D.T ≫ onLast (crossVertex D) := by
  let T := D.T
  let a := D.alpha
  let ab := D.alphaBar
  let l := D.leftWeight.hom
  let s₀ := (D.sheetWeight 0).hom
  let s₁ := (D.sheetWeight 1).hom
  let si := (D.sheetWeight 0).inv
  let w := D.leftWeight.inv ≫ s₀ ≫ s₀
  let bi := (β_ T T).inv
  have al : l ▷ T ≫ a = a ≫ l ▷ T := alpha_edge_ad D D.psi.hom
  have a1 : s₀ ▷ T ≫ a = a ≫ T ◁ s₀ := alpha_edge_ab D D.psi.hom
  have a2 : T ◁ s₀ ≫ a = a ≫ T ◁ s₁ := alpha_edge_bc D D.psi.hom
  have a3 : T ◁ s₁ ≫ a = a ≫ s₁ ▷ T := alpha_edge_cd D D.psi.hom
  have hs : s₀ ≫ s₁ = s₁ ≫ s₀ := sheetWeight_comm D 0 1
  have hl : s₀ ≫ l = l ≫ s₀ := (D.leftWeight_sheetWeight 0).symm
  have key : onLast ab ≫ a ▷ T ≫ onLast bi ≫ ((s₁ ≫ s₁) ▷ T ≫ a) ▷ T = a ▷ T ≫ onLast a := by
    rw [← cancel_epi ((T ◁ (D.sheetWeight 0).hom) ▷ T),
      ← cancel_epi ((D.sheetWeight 1).hom ▷ T ▷ T),
      ← cancel_mono ((T ◁ (D.sheetWeight 0).hom) ▷ T),
      ← cancel_mono ((D.sheetWeight 0).hom ▷ T ▷ T)]
    have hp : onLast D.vertexBar ≫ D.vertex ▷ T ≫ onLast bi ≫ D.vertex ▷ T =
        D.vertex ▷ T ≫ onLast D.vertex := vertexBar_pentagon D
    simp only [Category.assoc]
    refine Eq.trans ?_ (hp.trans ?_)
    · symm
      calc
        _ = 𝟙 _ ⊗≫ (onLast (s₀ ▷ T ≫ ab ≫ s₁ ▷ T) ≫ s₁ ▷ T ▷ T) ⊗≫ a ▷ T ⊗≫
            (s₀ ▷ T ▷ T ≫ onLast bi) ⊗≫ (s₁ ▷ T ≫ a) ▷ T ⊗≫ s₀ ▷ T ▷ T ⊗≫ 𝟙 _ := by
          simp only [SpecialOrbifoldDatum.vertex, SpecialOrbifoldDatum.vertexBar, onLast, a, ab, s₀,
            s₁, T]
          monoidal
        _ = 𝟙 _ ⊗≫ s₁ ▷ T ▷ T ⊗≫ onLast (s₀ ▷ T ≫ ab) ⊗≫ (T ◁ s₁ ≫ a) ▷ T ⊗≫
            (s₀ ▷ T ▷ T ≫ onLast bi) ⊗≫ (s₁ ▷ T ≫ a) ▷ T ⊗≫ s₀ ▷ T ▷ T ⊗≫ 𝟙 _ := by
          rw [← whiskerFirst_onLast]; simp only [onLast]; monoidal
        _ = 𝟙 _ ⊗≫ s₁ ▷ T ▷ T ⊗≫ onLast (s₀ ▷ T ≫ ab) ⊗≫ a ▷ T ⊗≫
            ((s₁ ≫ s₀) ▷ T ▷ T ≫ onLast bi) ⊗≫ (s₁ ▷ T ≫ a) ▷ T ⊗≫ s₀ ▷ T ▷ T ⊗≫ 𝟙 _ := by
          rw [a3]; monoidal
        _ = 𝟙 _ ⊗≫ s₁ ▷ T ▷ T ⊗≫ onLast (s₀ ▷ T ≫ ab) ⊗≫ a ▷ T ⊗≫ onLast bi ⊗≫
            ((s₁ ≫ s₀ ≫ s₁) ▷ T ≫ a) ▷ T ⊗≫ s₀ ▷ T ▷ T ⊗≫ 𝟙 _ := by
          rw [whiskerFirst_onLast]; monoidal
        _ = 𝟙 _ ⊗≫ s₁ ▷ T ▷ T ⊗≫ onLast (s₀ ▷ T ≫ ab) ⊗≫ a ▷ T ⊗≫ onLast bi ⊗≫
            ((s₁ ≫ s₁) ▷ T ≫ (s₀ ▷ T ≫ a)) ▷ T ⊗≫ s₀ ▷ T ▷ T ⊗≫ 𝟙 _ := by
          rw [hs]; monoidal
        _ = _ := by rw [a1]; simp only [onLast, s₀, s₁, T]; monoidal
    · calc
        _ = 𝟙 _ ⊗≫ s₁ ▷ T ▷ T ⊗≫ a ▷ T ⊗≫ (s₀ ▷ T ▷ T ≫ onLast (s₁ ▷ T ≫ a ≫ s₀ ▷ T)) ⊗≫ 𝟙 _ := by
          simp only [SpecialOrbifoldDatum.vertex, onLast, a, s₀, s₁, T]; monoidal
        _ = 𝟙 _ ⊗≫ s₁ ▷ T ▷ T ⊗≫ (a ≫ T ◁ s₁) ▷ T ⊗≫ onLast a ⊗≫ onLast (s₀ ▷ T) ⊗≫
            s₀ ▷ T ▷ T ⊗≫ 𝟙 _ := by
          rw [whiskerFirst_onLast]; simp only [onLast]; monoidal
        _ = _ := by rw [← a2]; simp only [onLast, s₀, s₁, T]; monoidal
  have hw : w ≫ l = s₀ ≫ s₀ := by
    simp only [w, Category.assoc]
    rw [hl, reassoc_of% hl]
    simp [l]
  calc
    _ = 𝟙 _ ⊗≫ (onLast (s₁ ▷ T ≫ ab ≫ s₀ ▷ T) ≫ w ▷ T ▷ T) ⊗≫
        (T ◁ si ≫ T ◁ s₁ ≫ T ◁ s₁ ≫ a) ▷ T ⊗≫ onLast bi ⊗≫ (T ◁ s₀ ≫ a) ▷ T ⊗≫
          l ▷ T ▷ T ⊗≫
          𝟙 _ := by
      simp only [crossVertexBar, cancelVertex, sideVertex_eq_alpha, onLast, a, ab, l, s₀, s₁, si, w,
        bi, T]
      monoidal
    _ = 𝟙 _ ⊗≫ w ▷ T ▷ T ⊗≫ onLast (s₁ ▷ T ≫ ab ≫ (s₀ ≫ si) ▷ T) ⊗≫ a ▷ T ⊗≫
        ((s₁ ≫ s₁) ▷ T ▷ T ≫ onLast bi) ⊗≫ (a ≫ T ◁ s₁) ▷ T ⊗≫ l ▷ T ▷ T ⊗≫ 𝟙 _ := by
      rw [← whiskerFirst_onLast, a3, reassoc_of% a3, a2]; simp only [onLast]; monoidal
    _ = 𝟙 _ ⊗≫ w ▷ T ▷ T ⊗≫ onLast (s₁ ▷ T) ⊗≫
        (onLast ab ≫ a ▷ T ≫ onLast bi ≫ ((s₁ ≫ s₁) ▷ T ≫ a) ▷ T) ⊗≫
          (T ◁ s₁ ≫ l ▷ T) ▷ T ⊗≫ 𝟙 _ := by
      rw [whiskerFirst_onLast]; simp only [si, s₀, Iso.hom_inv_id, onLast]; monoidal
    _ = 𝟙 _ ⊗≫ w ▷ T ▷ T ⊗≫ onLast (s₁ ▷ T) ⊗≫ a ▷ T ⊗≫ (onLast a ≫ l ▷ T ▷ T) ⊗≫
        onLast (s₁ ▷ T) ⊗≫ 𝟙 _ := by
      rw [key, whisker_exchange]; simp only [onLast]; monoidal
    _ = 𝟙 _ ⊗≫ w ▷ T ▷ T ⊗≫ onLast (s₁ ▷ T) ⊗≫ (a ≫ l ▷ T) ▷ T ⊗≫ onLast (a ≫ s₁ ▷ T) ⊗≫
        𝟙 _ := by
      rw [← whiskerFirst_onLast]; simp only [onLast]; monoidal
    _ = 𝟙 _ ⊗≫ w ▷ T ▷ T ⊗≫ (T ◁ s₁ ≫ l ▷ T) ▷ T ⊗≫ a ▷ T ⊗≫ onLast (a ≫ s₁ ▷ T) ⊗≫ 𝟙 _ := by
      rw [← al]; simp only [onLast]; monoidal
    _ = 𝟙 _ ⊗≫ (w ≫ l) ▷ T ▷ T ⊗≫ (T ◁ s₁ ≫ a) ▷ T ⊗≫ onLast (a ≫ s₁ ▷ T) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ s₀ ▷ T ▷ T ⊗≫ (s₀ ▷ T ≫ a) ▷ T ⊗≫ s₁ ▷ T ▷ T ⊗≫ onLast (a ≫ s₁ ▷ T) ⊗≫
        𝟙 _ := by
      rw [hw, a3]; monoidal
    _ = 𝟙 _ ⊗≫ s₀ ▷ T ▷ T ⊗≫ a ▷ T ⊗≫ (onLast (s₀ ▷ T) ≫ s₁ ▷ T ▷ T) ⊗≫
        onLast (a ≫ s₁ ▷ T) ⊗≫ 𝟙 _ := by
      rw [a1]; simp only [onLast]; monoidal
    _ = _ := by
      rw [← whiskerFirst_onLast]; simp only [crossVertex, onLast, a, s₀, s₁, T]; monoidal

end FieldTheoryResults.Orbifold

end
