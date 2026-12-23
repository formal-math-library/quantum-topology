/-
The zigzag identity of the bent cylinders with both structures.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.ZigzagPullback
import Canon.Lemmas.Bordism.SpinP1.Dual
import Canon.Lemmas.Bordism.SpinP1.Monoidal

/-!
# The zigzag identity for spin surfaces with `p₁`-structure

The coevaluation beside a cylinder, followed by a cylinder beside the evaluation, is the composite
of the unit isomorphisms: four product cylinders are glued to one.

## Main results

* `BordismB.SpinP1Surface.zigzag`
-/

open Set Manifold CategoryTheory MonoidalCategory BordismB.ClosedOrientedManifold
open Supplements.SpinP1 (isPullback_sum isPullback_comp)
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

/-- A gluing of the bordisms beneath two bordisms carries structures that make it a gluing, and the
`p₁`-structure may pull back exactly to those of the two. -/
theorem SpinP1Bordism.exists_isGluing_of {S T U : SpinP1Surface} (W₁ : SpinP1Bordism S T)
    (W₂ : SpinP1Bordism T U) {X : BordismB S.manifold U.manifold}
    {j₁ : W₁.bordism.carrier → X.carrier} {j₂ : W₂.bordism.carrier → X.carrier}
    (h : BordismB.IsGluing W₁.bordism W₂.bordism X j₁ j₂) :
    ∃ (β : P1Lift X.orientation 0) (q : RigidSpinStructure X.orientation) (h₀ h₁ h₂ h₃ : _),
      W₁.IsGluing W₂ ⟨X, β, h₀, h₁, q, h₂, h₃⟩ j₁ j₂ ∧ W₁.p1Structure.IsPullback j₁ β ∧
        W₂.p1Structure.IsPullback j₂ β := by
  obtain ⟨q, h₂, h₃, hq⟩ := W₁.toSpinBordism.exists_isGluing_of W₂.toSpinBordism X h
  obtain ⟨β, ⟨k₁, k₂⟩, -⟩ := h.existsUnique_p1Structure W₁.p1Structure W₂.p1Structure
    fun y u => (W₁.p1_outCollar y u).trans (W₂.p1_inCollar y u).symm
  have k : W₁.p1Structure.IsPullback j₁ β ∧ W₂.p1Structure.IsPullback j₂ β :=
    ⟨fun x u => (k₁ x u).symm, fun x u => (k₂ x u).symm⟩
  exact ⟨β, q, fun y u => (h.restricts_inCollar k₁ y u).trans (W₁.p1_inCollar y u),
    fun y u => (h.restricts_outCollar k₂ y u).trans (W₂.p1_outCollar y u), h₂, h₃,
    ⟨hq, β, P1Lift.homotopic_equivalence.refl _, k⟩, k⟩

namespace SpinP1Surface

variable {S : SpinP1Surface} {q : RigidSpinStructure (cylinder S.manifold).orientation}

/-- **The zigzag identity**: the coevaluation beside a cylinder, followed by a cylinder beside the
evaluation, is the composite of the unit isomorphisms. -/
theorem zigzag (hb : IsBentProduct S.spin q) :
    (homMk (SpinP1Bordism.coevaluation hb) ▷ S) ≫ (α_ S S.reverse S).hom ≫
      (S ◁ homMk (SpinP1Bordism.evaluation hb)) = (λ_ S).hom ≫ (ρ_ S).inv := by
  let M := S.manifold
  let C := cylinder M
  let P : SpinP1Bordism S S := .ofP1Cobordism (P1Cobordism.cylinder S.toP1Surface) q
    hb.1.isSpinRestriction_inCollar hb.1.isSpinRestriction_outCollar
  have eP : homMk P = 𝟙 S := by
    have h : P.IsMappingCylinder (Diffeomorph.refl _ _ _) (preserves_refl M) :=
      ⟨_, q, _, _, _, _, fun _ _ => rfl, hb.1, rfl⟩
    exact (h.homMk_eq (.refl S)).trans (ofDiffeo_refl S _)
  obtain ⟨j₁, j₂, h⟩ := exists_isGluing_self_cylinder C
  have hcl : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) 1 j₁ := h.contMDiff_left.of_le (by simp)
  have hcr : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) 1 j₂ := h.contMDiff_right.of_le (by simp)
  obtain ⟨β₁, q₁, a₀, a₁, d₀, d₁, hX₁, k₁, k₁'⟩ := P.exists_isGluing_of P h
  let X₁ : SpinP1Bordism S S := ⟨C, β₁, a₀, a₁, q₁, d₀, d₁⟩
  obtain ⟨β₂, q₂, b₀, b₁, c₀, c₁, hX₂, k₂, k₂'⟩ := X₁.exists_isGluing_of X₁ h
  let X₂ : SpinP1Bordism S S := ⟨C, β₂, b₀, b₁, q₂, c₀, c₁⟩
  have e₂ : homMk X₂ = 𝟙 S := by
    have e₁ : homMk X₁ = 𝟙 S := hX₁.homMk_eq.trans (by rw [eP, Category.comp_id])
    exact hX₂.homMk_eq.trans (by rw [e₁, Category.comp_id])
  obtain ⟨r, hr, hP₁, hP₂, hP₃, hP₄⟩ :=
    h.exists_zigzag_marks hb hX₁.1.2.1 hX₁.1.2.2 hX₂.1.2.1 hX₂.1.2.2
  have hid : C.orientation.Preserves C.orientation id := Manifold.Orientation.Preserves.id _
  let X₃ : SpinP1Bordism S S := ⟨C, β₂, b₀, b₁, r,
    c₀.of_isPullback hid contMDiff_id C.isLocalDiffeomorph_inCollar.contMDiff
      ⟨1, one_pos, fun _ _ => rfl⟩ hr fun p _ hp => Or.inl ⟨p, hp⟩,
    c₁.of_isPullback hid contMDiff_id C.isLocalDiffeomorph_outCollar.contMDiff
      ⟨1, one_pos, fun _ _ => rfl⟩ hr fun p _ hp => Or.inr ⟨p, hp⟩⟩
  have e₃ : homMk X₃ = 𝟙 S := (homMk_eq_iff.2 (X₂.equiv_of_homotopic
    (P1Lift.homotopic_equivalence.refl _) hr _ _ _ _)).symm.trans e₂
  have hE := S.carries_emptySum
  have hE' := S.carries_sumEmpty.symm
  let X := (X₃.relabelIn _ hE.preserves.orientation hE.isPullback).relabelOut _
    hE'.preserves.orientation hE'.isPullback
  have eX : homMk X = (λ_ S).hom ≫ (ρ_ S).inv := by
    refine (homMk_comp_ofDiffeo _ hE').symm.trans (congrArg (· ≫ (ρ_ S).inv) ?_)
    exact (ofDiffeo_comp_homMk hE X₃).symm.trans (by rw [e₃, Category.comp_id]; rfl)
  -- the two halves
  let ev := SpinP1Bordism.evaluation hb
  let cv := SpinP1Bordism.coevaluation hb
  obtain ⟨qA, hA₀, hA₁, hAl, hAr⟩ := cv.toSpinBordism.exists_sum P.toSpinBordism
    (empty.isSum_sum S).1 ((S.sum S.reverse).isSum_sum S).1
  obtain ⟨qB, hB₀, hB₁, hBl, hBr⟩ := P.toSpinBordism.exists_sum ev.toSpinBordism
    (S.isSum_sum (S.reverse.sum S)).1 (S.isSum_sum empty).1
  let A₀ : SpinP1Bordism (empty.sum S) ((S.sum S.reverse).sum S) :=
    .ofP1Cobordism (cv.toP1Cobordism.sum P.toP1Cobordism) qA hA₀ hA₁
  have hA : cv.IsSum P A₀ := ⟨_, qA, _, _, hA₀, hA₁, ⟨P1Lift.isPullback_sum_inl _ _,
    P1Lift.isPullback_sum_inr _ _⟩, ⟨hAl.mono (subset_univ _), hAr.mono (subset_univ _)⟩, rfl⟩
  let B : SpinP1Bordism (S.sum (S.reverse.sum S)) (S.sum empty) :=
    .ofP1Cobordism (P.toP1Cobordism.sum ev.toP1Cobordism) qB hB₀ hB₁
  have hB : P.IsSum ev B := ⟨_, qB, _, _, hB₀, hB₁, ⟨P1Lift.isPullback_sum_inl _ _,
    P1Lift.isPullback_sum_inr _ _⟩, ⟨hBl.mono (subset_univ _), hBr.mono (subset_univ _)⟩, rfl⟩
  have ha := S.carries_sumAssoc S.reverse S
  let A := A₀.relabelOut _ ha.preserves.orientation ha.isPullback
  have p₁ : P.p1Structure.IsPullback (j₂ ∘ j₁) β₂ := isPullback_comp hcr hcl k₁ k₂'
  have p₂ : P.p1Structure.IsPullback (j₁ ∘ j₁) β₂ := isPullback_comp hcl hcl k₁ k₂
  have p₃ : P.p1Structure.IsPullback (j₂ ∘ j₂) β₂ := isPullback_comp hcr hcr k₁' k₂'
  have p₄ : P.p1Structure.IsPullback (j₁ ∘ j₂) β₂ := isPullback_comp hcl hcr k₁' k₂
  have hG : A.IsGluing B X (Sum.elim (j₂ ∘ j₁) (j₁ ∘ j₁)) (Sum.elim (j₂ ∘ j₂) (j₁ ∘ j₂)) :=
    ⟨⟨h.zigzag h h, h.isPullback_zigzag_left hAl hAr hP₁ hP₂,
      h.isPullback_zigzag_right hBl hBr hP₃ hP₄⟩, β₂, P1Lift.homotopic_equivalence.refl _,
      isPullback_sum p₁ p₂, isPullback_sum p₃ p₄⟩
  have eA : homMk A = (homMk cv ▷ S) ≫ (α_ S S.reverse S).hom :=
    (homMk_comp_ofDiffeo A₀ ha).symm.trans
      (congrArg (· ≫ (α_ S S.reverse S).hom) (hA.homMk_eq.trans (by rw [eP]; rfl)))
  have eB : homMk B = S ◁ homMk ev := hB.homMk_eq.trans (by rw [eP]; rfl)
  rw [← eX, hG.homMk_eq, eA, eB, Category.assoc]

end SpinP1Surface

end BordismB
