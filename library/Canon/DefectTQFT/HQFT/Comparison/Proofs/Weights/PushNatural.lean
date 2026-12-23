/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Weights.PushInvariance
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Weights.RowCrossing

/-!
# The morphisms of coupons commute with the pushes

For the pairings of surgery rows with their slits, the pushes of an object through the slits undo
the mate of the dual object crossed past the row.  So the mate of a morphism of rows, at any end,
is carried by the pushes to the mate of the moved morphism.

## Main results

* `FieldTheoryResults.CouponWeights.pushCuts_slotsCrossing`: the pushes undo the mate of the crossing.
* `FieldTheoryResults.CouponWeights.pushCuts_slotsHom_rightMate`: the mate of a morphism of rows commutes
  with the pushes.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CenterInduction TensorCat Pivotal
  TensorCat.Grading TensorCat.Grading.GCentre StateSum CategoryTheory.Semisimple
open DefectTQFT DefectTQFT.SurgeryHQFT FieldTheoryResults.SurgeryHQFT

universe w w' v u z'

noncomputable section

namespace FieldTheoryResults.CouponWeights

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable {k : Type w} [Field k] {G : Type w'} [Group G] [DecidableEq G] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C] [IsIdempotentComplete C]
  {γ : Grading G C} (an : ∀ g, Anchor k γ g)
  (cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A)
  {n : G → ℕ} {R : ∀ g, Fin (n g) → C} (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)] {J : Type z'} [Fintype J] [DecidableEq J]
  {S S' : J → C} {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} (D : ∀ j, TraceDual tr (S j) (S' j))
  {deg : J → G} (hS : ∀ j, γ.component (deg j) (S j)) {ι : Type} (hi lo : ι → J)
  {w : ∀ g, Fin (n g) → k} (hw0 : ∀ g i, w g i ≠ 0)
  (hw : ∀ g i, rightTrace (R g i) ((R g i)ᘁ : C) (𝟙 _) = w g i • 𝟙 _)
  (z : J) {g : G} (hg : deg z = g⁻¹)

include hS hg in
omit [DecidableEq G] [Fintype J] [DecidableEq J] [RightRigidCategory C] [PivotalCategoryB C]
  [IsIdempotentComplete C] in
/-- A label of degree `g⁻¹` has a dual of degree `g` on its left. -/
theorem component_leftDual (U : C) [ExactPairing U (S z)] : γ.component g U := by
  have h := γ.of_exactPairing_left U (S z) (hS z)
  rwa [hg, inv_inv] at h

include hg in
omit [DecidableEq G] [Fintype J] [DecidableEq J] in
/-- The slits of a moved row are the shifted slits. -/
theorem map_shiftSlit_dualRow (r : List (G × ι)) :
    (dualRow hi lo r).map (shiftSlit deg z) = dualRow hi lo (r.map (moveLabel g)) := by
  simp [List.map_map, Function.comp_def, shiftSlit, moveLabel, hg]

include hw in
omit [DecidableEq G] [Fintype J] [DecidableEq J] in
/-- **The pushes undo the mate of the crossing of a row.** -/
theorem pushCuts_slotsCrossing (hU : γ.component g ((S z)ᘁ : C)) : ∀ (r : List (G × ι)) (X : C),
    pushCuts S S' D hR hS z (dualRow hi lo r) X ≫
        eqToHom (congrArg (fun l => slotsObj S S' R l (X ⊗ S z))
          (map_shiftSlit_dualRow hi lo z hg r)) ≫
        (slotsObjIso R S S' (dualRow hi lo (r.map (moveLabel g))) (X ⊗ S z)).hom ≫
        (α_ _ _ _).hom ≫ X ◁ slotsCrossing an cr hR D hi lo hw0 g ((S z)ᘁ : C) (S z) hU r =
      (slotsObjIso R S S' (dualRow hi lo r) X).hom ▷ S z ≫ (α_ _ _ _).hom
  | [], X => by
    rw [slotsCrossing_nil]
    change 𝟙 (X ⊗ S z) ≫ 𝟙 _ ≫ (ρ_ (X ⊗ S z)).inv ≫ (α_ X (S z) (𝟙_ C)).hom ≫
        X ◁ ((ρ_ (S z)).hom ≫ (λ_ (S z)).inv) =
      (ρ_ X).inv ▷ S z ≫ (α_ X (𝟙_ C) (S z)).hom
    monoidal
  | a :: r, X => by
    have hZ : γ.component g⁻¹ (S z) := hg ▸ hS z
    have hone : ∀ (b : G) (e : a.1⁻¹ * deg z = b) (e' : a.1⁻¹ * g⁻¹ = b),
        pushCut S S' D hR hS (dualSlit hi lo a) z ≫
          eqToHom (congrArg (fun l => S z ⊗ cutObj S S' R (l, hi a.2, lo a.2)) e) ≫
          segInv (hR a.1⁻¹) (hR b) (S (hi a.2) ⊗ S' (lo a.2)) (S z) hZ e' = 𝟙 _ := by
      rintro b rfl e'
      rw [eqToHom_refl, Category.id_comp, pushCut_eq_segIso hR D hS (dualSlit hi lo a) z]
      exact segHom_segInv _ _ _ _ (hS z) rfl
    have key : ∀ {O O' P P' T T₁ T' : C} (φ : T ⊗ S z ⟶ S z ⊗ T₁) (h : T₁ = T')
        (ψ : S z ⊗ T' ⟶ T ⊗ S z) (p : O ⊗ S z ⟶ O') {O'' : C} (h' : O' = O'')
        (i : O ⟶ X ⊗ P) (i' : O'' ⟶ (X ⊗ S z) ⊗ P') (K : S z ⊗ P' ⟶ P ⊗ S z),
        φ ≫ eqToHom (congrArg (S z ⊗ ·) h) ≫ ψ = 𝟙 _ →
        p ≫ eqToHom h' ≫ i' ≫ (α_ _ _ _).hom ≫ X ◁ K = i ▷ S z ≫ (α_ _ _ _).hom →
        ((α_ O T (S z)).hom ≫ O ◁ φ ≫ (α_ O (S z) T₁).inv ≫ p ▷ T₁) ≫
            eqToHom (congrArg₂ (· ⊗ ·) h' h) ≫ (i' ▷ T' ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).hom ≫
            X ◁ ((α_ (S z) P' T').inv ≫ K ▷ T' ≫ (α_ _ _ _).hom ≫ P ◁ ψ ≫ (α_ _ _ _).inv) =
          (i ▷ T ≫ (α_ _ _ _).hom) ▷ S z ≫ (α_ _ _ _).hom := by
      rintro O O' P P' T T₁ _ φ rfl ψ p _ rfl i i' K h₁ h₂
      simp only [eqToHom_refl, Category.id_comp] at h₁ h₂ ⊢
      calc _ = (α_ O T (S z)).hom ≫ O ◁ φ ≫ (α_ O (S z) T₁).inv ≫
            (p ≫ i' ≫ (α_ _ _ _).hom ≫ X ◁ K) ▷ T₁ ≫ (α_ _ _ _).hom ≫
              X ◁ ((α_ _ _ _).hom ≫ P ◁ ψ ≫ (α_ _ _ _).inv) := by monoidal
        _ = 𝟙 _ ⊗≫ (O ◁ φ ≫ i ▷ (S z ⊗ T₁)) ⊗≫ X ◁ P ◁ ψ ⊗≫ 𝟙 _ := by
            rw [h₂]; monoidal
        _ = 𝟙 _ ⊗≫ i ▷ (T ⊗ S z) ⊗≫ X ◁ P ◁ (φ ≫ ψ) ⊗≫ 𝟙 _ := by
            rw [whisker_exchange]; monoidal
        _ = _ := by
            rw [h₁]; monoidal
    rw [slotsCrossing_cons an cr hR D hi lo hw0 hw g _ _ hU hZ a r]
    exact key (pushCut S S' D hR hS (dualSlit hi lo a) z)
      (congrArg (fun b => cutObj S S' R (b, hi a.2, lo a.2))
        (show a.1⁻¹ * deg z = (g * a.1)⁻¹ by rw [hg, mul_inv_rev])) _ _
      (congrArg (fun l => slotsObj S S' R l (X ⊗ S z)) (map_shiftSlit_dualRow hi lo z hg r)) _ _ _
      (hone _ (by rw [hg, mul_inv_rev]) _) (pushCuts_slotsCrossing hU r X)

include hw in
omit [Fintype J] [DecidableEq J] [DecidableEq G] in
/-- **The mate of a morphism of rows commutes with the pushes**: it goes to that of the moved
morphism. -/
theorem pushCuts_slotsHom_rightMate (i o : List (G × ι))
    (f : rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) i ⟶
      rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) o) (X : C) :
    letI := rowPairing hR an cr D hi lo hw0 i
    letI := rowPairing hR an cr D hi lo hw0 o
    letI := rowPairing hR an cr D hi lo hw0 (i.map (moveLabel g))
    letI := rowPairing hR an cr D hi lo hw0 (o.map (moveLabel g))
    pushCuts S S' D hR hS z (dualRow hi lo o) X ≫
        eqToHom (congrArg (fun l => slotsObj S S' R l (X ⊗ S z))
          (map_shiftSlit_dualRow hi lo z hg o)) ≫
        slotsHom R S S' (rightMate
          (rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) (i.map (moveLabel g))).1
          (slotsObj S S' R (dualRow hi lo (i.map (moveLabel g))) (𝟙_ C))
          (rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) (o.map (moveLabel g))).1
          (slotsObj S S' R (dualRow hi lo (o.map (moveLabel g))) (𝟙_ C))
          ((rowMoveIso (Crossing.structure' an cr) (slitColour hR S S' hi lo) g i).hom ≫
            ((Crossing.structure' an cr).action.F g).map f ≫
            (rowMoveIso (Crossing.structure' an cr) (slitColour hR S S' hi lo) g o).inv).f)
          (X ⊗ S z) =
      slotsHom R S S' (rightMate
          (rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) i).1
          (slotsObj S S' R (dualRow hi lo i) (𝟙_ C))
          (rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) o).1
          (slotsObj S S' R (dualRow hi lo o) (𝟙_ C)) f.f) X ▷ S z ≫
        pushCuts S S' D hR hS z (dualRow hi lo i) X ≫
        eqToHom (congrArg (fun l => slotsObj S S' R l (X ⊗ S z))
          (map_shiftSlit_dualRow hi lo z hg i)) := by
  let _ := rowPairing hR an cr D hi lo hw0 i
  let _ := rowPairing hR an cr D hi lo hw0 o
  let _ := rowPairing hR an cr D hi lo hw0 (i.map (moveLabel g))
  let _ := rowPairing hR an cr D hi lo hw0 (o.map (moveLabel g))
  have hU := component_leftDual hS z hg ((S z)ᘁ : C)
  have hP := pushCuts_slotsCrossing an cr hR D hS hi lo hw0 hw z hg hU
  -- the end of the pushes is invertible
  let T := eqToHom (congrArg (fun l => slotsObj S S' R l (X ⊗ S z))
      (map_shiftSlit_dualRow hi lo z hg i)) ≫
    (slotsObjIso R S S' (dualRow hi lo (i.map (moveLabel g))) (X ⊗ S z)).hom ≫
    (α_ _ _ _).hom ≫ X ◁ slotsCrossing an cr hR D hi lo hw0 g ((S z)ᘁ : C) (S z) hU i
  have : IsIso T := by
    have := isIso_pushCuts hR D hS z (dualRow hi lo i) X
    exact IsIso.of_isIso_fac_left (hP i X)
  have : IsIso ((slotsObjIso R S S' (dualRow hi lo (i.map (moveLabel g))) (X ⊗ S z)).hom ≫
      (α_ _ _ _).hom ≫ X ◁ slotsCrossing an cr hR D hi lo hw0 g ((S z)ᘁ : C) (S z) hU i) :=
    IsIso.of_isIso_comp_left
      (eqToHom (congrArg (fun l => slotsObj S S' R l (X ⊗ S z))
        (map_shiftSlit_dualRow hi lo z hg i))) _
  have hnat := slotsCrossing_natural an cr hR D hi lo hw0 g ((S z)ᘁ : C) (S z) hU i o f
  set m' := rightMate
    (rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) (i.map (moveLabel g))).1
    (slotsObj S S' R (dualRow hi lo (i.map (moveLabel g))) (𝟙_ C))
    (rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) (o.map (moveLabel g))).1
    (slotsObj S S' R (dualRow hi lo (o.map (moveLabel g))) (𝟙_ C))
    ((rowMoveIso (Crossing.structure' an cr) (slitColour hR S S' hi lo) g i).hom ≫
      ((Crossing.structure' an cr).action.F g).map f ≫
      (rowMoveIso (Crossing.structure' an cr) (slitColour hR S S' hi lo) g o).inv).f
  set m := rightMate (rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) i).1
    (slotsObj S S' R (dualRow hi lo i) (𝟙_ C))
    (rowObj (Crossing.structure' an cr) (slitColour hR S S' hi lo) o).1
    (slotsObj S S' R (dualRow hi lo o) (𝟙_ C)) f.f
  have hl : slotsHom R S S' m' (X ⊗ S z) ≫
      (slotsObjIso R S S' (dualRow hi lo (i.map (moveLabel g))) (X ⊗ S z)).hom ≫
        (α_ _ _ _).hom ≫ X ◁ slotsCrossing an cr hR D hi lo hw0 g ((S z)ᘁ : C) (S z) hU i =
      ((slotsObjIso R S S' (dualRow hi lo (o.map (moveLabel g))) (X ⊗ S z)).hom ≫
        (α_ _ _ _).hom ≫ X ◁ slotsCrossing an cr hR D hi lo hw0 g ((S z)ᘁ : C) (S z) hU o) ≫
          X ◁ (m ▷ S z) := by
    simp only [slotsHom, Category.assoc, Iso.inv_hom_id_assoc]
    rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp, hnat,
      MonoidalCategory.whiskerLeft_comp]
  have hr : slotsHom R S S' m X ▷ S z ≫
      (slotsObjIso R S S' (dualRow hi lo i) X).hom ▷ S z ≫ (α_ _ _ _).hom =
      ((slotsObjIso R S S' (dualRow hi lo o) X).hom ▷ S z ≫ (α_ _ _ _).hom) ≫
        X ◁ (m ▷ S z) := by
    simp only [slotsHom, Category.assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
      Category.comp_id]
    monoidal
  -- both sides, followed by the crossing
  refine (cancel_mono ((slotsObjIso R S S' (dualRow hi lo (i.map (moveLabel g))) (X ⊗ S z)).hom ≫
    (α_ _ _ _).hom ≫ X ◁ slotsCrossing an cr hR D hi lo hw0 g ((S z)ᘁ : C) (S z) hU i)).1 ?_
  simp only [Category.assoc]
  rw [hl]
  refine Eq.trans ?_ ((congrArg (_ ≫ ·) (hP i X)).trans hr).symm
  rw [← hP o X]
  simp only [Category.assoc]

end FieldTheoryResults.CouponWeights

end
