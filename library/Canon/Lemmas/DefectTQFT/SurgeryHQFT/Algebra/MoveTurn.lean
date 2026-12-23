import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.MoveLoop
import Canon.Lemmas.TensorCat.PivotalRotation
import Canon.Lemmas.TensorCat.PivotalTrace
import Canon.TensorCat.AdditiveSpherical

/-!
# Turning a strand round in a spherical category

A strand turned round one side of a neutral object is turned back round the other, by zigzags and
naturality alone.  In a spherical category with non-degenerate traces the two ways of turning it
back agree, so the two turns that occur in a closed strand are inverse.

* `DefectTQFT.NeutralBraiding.turnIn_comp_turnBack`,
  `DefectTQFT.NeutralBraiding.turnBack_comp_turnIn`: the turn has an inverse.
* `CategoryTheory.IsNonDegenerate.eq_of_leftTrace_comp`: traces separate morphisms.
* `DefectTQFT.NeutralBraiding.turnIn_comp_turnOut`: the two turns of the dual pairings.
* `DefectTQFT.NeutralBraiding.leftPartialTrace_swing`: a closed neutral strand may be swung from
  one side to the other.
-/

open CategoryTheory MonoidalCategory
open CategoryTheory.PivotalCategoryB (leftDualPairing leftTrace rightTrace pivotalIso)

noncomputable section

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The left-duality coevaluation of a right dual is the coevaluation followed by the pivotal
isomorphism. -/
theorem PivotalCategoryB.leftDualPairing_rightDual_coevaluation (x : C) :
    @ExactPairing.coevaluation C _ _ ((xᘁ : C)ᘁ : C) (xᘁ : C) (leftDualPairing (xᘁ : C)) =
      η_ x (xᘁ : C) ≫ (pivotalIso x).hom ▷ (xᘁ : C) := by
  have e : (pivotalIso (xᘁ : C)).inv = ((pivotalIso x).hom)ᘁ := by
    rw [← cancel_epi (pivotalIso (xᘁ : C)).hom, Iso.hom_inv_id]
    exact (PivotalCategoryB.pivotalIso_rightDual_hom_comp x).symm
  rw [PivotalCategoryB.leftDualPairing_coevaluation, e, coevaluation_comp_rightAdjointMate]

/-- The left-duality evaluation of a right dual is the inverse pivotal isomorphism followed by
the evaluation. -/
theorem PivotalCategoryB.leftDualPairing_rightDual_evaluation (x : C) :
    @ExactPairing.evaluation C _ _ ((xᘁ : C)ᘁ : C) (xᘁ : C) (leftDualPairing (xᘁ : C)) =
      (xᘁ : C) ◁ (pivotalIso x).inv ≫ ε_ x (xᘁ : C) := by
  rw [PivotalCategoryB.leftDualPairing_evaluation,
    PivotalCategoryB.pivotalIso_rightDual_hom_eq, rightAdjointMate_comp_evaluation]

/-- Morphisms with the same traces against everything agree. -/
theorem IsNonDegenerate.eq_of_leftTrace_comp [Preadditive C] [MonoidalPreadditive C]
    (h : IsNonDegenerate C) {X Y : C} {f g : X ⟶ Y}
    (hfg : ∀ u : Y ⟶ X, leftTrace (f ≫ u) = leftTrace (g ≫ u)) : f = g := by
  refine sub_eq_zero.1 ((h X Y).1 (f - g) fun u => ?_)
  have e := PivotalCategoryB.leftTrace_add ((f - g) ≫ u) (g ≫ u)
  rw [← Preadditive.add_comp, sub_add_cancel, hfg u] at e
  exact left_eq_add.1 (e.trans (add_comm _ _))

end CategoryTheory

namespace DefectTQFT.NeutralBraiding

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (N : NeutralBraiding C)

section Turn

variable {x x' x'' : C}

/-- The factor `x''` on the right of `B` is turned back to its left round the other side. -/
def turnBack (cvl : 𝟙_ C ⟶ x' ⊗ x) (evr : x' ⊗ x'' ⟶ 𝟙_ C) (B : C) (h : N.mem (x ⊗ B)) :
    B ⊗ x'' ⟶ x ⊗ B :=
  𝟙 _ ⊗≫ cvl ▷ (B ⊗ x'') ⊗≫ x' ◁ (N.β (x ⊗ B) h x'').hom ⊗≫ evr ▷ (x ⊗ B) ⊗≫ 𝟙 _

/-- Turning back and then in is nothing, when both pairs straighten. -/
theorem turnBack_comp_turnIn (cva : 𝟙_ C ⟶ x'' ⊗ x') (ev : x ⊗ x' ⟶ 𝟙_ C)
    (cvl : 𝟙_ C ⟶ x' ⊗ x) (evr : x' ⊗ x'' ⟶ 𝟙_ C)
    (z1 : (𝟙 x' ⊗≫ cvl ▷ x' ⊗≫ x' ◁ ev ⊗≫ 𝟙 x') = 𝟙 x')
    (z2 : (𝟙 x'' ⊗≫ cva ▷ x'' ⊗≫ x'' ◁ evr ⊗≫ 𝟙 x'') = 𝟙 x'')
    (B : C) (hV : N.mem (x ⊗ B)) (hW : N.mem (B ⊗ x'')) :
    N.turnBack cvl evr B hV ≫ N.turnIn cva ev B hW = 𝟙 (B ⊗ x'') := by
  let f := N.turnIn cva ev B hW
  let g0 : x ⊗ (x' ⊗ x'') ⟶ x'' := 𝟙 _ ⊗≫ ev ▷ x'' ⊗≫ 𝟙 _
  have hev : (B ⊗ x'') ◁ evr ≫ (ρ_ (B ⊗ x'')).hom =
      (N.β (B ⊗ x'') hW (x' ⊗ x'')).hom ≫ evr ▷ (B ⊗ x'') ≫ (λ_ (B ⊗ x'')).hom := by
    rw [← reassoc_of% N.natural_right (B ⊗ x'') hW evr, N.β_unit_right]
    simp
  calc
    _ = 𝟙 _ ⊗≫ cvl ▷ (B ⊗ x'') ⊗≫ x' ◁ (N.β (x ⊗ B) hV x'').hom ⊗≫
          (evr ▷ (x ⊗ B) ≫ 𝟙_ C ◁ f) ⊗≫ 𝟙 _ := by simp [f, turnBack]; monoidal
    _ = 𝟙 _ ⊗≫ cvl ▷ (B ⊗ x'') ⊗≫ x' ◁ ((N.β (x ⊗ B) hV x'').hom ≫ x'' ◁ f) ⊗≫
          evr ▷ (B ⊗ x'') ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ cvl ▷ (B ⊗ x'') ⊗≫ x' ◁ (f ▷ x'' ≫ (N.β (B ⊗ x'') hW x'').hom) ⊗≫
          evr ▷ (B ⊗ x'') ⊗≫ 𝟙 _ := by
        rw [N.natural_left]
    _ = 𝟙 _ ⊗≫ cvl ▷ (B ⊗ x'') ⊗≫ x' ◁ ((x ⊗ B) ◁ cva ▷ x'') ⊗≫
          x' ◁ (N.β (B ⊗ x'') hW x).inv ▷ (x' ⊗ x'') ⊗≫
          x' ◁ ((B ⊗ x'') ◁ g0 ≫ (N.β (B ⊗ x'') hW x'').hom) ⊗≫
          evr ▷ (B ⊗ x'') ⊗≫ 𝟙 _ := by simp [f, g0, turnIn]; monoidal
    _ = 𝟙 _ ⊗≫ cvl ▷ (B ⊗ x'') ⊗≫ x' ◁ ((x ⊗ B) ◁ cva ▷ x'') ⊗≫
          x' ◁ ((N.β (B ⊗ x'') hW x).inv ≫ (N.β (B ⊗ x'') hW x).hom) ▷ (x' ⊗ x'') ⊗≫
          (x' ⊗ x) ◁ (N.β (B ⊗ x'') hW (x' ⊗ x'')).hom ⊗≫
          x' ◁ g0 ▷ (B ⊗ x'') ⊗≫ evr ▷ (B ⊗ x'') ⊗≫ 𝟙 _ := by
        rw [N.natural_right, N.β_tensor_right]; monoidal
    _ = 𝟙 _ ⊗≫ (cvl ▷ (B ⊗ x'') ≫ (x' ⊗ x) ◁ (B ◁ ((λ_ x'').inv ≫ cva ▷ x''))) ⊗≫
          (x' ⊗ x) ◁ (N.β (B ⊗ x'') hW (x' ⊗ x'')).hom ⊗≫
          x' ◁ g0 ▷ (B ⊗ x'') ⊗≫ evr ▷ (B ⊗ x'') ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]; monoidal
    _ = 𝟙 _ ⊗≫ B ◁ ((λ_ x'').inv ≫ cva ▷ x'') ⊗≫
          (cvl ▷ ((B ⊗ x'') ⊗ (x' ⊗ x'')) ≫
            (x' ⊗ x) ◁ (N.β (B ⊗ x'') hW (x' ⊗ x'')).hom) ⊗≫
          x' ◁ g0 ▷ (B ⊗ x'') ⊗≫ evr ▷ (B ⊗ x'') ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ B ◁ cva ▷ x'' ⊗≫ (N.β (B ⊗ x'') hW (x' ⊗ x'')).hom ⊗≫
          (𝟙 x' ⊗≫ cvl ▷ x' ⊗≫ x' ◁ ev ⊗≫ 𝟙 x') ▷ x'' ▷ (B ⊗ x'') ⊗≫
          evr ▷ (B ⊗ x'') ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; simp [g0]; monoidal
    _ = 𝟙 _ ⊗≫ B ◁ cva ▷ x'' ⊗≫ ((N.β (B ⊗ x'') hW (x' ⊗ x'')).hom ≫
          evr ▷ (B ⊗ x'') ≫ (λ_ (B ⊗ x'')).hom) := by
        rw [z1]; monoidal
    _ = B ◁ (𝟙 x'' ⊗≫ cva ▷ x'' ⊗≫ x'' ◁ evr ⊗≫ 𝟙 x'') := by
        rw [← hev]; monoidal
    _ = _ := by rw [z2, whiskerLeft_id]

/-- Turning in and then back is nothing, when both pairs straighten. -/
theorem turnIn_comp_turnBack (cva : 𝟙_ C ⟶ x'' ⊗ x') (ev : x ⊗ x' ⟶ 𝟙_ C)
    (cvl : 𝟙_ C ⟶ x' ⊗ x) (evr : x' ⊗ x'' ⟶ 𝟙_ C)
    (z3 : (𝟙 x ⊗≫ x ◁ cvl ⊗≫ ev ▷ x ⊗≫ 𝟙 x) = 𝟙 x)
    (z4 : (𝟙 x' ⊗≫ x' ◁ cva ⊗≫ evr ▷ x' ⊗≫ 𝟙 x') = 𝟙 x')
    (B : C) (hV : N.mem (x ⊗ B)) (hW : N.mem (B ⊗ x'')) :
    N.turnIn cva ev B hW ≫ N.turnBack cvl evr B hV = 𝟙 (x ⊗ B) := by
  let k := N.turnBack cvl evr B hV
  let g2 : (x ⊗ x') ⊗ x'' ⟶ x := (α_ x x' x'').hom ≫ x ◁ evr ≫ (ρ_ x).hom
  have hk : (N.β (B ⊗ x'') hW x).inv ≫ k ▷ x = x ◁ k ≫ (N.β (x ⊗ B) hV x).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact N.natural_left hW hV k x
  have hg : g2 ▷ (x ⊗ B) ≫ (N.β (x ⊗ B) hV x).inv =
      (N.β (x ⊗ B) hV ((x ⊗ x') ⊗ x'')).inv ≫ (x ⊗ B) ◁ g2 := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact (N.natural_right _ hV g2).symm
  have hsplit : (N.β (x ⊗ B) hV ((x ⊗ x') ⊗ x'')).inv =
      (α_ _ _ _).hom ≫ (x ⊗ x') ◁ (N.β (x ⊗ B) hV x'').inv ≫ (α_ _ _ _).inv ≫
        (N.β (x ⊗ B) hV (x ⊗ x')).inv ▷ x'' ≫ (α_ _ _ _).hom := by
    refine Iso.inv_ext ?_
    rw [N.β_tensor_right (x ⊗ B) hV (x ⊗ x') x'']
    simp
  have hev : (N.β (x ⊗ B) hV (x ⊗ x')).inv ≫ (x ⊗ B) ◁ ev ≫ (ρ_ (x ⊗ B)).hom =
      ev ▷ (x ⊗ B) ≫ (λ_ (x ⊗ B)).hom := by
    have h := N.natural_right (x ⊗ B) hV ev
    rw [N.β_unit_right] at h
    rw [Iso.inv_comp_eq, ← reassoc_of% h]
    simp
  calc
    _ = 𝟙 _ ⊗≫ (x ⊗ B) ◁ cva ⊗≫ (N.β (B ⊗ x'') hW x).inv ▷ x' ⊗≫
          ((B ⊗ x'') ◁ ev ≫ k ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by simp [k, turnIn]; monoidal
    _ = 𝟙 _ ⊗≫ (x ⊗ B) ◁ cva ⊗≫ ((N.β (B ⊗ x'') hW x).inv ≫ k ▷ x) ▷ x' ⊗≫
          (x ⊗ B) ◁ ev ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (x ⊗ B) ◁ cva ⊗≫ x ◁ cvl ▷ ((B ⊗ x'') ⊗ x') ⊗≫
          (x ⊗ x') ◁ (N.β (x ⊗ B) hV x'').hom ▷ x' ⊗≫
          (g2 ▷ (x ⊗ B) ≫ (N.β (x ⊗ B) hV x).inv) ▷ x' ⊗≫
          (x ⊗ B) ◁ ev ⊗≫ 𝟙 _ := by
        rw [hk]; simp [k, g2, turnBack]; monoidal
    _ = 𝟙 _ ⊗≫ (x ⊗ B) ◁ cva ⊗≫ x ◁ cvl ▷ ((B ⊗ x'') ⊗ x') ⊗≫
          (x ⊗ x') ◁ ((N.β (x ⊗ B) hV x'').hom ≫ (N.β (x ⊗ B) hV x'').inv) ▷ x' ⊗≫
          (N.β (x ⊗ B) hV (x ⊗ x')).inv ▷ (x'' ⊗ x') ⊗≫
          (x ⊗ B) ◁ g2 ▷ x' ⊗≫ (x ⊗ B) ◁ ev ⊗≫ 𝟙 _ := by
        rw [hg, hsplit]; monoidal
    _ = 𝟙 _ ⊗≫ ((x ⊗ B) ◁ cva ≫ (x ◁ ((λ_ B).inv ≫ cvl ▷ B)) ▷ (x'' ⊗ x')) ⊗≫
          (N.β (x ⊗ B) hV (x ⊗ x')).inv ▷ (x'' ⊗ x') ⊗≫
          (x ⊗ B) ◁ g2 ▷ x' ⊗≫ (x ⊗ B) ◁ ev ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]; monoidal
    _ = 𝟙 _ ⊗≫ x ◁ cvl ▷ B ⊗≫
          (((x ⊗ x') ⊗ (x ⊗ B)) ◁ cva ≫
            (N.β (x ⊗ B) hV (x ⊗ x')).inv ▷ (x'' ⊗ x')) ⊗≫
          (x ⊗ B) ◁ g2 ▷ x' ⊗≫ (x ⊗ B) ◁ ev ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ x ◁ cvl ▷ B ⊗≫ (N.β (x ⊗ B) hV (x ⊗ x')).inv ⊗≫
          (x ⊗ B) ◁ (x ◁ (𝟙 x' ⊗≫ x' ◁ cva ⊗≫ evr ▷ x' ⊗≫ 𝟙 x')) ⊗≫
          (x ⊗ B) ◁ ev ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; simp [g2]; monoidal
    _ = 𝟙 _ ⊗≫ x ◁ cvl ▷ B ⊗≫
          ((N.β (x ⊗ B) hV (x ⊗ x')).inv ≫ (x ⊗ B) ◁ ev ≫ (ρ_ (x ⊗ B)).hom) := by
        rw [z4]; monoidal
    _ = (𝟙 x ⊗≫ x ◁ cvl ⊗≫ ev ▷ x ⊗≫ 𝟙 x) ▷ B := by
        rw [hev]; monoidal
    _ = _ := by rw [z3, id_whiskerRight]

end Turn

variable [RightRigidCategory C] [PivotalCategoryB C] [IsSpherical C] [Preadditive C]
  [MonoidalPreadditive C]

omit [Preadditive C] [MonoidalPreadditive C] in
/-- In a spherical category the turn out and the turn back have the same traces. -/
theorem leftTrace_turnOut_comp (x B : C) (hV : N.mem (x ⊗ B))
    (hW : N.mem (B ⊗ ((xᘁ : C)ᘁ : C))) (h : x ⊗ B ⟶ B ⊗ ((xᘁ : C)ᘁ : C)) :
    leftTrace (N.turnOut (η_ x (xᘁ : C)) (ε_ (xᘁ : C) ((xᘁ : C)ᘁ : C)) B hW ≫ h) =
      leftTrace (N.turnBack
        (@ExactPairing.coevaluation C _ _ (xᘁ : C) x (leftDualPairing x))
        (@ExactPairing.evaluation C _ _ ((xᘁ : C)ᘁ : C) (xᘁ : C) (leftDualPairing (xᘁ : C)))
        B hV ≫ h) := by
  let W := B ⊗ ((xᘁ : C)ᘁ : C)
  let _ := leftDualPairing x
  let K : x ⊗ W ⟶ x ⊗ (x ⊗ B) :=
    (α_ _ _ _).inv ≫ (x ⊗ B) ◁ (pivotalIso x).inv ≫ (N.β (x ⊗ B) hV x).hom
  let A : W ⊗ x ⟶ (x ⊗ B) ⊗ x :=
    (N.β W hW x).hom ≫ (α_ _ _ _).inv ≫ (x ⊗ B) ◁ (pivotalIso x).inv
  have hA : N.turnOut (η_ x (xᘁ : C)) (ε_ (xᘁ : C) ((xᘁ : C)ᘁ : C)) B hW =
      Pivotal.rightPartialTrace x (xᘁ : C) A := by
    have e : (pivotalIso x).inv ▷ (xᘁ : C) ≫
        @ExactPairing.evaluation C _ _ (xᘁ : C) x (leftDualPairing x) =
          ε_ (xᘁ : C) ((xᘁ : C)ᘁ : C) := by
      rw [PivotalCategoryB.leftDualPairing_evaluation, ← comp_whiskerRight_assoc,
        Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
    simp [turnOut, Pivotal.rightPartialTrace, A, W, ← e]
    monoidal
  have hK : Pivotal.leftPartialTrace x (xᘁ : C) K = N.turnBack
      (@ExactPairing.coevaluation C _ _ (xᘁ : C) x (leftDualPairing x))
      (@ExactPairing.evaluation C _ _ ((xᘁ : C)ᘁ : C) (xᘁ : C) (leftDualPairing (xᘁ : C)))
      B hV := by
    have e : K = (α_ _ _ _).inv ≫ (N.β (x ⊗ B) hV ((xᘁ : C)ᘁ : C)).hom ≫
        (pivotalIso x).inv ▷ (x ⊗ B) := by
      simp only [K]
      rw [N.natural_right]
    rw [e, PivotalCategoryB.leftDualPairing_rightDual_evaluation]
    simp [turnBack, Pivotal.leftPartialTrace]
    monoidal
  calc leftTrace (N.turnOut _ _ B hW ≫ h)
      = rightTrace (Pivotal.rightPartialTrace x (xᘁ : C) (A ≫ h ▷ x)) := by
        rw [hA, ← Pivotal.rightPartialTrace_comp_right, IsSpherical.leftTrace_eq_rightTrace]
    _ = rightTrace (A ≫ h ▷ x) := (PivotalCategoryB.rightTrace_tensor _).symm
    _ = rightTrace ((α_ _ _ _).inv ≫ (x ⊗ B) ◁ (pivotalIso x).inv ≫ h ▷ x ≫
          (N.β W hW x).hom) := by
        simp only [A, Category.assoc]
        rw [PivotalCategoryB.rightTrace_comp_comm]
        simp only [Category.assoc]
    _ = leftTrace (K ≫ x ◁ h) := by
        rw [IsSpherical.leftTrace_eq_rightTrace, N.natural_left hV hW h x]
        simp [K]
    _ = leftTrace (Pivotal.leftPartialTrace x (xᘁ : C) K ≫ h) := by
        rw [PivotalCategoryB.leftTrace_tensor, Pivotal.leftPartialTrace_comp_right]
    _ = _ := by rw [hK]

/-- **The two turns of the dual pairings are inverse**, in a spherical category with
non-degenerate traces. -/
theorem turnIn_comp_turnOut (hnd : IsNonDegenerate C) (x B : C) (hV : N.mem (x ⊗ B))
    (hW : N.mem (B ⊗ ((xᘁ : C)ᘁ : C))) :
    N.turnIn (@ExactPairing.coevaluation C _ _ ((xᘁ : C)ᘁ : C) (xᘁ : C) (leftDualPairing (xᘁ : C)))
        (@ExactPairing.evaluation C _ _ (xᘁ : C) x (leftDualPairing x)) B hW ≫
      N.turnOut (η_ x (xᘁ : C)) (ε_ (xᘁ : C) ((xᘁ : C)ᘁ : C)) B hW = 𝟙 (x ⊗ B) := by
  let p := leftDualPairing x
  let p' := leftDualPairing (xᘁ : C)
  have e := hnd.eq_of_leftTrace_comp fun h => N.leftTrace_turnOut_comp x B hV hW h
  rw [e]
  refine N.turnIn_comp_turnBack _ _ _ _ ?_ ?_ B hV hW
  · calc _ = 𝟙 _ ⊗≫ (x ◁ @ExactPairing.coevaluation C _ _ _ _ p ⊗≫
          @ExactPairing.evaluation C _ _ _ _ p ▷ x) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [@ExactPairing.coevaluation_evaluation'' C _ _ _ _ p]; monoidal
  · calc _ = 𝟙 _ ⊗≫ ((xᘁ : C) ◁ @ExactPairing.coevaluation C _ _ _ _ p' ⊗≫
          @ExactPairing.evaluation C _ _ _ _ p' ▷ (xᘁ : C)) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [@ExactPairing.coevaluation_evaluation'' C _ _ _ _ p']; monoidal

/-- **A closed neutral strand swings round.**  Its partial trace on the left after a crossing is
that on the right before the crossing. -/
theorem leftPartialTrace_swing (hnd : IsNonDegenerate C) {W : C} (hW : N.mem W) {V V' : C}
    (h : V ⊗ W ⟶ W ⊗ V') :
    @Pivotal.leftPartialTrace C _ _ W (Wᘁ : C) _ (leftDualPairing W) V V'
        ((N.β W hW V).hom ≫ h) =
      @Pivotal.rightPartialTrace C _ _ W (Wᘁ : C) _ (leftDualPairing W) V V'
        (h ≫ (N.β W hW V').hom) := by
  let _ := leftDualPairing W
  refine hnd.eq_of_leftTrace_comp fun u => ?_
  calc leftTrace (Pivotal.leftPartialTrace W (Wᘁ : C) ((N.β W hW V).hom ≫ h) ≫ u)
      = leftTrace ((N.β W hW V).hom ≫ h ≫ W ◁ u) := by
        rw [← Pivotal.leftPartialTrace_comp_right, ← PivotalCategoryB.leftTrace_tensor,
          Category.assoc]
    _ = leftTrace (h ≫ W ◁ u ≫ (N.β W hW V).hom) := by
        rw [PivotalCategoryB.leftTrace_comp_comm, Category.assoc]
    _ = leftTrace ((h ≫ (N.β W hW V').hom) ≫ u ▷ W) := by
        rw [N.natural_right, Category.assoc]
    _ = _ := by
        rw [IsSpherical.leftTrace_eq_rightTrace, IsSpherical.leftTrace_eq_rightTrace,
          ← Pivotal.rightPartialTrace_comp_right, ← PivotalCategoryB.rightTrace_tensor]

end DefectTQFT.NeutralBraiding

end
