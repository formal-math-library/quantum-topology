/-
Labels as Frobenius algebras of bimodules over the pair.
-/
import Canon.Lemmas.DefectTQFT.Walls.Labels.Algebra
import Canon.Lemmas.DefectTQFT.Walls.Labels.Averages
import Canon.Lemmas.DefectTQFT.Walls.Labels.CounitLaws

/-!
# The Frobenius algebra of bimodules of a label

* `DefectTQFT.Walls.labelFrobeniusObj`: the comultiplication of a label, projected, and the spread
  counit make it a Frobenius object of bimodules over the pair.
* `DefectTQFT.Walls.labelComul_incl`: the coproduct is the included one over the pair.
* `DefectTQFT.Walls.labelComul_mul`: it is Δ-separable when the label is.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory
open TensorCat (FrobeniusAlgebraOver)

namespace DefectTQFT.Walls

open BimodulesOverPair

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  [IsIdempotentComplete E] {A B : E} [FrobeniusObj A] [FrobeniusObj B] [IsCommMonObj A]
  [IsCommMonObj B] (hA : Δ[A] ≫ μ[A] = 𝟙 A) (hB : Δ[B] ≫ μ[B] = 𝟙 B)
  (F : FrobeniusAlgebraOver A B)

/-- The comultiplication of a label as a map of bimodules. -/
noncomputable def labelComul : labelBimod F ⟶ tensor hA hB (labelBimod F) (labelBimod F) where
  hom := Δ[F.obj] ≫ proj hA hB (labelBimod F) (labelBimod F)
  left_act_hom := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    exact ((reassoc_of% (actLeft_comul_fst F)) _).trans
      (congrArg (A ◁ Δ[F.obj] ≫ ·) (proj_actLeft hA hB (labelBimod F) (labelBimod F)).symm)
  right_act_hom := by
    rw [comp_whiskerRight, Category.assoc]
    exact ((reassoc_of% (actRight_comul_snd F)) _).trans
      (congrArg (Δ[F.obj] ▷ B ≫ ·) (proj_actRight hA hB (labelBimod F) (labelBimod F)).symm)

/-- The comultiplication of a label takes its values in the product over the pair. -/
theorem labelComul_incl :
    (labelComul hA hB F).hom ≫ incl hA hB (labelBimod F) (labelBimod F) = Δ[F.obj] := by
  change (Δ[F.obj] ≫ proj hA hB (labelBimod F) (labelBimod F)) ≫ _ = _
  rw [Category.assoc, proj_incl, pairProjector, ← Category.assoc]
  rw [← averageLeft_natural (l₁ := F.bimodule.actLeft) (l₂ := F.bimodule.actLeft) Δ[F.obj]
      (actLeft_comul_fst F) (actLeft_comul_snd F), Category.assoc,
    ← averageRight_natural (r₁ := F.bimodule.actRight) (r₂ := F.bimodule.actRight) Δ[F.obj]
      (actRight_comul_fst F) (actRight_comul_snd F), ← Category.assoc]
  have hl : averageLeft F.bimodule.actLeft F.bimodule.actLeft = 𝟙 F.obj :=
    (Category.comp_id _).symm.trans (averageLeft_comp hA F.bimodule.one_actLeft
      F.bimodule.mul_actLeft (𝟙 _) rfl)
  have hr : averageRight F.bimodule.actRight F.bimodule.actRight = 𝟙 F.obj :=
    (Category.comp_id _).symm.trans (averageRight_comp hB F.bimodule.actRight_one
      F.bimodule.actRight_mul (𝟙 _) rfl)
  rw [hl, hr, Category.id_comp, Category.id_comp]

omit [IsIdempotentComplete E] [IsCommMonObj A] [IsCommMonObj B] in
/-- The spread counit as a map of bimodules. -/
def labelCounitHom : labelBimod F ⟶ pairUnit A B where
  hom := labelCounit F
  left_act_hom := labelCounit_actLeft F
  right_act_hom := labelCounit_actRight F

/-- The left counit law. -/
theorem labelComul_counit_left :
    labelComul hA hB F ≫ tensorMap hA hB (labelCounitHom F) (𝟙 (labelBimod F)) =
      (leftUnitIso hA hB (labelBimod F)).inv := by
  rw [← cancel_mono (leftUnitIso hA hB (labelBimod F)).hom, Iso.inv_hom_id]
  apply Bimod.hom_ext
  rw [Bimod.comp_hom', Bimod.comp_hom', Bimod.id_hom']
  change ((Δ[F.obj] ≫ proj hA hB (labelBimod F) (labelBimod F)) ≫
    (tensorMap hA hB (labelCounitHom F) (𝟙 (labelBimod F))).hom) ≫
      (leftUnitIso hA hB (labelBimod F)).hom.hom = _
  rw [Category.assoc, Category.assoc, proj_tensorMap_assoc, proj_leftUnitIso, Bimod.id_hom',
    tensorHom_id]
  exact comul_labelCounit_pairUnitAct F hA hB

/-- The right counit law. -/
theorem labelComul_counit_right :
    labelComul hA hB F ≫ tensorMap hA hB (𝟙 (labelBimod F)) (labelCounitHom F) =
      (rightUnitIso hA hB (labelBimod F)).inv := by
  rw [← cancel_mono (rightUnitIso hA hB (labelBimod F)).hom, Iso.inv_hom_id]
  apply Bimod.hom_ext
  rw [Bimod.comp_hom', Bimod.comp_hom', Bimod.id_hom']
  change ((Δ[F.obj] ≫ proj hA hB (labelBimod F) (labelBimod F)) ≫
    (tensorMap hA hB (𝟙 (labelBimod F)) (labelCounitHom F)).hom) ≫
      (rightUnitIso hA hB (labelBimod F)).hom.hom = _
  rw [Category.assoc, Category.assoc, proj_tensorMap_assoc, proj_rightUnitIso, Bimod.id_hom',
    id_tensorHom]
  exact comul_labelCounit_actPairUnit F hA hB

/-- Coassociativity. -/
theorem labelComul_assoc :
    labelComul hA hB F ≫ tensorMap hA hB (𝟙 (labelBimod F)) (labelComul hA hB F) =
      labelComul hA hB F ≫ tensorMap hA hB (labelComul hA hB F) (𝟙 (labelBimod F)) ≫
        (assocIso hA hB (labelBimod F) (labelBimod F) (labelBimod F)).hom := by
  apply Bimod.hom_ext
  rw [Bimod.comp_hom', Bimod.comp_hom', Bimod.comp_hom']
  change (Δ[F.obj] ≫ proj hA hB (labelBimod F) (labelBimod F)) ≫ _ =
    (Δ[F.obj] ≫ proj hA hB (labelBimod F) (labelBimod F)) ≫ _
  rw [Category.assoc, Category.assoc, proj_tensorMap, proj_tensorMap_assoc, Bimod.id_hom',
    tensorHom_id, id_tensorHom]
  change Δ[F.obj] ≫ F.obj ◁ (Δ[F.obj] ≫ proj hA hB (labelBimod F) (labelBimod F)) ≫ _ =
    Δ[F.obj] ≫ (Δ[F.obj] ≫ proj hA hB (labelBimod F) (labelBimod F)) ▷ (labelBimod F).X ≫ _
  rw [comp_whiskerRight_assoc, proj_assocIso, MonoidalCategory.whiskerLeft_comp_assoc,
    ComonObj.comul_assoc_assoc]

/-- The first Frobenius law. -/
theorem labelMul_comul :
    labelMul hA hB F ≫ labelComul hA hB F =
      tensorMap hA hB (labelComul hA hB F) (𝟙 (labelBimod F)) ≫
        (assocIso hA hB (labelBimod F) (labelBimod F) (labelBimod F)).hom ≫
          tensorMap hA hB (𝟙 (labelBimod F)) (labelMul hA hB F) := by
  apply Bimod.hom_ext
  rw [← cancel_epi (proj hA hB (labelBimod F) (labelBimod F)), Bimod.comp_hom', Bimod.comp_hom',
    Bimod.comp_hom', reassoc_of% (proj_labelMul (hA := hA) (hB := hB) F), proj_tensorMap_assoc,
    Bimod.id_hom', tensorHom_id]
  change μ[F.obj] ≫ Δ[F.obj] ≫ _ =
    (Δ[F.obj] ≫ proj hA hB (labelBimod F) (labelBimod F)) ▷ (labelBimod F).X ≫ _
  rw [comp_whiskerRight_assoc, proj_assocIso_assoc, proj_tensorMap, Bimod.id_hom', id_tensorHom,
    ← MonoidalCategory.whiskerLeft_comp_assoc, proj_labelMul,
    reassoc_of% (FrobeniusObj.mul_comul F.obj)]

/-- The second Frobenius law. -/
theorem labelMul_comul' :
    labelMul hA hB F ≫ labelComul hA hB F =
      tensorMap hA hB (𝟙 (labelBimod F)) (labelComul hA hB F) ≫
        (assocIso hA hB (labelBimod F) (labelBimod F) (labelBimod F)).inv ≫
          tensorMap hA hB (labelMul hA hB F) (𝟙 (labelBimod F)) := by
  apply Bimod.hom_ext
  have h : ∀ {Z : E}
      (g : (tensor hA hB (tensor hA hB (labelBimod F) (labelBimod F)) (labelBimod F)).X ⟶ Z),
      (labelBimod F).X ◁ proj hA hB (labelBimod F) (labelBimod F) ≫
          proj hA hB (labelBimod F) (tensor hA hB (labelBimod F) (labelBimod F)) ≫
            (assocIso hA hB (labelBimod F) (labelBimod F) (labelBimod F)).inv.hom ≫ g =
        (α_ (labelBimod F).X (labelBimod F).X (labelBimod F).X).inv ≫
          proj hA hB (labelBimod F) (labelBimod F) ▷ (labelBimod F).X ≫
            proj hA hB (tensor hA hB (labelBimod F) (labelBimod F)) (labelBimod F) ≫ g := by
    intro Z g
    rw [Iso.eq_inv_comp, ← proj_assocIso_assoc hA hB (labelBimod F) (labelBimod F) (labelBimod F)]
    rw [← Category.assoc (Bimod.Hom.hom _), ← Bimod.comp_hom', Iso.hom_inv_id, Bimod.id_hom',
      Category.id_comp]
  rw [← cancel_epi (proj hA hB (labelBimod F) (labelBimod F)), Bimod.comp_hom', Bimod.comp_hom',
    Bimod.comp_hom', reassoc_of% (proj_labelMul (hA := hA) (hB := hB) F), proj_tensorMap_assoc,
    Bimod.id_hom', id_tensorHom]
  change μ[F.obj] ≫ Δ[F.obj] ≫ _ =
    (labelBimod F).X ◁ (Δ[F.obj] ≫ proj hA hB (labelBimod F) (labelBimod F)) ≫ _
  rw [MonoidalCategory.whiskerLeft_comp_assoc, h, proj_tensorMap, Bimod.id_hom', tensorHom_id,
    ← comp_whiskerRight_assoc, proj_labelMul, reassoc_of% (FrobeniusObj.mul_comul' F.obj)]

/-- The Frobenius algebra of bimodules over the pair of a label. -/
@[instance_reducible]
noncomputable def labelFrobeniusObj : FrobeniusObj (labelObj hA hB F) :=
  { labelMonObj hA hB F with
    counit := labelCounitHom F
    comul := labelComul hA hB F
    counit_comul := labelComul_counit_left hA hB F
    comul_counit := labelComul_counit_right hA hB F
    comul_assoc := labelComul_assoc hA hB F
    mul_comul := labelMul_comul hA hB F
    mul_comul' := labelMul_comul' hA hB F }

/-- The Frobenius algebra of a Δ-separable label is Δ-separable. -/
theorem labelComul_mul (h : Δ[F.obj] ≫ μ[F.obj] = 𝟙 F.obj) :
    labelComul hA hB F ≫ labelMul hA hB F = 𝟙 (labelBimod F) := by
  apply Bimod.hom_ext
  rw [Bimod.comp_hom', Bimod.id_hom']
  change (Δ[F.obj] ≫ proj hA hB (labelBimod F) (labelBimod F)) ≫ _ = _
  rw [Category.assoc, proj_labelMul]
  exact h

end DefectTQFT.Walls
