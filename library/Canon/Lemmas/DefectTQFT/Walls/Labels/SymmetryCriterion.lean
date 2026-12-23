/-
Symmetric forms over a pair and underneath.
-/
import Canon.Lemmas.DefectTQFT.Walls.Labels.Underlying
import Canon.Lemmas.DefectTQFT.Walls.SymmetricForm

/-!
# Symmetry over a pair

* `DefectTQFT.Walls.labelCounit_comp_pairUnitCounit`: the spread counit lies over the counit.
* `DefectTQFT.Walls.proj_labelForm`: the form of the algebra of bimodules of a label lies over its
  form.
* `DefectTQFT.Walls.formSymmetric_iff_of_evaluations`: for duals and evaluations over the pair
  that lie over those underneath, a form is symmetric exactly when the form underneath is.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory PivotalCategoryB
open TensorCat (FrobeniusAlgebraOver)

attribute [local instance 2000] RightRigidCategory.rightDual

namespace DefectTQFT.Walls

open BimodulesOverPair

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E] {A B : E}
  [FrobeniusObj A] [FrobeniusObj B]

/-- The spread counit followed by the counits of `A` and `B` is the counit. -/
theorem labelCounit_comp_pairUnitCounit (F : FrobeniusAlgebraOver A B) :
    labelCounit F ≫ pairUnitCounit A B = ε[F.obj] := by
  have hk : rightCounit F ≫ ε[B] = ε[F.obj] := by
    calc _ = 𝟙 _ ⊗≫ F.obj ◁ (η[B] ≫ Δ[B]) ⊗≫
          ((F.bimodule.actRight ≫ ε[F.obj]) ▷ B ≫ 𝟙_ E ◁ ε[B]) ⊗≫ 𝟙 _ := by
          unfold rightCounit; monoidal
      _ = (ρ_ F.obj).inv ≫ F.obj ◁ ((η[B] ≫ Δ[B]) ≫ B ◁ ε[B] ≫ (ρ_ B).hom) ≫
            F.bimodule.actRight ≫ ε[F.obj] := by rw [← whisker_exchange]; monoidal
      _ = _ := by
          rw [copairing_counit_right, reassoc_of% (F.bimodule.actRight_one),
            Iso.inv_hom_id_assoc]
  calc _ = 𝟙 _ ⊗≫ (η[A] ≫ Δ[A]) ▷ F.obj ⊗≫ A ◁ F.bimodule.actLeft ⊗≫
        A ◁ (rightCounit F ≫ ε[B]) ⊗≫ ε[A] ⊗≫ 𝟙 _ := by
        unfold labelCounit pairUnitCounit; rw [MonoidalCategory.tensorHom_def']; monoidal
    _ = 𝟙 _ ⊗≫ (η[A] ≫ Δ[A]) ▷ F.obj ⊗≫ A ◁ (F.bimodule.actLeft ≫ ε[F.obj]) ⊗≫
        ε[A] ⊗≫ 𝟙 _ := by rw [hk]; monoidal
    _ = 𝟙 _ ⊗≫ (η[A] ≫ Δ[A]) ▷ F.obj ⊗≫
        (A ◁ (F.bimodule.actLeft ≫ ε[F.obj]) ≫ ε[A] ▷ 𝟙_ E) ⊗≫ 𝟙 _ := by monoidal
    _ = (λ_ F.obj).inv ≫ ((η[A] ≫ Δ[A]) ≫ ε[A] ▷ A ≫ (λ_ A).hom) ▷ F.obj ≫
          F.bimodule.actLeft ≫ ε[F.obj] := by rw [whisker_exchange]; monoidal
    _ = _ := by
      rw [copairing_counit_left, reassoc_of% (F.bimodule.one_actLeft), Iso.inv_hom_id_assoc]

variable [IsIdempotentComplete E] [IsCommMonObj A] [IsCommMonObj B]
  {hA : Δ[A] ≫ μ[A] = 𝟙 A} {hB : Δ[B] ≫ μ[B] = 𝟙 B}

/-- The form of the algebra of bimodules of a label lies over the form of the label. -/
theorem proj_labelForm (F : FrobeniusAlgebraOver A B) :
    proj hA hB (labelBimod F) (labelBimod F) ≫ (labelMul hA hB F ≫ labelCounitHom F).hom ≫
      pairUnitCounit A B = μ[F.obj] ≫ ε[F.obj] := by
  rw [Bimod.comp_hom', Category.assoc, reassoc_of% (proj_labelMul (hA := hA) (hB := hB) F)]
  exact congrArg (μ[F.obj] ≫ ·) (labelCounit_comp_pairUnitCounit F)

variable [RightRigidCategory E] [PivotalCategoryB E]

omit [BraidedCategory E] [IsIdempotentComplete E] in
/-- A map to the dual is determined by its pairing through the pivotal evaluation. -/
theorem whiskerLeft_evaluationPivotal_injective {X Z : E} {f g : Z ⟶ (Xᘁ : E)}
    (h : X ◁ f ≫ evaluationPivotal X = X ◁ g ≫ evaluationPivotal X) : f = g := by
  let _ := leftDualPairing X
  have hev : evaluationPivotal X = ε_ (Xᘁ : E) X := rfl
  rw [hev] at h
  have key : ∀ t : Z ⟶ (Xᘁ : E), t = 𝟙 _ ⊗≫ η_ (Xᘁ : E) X ▷ Z ⊗≫
      (Xᘁ : E) ◁ (X ◁ t ≫ ε_ (Xᘁ : E) X) ⊗≫ 𝟙 _ := by
    intro t
    symm
    calc _ = 𝟙 _ ⊗≫ (η_ (Xᘁ : E) X ▷ Z ≫ ((Xᘁ : E) ⊗ X) ◁ t) ⊗≫
          (Xᘁ : E) ◁ ε_ (Xᘁ : E) X ⊗≫ 𝟙 _ := by monoidal
      _ = t ⊗≫ (η_ (Xᘁ : E) X ▷ (Xᘁ : E) ⊗≫ (Xᘁ : E) ◁ ε_ (Xᘁ : E) X) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = t := by rw [ExactPairing.evaluation_coevaluation'']; monoidal
  rw [key f, key g, h]

/-- For a dual over the pair whose two evaluations lie over those underneath, a form is symmetric
exactly when the form underneath is. -/
theorem formSymmetric_iff_of_evaluations (P D : Bimod (Mon.mk A) (Mon.mk B))
    (u : D.X ≅ (P.Xᘁ : E)) (ev : tensor hA hB D P ⟶ pairUnit A B)
    (ev' : tensor hA hB P D ⟶ pairUnit A B)
    (hev : proj hA hB D P ≫ ev.hom ≫ pairUnitCounit A B = u.hom ▷ P.X ≫ ε_ P.X (P.Xᘁ : E))
    (hev' : proj hA hB P D ≫ ev'.hom ≫ pairUnitCounit A B =
      P.X ◁ u.hom ≫ evaluationPivotal P.X)
    (b : tensor hA hB P P ⟶ pairUnit A B) (f g : P ⟶ D)
    (hf : tensorMap hA hB f (𝟙 P) ≫ ev = b) (hg : tensorMap hA hB (𝟙 P) g ≫ ev' = b) :
    f = g ↔ FormSymmetric (proj hA hB P P ≫ b.hom ≫ pairUnitCounit A B) := by
  have h₁ : formMapRight (proj hA hB P P ≫ b.hom ≫ pairUnitCounit A B) = f.hom ≫ u.hom := by
    apply curry_injective
    rw [formMapRight_evaluation, ← hf, Bimod.comp_hom', Category.assoc, proj_tensorMap_assoc,
      hev, Bimod.id_hom', tensorHom_id, comp_whiskerRight_assoc]
  have h₂ : formMapPivotal (proj hA hB P P ≫ b.hom ≫ pairUnitCounit A B) = g.hom ≫ u.hom := by
    apply whiskerLeft_evaluationPivotal_injective
    rw [formMapPivotal_evaluation, ← hg, Bimod.comp_hom', Category.assoc, proj_tensorMap_assoc,
      hev', Bimod.id_hom', id_tensorHom, MonoidalCategory.whiskerLeft_comp_assoc]
  rw [FormSymmetric, h₁, h₂, cancel_mono]
  exact ⟨fun h => congrArg Bimod.Hom.hom h, fun h => Bimod.hom_ext _ _ h⟩

end DefectTQFT.Walls
