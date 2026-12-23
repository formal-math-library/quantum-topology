/-
Pictures of two models placed in the sheets of the glued model.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.SeamCoords
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.SheetFilling
import Canon.Lemmas.DGGPR.LawsHold.Support

/-!
# Pictures in the sheets of a glued model

A graph which shows networks on the sheets of one of two models, pushed into the glued bordism,
shows them on the sheets of the glued model, placed by the maps of the sheets.

## Main results

* `FieldTheoryResults.RTDefect.IsGluedModel.map_figure_left`,
  `FieldTheoryResults.RTDefect.IsGluedModel.map_figure_right`: the two sides.
-/

open Set Function Manifold CategoryTheory MonoidalCategory BordismB DGGPR
open DefectTQFT DefectTQFT.FRS DefectTQFT.RTDefect
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C]

/-- A placed network followed by a map which is differentiable at its strands is placed by the
composite. -/
theorem map_placedFigure_of_mem {Pm Qm Pm' Qm' : BordismB.ClosedOrientedManifold 2} {W : BordismB Pm Qm}
    {W' : BordismB Pm' Qm'} {A : C} [FrobeniusObj A] {X : WorldSheet k A}
    (j : W.carrier → W'.carrier) {B : X.carrier × ℝ → W.carrier}
    (hB : ∀ x, MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ)) (𝓡∂ (2 + 1)) B x) {h : X.carrier → ℝ}
    {N : Network X}
    (hj : ∀ z ∈ (placedFigure B h N).1, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j z.1) :
    BordismFigure.map j (placedFigure B h N) = placedFigure (j ∘ B) h N := by
  refine Prod.ext ?_ ?_
  · show _ '' (_ '' N.strandFigure h) = _ '' N.strandFigure h
    rw [image_image]
    refine image_congr fun z hz => ?_
    have hd := hj _ ⟨z, hz, rfl⟩
    have key : ∀ (y : W'.carrier) (a a' b b' : EuclideanSpace ℝ (Fin (2 + 1))) (c : C), a = a' →
        b = b' → (⟨y, a, b, c⟩ : Σ x : W'.carrier, TangentSpace (𝓡∂ (2 + 1)) x ×
          TangentSpace (𝓡∂ (2 + 1)) x × C) = ⟨y, a', b', c⟩ := by
      rintro _ _ _ _ _ _ rfl rfl
      rfl
    exact key _ _ _ _ _ _ (mfderiv_comp_apply z.1 hd (hB _) z.2.1).symm
      (mfderiv_comp_apply z.1 hd (hB _) z.2.2.1).symm
  · show _ '' (_ '' N.couponFigure) = _ '' N.couponFigure
    rw [image_image]
    rfl

omit [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C] [BraidedCategory C]
  [RightRigidCategory C] in
/-- The image of a union of figures is the union of the images. -/
theorem map_figure_iSup {Pm Qm Pm' Qm' : BordismB.ClosedOrientedManifold 2} {W : BordismB Pm Qm}
    {W' : BordismB Pm' Qm'} (j : W.carrier → W'.carrier) {ι : Sort*}
    (F : ι → BordismFigure C W.carrier) :
    BordismFigure.map j (⨆ i, F i) = ⨆ i, BordismFigure.map j (F i) := by
  refine Prod.ext ?_ ?_
  · show _ '' (⨆ i, F i).1 = (⨆ i, BordismFigure.map j (F i)).1
    rw [Prod.fst_iSup, Prod.fst_iSup, iSup_eq_iUnion, image_iUnion]
    rfl
  · show _ '' (⨆ i, F i).2 = (⨆ i, BordismFigure.map j (F i)).2
    rw [Prod.snd_iSup, Prod.snd_iSup, iSup_eq_iUnion, image_iUnion]
    rfl

variable {θ : 𝟭 C ≅ 𝟭 C} {S S' S'' : BordismB.ExtendedSurface}
  {P : CircleModel θ S} {Q : CircleModel θ S'} {R : CircleModel θ S''}
  {V : BordismB S.surface S'.surface} {V' : BordismB S'.surface S''.surface}
  {X : BordismB S.surface S''.surface} {j₁ : V.carrier → X.carrier} {j₂ : V'.carrier → X.carrier}
  {M : WallModel k P Q V} {M' : WallModel k Q R V'} {N : WallModel k P R X}

/-- **A picture of the first model in the glued model.** -/
theorem IsGluedModel.map_figure_left {σ : Fin M.count → Fin N.count}
    {φ : ∀ i, (M.sheet i).carrier → (N.sheet (σ i)).carrier}
    {g : (Σ i, (M'.sheet i).carrier) → Σ i, (N.sheet i).carrier}
    (hN : IsGluedModel M M' N (fun p => ⟨σ p.1, φ p.1 p.2⟩) g j₁ j₂)
    (hgl : BordismB.IsGluing V V' X j₁ j₂)
    (G : CobordismGraph (S := P.marked true) (S' := Q.marked false) V)
    {h : ∀ i, (M.sheet i).carrier → ℝ} {H : ∀ i, Network (M.sheet i)}
    (hG : G.figure = ⨆ i, placedFigure (M.band i) (h i) (H i)) :
    G.figure.map j₁ =
      ⨆ i, placedFigure (fun p => N.band (σ i) (φ i p.1, p.2)) (h i) (H i) := by
  rw [hG, map_figure_iSup (W' := X) j₁]
  refine iSup_congr fun i => ?_
  rw [map_placedFigure_of_mem (W' := X) j₁
    (fun x => (M.isLocalDiffeomorph_band i).contMDiff.mdifferentiableAt (by simp)) fun z hz =>
      (hgl.isLocalDiffeomorphAt_left _ (G.fst_mem_of_mem_figure
        (hG ▸ (Prod.fst_iSup fun i => placedFigure (M.band i) (h i) (H i)) ▸
          mem_iUnion.2 ⟨i, hz⟩)).2.2).mdifferentiableAt (by simp)]
  exact congrArg (placedFigure · _ _) (funext fun p => (hN.band_left ⟨i, p.1⟩ p.2).symm)

/-- **A picture of the second model in the glued model.** -/
theorem IsGluedModel.map_figure_right {σ : Fin M'.count → Fin N.count}
    {φ : ∀ i, (M'.sheet i).carrier → (N.sheet (σ i)).carrier}
    {f : (Σ i, (M.sheet i).carrier) → Σ i, (N.sheet i).carrier}
    (hN : IsGluedModel M M' N f (fun p => ⟨σ p.1, φ p.1 p.2⟩) j₁ j₂)
    (hgl : BordismB.IsGluing V V' X j₁ j₂)
    (G : CobordismGraph (S := Q.marked true) (S' := R.marked false) V')
    {h : ∀ i, (M'.sheet i).carrier → ℝ} {H : ∀ i, Network (M'.sheet i)}
    (hG : G.figure = ⨆ i, placedFigure (M'.band i) (h i) (H i)) :
    G.figure.map j₂ =
      ⨆ i, placedFigure (fun p => N.band (σ i) (φ i p.1, p.2)) (h i) (H i) := by
  rw [hG, map_figure_iSup (W' := X) j₂]
  refine iSup_congr fun i => ?_
  rw [map_placedFigure_of_mem (W' := X) j₂
    (fun x => (M'.isLocalDiffeomorph_band i).contMDiff.mdifferentiableAt (by simp)) fun z hz =>
      (hgl.isLocalDiffeomorphAt_right _ (G.fst_mem_of_mem_figure
        (hG ▸ (Prod.fst_iSup fun i => placedFigure (M'.band i) (h i) (H i)) ▸
          mem_iUnion.2 ⟨i, hz⟩)).2.1).mdifferentiableAt (by simp)]
  exact congrArg (placedFigure · _ _) (funext fun p => (hN.band_right ⟨i, p.1⟩ p.2).symm)

end FieldTheoryResults.RTDefect

end
