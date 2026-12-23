/-
The crossings back of a segment.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.RowProjection.SlotCrossings

/-!
# The line back across a segment

The strands of a segment are parts for both of its crossings, so the map to its pipe, which
carries the crossings to those of the pipe, carries the crossings back as well.  The same holds
for all slots at once and the product of their pipes in `C_A`.

## Main definitions

* `FieldTheoryResults.Orbifold.segmentCrossBar`: the crossings back.
* `FieldTheoryResults.Orbifold.rowProj`, `rowIncl`: the segments of all slots and the product of the pipes.

## Main results

* `FieldTheoryResults.Orbifold.segmentProj_sigmaBar`: the map to a pipe.
* `FieldTheoryResults.Orbifold.rowProj_sigma`, `rowProj_sigmaBar`, `rowIncl_sigma`: all slots.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SpecialOrbifoldDatum.CrossingObject

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)
  (S : C)

/-- **The crossings back of a segment.** -/
def segmentCrossBar : Fin 2 → (D.T ⊗ pipeStrands D S ⟶ pipeStrands D S ⊗ D.T) :=
  ![crossPairBar (crossPairBar D.vertexBar (crossPairBar
        (crossPairBar (β_ D.T D.T).hom (β_ D.T S).hom)
        (dualStrandBar D (D.sheetBimodule 1) D.vertex)))
      (dualStrandBar D (D.sheetBimodule 1) D.vertex),
    crossPairBar (crossPairBar D.vertex (crossPairBar (crossPairBar D.vertex (β_ S D.T).inv)
        (β_ (D.Tᘁ : C) D.T).inv)) (dualStrandBar D (D.sheetBimodule 0) D.vertexBar)]

omit [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C] in
/-- Three objects cross a strand back alike for either bracketing. -/
theorem crossPairBar_assoc {X Y Z S₀ S₁ S₂ S₃ : C} (a : S₀ ⊗ X ⟶ X ⊗ S₁)
    (b : S₁ ⊗ Y ⟶ Y ⊗ S₂) (c : S₂ ⊗ Z ⟶ Z ⊗ S₃) :
    S₀ ◁ (α_ X Y Z).hom ≫ crossPairBar a (crossPairBar b c) =
      crossPairBar (crossPairBar a b) c ≫ (α_ X Y Z).hom ▷ S₃ := by
  simp only [crossPairBar]
  monoidal

variable [IsIdempotentComplete C]

/-- **The map to a pipe carries the crossings back to those of the pipe.** -/
theorem segmentProj_sigmaBar (i : Fin 2) :
    D.T ◁ segmentProj D S ≫ (pipeObject D S).sigmaBar i =
      segmentCrossBar D S i ≫ segmentProj D S ▷ D.T := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · let a : ((D.T ⊗ (D.T ⊗ S)) ⊗ (D.Tᘁ : C)) ⊗ (D.Tᘁ : C) ⟶ pipeStrands D S :=
      (α_ D.T (D.T ⊗ S) (D.Tᘁ : C)).hom ▷ (D.Tᘁ : C)
    let c := crossPair (crossPair (crossPair D.vertex (β_ D.T (D.T ⊗ S)).inv)
      (transpose D.T (D.Tᘁ : C) D.vertexBar)) (transpose D.T (D.Tᘁ : C) D.vertexBar)
    let c' := crossPairBar (crossPairBar (crossPairBar D.vertexBar (β_ D.T (D.T ⊗ S)).hom)
      (dualStrandBar D (D.sheetBimodule 1) D.vertex))
      (dualStrandBar D (D.sheetBimodule 1) D.vertex)
    have h : IsPartCrossing D _ 0 _ c c' :=
      (((IsPartCrossing.of_inverse (isCrossing_line D 1) (isCrossingBar_line D 1)
        (line_comp_bar D 1) (line_bar_comp D 1)).pass (D.T ⊗ S)).pair
          (IsPartCrossing.of_inverse (isCrossing_dualLine D 1) (isCrossingBar_dualLine D 1)
            (dualLine_comp_bar D 1) (dualLine_bar_comp D 1))).pair
          (IsPartCrossing.of_inverse (isCrossing_dualLine D 1) (isCrossingBar_dualLine D 1)
            (dualLine_comp_bar D 1) (dualLine_bar_comp D 1))
    have ha : a ▷ D.T ≫ segmentCross D S 0 = c ≫ D.T ◁ a := by
      have p := crossPair_natural (g := 𝟙 (D.Tᘁ : C))
        (b := transpose D.T (D.Tᘁ : C) D.vertexBar) (b' := transpose D.T (D.Tᘁ : C) D.vertexBar)
        (crossPair_assoc D.vertex (β_ D.T (D.T ⊗ S)).inv
          (transpose D.T (D.Tᘁ : C) D.vertexBar)).symm (by simp)
      rw [tensorHom_id] at p
      simp only [segmentCross, Matrix.cons_val_zero]
      rw [crossPair_braiding_inv D.T S]
      exact p
    have ha' : D.T ◁ a ≫ segmentCrossBar D S 0 = c' ≫ a ▷ D.T := by
      have p := crossPairBar_natural (g := 𝟙 (D.Tᘁ : C))
        (b := dualStrandBar D (D.sheetBimodule 1) D.vertex)
        (b' := dualStrandBar D (D.sheetBimodule 1) D.vertex)
        (crossPairBar_assoc D.vertexBar (β_ D.T (D.T ⊗ S)).hom
          (dualStrandBar D (D.sheetBimodule 1) D.vertex)) (by simp)
      rw [tensorHom_id] at p
      simp only [segmentCrossBar, Matrix.cons_val_zero]
      rw [show crossPairBar (β_ D.T D.T).hom (β_ D.T S).hom = (β_ D.T (D.T ⊗ S)).hom by
        simp [crossPairBar, braiding_tensor_right_hom]]
      exact p
    have hf : (a ≫ segmentProj D S) ▷ D.T ≫ (pipeObject D S).sigma 0 =
        c ≫ D.T ◁ (a ≫ segmentProj D S) := by
      refine (congrArg (· ≫ _) (comp_whiskerRight ..)).trans ((Category.assoc ..).trans
        ((congrArg (_ ≫ ·) (segmentProj_sigma D S 0)).trans ?_))
      refine (Category.assoc ..).symm.trans ((congrArg (· ≫ _) ha).trans ?_)
      exact (Category.assoc ..).trans
        (congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_comp ..).symm)
    have q := h.map_crossBar (isPartCrossing_sigma (pipeObject D S) 0)
      (h.absorb_source (isPartCrossing_sigma _ 0) hf) (Category.comp_id _) hf
    rw [← cancel_epi (D.T ◁ a), ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
    refine q.symm.trans ?_
    rw [comp_whiskerRight]
    exact (Category.assoc ..).symm.trans ((congrArg (· ≫ _) ha'.symm).trans (Category.assoc ..))
  · have h : IsPartCrossing D _ 1 _ (segmentCross D S 1) (segmentCrossBar D S 1) :=
      ((IsPartCrossing.of_inverse (isCrossing_line D 0) (isCrossingBar_line D 0)
        (line_comp_bar D 0) (line_bar_comp D 0)).pair
          (((IsPartCrossing.of_inverse (isCrossing_line D 0) (isCrossingBar_line D 0)
            (line_comp_bar D 0) (line_bar_comp D 0)).pass S).pass (D.Tᘁ : C))).pair
        (IsPartCrossing.of_inverse (isCrossing_dualLine D 0) (isCrossingBar_dualLine D 0)
          (dualLine_comp_bar D 0) (dualLine_bar_comp D 0))
    exact (h.map_crossBar (isPartCrossing_sigma (pipeObject D S) 1)
      (h.absorb_source (isPartCrossing_sigma _ 1) (segmentProj_sigma D S 1))
      (Category.comp_id _) (segmentProj_sigma D S 1)).symm

variable {D} {n : ℕ} (S : Fin (n + 1) → C)

attribute [local instance] CrossingObject.monoidalCategory

/-- **The segments of all slots onto the product of their pipes.** -/
def rowProj : slotsObj (fun s => pipeStrands D (S s)) ⟶
    (slotsObj fun s => pipeObject D (S s)).X :=
  slotsMap (fun s => segmentProj D (S s)) ≫ slotsProj fun s => pipeObject D (S s)

/-- **The product of the pipes into the segments of all slots.** -/
def rowIncl : (slotsObj fun s => pipeObject D (S s)).X ⟶
    slotsObj (fun s => pipeStrands D (S s)) :=
  slotsIncl (fun s => pipeObject D (S s)) ≫ slotsMap fun s => segmentIncl D (S s)

/-- **The projection carries the lines to the crossings of the product.** -/
theorem rowProj_sigma (i : Fin 2) :
    rowProj S ▷ D.T ≫ (slotsObj fun s => pipeObject D (S s)).sigma i =
      slotsCrossing (fun s => segmentCross D (S s) i) ≫ D.T ◁ rowProj S := by
  rw [rowProj, comp_whiskerRight, Category.assoc, slotsProj_sigma,
    reassoc_of% slotsMap_crossing (fun s => segmentProj_sigma D (S s) i),
    MonoidalCategory.whiskerLeft_comp]

/-- **The projection carries the lines back.** -/
theorem rowProj_sigmaBar (i : Fin 2) :
    D.T ◁ rowProj S ≫ (slotsObj fun s => pipeObject D (S s)).sigmaBar i =
      slotsCrossingBar (fun s => segmentCrossBar D (S s) i) ≫ rowProj S ▷ D.T := by
  rw [rowProj, MonoidalCategory.whiskerLeft_comp, Category.assoc, slotsProj_sigmaBar,
    reassoc_of% slotsMap_crossingBar (fun s => segmentProj_sigmaBar D (S s) i),
    comp_whiskerRight]

/-- **The section carries the crossings of the product to the lines.** -/
theorem rowIncl_sigma (i : Fin 2) :
    rowIncl S ▷ D.T ≫ slotsCrossing (fun s => segmentCross D (S s) i) =
      (slotsObj fun s => pipeObject D (S s)).sigma i ≫ D.T ◁ rowIncl S := by
  rw [rowIncl, comp_whiskerRight, Category.assoc,
    slotsMap_crossing (fun s => segmentIncl_sigma D (S s) i), reassoc_of% slotsIncl_sigma,
    MonoidalCategory.whiskerLeft_comp]

end FieldTheoryResults.Orbifold

end
