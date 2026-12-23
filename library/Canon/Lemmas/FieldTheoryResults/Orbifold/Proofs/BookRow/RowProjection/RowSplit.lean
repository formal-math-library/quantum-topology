/-
The maps of a row of segments, split at a slot.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.RowProjection.SlotSplit
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.RowProjection.SegmentBar
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.CrossedAbsorption

/-!
# The maps of a row, split at a slot

The segments of a row map onto the product of their pipes in `C_A` with a section: two flips at
a slot give a contraction that the inclusion of the pipe absorbs.  Both maps split at every slot
into those of the two parts.

## Main results

* `FieldTheoryResults.Orbifold.segmentIncl_proj`, `rowIncl_proj`: sections.
* `FieldTheoryResults.Orbifold.rowProj_succ`, `rowIncl_succ`: the first segment and the others.
* `FieldTheoryResults.Orbifold.rowProj_split`, `rowIncl_split`, `rowIncl_split_zero`: a split at a slot.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SpecialOrbifoldDatum.CrossingObject

attribute [local instance] CrossingObject.monoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : SpecialOrbifoldDatum k θ} [IsIdempotentComplete C]

/-- **The map of a pipe to its segment is a section of the map back.** -/
theorem segmentIncl_proj (S : C) : segmentIncl D S ≫ segmentProj D S = 𝟙 _ := by
  let K := contraction (dualActLeft D.bimodule.actLeft) (dualActRight θ (D.actAt 0))
  let P := pairBimodule (D.sheetBimodule 0) (innerBimodule D S)
  let Q := dualBimodule D (D.sheetBimodule 0)
  have hk : dualFlip D D.vertex ≫ dualFlip D D.vertexBar = K := by
    rw [dualFlip, dualFlip, ← transpose_transpose_comp, D.vertexBar_vertex,
      transpose_transpose_contraction D.isRibbon D.symmetric]
  have hc : contraction P.actRight Q.actLeft = onTail D.T (D.T ⊗ S) K := by
    change contraction (actSecondRight (actSecondRight (dualActLeft D.bimodule.actLeft) (D.T ⊗ S))
      D.T) (dualActRight θ (D.actAt 0)) = _
    rw [contraction_actSecondRight, contraction_actSecondRight]
    rfl
  have h := partSlide_pipe D S
  obtain ⟨-, i₁⟩ := h.incl_idem (pipeIncl_proj D S) (pipeProj_incl D S)
  have cI : contraction P.actRight Q.actLeft ≫ contraction P.actRight Q.actLeft =
      contraction P.actRight Q.actLeft :=
    contraction_comp D.comul_mul P.actRight_one P.actRight_mul
      (contraction_isBalanced P.actRight_mul Q.mul_actLeft)
  have absorb : pipeIncl D S ≫ contraction P.actRight Q.actLeft = pipeIncl D S := by
    conv_lhs => rw [← i₁]
    simp only [pipeGlue, Matrix.cons_val_one, Matrix.cons_val_fin_one, glue, Category.assoc]
    rw [cI]
    simpa [pipeGlue, glue] using i₁
  change (pipeIncl D S ≫ onTail D.T (D.T ⊗ S) (dualFlip D D.vertex)) ≫
    onTail D.T (D.T ⊗ S) (dualFlip D D.vertexBar) ≫ pipeProj D S = 𝟙 (pipeCarrier D S)
  rw [Category.assoc]
  rw [show ∀ {U : C} (p : pipeStrands D S ⟶ U), onTail D.T (D.T ⊗ S) (dualFlip D D.vertex) ≫
      onTail D.T (D.T ⊗ S) (dualFlip D D.vertexBar) ≫ p = onTail D.T (D.T ⊗ S) K ≫ p from
      fun p => by rw [← hk]; simp [onTail], ← hc, reassoc_of% absorb]
  exact pipeIncl_proj D S

/-- **The section of a row is a section of its projection.** -/
theorem rowIncl_proj {n : ℕ} (S : Fin (n + 1) → C) :
    rowIncl (D := D) S ≫ rowProj S = 𝟙 _ := by
  have e : slotsMap (fun s => segmentIncl D (S s)) ≫ slotsMap (fun s => segmentProj D (S s)) =
      𝟙 _ := by
    rw [slotsMap_comp, ← slotsMap_id]
    exact congrArg slotsMap (funext fun s => segmentIncl_proj (S s))
  rw [rowIncl, rowProj, Category.assoc, reassoc_of% e]
  exact slotsIncl_proj _

/-- The first segment of a row and the others. -/
theorem rowProj_succ {n : ℕ} (S : Fin (n + 2) → C) :
    rowProj (D := D) S = (segmentProj D (S 0) ⊗ₘ rowProj fun s => S s.succ) ≫ pairProj _ _ := by
  change (segmentProj D (S 0) ⊗ₘ slotsMap fun s : Fin (n + 1) => segmentProj D (S s.succ)) ≫
      (pipeObject D (S 0)).X ◁ slotsProj (fun s => pipeObject D (S s.succ)) ≫ pairProj _ _ = _
  rw [rowProj, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]

/-- The section of the first segment of a row and the others. -/
theorem rowIncl_succ {n : ℕ} (S : Fin (n + 2) → C) :
    rowIncl (D := D) S = pairIncl _ _ ≫ (segmentIncl D (S 0) ⊗ₘ rowIncl fun s => S s.succ) := by
  change (pairIncl _ _ ≫ (pipeObject D (S 0)).X ◁ slotsIncl fun s => pipeObject D (S s.succ)) ≫
      (segmentIncl D (S 0) ⊗ₘ slotsMap fun s : Fin (n + 1) => segmentIncl D (S s.succ)) = _
  rw [rowIncl, ← id_tensorHom, Category.assoc, tensorHom_comp_tensorHom, Category.id_comp]

/-- **The projection of a row splits at a slot.** -/
theorem rowProj_split {g m n : ℕ} (h : m + g = n + 1) (S : Fin (n + 1) → C) :
    rowProj (D := D) S = (slotsSplit g m h fun s => pipeStrands D (S s)).hom ≫
      ((slotsMap (fun j : Fin g => segmentProj D (S ⟨j, by omega⟩)) ≫ slotsProj _) ⊗ₘ
        (slotsMap (fun j : Fin m => segmentProj D (S ⟨j + g, by omega⟩)) ≫ slotsProj _)) ≫
      pairProj _ _ ≫ (slotsSplit g m h fun s => pipeObject D (S s)).inv.1 := by
  rw [rowProj, slotsProj_split h, reassoc_of% slotsSplit_natural g m h,
    tensorHom_comp_tensorHom_assoc]

/-- **The section of a row splits at a slot.** -/
theorem rowIncl_split {g m n : ℕ} (h : (m + 1) + (g + 1) = n + 1) (S : Fin (n + 1) → C) :
    rowIncl (D := D) S = (slotsSplit (g + 1) (m + 1) h fun s => pipeObject D (S s)).hom.1 ≫
      pairIncl _ _ ≫ (rowIncl (fun j : Fin (g + 1) => S ⟨j, by omega⟩) ⊗ₘ
        rowIncl (fun j : Fin (m + 1) => S ⟨j + (g + 1), by omega⟩)) ≫
      (slotsSplit (g + 1) (m + 1) h fun s => pipeStrands D (S s)).inv := by
  have n₁ := slotsSplit_natural (g + 1) (m + 1) h fun s => segmentIncl D (S s)
  rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq] at n₁
  rw [rowIncl, slotsIncl_split h]
  simp only [Category.assoc]
  rw [n₁, tensorHom_comp_tensorHom_assoc]
  rfl

/-- The section of a row before a split with nothing on the right. -/
theorem rowIncl_split_zero {g n : ℕ} (h : 0 + (g + 1) = n + 1) (S : Fin (n + 1) → C) :
    rowIncl (D := D) S ≫ (slotsSplit (g + 1) 0 h fun s => pipeStrands D (S s)).hom =
      (slotsSplit (g + 1) 0 h fun s => pipeObject D (S s)).hom.1 ≫
        (ρ_ (slotsObj fun j : Fin (g + 1) => pipeObject D (S ⟨j, by omega⟩))).hom.1 ≫
          rowIncl (fun j : Fin (g + 1) => S ⟨j, by omega⟩) ≫ (ρ_ _).inv := by
  rw [rowIncl, Category.assoc, slotsSplit_natural (g + 1) 0 h,
    reassoc_of% slotsIncl_split_zero h, rowIncl]
  simp only [Category.assoc]
  congr 3
  exact (congrArg (fun t => (ρ_ _).inv ≫ t) (tensorHom_id _ _)).trans
    (rightUnitor_inv_naturality _).symm

end FieldTheoryResults.Orbifold

end
