/-
A row as the block of a region between its two ends.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.RowProjection.RegionAverage
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.RowProjection.RowSplit

/-!
# A row as a block

A row of at least three segments is the block of the region between its first and its last
segment, with the middle segments as strands, and the maps of the row to and from the product of
its pipes are those of the block.  A coupon of the region with two loops of opposite sheets round
it is therefore carried by the maps of the row to the average of the coupon.

## Main definitions

* `FieldTheoryResults.Orbifold.rowBlockStrands`, `rowBlockObject`: the brackets of the row and of the
  product of its pipes.

## Main results

* `FieldTheoryResults.Orbifold.rowIncl_eq_segmentsIncl`, `rowProj_eq_segmentsProj`: the maps agree.
* `FieldTheoryResults.Orbifold.smul_rowIncl_loop_loop`: two loops round a region average its coupon.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SpecialOrbifoldDatum.CrossingObject

section Shift

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {T U S₀ S₁ Y Y' : C}

/-- The brackets of a block pass maps of the middle strands. -/
theorem blockShift_inv_natural (f : Y ⟶ Y') :
    (blockShift T U S₀ S₁ Y).inv ≫
        ((((T ⊗ T) ⊗ S₀) ⊗ U) ◁ (((((U ◁ f ▷ T) ▷ T) ▷ S₁) ▷ U) ▷ U)) =
      (((T ⊗ ((T ⊗ S₀) ⊗ U)) ⊗ U) ◁ f ▷ ((T ⊗ ((T ⊗ S₁) ⊗ U)) ⊗ U)) ≫
        (blockShift T U S₀ S₁ Y').inv := by
  simp only [blockShift]
  monoidal

/-- The brackets of a block pass maps of the middle strands, forwards. -/
theorem blockShift_hom_natural (f : Y ⟶ Y') :
    ((((T ⊗ T) ⊗ S₀) ⊗ U) ◁ (((((U ◁ f ▷ T) ▷ T) ▷ S₁) ▷ U) ▷ U)) ≫
        (blockShift T U S₀ S₁ Y').hom =
      (blockShift T U S₀ S₁ Y).hom ≫
        (((T ⊗ ((T ⊗ S₀) ⊗ U)) ⊗ U) ◁ f ▷ ((T ⊗ ((T ⊗ S₁) ⊗ U)) ⊗ U)) := by
  rw [← Iso.inv_comp_eq, reassoc_of% blockShift_inv_natural f]
  simp

end Shift

attribute [local instance] CrossingObject.monoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : SpecialOrbifoldDatum k θ} [IsIdempotentComplete C] {m : ℕ} (S : Fin (m + 3) → C)

omit [IsIdempotentComplete C] in
/-- The segments of a row of at least two, bracketed as the block of the region between the first
and the last, whose middle may be empty. -/
def rowBlockStrands {g : ℕ} (S : Fin (g + 2) → C) : slotsObj (fun s => pipeStrands D (S s)) ≅
    blockStrands D (S 0) (S ⟨0 + g + 1, by omega⟩)
      (slotsObj fun s : Fin g => pipeStrands D (S ⟨s + 1, by omega⟩)) :=
  whiskerLeftIso (pipeStrands D (S 0))
      (slotsSplit g 1 (Nat.add_comm 1 g)
          (fun s : Fin (g + 1) => pipeStrands D (S s.succ)) ≪≫
        whiskerLeftIso _ (ρ_ _)) ≪≫
    (blockShift D.T (D.Tᘁ : C) (S 0) (S ⟨0 + g + 1, by omega⟩) _).symm

/-- The product of the pipes of a row, bracketed as that of a block. -/
def rowBlockObject : slotsObj (fun s => pipeObject D (S s)) ≅
    blockObject D (S 0) (S ⟨0 + (m + 1) + 1, by omega⟩)
      (slotsObj fun s : Fin (m + 1) => pipeObject D (S ⟨s + 1, by omega⟩)) :=
  whiskerLeftIso (pipeObject D (S 0))
    (slotsSplit (m + 1) 1 (Nat.add_comm 1 (m + 1))
        (fun s : Fin (m + 2) => pipeObject D (S s.succ)) ≪≫
      whiskerLeftIso _ (ρ_ _))

section Steps

variable {A Z Y Q P : D.CrossingObject} {x z y q p : C}

/-- A section of one object before a split one with a single object on the right. -/
theorem block_section_eq (s' : Z ≅ Y ⊗ Q) (r' : Q ≅ P) (s : z ≅ y ⊗ q) (r : q ≅ p)
    (i₀ : A.X ⟶ x) (il : Y.X ⟶ y) (i₁ : P.X ⟶ p) :
    pairIncl A Z ≫
        (i₀ ⊗ₘ (s'.hom.1 ≫ pairIncl Y Q ≫ (il ⊗ₘ (r'.hom.1 ≫ i₁ ≫ r.inv)) ≫ s.inv)) =
      (whiskerLeftIso A (s' ≪≫ whiskerLeftIso Y r')).hom.1 ≫
        (pairIncl A (Y ⊗ P) ≫ (i₀ ⊗ₘ (pairIncl Y P ≫ (il ⊗ₘ i₁)))) ≫
          (whiskerLeftIso x (s ≪≫ whiskerLeftIso y r)).inv := by
  simp only [whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.trans_hom, Iso.trans_inv, Category.assoc]
  rw [reassoc_of% pairIncl_natural_right, comp_fst]
  simp only [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  congr 1
  simp only [Category.assoc]
  rw [reassoc_of% pairIncl_natural, id_fst]
  simp only [tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id]

/-- A projection of one object before a split one with a single object on the right. -/
theorem block_projection_eq (s' : Z ≅ Y ⊗ Q) (r' : Q ≅ P) (s : z ≅ y ⊗ q) (r : q ≅ p)
    (p₀ : x ⟶ A.X) (pl : y ⟶ Y.X) (p₁ : p ⟶ P.X) :
    (p₀ ⊗ₘ (s.hom ≫ (pl ⊗ₘ (r.hom ≫ p₁ ≫ r'.inv.1)) ≫ pairProj Y Q ≫ s'.inv.1)) ≫
        pairProj A Z =
      (whiskerLeftIso x (s ≪≫ whiskerLeftIso y r)).hom ≫
        ((p₀ ⊗ₘ ((pl ⊗ₘ p₁) ≫ pairProj Y P)) ≫ pairProj A (Y ⊗ P)) ≫
          (whiskerLeftIso A (s' ≪≫ whiskerLeftIso Y r')).inv.1 := by
  simp only [whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.trans_hom, Iso.trans_inv, Category.assoc]
  rw [pairProj_whiskerLeft, comp_fst]
  simp only [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id,
    Category.assoc]
  congr 2
  rw [pairProj_tensorHom_assoc, id_fst]
  simp only [tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.assoc]

end Steps

/-- The section of a single segment. -/
theorem rowIncl_single (W : Fin 1 → C) : rowIncl (D := D) W =
    (ρ_ (pipeObject D (W 0))).hom.1 ≫ segmentIncl D (W 0) ≫ (ρ_ _).inv := by
  change ((ρ_ (pipeObject D (W 0))).hom.1 ≫ (ρ_ _).inv) ≫ (segmentIncl D (W 0) ⊗ₘ 𝟙 (𝟙_ C)) = _
  rw [Category.assoc, tensorHom_id, ← rightUnitor_inv_naturality]

/-- The projection of a single segment. -/
theorem rowProj_single (W : Fin 1 → C) : rowProj (D := D) W =
    (ρ_ _).hom ≫ segmentProj D (W 0) ≫ (ρ_ (pipeObject D (W 0))).inv.1 := by
  have h : ((pipeObject D (W 0)).X ◁ η[D.A] ≫ pairProj (pipeObject D (W 0)) D.unitObject) ≫
      (ρ_ (pipeObject D (W 0))).hom.1 = (ρ_ (pipeObject D (W 0)).X).hom :=
    (Category.assoc ..).trans ((congrArg (_ ◁ η[D.A] ≫ ·) (pairProj_rightUnitor _)).trans
      (pipeObject D (W 0)).bimodule.actRight_one)
  have e : (ρ_ (pipeObject D (W 0))).hom.1 ≫ (ρ_ (pipeObject D (W 0))).inv.1 = 𝟙 _ :=
    congrArg Subtype.val (ρ_ (pipeObject D (W 0))).hom_inv_id
  change (segmentProj D (W 0) ⊗ₘ 𝟙 (𝟙_ C)) ≫ (pipeObject D (W 0)).X ◁ η[D.A] ≫
    pairProj (pipeObject D (W 0)) D.unitObject = _
  rw [← Category.comp_id ((pipeObject D (W 0)).X ◁ η[D.A] ≫
    pairProj (pipeObject D (W 0)) D.unitObject)]
  erw [← e, reassoc_of% h]
  rw [tensorHom_id, rightUnitor_naturality_assoc]

variable (D) (S₀ S₁ : C) (W : Fin (m + 1) → C)

/-- The inclusion of a block, on nested strands. -/
theorem segmentsIncl_eq :
    segmentsIncl D S₀ S₁ W =
      (pairIncl _ _ ≫ (segmentIncl D S₀ ⊗ₘ (pairIncl _ _ ≫ (rowIncl W ⊗ₘ segmentIncl D S₁)))) ≫
        (blockShift D.T (D.Tᘁ : C) S₀ S₁ _).inv := by
  simp only [segmentsIncl, blockIncl, regionEmbed, Category.assoc]
  rw [blockShift_inv_natural]
  simp only [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id,
    Category.assoc, tensorHom_comp_tensorHom, Category.id_comp]

/-- The projection of a block, on nested strands. -/
theorem segmentsProj_eq :
    segmentsProj D S₀ S₁ W = (blockShift D.T (D.Tᘁ : C) S₀ S₁ _).hom ≫
      ((segmentProj D S₀ ⊗ₘ ((rowProj W ⊗ₘ segmentProj D S₁) ≫ pairProj _ _)) ≫
        pairProj _ _) := by
  simp only [segmentsProj, blockProj, regionEmbed]
  rw [reassoc_of% blockShift_hom_natural]
  simp only [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp,
    Category.comp_id]

variable {D}

/-- **The section of a row is that of its block.** -/
theorem rowIncl_eq_segmentsIncl :
    rowIncl (D := D) S = (rowBlockObject S).hom.1 ≫
      segmentsIncl D (S 0) (S ⟨0 + (m + 1) + 1, by omega⟩)
          (fun s : Fin (m + 1) => S ⟨s + 1, by omega⟩) ≫
        (rowBlockStrands S).inv := by
  rw [rowIncl_succ, rowIncl_split (Nat.add_comm 1 (m + 1)) fun s : Fin (m + 2) => S s.succ,
    rowIncl_single, segmentsIncl_eq]
  refine (block_section_eq _ (ρ_ _) _ (ρ_ _) _ _ _).trans ?_
  simp only [rowBlockStrands, Iso.trans_inv, Iso.symm_inv, Category.assoc]
  erw [Iso.inv_hom_id_assoc]
  rfl

/-- **The projection of a row is that of its block.** -/
theorem rowProj_eq_segmentsProj :
    rowProj (D := D) S = (rowBlockStrands S).hom ≫
      segmentsProj D (S 0) (S ⟨0 + (m + 1) + 1, by omega⟩)
          (fun s : Fin (m + 1) => S ⟨s + 1, by omega⟩) ≫
        (rowBlockObject S).inv.1 := by
  have e := rowProj_split (D := D) (Nat.add_comm 1 (m + 1)) fun s : Fin (m + 2) => S s.succ
  change _ = _ ≫ (rowProj (fun j : Fin (m + 1) => S (Fin.succ ⟨j, by omega⟩)) ⊗ₘ
    rowProj (fun j : Fin 1 => S (Fin.succ ⟨j + (m + 1), by omega⟩))) ≫ _ at e
  rw [rowProj_succ, e, rowProj_single, segmentsProj_eq]
  refine (block_projection_eq _ (ρ_ _) _ (ρ_ _) _ _ _).trans ?_
  simp only [rowBlockStrands, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  erw [Iso.inv_hom_id_assoc]
  rfl

variable [IsAlgClosed k] [TensorCat.IsFusion k C]

/-- **Two loops of opposite sheets round the region of a row average its coupon.** -/
theorem smul_rowIncl_loop_loop
    (E : regionStrands D (slotsObj fun s : Fin (m + 1) => pipeStrands D (S ⟨s + 1, by omega⟩)) ⟶
      regionStrands D (slotsObj fun s : Fin (m + 1) => pipeStrands D (S ⟨s + 1, by omega⟩))) :
    let L := fun i => regionLoop D
      (fun j => slotsCrossing fun s : Fin (m + 1) => segmentCross D (S ⟨s + 1, by omega⟩) j)
      (fun j =>
        slotsCrossingBar fun s : Fin (m + 1) => segmentCrossBar D (S ⟨s + 1, by omega⟩) j) i
    ((D.phi ^ 4 : kˣ) : k) • (rowIncl S ≫ (rowBlockStrands S).hom ≫
        regionEmbed D (S 0) (S ⟨0 + (m + 1) + 1, by omega⟩) (L 0 (L 1 E)) ≫
          (rowBlockStrands S).inv ≫ rowProj S) =
      ((rowBlockObject S).hom ≫ averageMap
        (segmentsIncl D (S 0) (S ⟨0 + (m + 1) + 1, by omega⟩)
            (fun s : Fin (m + 1) => S ⟨s + 1, by omega⟩) ≫
          regionEmbed D (S 0) (S ⟨0 + (m + 1) + 1, by omega⟩) E ≫
            segmentsProj D (S 0) (S ⟨0 + (m + 1) + 1, by omega⟩)
              (fun s : Fin (m + 1) => S ⟨s + 1, by omega⟩)) ≫ (rowBlockObject S).inv).1 := by
  intro L
  rw [rowIncl_eq_segmentsIncl S, rowProj_eq_segmentsProj S]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, comp_fst]
  rw [← Linear.comp_smul, ← smul_segments_loop_loop]
  simp only [Linear.smul_comp, Category.assoc]
  rfl

end FieldTheoryResults.Orbifold

end
