/-
A region between the segments of two pipes, in `C_A`.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.RowProjection.RegionBlock

/-!
# Two loops round a region, in the block of its segments

The segment before a region, the middle of the region and the segment after it make a block,
whose product in `C_A` is included in the strands and projected from them.  Between these maps
two loops of opposite sheets round a coupon of the region give the average of the coupon, so a
morphism of `C_A`.

## Main definitions

* `FieldTheoryResults.Orbifold.blockIncl`, `blockProj`: the product in `C_A` and the strands of the block.
* `FieldTheoryResults.Orbifold.segmentsIncl`, `segmentsProj`: the same with all segments as strands.

## Main results

* `FieldTheoryResults.Orbifold.blockIncl_sigma`, `blockProj_sigma`: they carry the crossings.
* `FieldTheoryResults.Orbifold.smul_block_loop_loop`, `smul_segments_loop_loop`: the two loops average.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SpecialOrbifoldDatum.CrossingObject

section Shift

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (T U S₀ S₁ Y : C)

/-- The strands of a block bracketed by its segments. -/
def blockShift : (((T ⊗ T) ⊗ S₀) ⊗ U) ⊗ (((((U ⊗ (Y ⊗ T)) ⊗ T) ⊗ S₁) ⊗ U) ⊗ U) ≅
    ((T ⊗ ((T ⊗ S₀) ⊗ U)) ⊗ U) ⊗ (Y ⊗ ((T ⊗ ((T ⊗ S₁) ⊗ U)) ⊗ U)) :=
  ⊗𝟙

variable {T U S₀ S₁ Y}

/-- The brackets pass a line. -/
theorem blockShift_cross (a₁ a₂ a₇ a₈ : T ⊗ T ⟶ T ⊗ T) (a₃ : S₀ ⊗ T ⟶ T ⊗ S₀)
    (a₄ a₅ a₁₀ a₁₁ : U ⊗ T ⟶ T ⊗ U) (a₆ : Y ⊗ T ⟶ T ⊗ Y) (a₉ : S₁ ⊗ T ⟶ T ⊗ S₁) :
    (blockShift T U S₀ S₁ Y).hom ▷ T ≫
        crossPair (crossPair (crossPair a₁ (crossPair (crossPair a₂ a₃) a₄)) a₅)
          (crossPair a₆ (crossPair (crossPair a₇ (crossPair (crossPair a₈ a₉) a₁₀)) a₁₁)) =
      crossPair (crossPair (crossPair (crossPair a₁ a₂) a₃) a₄)
        (crossPair (crossPair (crossPair (crossPair (crossPair a₅ (crossPair a₆ a₇)) a₈) a₉) a₁₀)
          a₁₁) ≫ T ◁ (blockShift T U S₀ S₁ Y).hom := by
  simp only [blockShift, crossPair]
  monoidal

end Shift

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)
  (S₀ S₁ : C) (Y : D.CrossingObject)

/-- The brackets of a block carry the crossings of its segments to those of the block. -/
theorem blockShift_segmentCross (i : Fin 2) :
    (blockShift D.T (D.Tᘁ : C) S₀ S₁ Y.X).hom ▷ D.T ≫
        crossPair (segmentCross D S₀ i) (crossPair (Y.sigma i) (segmentCross D S₁ i)) =
      blockCross D S₀ S₁ Y.sigma i ≫ D.T ◁ (blockShift D.T (D.Tᘁ : C) S₀ S₁ Y.X).hom := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals
    simp only [segmentCross, blockCross, regionCross, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact blockShift_cross ..

variable [IsIdempotentComplete C]

/-- The product of the pipes of a block. -/
abbrev blockObject : D.CrossingObject :=
  pairObject (pipeObject D S₀) (pairObject Y (pipeObject D S₁))

/-- **The product of a block into its strands.** -/
def blockIncl : (blockObject D S₀ S₁ Y).X ⟶ blockStrands D S₀ S₁ Y.X :=
  pairIncl _ _ ≫ (segmentIncl D S₀ ⊗ₘ (pairIncl _ _ ≫ Y.X ◁ segmentIncl D S₁)) ≫
    (blockShift D.T (D.Tᘁ : C) S₀ S₁ Y.X).inv

/-- **The strands of a block onto the product.** -/
def blockProj : blockStrands D S₀ S₁ Y.X ⟶ (blockObject D S₀ S₁ Y).X :=
  (blockShift D.T (D.Tᘁ : C) S₀ S₁ Y.X).hom ≫
    (segmentProj D S₀ ⊗ₘ (Y.X ◁ segmentProj D S₁ ≫ pairProj _ _)) ≫ pairProj _ _

/-- **The inclusion carries the crossings.** -/
theorem blockIncl_sigma (i : Fin 2) :
    blockIncl D S₀ S₁ Y ▷ D.T ≫ blockCross D S₀ S₁ Y.sigma i =
      (blockObject D S₀ S₁ Y).sigma i ≫ D.T ◁ blockIncl D S₀ S₁ Y := by
  let a := blockShift D.T (D.Tᘁ : C) S₀ S₁ Y.X
  have e : a.inv ▷ D.T ≫ blockCross D S₀ S₁ Y.sigma i =
      crossPair (segmentCross D S₀ i) (crossPair (Y.sigma i) (segmentCross D S₁ i)) ≫
        D.T ◁ a.inv := by
    rw [← cancel_epi (a.hom ▷ D.T), hom_inv_whiskerRight_assoc,
      reassoc_of% blockShift_segmentCross D S₀ S₁ Y i, whiskerLeft_hom_inv, Category.comp_id]
  have tail : (pairIncl _ _ ≫ Y.X ◁ segmentIncl D S₁) ▷ D.T ≫
      crossPair (Y.sigma i) (segmentCross D S₁ i) =
      (pairObject Y (pipeObject D S₁)).sigma i ≫
        D.T ◁ (pairIncl _ _ ≫ Y.X ◁ segmentIncl D S₁) := by
    have n := crossPair_natural (f := 𝟙 Y.X) (a := Y.sigma i) (a' := Y.sigma i) (by simp)
      (segmentIncl_sigma D S₁ i)
    rw [id_tensorHom] at n
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [n, ← reassoc_of% pairIncl_sigma]
  simp only [blockIncl, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [e, reassoc_of% crossPair_natural (segmentIncl_sigma D S₀ i) tail]
  exact (reassoc_of% pairIncl_sigma (pipeObject D S₀) (pairObject Y (pipeObject D S₁)) i) _

/-- **The projection carries the crossings.** -/
theorem blockProj_sigma (i : Fin 2) :
    blockProj D S₀ S₁ Y ▷ D.T ≫ (blockObject D S₀ S₁ Y).sigma i =
      blockCross D S₀ S₁ Y.sigma i ≫ D.T ◁ blockProj D S₀ S₁ Y := by
  have tail : (Y.X ◁ segmentProj D S₁ ≫ pairProj _ _) ▷ D.T ≫
      (pairObject Y (pipeObject D S₁)).sigma i =
      crossPair (Y.sigma i) (segmentCross D S₁ i) ≫
        D.T ◁ (Y.X ◁ segmentProj D S₁ ≫ pairProj _ _) := by
    have n := crossPair_natural (f := 𝟙 Y.X) (a := Y.sigma i) (a' := Y.sigma i) (by simp)
      (segmentProj_sigma D S₁ i)
    rw [id_tensorHom] at n
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [pairProj_sigma]
    exact (reassoc_of% n) _
  simp only [blockProj, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [pairProj_sigma]
  unfold pairSigma
  rw [reassoc_of% crossPair_natural (segmentProj_sigma D S₀ i) tail,
    reassoc_of% blockShift_segmentCross D S₀ S₁ Y i]

variable [IsAlgClosed k] [TensorCat.IsFusion k C]

/-- **Two loops of opposite sheets round a region average it in its block.** -/
theorem smul_block_loop_loop (E : regionStrands D Y.X ⟶ regionStrands D Y.X) :
    ((D.phi ^ 4 : kˣ) : k) • (blockIncl D S₀ S₁ Y ≫
        regionEmbed D S₀ S₁
          (regionLoop D Y.sigma Y.sigmaBar 0 (regionLoop D Y.sigma Y.sigmaBar 1 E)) ≫
            blockProj D S₀ S₁ Y) =
      (averageMap (blockIncl D S₀ S₁ Y ≫ regionEmbed D S₀ S₁ E ≫ blockProj D S₀ S₁ Y)).1 :=
  smul_regionEmbed_loop_loop (blockIncl_sigma D S₀ S₁ Y) (blockProj_sigma D S₀ S₁ Y) E

attribute [local instance] CrossingObject.monoidalCategory

variable {m : ℕ} (S : Fin (m + 1) → C)

omit [IsAlgClosed k] [TensorCat.IsFusion k C] in
/-- The product of a block into its strands, the middle ones those of the segments. -/
def segmentsIncl : (blockObject D S₀ S₁ (slotsObj fun s => pipeObject D (S s))).X ⟶
    blockStrands D S₀ S₁ (slotsObj fun s => pipeStrands D (S s)) :=
  blockIncl D S₀ S₁ _ ≫ regionEmbed D S₀ S₁ ((D.Tᘁ : C) ◁ rowIncl S ▷ D.T)

omit [IsAlgClosed k] [TensorCat.IsFusion k C] in
/-- The strands of a block onto the product. -/
def segmentsProj : blockStrands D S₀ S₁ (slotsObj fun s => pipeStrands D (S s)) ⟶
    (blockObject D S₀ S₁ (slotsObj fun s => pipeObject D (S s))).X :=
  regionEmbed D S₀ S₁ ((D.Tᘁ : C) ◁ rowProj S ▷ D.T) ≫ blockProj D S₀ S₁ _

/-- **Two loops of opposite sheets round a region of segments average its coupon.** -/
theorem smul_segments_loop_loop
    (E : regionStrands D (slotsObj fun s => pipeStrands D (S s)) ⟶
      regionStrands D (slotsObj fun s => pipeStrands D (S s))) :
    let L := fun i => regionLoop D (fun j => slotsCrossing fun s => segmentCross D (S s) j)
      (fun j => slotsCrossingBar fun s => segmentCrossBar D (S s) j) i
    ((D.phi ^ 4 : kˣ) : k) • (segmentsIncl D S₀ S₁ S ≫
        regionEmbed D S₀ S₁ (L 0 (L 1 E)) ≫ segmentsProj D S₀ S₁ S) =
      (averageMap (segmentsIncl D S₀ S₁ S ≫ regionEmbed D S₀ S₁ E ≫
        segmentsProj D S₀ S₁ S)).1 := by
  intro L
  have nat : ∀ (i : Fin 2) (F : regionStrands D (slotsObj fun s => pipeStrands D (S s)) ⟶
      regionStrands D (slotsObj fun s => pipeStrands D (S s))),
      (D.Tᘁ : C) ◁ rowIncl S ▷ D.T ≫ L i F ≫ (D.Tᘁ : C) ◁ rowProj S ▷ D.T =
        regionLoop D (slotsObj fun s => pipeObject D (S s)).sigma
          (slotsObj fun s => pipeObject D (S s)).sigmaBar i
          ((D.Tᘁ : C) ◁ rowIncl S ▷ D.T ≫ F ≫ (D.Tᘁ : C) ◁ rowProj S ▷ D.T) := fun i F =>
    regionLoop_natural D i (rowIncl_sigma S i) (rowProj_sigmaBar S i) F
  simp only [segmentsIncl, segmentsProj, Category.assoc]
  simp only [← Category.assoc (regionEmbed D S₀ S₁ _) (regionEmbed D S₀ S₁ _),
    ← regionEmbed_comp, nat]
  exact smul_block_loop_loop D S₀ S₁ _ _

end FieldTheoryResults.Orbifold

end
