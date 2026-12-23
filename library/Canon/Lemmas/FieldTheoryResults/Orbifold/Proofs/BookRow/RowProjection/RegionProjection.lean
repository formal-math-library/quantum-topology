/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.RowProjection.LoopAbsorb
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.RowProjection.RegionClose

/-!
# Looped coupons of a region descend to the product of the pipes

Two loops of opposite sheets round a coupon of a region of segments commute with the projection
onto the product of the pipes: followed by it they are the projection followed by the coupon they
give on the product.  So a trace with such an operator is a trace in `C_A`.

## Main results

* `FieldTheoryResults.Orbifold.loop_loop_segmentsProj`: the looped coupon descends.
* `FieldTheoryResults.Orbifold.smul_loop_loop_segmentsProj`: to the average of the coupon.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SpecialOrbifoldDatum.CrossingObject

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- A loop round a region followed by a map of the middle strands that carries the crossings
back. -/
theorem regionLoop_comp {N N' : C} (c : Fin 2 → (N ⊗ D.T ⟶ D.T ⊗ N))
    {c' : Fin 2 → (D.T ⊗ N ⟶ N ⊗ D.T)} {d' : Fin 2 → (D.T ⊗ N' ⟶ N' ⊗ D.T)} {π : N ⟶ N'}
    (i : Fin 2) (hπ : D.T ◁ π ≫ d' i = c' i ≫ π ▷ D.T)
    (E : regionStrands D N ⟶ regionStrands D N) :
    regionLoop D c c' i E ≫ (D.Tᘁ : C) ◁ π ▷ D.T =
      loop θ (regionStrands D N ◁ D.bubbleWeight ≫ regionCross D c i ≫
        D.T ◁ (E ≫ (D.Tᘁ : C) ◁ π ▷ D.T) ≫ regionCrossBar D d' i) := by
  have whisker : ∀ {M M' : C} (f : M ⟶ M'),
      (D.Tᘁ : C) ◁ f ▷ D.T = 𝟙 (D.Tᘁ : C) ⊗ₘ (f ⊗ₘ 𝟙 D.T) := fun f => by simp
  have above : D.T ◁ ((D.Tᘁ : C) ◁ π ▷ D.T) ≫ regionCrossBar D d' i =
      regionCrossBar D c' i ≫ ((D.Tᘁ : C) ◁ π ▷ D.T) ▷ D.T := by
    rw [whisker]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals refine crossPairBar_natural ?_ (crossPairBar_natural hπ ?_) <;> simp
  rw [regionLoop, ← loop_comp_whiskerRight]
  congr 1
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [above]

variable [IsIdempotentComplete C] (S₀ S₁ : C) {m : ℕ} (sl : Fin (m + 1) → C)

attribute [local instance] CrossingObject.monoidalCategory

/-- **The looped coupon of a region of segments descends to the product of the pipes.** -/
theorem loop_loop_segmentsProj
    (E : regionStrands D (slotsObj fun s => pipeStrands D (sl s)) ⟶
      regionStrands D (slotsObj fun s => pipeStrands D (sl s))) :
    let L := fun i => regionLoop D (fun j => slotsCrossing fun s => segmentCross D (sl s) j)
      (fun j => slotsCrossingBar fun s => segmentCrossBar D (sl s) j) i
    regionEmbed D S₀ S₁ (L 0 (L 1 E)) ≫ segmentsProj D S₀ S₁ sl =
      segmentsProj D S₀ S₁ sl ≫ segmentsIncl D S₀ S₁ sl ≫
        regionEmbed D S₀ S₁ (L 0 (L 1 E)) ≫ segmentsProj D S₀ S₁ sl := by
  intro L
  let Y := slotsObj fun s => pipeObject D (sl s)
  let c := fun j : Fin 2 => slotsCrossing fun s => segmentCross D (sl s) j
  have one : ∀ (i : Fin 2) (F : regionStrands D (slotsObj fun s => pipeStrands D (sl s)) ⟶
      regionStrands D (slotsObj fun s => pipeStrands D (sl s))),
      regionEmbed D S₀ S₁ (L i F) ≫ segmentsProj D S₀ S₁ sl =
        loop θ (blockStrands D S₀ S₁ _ ◁ D.bubbleWeight ≫ blockCross D S₀ S₁ c i ≫
          D.T ◁ (regionEmbed D S₀ S₁ F ≫ segmentsProj D S₀ S₁ sl) ≫
            (blockObject D S₀ S₁ Y).sigmaBar i) := fun i F => by
    rw [segmentsProj, ← Category.assoc, ← regionEmbed_comp,
      regionLoop_comp D _ i (rowProj_sigmaBar sl i) F,
      regionEmbed_loop_comp i (blockProj_sigma D S₀ S₁ Y i) c _, regionEmbed_comp, Category.assoc]
  rw [one 0, one 1, ← Category.assoc (segmentsProj D S₀ S₁ sl)]
  exact ((isDblAbsorbed_segments D S₀ S₁ sl).comp_loop_loop _ _ _ _).symm

variable [IsAlgClosed k] [TensorCat.IsFusion k C]

/-- **Scaled, the looped coupon descends to the average of the coupon.** -/
theorem smul_loop_loop_segmentsProj
    (E : regionStrands D (slotsObj fun s => pipeStrands D (sl s)) ⟶
      regionStrands D (slotsObj fun s => pipeStrands D (sl s))) :
    let L := fun i => regionLoop D (fun j => slotsCrossing fun s => segmentCross D (sl s) j)
      (fun j => slotsCrossingBar fun s => segmentCrossBar D (sl s) j) i
    ((D.phi ^ 4 : kˣ) : k) •
        (regionEmbed D S₀ S₁ (L 0 (L 1 E)) ≫ segmentsProj D S₀ S₁ sl) =
      segmentsProj D S₀ S₁ sl ≫ (averageMap (segmentsIncl D S₀ S₁ sl ≫
        regionEmbed D S₀ S₁ E ≫ segmentsProj D S₀ S₁ sl)).1 := by
  intro L
  rw [loop_loop_segmentsProj, ← Linear.comp_smul, smul_segments_loop_loop]

end FieldTheoryResults.Orbifold

end
