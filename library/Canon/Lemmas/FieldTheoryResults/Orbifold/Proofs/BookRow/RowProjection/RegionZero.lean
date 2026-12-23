/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.RowProjection.RegionProjection
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.RowProjection.RestLoop
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.RowProjection.RowBlock
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.Assembly.SegmentLinear
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Pipe.MonodromyTrace
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Transparent.UnitLoops

/-!
# A region with nothing between its segments

In a region between two neighbouring segments the middle is empty.  Beside a line the unit of
`C_A` and nothing are the same: the left action and the coaction carry the crossings of the one
to those of the other.  So two loops of opposite sheets round such a region average its coupon in
the product of the two pipes with the unit between them, as for a region with segments, and a
row of two segments is this block.

## Main definitions

* `FieldTheoryResults.Orbifold.unitLineIncl`, `unitLineProj`: the unit beside a line, and the line alone.
* `FieldTheoryResults.Orbifold.segmentsInclZero`, `segmentsProjZero`: the maps of the block.
* `FieldTheoryResults.Orbifold.rowBlockObjectZero`: the product of two pipes as a block.

## Main results

* `FieldTheoryResults.Orbifold.smul_segments_loop_loop_zero`: two loops average.
* `FieldTheoryResults.Orbifold.smul_loop_loop_segmentsProj_zero`: the looped coupon descends.
* `FieldTheoryResults.Orbifold.rowIncl_eq_segmentsInclZero`, `rowProj_eq_segmentsProjZero`: a row of two
  segments.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SpecialOrbifoldDatum.CrossingObject

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

section Region

variable {D} {N N' : C} {c : Fin 2 → (N ⊗ D.T ⟶ D.T ⊗ N)} {c' : Fin 2 → (D.T ⊗ N ⟶ N ⊗ D.T)}
  {d : Fin 2 → (N' ⊗ D.T ⟶ D.T ⊗ N')} {d' : Fin 2 → (D.T ⊗ N' ⟶ N' ⊗ D.T)}
  {f : regionStrands D N' ⟶ regionStrands D N} {g : regionStrands D N ⟶ regionStrands D N'}

/-- Maps of the strands of a region that carry its crossings carry its loop. -/
theorem regionLoop_carry (i : Fin 2) (hf : f ▷ D.T ≫ regionCross D c i = regionCross D d i ≫
      D.T ◁ f) (hg : D.T ◁ g ≫ regionCrossBar D d' i = regionCrossBar D c' i ≫ g ▷ D.T)
    (E : regionStrands D N ⟶ regionStrands D N) :
    f ≫ regionLoop D c c' i E ≫ g = regionLoop D d d' i (f ≫ E ≫ g) := by
  rw [regionLoop, ← loop_comp_whiskerRight, ← loop_whiskerRight_comp, regionLoop]
  congr 1
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [← whisker_exchange_assoc, reassoc_of% hf, hg]

/-- A loop round a region followed by a map that carries the crossings back. -/
theorem regionLoop_close (i : Fin 2)
    (hg : D.T ◁ g ≫ regionCrossBar D d' i = regionCrossBar D c' i ≫ g ▷ D.T)
    (E : regionStrands D N ⟶ regionStrands D N) :
    regionLoop D c c' i E ≫ g = loop θ (regionStrands D N ◁ D.bubbleWeight ≫
      regionCross D c i ≫ D.T ◁ (E ≫ g) ≫ regionCrossBar D d' i) := by
  rw [regionLoop, ← loop_comp_whiskerRight]
  congr 1
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [hg]

/-- A map of the strands of a region that carries its crossings carries those of its block. -/
theorem regionEmbed_blockCross (S₀ S₁ : C) (i : Fin 2)
    (hf : f ▷ D.T ≫ regionCross D c i = regionCross D d i ≫ D.T ◁ f) :
    regionEmbed D S₀ S₁ f ▷ D.T ≫ blockCross D S₀ S₁ c i =
      blockCross D S₀ S₁ d i ≫ D.T ◁ regionEmbed D S₀ S₁ f := by
  have right : ∀ {X X' R : C} {v : X' ⟶ X} {a : X ⊗ D.T ⟶ D.T ⊗ X} {a' : X' ⊗ D.T ⟶ D.T ⊗ X'}
      (r : R ⊗ D.T ⟶ D.T ⊗ R), v ▷ D.T ≫ a = a' ≫ D.T ◁ v →
      (v ▷ R) ▷ D.T ≫ crossPair a r = crossPair a' r ≫ D.T ◁ (v ▷ R) := fun r h => by
    simpa using crossPair_natural (g := 𝟙 _) (b := r) (b' := r) h (by simp)
  have left : ∀ {X X' L : C} {v : X' ⟶ X} {a : X ⊗ D.T ⟶ D.T ⊗ X} {a' : X' ⊗ D.T ⟶ D.T ⊗ X'}
      (l : L ⊗ D.T ⟶ D.T ⊗ L), v ▷ D.T ≫ a = a' ≫ D.T ◁ v →
      (L ◁ v) ▷ D.T ≫ crossPair l a = crossPair l a' ≫ D.T ◁ (L ◁ v) := fun l h => by
    simpa using crossPair_natural (f := 𝟙 _) (a := l) (a' := l) (by simp) h
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals exact left _ (right _ (right _ (right _ (right _ hf))))

end Region

/-! ### The unit beside a line -/

/-- **The unit beside a line onto the line alone**, by the left action. -/
def unitLineIncl : D.unitObject.X ⊗ D.T ⟶ 𝟙_ C ⊗ D.T :=
  (D.bimodule.actLeft ≫ (λ_ D.T).inv : D.A ⊗ D.T ⟶ 𝟙_ C ⊗ D.T)

/-- **The line alone into the unit beside it**, by the coaction. -/
def unitLineProj : 𝟙_ C ⊗ D.T ⟶ D.unitObject.X ⊗ D.T :=
  ((λ_ D.T).hom ≫ coLeft (A := D.A) D.bimodule.actLeft : 𝟙_ C ⊗ D.T ⟶ D.A ⊗ D.T)

/-- The action undoes the coaction. -/
theorem unitLineProj_incl : unitLineProj D ≫ unitLineIncl D = 𝟙 _ := by
  change ((λ_ D.T).hom ≫ coLeft D.bimodule.actLeft) ≫ D.bimodule.actLeft ≫ (λ_ D.T).inv = _
  rw [Category.assoc, coLeft_act_assoc D.comul_mul D.bimodule.one_actLeft D.bimodule.mul_actLeft,
    Iso.hom_inv_id]

/-- The action carries the crossing of the unit to nothing. -/
theorem unitLineIncl_cross (i : Fin 2) :
    unitLineIncl D ▷ D.T ≫ crossPair ((λ_ D.T).hom ≫ (ρ_ D.T).inv) (vertexAt D i.rev) =
      crossPair (D.unitObject.sigma i) (vertexAt D i.rev) ≫ D.T ◁ unitLineIncl D := by
  have hx := isCrossing_line D i.rev
  rw [Fin.rev_rev] at hx
  rw [sigma_unitObject]
  change (D.bimodule.actLeft ≫ (λ_ D.T).inv) ▷ D.T ≫ _ =
    crossPair (X := D.A) (D.bimodule.actLeft ≫ coRight (D.actAt i)) (vertexAt D i.rev) ≫
      D.T ◁ (D.bimodule.actLeft ≫ (λ_ D.T).inv)
  have h := hx.left
  simp only [sheetBimodule, actFirstLeft, Category.assoc] at h
  calc
    _ = D.bimodule.actLeft ▷ D.T ≫ (vertexAt D i.rev ≫
        contraction (D.actAt i) D.bimodule.actLeft) ≫ D.T ◁ (λ_ D.T).inv := by
      rw [show vertexAt D i.rev ≫ contraction (D.actAt i) D.bimodule.actLeft = vertexAt D i.rev
        from hx.comp_above]
      simp only [crossPair]
      monoidal
    _ = (α_ D.A D.T D.T).hom ≫ D.A ◁ vertexAt D i.rev ≫ (α_ D.A D.T D.T).inv ≫
        D.bimodule.actLeft ▷ D.T ≫ (coRight (D.actAt i) ▷ D.T ≫ (α_ D.T D.A D.T).hom ≫
          D.T ◁ D.bimodule.actLeft) ≫ D.T ◁ (λ_ D.T).inv := by
      rw [coRight_contraction, ← reassoc_of% h, Iso.hom_inv_id_assoc, Category.assoc]
    _ = _ := by simp [crossPair]

/-- The coaction carries nothing to the crossing back of the unit. -/
theorem unitLineProj_crossBar (i : Fin 2) :
    D.T ◁ unitLineProj D ≫ crossPairBar (D.unitObject.sigmaBar i) (vertexAt D i) =
      crossPairBar ((ρ_ D.T).hom ≫ (λ_ D.T).inv) (vertexAt D i) ≫ unitLineProj D ▷ D.T := by
  have hx := isCrossingBar_line D i.rev
  rw [Fin.rev_rev] at hx
  rw [sigmaBar_unitObject]
  change D.T ◁ ((λ_ D.T).hom ≫ coLeft D.bimodule.actLeft) ≫
      crossPairBar (X := D.A) (D.actAt i ≫ coLeft D.bimodule.actLeft) (vertexAt D i) = _ ≫
    ((λ_ D.T).hom ≫ coLeft D.bimodule.actLeft) ▷ D.T
  have hn : coLeft (actFirstLeft D.bimodule.actLeft D.T) ≫ D.A ◁ vertexAt D i =
      vertexAt D i ≫ coLeft (actFirstLeft D.bimodule.actLeft D.T) :=
    (coLeft_natural hx.left.symm).symm
  calc
    _ = D.T ◁ (λ_ D.T).hom ≫ (D.T ◁ coLeft D.bimodule.actLeft ≫ (α_ D.T D.A D.T).inv ≫
        D.actAt i ▷ D.T) ≫ (coLeft (actFirstLeft D.bimodule.actLeft D.T) ≫
          D.A ◁ vertexAt D i) ≫ (α_ D.A D.T D.T).inv := by
      rw [coLeft_actFirstLeft]
      simp [crossPairBar]
    _ = D.T ◁ (λ_ D.T).hom ≫ (contraction (D.actAt i) D.bimodule.actLeft ≫ vertexAt D i) ≫
        coLeft D.bimodule.actLeft ▷ D.T := by
      rw [coLeft_contraction, hn, coLeft_actFirstLeft]
      simp
    _ = _ := by
      rw [show contraction (D.actAt i) D.bimodule.actLeft ≫ vertexAt D i = vertexAt D i
        from hx.above_comp]
      simp only [crossPairBar]
      monoidal

variable (W : Fin 0 → C)

/-- The action carries the crossings of the two regions. -/
theorem unitLineIncl_regionCross (i : Fin 2) :
    ((D.Tᘁ : C) ◁ unitLineIncl D) ▷ D.T ≫ regionCross D (segmentsCross D W) i =
      regionCross D D.unitObject.sigma i ≫ D.T ◁ ((D.Tᘁ : C) ◁ unitLineIncl D) := by
  have left : ∀ {X X' L : C} {v : X' ⟶ X} {a : X ⊗ D.T ⟶ D.T ⊗ X} {a' : X' ⊗ D.T ⟶ D.T ⊗ X'}
      (l : L ⊗ D.T ⟶ D.T ⊗ L), v ▷ D.T ≫ a = a' ≫ D.T ◁ v →
      (L ◁ v) ▷ D.T ≫ crossPair l a = crossPair l a' ≫ D.T ◁ (L ◁ v) := fun l h => by
    simpa using crossPair_natural (f := 𝟙 _) (a := l) (a' := l) (by simp) h
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact left _ (unitLineIncl_cross D 0)
  · exact left _ (unitLineIncl_cross D 1)

/-- The coaction carries the crossings back of the two regions. -/
theorem unitLineProj_regionCrossBar (i : Fin 2) :
    D.T ◁ ((D.Tᘁ : C) ◁ unitLineProj D) ≫ regionCrossBar D D.unitObject.sigmaBar i =
      regionCrossBar D (segmentsCrossBar D W) i ≫ ((D.Tᘁ : C) ◁ unitLineProj D) ▷ D.T := by
  have left : ∀ {X X' L : C} {v : X' ⟶ X} {a : D.T ⊗ X ⟶ X ⊗ D.T} {a' : D.T ⊗ X' ⟶ X' ⊗ D.T}
      (l : D.T ⊗ L ⟶ L ⊗ D.T), D.T ◁ v ≫ a = a' ≫ v ▷ D.T →
      D.T ◁ (L ◁ v) ≫ crossPairBar l a = crossPairBar l a' ≫ (L ◁ v) ▷ D.T := fun l h => by
    simpa using crossPairBar_natural (f := 𝟙 _) (a := l) (a' := l) (by simp) h
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact left _ (unitLineProj_crossBar D 0)
  · exact left _ (unitLineProj_crossBar D 1)

/-! ### The block of two segments -/

variable [IsIdempotentComplete C] (S₀ S₁ : C)

/-- **The product of two pipes and the unit into the strands of a region with nothing between.** -/
def segmentsInclZero : (blockObject D S₀ S₁ D.unitObject).X ⟶ blockStrands D S₀ S₁ (𝟙_ C) :=
  blockIncl D S₀ S₁ D.unitObject ≫ regionEmbed D S₀ S₁ ((D.Tᘁ : C) ◁ unitLineIncl D)

/-- The strands onto the product. -/
def segmentsProjZero : blockStrands D S₀ S₁ (𝟙_ C) ⟶ (blockObject D S₀ S₁ D.unitObject).X :=
  regionEmbed D S₀ S₁ ((D.Tᘁ : C) ◁ unitLineProj D) ≫ blockProj D S₀ S₁ D.unitObject

/-- **The gluing of the block is absorbed.** -/
theorem isDblAbsorbed_segments_zero :
    IsDblAbsorbed (blockCross D S₀ S₁ (N := 𝟙_ C) (segmentsCross D W) 0)
      (blockCross D S₀ S₁ (N := 𝟙_ C) (segmentsCross D W) 1)
      (segmentsProjZero D S₀ S₁ ≫ segmentsInclZero D S₀ S₁) := by
  have e : regionEmbed D S₀ S₁ ((D.Tᘁ : C) ◁ unitLineProj D) ≫
      regionEmbed D S₀ S₁ ((D.Tᘁ : C) ◁ unitLineIncl D) = 𝟙 _ := by
    rw [← regionEmbed_comp, ← MonoidalCategory.whiskerLeft_comp, unitLineProj_incl]
    simp [regionEmbed]
  have key := IsDblAbsorbed.conj (u := regionEmbed D S₀ S₁ ((D.Tᘁ : C) ◁ unitLineProj D))
    (by rw [e]; exact isDblAbsorbed_id) (isDblAbsorbed_block D S₀ S₁ D.unitObject)
    (regionEmbed_blockCross S₀ S₁ 0 (unitLineIncl_regionCross D W 0))
    (regionEmbed_blockCross S₀ S₁ 1 (unitLineIncl_regionCross D W 1))
  simpa only [segmentsProjZero, segmentsInclZero, Category.assoc] using key

/-- **The looped coupon of the region descends to the product.** -/
theorem loop_loop_segmentsProj_zero (E : regionStrands D (𝟙_ C) ⟶ regionStrands D (𝟙_ C)) :
    let L := regionLoop D (N := 𝟙_ C) (segmentsCross D W) (segmentsCrossBar D W)
    regionEmbed D S₀ S₁ (L 0 (L 1 E)) ≫ segmentsProjZero D S₀ S₁ =
      segmentsProjZero D S₀ S₁ ≫ segmentsInclZero D S₀ S₁ ≫
        regionEmbed D S₀ S₁ (L 0 (L 1 E)) ≫ segmentsProjZero D S₀ S₁ := by
  intro L
  have one : ∀ (i : Fin 2) (F : regionStrands D (𝟙_ C) ⟶ regionStrands D (𝟙_ C)),
      regionEmbed D S₀ S₁ (L i F) ≫ segmentsProjZero D S₀ S₁ =
        loop θ (blockStrands D S₀ S₁ (𝟙_ C) ◁ D.bubbleWeight ≫
          blockCross D S₀ S₁ (N := 𝟙_ C) (segmentsCross D W) i ≫
            D.T ◁ (regionEmbed D S₀ S₁ F ≫ segmentsProjZero D S₀ S₁) ≫
              (blockObject D S₀ S₁ D.unitObject).sigmaBar i) := fun i F => by
    rw [segmentsProjZero, ← Category.assoc, ← regionEmbed_comp]
    refine (congrArg (fun z => regionEmbed D S₀ S₁ z ≫ _)
      (regionLoop_close i (unitLineProj_regionCrossBar D W i) F)).trans ?_
    rw [regionEmbed_loop_comp i (blockProj_sigma D S₀ S₁ D.unitObject i), regionEmbed_comp,
      Category.assoc]
  rw [one 0, one 1, ← Category.assoc (segmentsProjZero D S₀ S₁)]
  exact ((isDblAbsorbed_segments_zero D W S₀ S₁).comp_loop_loop _ _ _ _).symm

variable [IsAlgClosed k] [TensorCat.IsFusion k C]

/-- **Two loops of opposite sheets round a region with nothing between average its coupon.** -/
theorem smul_segments_loop_loop_zero (E : regionStrands D (𝟙_ C) ⟶ regionStrands D (𝟙_ C)) :
    let L := regionLoop D (N := 𝟙_ C) (segmentsCross D W) (segmentsCrossBar D W)
    ((D.phi ^ 4 : kˣ) : k) • (segmentsInclZero D S₀ S₁ ≫
        regionEmbed D S₀ S₁ (L 0 (L 1 E)) ≫ segmentsProjZero D S₀ S₁) =
      (averageMap (segmentsInclZero D S₀ S₁ ≫ regionEmbed D S₀ S₁ E ≫
        segmentsProjZero D S₀ S₁)).1 := by
  intro L
  have nat : ∀ (i : Fin 2) (F : regionStrands D (𝟙_ C) ⟶ regionStrands D (𝟙_ C)),
      (D.Tᘁ : C) ◁ unitLineIncl D ≫ L i F ≫ (D.Tᘁ : C) ◁ unitLineProj D =
        regionLoop D D.unitObject.sigma D.unitObject.sigmaBar i
          ((D.Tᘁ : C) ◁ unitLineIncl D ≫ F ≫ (D.Tᘁ : C) ◁ unitLineProj D) := fun i F =>
    regionLoop_carry i (unitLineIncl_regionCross D W i) (unitLineProj_regionCrossBar D W i) F
  simp only [segmentsInclZero, segmentsProjZero, Category.assoc]
  simp only [← Category.assoc (regionEmbed D S₀ S₁ _) (regionEmbed D S₀ S₁ _),
    ← regionEmbed_comp, nat]
  exact smul_block_loop_loop D S₀ S₁ D.unitObject _

/-- **Scaled, the looped coupon descends to the average of the coupon.** -/
theorem smul_loop_loop_segmentsProj_zero (E : regionStrands D (𝟙_ C) ⟶ regionStrands D (𝟙_ C)) :
    let L := regionLoop D (N := 𝟙_ C) (segmentsCross D W) (segmentsCrossBar D W)
    ((D.phi ^ 4 : kˣ) : k) •
        (regionEmbed D S₀ S₁ (L 0 (L 1 E)) ≫ segmentsProjZero D S₀ S₁) =
      segmentsProjZero D S₀ S₁ ≫ (averageMap (segmentsInclZero D S₀ S₁ ≫
        regionEmbed D S₀ S₁ E ≫ segmentsProjZero D S₀ S₁)).1 := by
  intro L
  rw [loop_loop_segmentsProj_zero, ← Linear.comp_smul, smul_segments_loop_loop_zero]

/-! ### A row of two segments -/

attribute [local instance] CrossingObject.monoidalCategory

omit [IsAlgClosed k] [TensorCat.IsFusion k C]

variable {D}

omit [IsIdempotentComplete C] in
/-- Composites of maps linear for left actions are linear. -/
theorem actLeft_comp {P Q R : C} {m : P ⟶ Q} {p : Q ⟶ R} {lP : D.A ⊗ P ⟶ P}
    {lQ : D.A ⊗ Q ⟶ Q} {lR : D.A ⊗ R ⟶ R} (h₁ : D.A ◁ m ≫ lQ = lP ≫ m)
    (h₂ : D.A ◁ p ≫ lR = lQ ≫ p) : D.A ◁ (m ≫ p) ≫ lR = lP ≫ m ≫ p := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, h₂, reassoc_of% h₁]

/-- **The map from a pipe to its segment is left linear.** -/
theorem segmentIncl_left (S : C) :
    D.A ◁ segmentIncl D S ≫
        actFirstLeft (actFirstLeft D.bimodule.actLeft (innerPipe D S)) (D.Tᘁ : C) =
      (pipeObject D S).bimodule.actLeft ≫ segmentIncl D S := by
  have h : D.A ◁ pipeIncl D S ≫
      actFirstLeft (actFirstLeft D.bimodule.actLeft (innerPipe D S)) (D.Tᘁ : C) =
      (pipeObject D S).bimodule.actLeft ≫ pipeIncl D S := pipeIncl_left S
  have t := actFirstLeft_outer D (a := 𝟙 D.T) (M := innerPipe D S) (M' := innerPipe D S)
    (N := (D.Tᘁ : C)) (N' := (D.Tᘁ : C)) (by simp)
    ((α_ (D.T ⊗ S) (D.Tᘁ : C) (D.Tᘁ : C)).hom ≫ (D.T ⊗ S) ◁ dualFlip D D.vertex ≫
      (α_ (D.T ⊗ S) (D.Tᘁ : C) (D.Tᘁ : C)).inv)
  simp only [id_whiskerRight, Category.id_comp] at t
  exact actLeft_comp h t

/-- **The map of a segment to its pipe without weights is left linear.** -/
theorem segmentProj_left (S : C) :
    D.A ◁ segmentProj D S ≫ (pipeObject D S).bimodule.actLeft =
      actFirstLeft (actFirstLeft D.bimodule.actLeft (innerPipe D S)) (D.Tᘁ : C) ≫
        segmentProj D S := by
  have t := actFirstLeft_outer D (a := 𝟙 D.T) (M := innerPipe D S) (M' := innerPipe D S)
    (N := (D.Tᘁ : C)) (N' := (D.Tᘁ : C)) (by simp)
    ((α_ (D.T ⊗ S) (D.Tᘁ : C) (D.Tᘁ : C)).hom ≫ (D.T ⊗ S) ◁ dualFlip D D.vertexBar ≫
      (α_ (D.T ⊗ S) (D.Tᘁ : C) (D.Tᘁ : C)).inv)
  simp only [id_whiskerRight, Category.id_comp] at t
  exact actLeft_comp t (pipeProj_left D S)

omit [IsIdempotentComplete C] in
variable (D) in
/-- The action between the brackets of a block. -/
theorem blockShift_unitLineIncl :
    (blockShift D.T (D.Tᘁ : C) S₀ S₁ D.unitObject.X).inv ≫
        regionEmbed D S₀ S₁ ((D.Tᘁ : C) ◁ unitLineIncl D) ≫
          (blockShift D.T (D.Tᘁ : C) S₀ S₁ (𝟙_ C)).hom =
      pipeStrands D S₀ ◁
        (actFirstLeft (actFirstLeft D.bimodule.actLeft (innerPipe D S₁)) (D.Tᘁ : C) ≫
          (λ_ (pipeStrands D S₁)).inv) := by
  simp only [blockShift, regionEmbed, unitLineIncl, actFirstLeft]
  monoidal

omit [IsIdempotentComplete C] in
variable (D) in
/-- The coaction between the brackets of a block. -/
theorem blockShift_unitLineProj :
    (blockShift D.T (D.Tᘁ : C) S₀ S₁ (𝟙_ C)).inv ≫
        regionEmbed D S₀ S₁ ((D.Tᘁ : C) ◁ unitLineProj D) ≫
          (blockShift D.T (D.Tᘁ : C) S₀ S₁ D.unitObject.X).hom =
      pipeStrands D S₀ ◁ ((λ_ (pipeStrands D S₁)).hom ≫
        coLeft (actFirstLeft (actFirstLeft D.bimodule.actLeft (innerPipe D S₁)) (D.Tᘁ : C))) := by
  simp only [blockShift, regionEmbed, unitLineProj, coLeft_actFirstLeft]
  monoidal

variable (S : Fin 2 → C)

omit [IsIdempotentComplete C] in
/-- The brackets of a row of two segments, as a block with nothing in the middle. -/
theorem rowBlockStrands_two : rowBlockStrands (D := D) (g := 0) S =
    whiskerLeftIso (pipeStrands D (S 0))
        (ρ_ (pipeStrands D (S 1)) ≪≫ (λ_ (pipeStrands D (S 1))).symm) ≪≫
      (blockShift D.T (D.Tᘁ : C) (S 0) (S 1) (𝟙_ C)).symm := by
  refine congrArg (fun e => whiskerLeftIso _ e ≪≫ _) (Iso.ext ?_)
  change (λ_ _).inv ≫ 𝟙_ C ◁ (ρ_ (pipeStrands D (S 1))).hom =
    (ρ_ (pipeStrands D (S 1))).hom ≫ (λ_ _).inv
  rw [← leftUnitor_inv_naturality]

/-- The product of two pipes, bracketed as a block with the unit in the middle. -/
def rowBlockObjectZero :
    slotsObj (fun s => pipeObject D (S s)) ≅ blockObject D (S 0) (S 1) D.unitObject :=
  whiskerLeftIso (pipeObject D (S 0))
    (ρ_ (pipeObject D (S 1)) ≪≫ (λ_ (pipeObject D (S 1))).symm)

/-- The inclusion into the pair with the unit, acted, is the unitor. -/
theorem pairIncl_leftUnit (X : D.CrossingObject) :
    pairIncl D.unitObject X ≫ X.bimodule.actLeft = (λ_ X).hom.1 := by
  exact (congrArg (pairIncl D.unitObject X ≫ ·) (pairProj_leftUnitor X)).symm.trans
    ((Category.assoc ..).symm.trans ((congrArg (· ≫ _) (pairIncl_proj D.unitObject X)).trans
      (Category.id_comp _)))

/-- The coaction into the pair with the unit is the unitor back. -/
theorem coLeft_pairProj (X : D.CrossingObject) :
    coLeft X.bimodule.actLeft ≫ pairProj D.unitObject X = (λ_ X).inv.1 := by
  have e : (λ_ X).hom.1 ≫ (λ_ X).inv.1 = 𝟙 _ := congrArg Subtype.val (λ_ X).hom_inv_id
  refine (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) e.symm).trans ?_)
  refine (Category.assoc ..).trans ((congrArg (coLeft X.bimodule.actLeft ≫ ·)
    (pairProj_leftUnitor_assoc X _)).trans ?_)
  exact coLeft_act_assoc D.comul_mul X.bimodule.one_actLeft X.bimodule.mul_actLeft _

section Steps

variable {P₀ P : D.CrossingObject} {x₀ x : C} {l : D.A ⊗ x ⟶ x}

omit [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C]
  [IsIdempotentComplete C] in
/-- Maps beside a tensor product of maps join its second factor. -/
theorem whiskerLeft_tensorHom_whiskerLeft {U V V' W W' Z : C} (g : V ⟶ V') (i : U ⟶ Z)
    (h : V' ⟶ W) (r : W ⟶ W') : U ◁ g ≫ (i ⊗ₘ h) ≫ Z ◁ r = i ⊗ₘ (g ≫ h ≫ r) := by
  simp only [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]

/-- A section of one object before another one and the unit. -/
theorem zero_section_eq (i₀ : P₀.X ⟶ x₀) (i₁ : P.X ⟶ x)
    (hl : D.A ◁ i₁ ≫ l = P.bimodule.actLeft ≫ i₁) :
    pairIncl P₀ (P ⊗ 𝟙_ D.CrossingObject) ≫ (i₀ ⊗ₘ ((ρ_ P).hom.1 ≫ i₁ ≫ (ρ_ x).inv)) =
      (whiskerLeftIso P₀ (ρ_ P ≪≫ (λ_ P).symm)).hom.1 ≫
        pairIncl P₀ (pairObject D.unitObject P) ≫
          (i₀ ⊗ₘ (pairIncl D.unitObject P ≫ D.unitObject.X ◁ i₁)) ≫
            x₀ ◁ (l ≫ (λ_ x).inv) ≫ x₀ ◁ ((λ_ x).hom ≫ (ρ_ x).inv) := by
  have e : ((ρ_ P).hom ≫ (λ_ P).inv).1 ≫ (pairIncl D.unitObject P ≫ D.A ◁ i₁) ≫
      (l ≫ (λ_ x).inv) ≫ (λ_ x).hom ≫ (ρ_ x).inv = (ρ_ P).hom.1 ≫ i₁ ≫ (ρ_ x).inv := by
    have q : (pairIncl D.unitObject P ≫ D.A ◁ i₁) ≫ l = (λ_ P).hom.1 ≫ i₁ :=
      (Category.assoc ..).trans ((congrArg (pairIncl D.unitObject P ≫ ·) hl).trans
        ((Category.assoc ..).symm.trans (congrArg (· ≫ i₁) (pairIncl_leftUnit P))))
    have u : ((ρ_ P).hom ≫ (λ_ P).inv).1 ≫ (λ_ P).hom.1 = (ρ_ P).hom.1 :=
      (Category.assoc ..).trans ((congrArg ((ρ_ P).hom.1 ≫ ·)
        (congrArg Subtype.val (λ_ P).inv_hom_id)).trans (Category.comp_id _))
    rw [Category.assoc l, Iso.inv_hom_id_assoc]
    exact (congrArg (_ ≫ ·) ((Category.assoc ..).symm.trans
      ((congrArg (· ≫ _) q).trans (Category.assoc ..)))).trans
        ((Category.assoc ..).symm.trans (congrArg (· ≫ _) u))
  refine Eq.trans ?_ ((Category.assoc ..).symm.trans ((congrArg (· ≫ _)
    (pairIncl_natural_right P₀ ((ρ_ P).hom ≫ (λ_ P).inv))).trans (Category.assoc ..))).symm
  refine congrArg (pairIncl P₀ _ ≫ ·) (Eq.trans ?_ (congrArg (fun z => _ ◁ _ ≫ (i₀ ⊗ₘ _) ≫ z)
    (MonoidalCategory.whiskerLeft_comp ..)))
  exact ((whiskerLeft_tensorHom_whiskerLeft _ i₀ _ _).trans
    (congrArg (i₀ ⊗ₘ ·) e)).symm

/-- A projection of one object before another one and the unit. -/
theorem zero_projection_eq (p₀ : x₀ ⟶ P₀.X) (p₁ : x ⟶ P.X)
    (hl : D.A ◁ p₁ ≫ P.bimodule.actLeft = l ≫ p₁) :
    (p₀ ⊗ₘ ((ρ_ x).hom ≫ p₁ ≫ (ρ_ P).inv.1)) ≫ pairProj P₀ (P ⊗ 𝟙_ D.CrossingObject) =
      x₀ ◁ ((ρ_ x).hom ≫ (λ_ x).inv) ≫ x₀ ◁ ((λ_ x).hom ≫ coLeft l) ≫
        (p₀ ⊗ₘ (D.unitObject.X ◁ p₁ ≫ pairProj D.unitObject P)) ≫
          pairProj P₀ (pairObject D.unitObject P) ≫
            (whiskerLeftIso P₀ (ρ_ P ≪≫ (λ_ P).symm)).inv.1 := by
  have q : coLeft l ≫ D.A ◁ p₁ ≫ pairProj D.unitObject P = p₁ ≫ (λ_ P).inv.1 :=
    (Category.assoc ..).symm.trans ((congrArg (· ≫ _) (coLeft_natural hl).symm).trans
      ((Category.assoc ..).trans (congrArg (p₁ ≫ ·) (coLeft_pairProj P))))
  have u : (λ_ P).inv.1 ≫ ((λ_ P).hom ≫ (ρ_ P).inv).1 = (ρ_ P).inv.1 :=
    (Category.assoc ..).symm.trans ((congrArg (· ≫ (ρ_ P).inv.1)
      (congrArg Subtype.val (λ_ P).inv_hom_id)).trans (Category.id_comp _))
  have e : ((ρ_ x).hom ≫ coLeft l) ≫ (D.A ◁ p₁ ≫ pairProj D.unitObject P) ≫
      ((λ_ P).hom ≫ (ρ_ P).inv).1 = (ρ_ x).hom ≫ p₁ ≫ (ρ_ P).inv.1 :=
    (Category.assoc ..).trans (congrArg ((ρ_ x).hom ≫ ·) ((Category.assoc ..).symm.trans
      ((congrArg (· ≫ _) q).trans ((Category.assoc ..).trans (congrArg (p₁ ≫ ·) u)))))
  refine Eq.symm ?_
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, Iso.inv_hom_id_assoc]
  refine (congrArg (fun z => _ ≫ (p₀ ⊗ₘ _) ≫ z)
    (pairProj_whiskerLeft P₀ ((λ_ P).hom ≫ (ρ_ P).inv))).trans ?_
  refine (congrArg (_ ≫ ·) (Category.assoc ..).symm).trans ((Category.assoc ..).symm.trans ?_)
  exact congrArg (· ≫ pairProj P₀ _)
    ((whiskerLeft_tensorHom_whiskerLeft _ p₀ _ _).trans (congrArg (p₀ ⊗ₘ ·) e))

end Steps

/-- **The section of a row of two segments is that of its block.** -/
theorem rowIncl_eq_segmentsInclZero :
    rowIncl (D := D) S = (rowBlockObjectZero S).hom.1 ≫
      segmentsInclZero D (S 0) (S 1) ≫ (rowBlockStrands (g := 0) S).inv := by
  rw [rowIncl_succ, rowIncl_single]
  refine (zero_section_eq _ _ (segmentIncl_left (S 1))).trans ?_
  simp only [segmentsInclZero, blockIncl, rowBlockStrands_two, rowBlockObjectZero, Iso.trans_inv,
    Iso.symm_inv, whiskerLeftIso_inv, Category.assoc]
  rw [reassoc_of% blockShift_unitLineIncl D (S 0) (S 1)]
  rfl

/-- **The projection of a row of two segments is that of its block.** -/
theorem rowProj_eq_segmentsProjZero :
    rowProj (D := D) S = (rowBlockStrands (g := 0) S).hom ≫
      segmentsProjZero D (S 0) (S 1) ≫ (rowBlockObjectZero S).inv.1 := by
  rw [rowProj_succ, rowProj_single]
  refine (zero_projection_eq _ _ (segmentProj_left (S 1))).trans ?_
  simp only [segmentsProjZero, blockProj, rowBlockStrands_two, rowBlockObjectZero, Iso.trans_hom,
    Iso.symm_hom, whiskerLeftIso_hom, Category.assoc]
  exact congrArg (_ ≫ ·) ((reassoc_of% (blockShift_unitLineProj D (S 0) (S 1))) _).symm

variable [IsAlgClosed k] [TensorCat.IsFusion k C]

/-- **Two loops of opposite sheets round the region of two segments average its coupon.** -/
theorem smul_rowIncl_loop_loop_zero (E : regionStrands D (𝟙_ C) ⟶ regionStrands D (𝟙_ C)) :
    let L := regionLoop D (N := 𝟙_ C) (segmentsCross D W) (segmentsCrossBar D W)
    ((D.phi ^ 4 : kˣ) : k) • (rowIncl S ≫ (rowBlockStrands (g := 0) S).hom ≫
        regionEmbed D (S 0) (S 1) (L 0 (L 1 E)) ≫ (rowBlockStrands (g := 0) S).inv ≫ rowProj S) =
      ((rowBlockObjectZero S).hom ≫ averageMap (segmentsInclZero D (S 0) (S 1) ≫
          regionEmbed D (S 0) (S 1) E ≫ segmentsProjZero D (S 0) (S 1)) ≫
        (rowBlockObjectZero S).inv).1 := by
  intro L
  rw [rowIncl_eq_segmentsInclZero S, rowProj_eq_segmentsProjZero S]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, comp_fst]
  rw [← Linear.comp_smul, ← smul_segments_loop_loop_zero D W (S 0) (S 1) E]
  simp only [Linear.smul_comp, Category.assoc]
  rfl

end FieldTheoryResults.Orbifold

end
