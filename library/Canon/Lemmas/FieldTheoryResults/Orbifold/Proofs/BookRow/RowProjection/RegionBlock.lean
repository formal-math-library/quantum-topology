/-
A region of a row between the segments at its two ends.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.RowProjection.RegionWiden
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.RowProjection.SegmentBar
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.VertexAverage

/-!
# The loops round a region

A region of the row consists of the last strand of one segment, the segments at its slots and the
first strand of the next segment.  A loop of a line round a coupon on these strands is the loop
of the line round the whole block of segments, cut down to `C_A`.  Two loops of opposite sheets
therefore average the coupon.

## Main definitions

* `FieldTheoryResults.Orbifold.regionCross`: the crossings of the strands of a region.
* `FieldTheoryResults.Orbifold.blockCross`: the crossings of the block, bracketed round the region.
* `FieldTheoryResults.Orbifold.regionEmbed`: a coupon of a region in its block.

## Main results

* `FieldTheoryResults.Orbifold.regionLoop_natural`: naturality in the middle strands.
* `FieldTheoryResults.Orbifold.lineLoop_regionEmbed`: one loop round a region.
* `FieldTheoryResults.Orbifold.smul_regionEmbed_loop_loop`: two loops round a region average it.
-/

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT
  DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SpecialOrbifoldDatum.CrossingObject

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- The strands of a region with middle strands `N`. -/
abbrev regionStrands (N : C) : C := (D.Tᘁ : C) ⊗ (N ⊗ D.T)

variable {N N' : C}

/-- The crossings of the strands of a region, from those of its middle strands. -/
def regionCross (c : Fin 2 → (N ⊗ D.T ⟶ D.T ⊗ N)) :
    Fin 2 → (regionStrands D N ⊗ D.T ⟶ D.T ⊗ regionStrands D N) :=
  ![crossPair (transpose D.T (D.Tᘁ : C) D.vertexBar) (crossPair (c 0) D.vertex),
    crossPair (transpose D.T (D.Tᘁ : C) D.vertex) (crossPair (c 1) D.vertexBar)]

/-- The crossings back of the strands of a region. -/
def regionCrossBar (c' : Fin 2 → (D.T ⊗ N ⟶ N ⊗ D.T)) :
    Fin 2 → (D.T ⊗ regionStrands D N ⟶ regionStrands D N ⊗ D.T) :=
  ![crossPairBar (dualStrandBar D (D.sheetBimodule 1) D.vertex)
      (crossPairBar (c' 0) D.vertexBar),
    crossPairBar (dualStrandBar D (D.sheetBimodule 0) D.vertexBar)
      (crossPairBar (c' 1) D.vertex)]

/-- The loop of a line round a coupon on a region. -/
def regionLoop (c : Fin 2 → (N ⊗ D.T ⟶ D.T ⊗ N)) (c' : Fin 2 → (D.T ⊗ N ⟶ N ⊗ D.T))
    (i : Fin 2) (E : regionStrands D N ⟶ regionStrands D N) :
    regionStrands D N ⟶ regionStrands D N :=
  loop θ (regionStrands D N ◁ D.bubbleWeight ≫ regionCross D c i ≫ D.T ◁ E ≫
    regionCrossBar D c' i)

/-- **The loop is natural in the middle strands.** -/
theorem regionLoop_natural {c : Fin 2 → (N ⊗ D.T ⟶ D.T ⊗ N)}
    {c' : Fin 2 → (D.T ⊗ N ⟶ N ⊗ D.T)} {d : Fin 2 → (N' ⊗ D.T ⟶ D.T ⊗ N')}
    {d' : Fin 2 → (D.T ⊗ N' ⟶ N' ⊗ D.T)} {ι : N' ⟶ N} {π : N ⟶ N'} (i : Fin 2)
    (hι : ι ▷ D.T ≫ c i = d i ≫ D.T ◁ ι) (hπ : D.T ◁ π ≫ d' i = c' i ≫ π ▷ D.T)
    (E : regionStrands D N ⟶ regionStrands D N) :
    (D.Tᘁ : C) ◁ ι ▷ D.T ≫ regionLoop D c c' i E ≫ (D.Tᘁ : C) ◁ π ▷ D.T =
      regionLoop D d d' i ((D.Tᘁ : C) ◁ ι ▷ D.T ≫ E ≫ (D.Tᘁ : C) ◁ π ▷ D.T) := by
  have whisker : ∀ {M M' : C} (f : M ⟶ M'),
      (D.Tᘁ : C) ◁ f ▷ D.T = 𝟙 (D.Tᘁ : C) ⊗ₘ (f ⊗ₘ 𝟙 D.T) := fun f => by simp
  have below : ((D.Tᘁ : C) ◁ ι ▷ D.T) ▷ D.T ≫ regionCross D c i =
      regionCross D d i ≫ D.T ◁ ((D.Tᘁ : C) ◁ ι ▷ D.T) := by
    rw [whisker]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals refine crossPair_natural ?_ (crossPair_natural hι ?_) <;> simp
  have above : D.T ◁ ((D.Tᘁ : C) ◁ π ▷ D.T) ≫ regionCrossBar D d' i =
      regionCrossBar D c' i ≫ ((D.Tᘁ : C) ◁ π ▷ D.T) ▷ D.T := by
    rw [whisker]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals refine crossPairBar_natural ?_ (crossPairBar_natural hπ ?_) <;> simp
  rw [regionLoop, ← loop_comp_whiskerRight, ← loop_whiskerRight_comp, regionLoop]
  congr 1
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [← whisker_exchange_assoc, reassoc_of% below, above]

variable (S₀ S₁ : C)

/-- A block of a row, bracketed round the region: the other strands of the segment on the left,
and the region followed by the other strands of the segment on the right. -/
abbrev blockStrands (N : C) : C :=
  (((D.T ⊗ D.T) ⊗ S₀) ⊗ (D.Tᘁ : C)) ⊗
    ((((regionStrands D N ⊗ D.T) ⊗ S₁) ⊗ (D.Tᘁ : C)) ⊗ (D.Tᘁ : C))

/-- The crossings of a block. -/
def blockCross (c : Fin 2 → (N ⊗ D.T ⟶ D.T ⊗ N)) :
    Fin 2 → (blockStrands D S₀ S₁ N ⊗ D.T ⟶ D.T ⊗ blockStrands D S₀ S₁ N) :=
  ![crossPair (crossPair (crossPair (crossPair D.vertex (β_ D.T D.T).inv) (β_ D.T S₀).inv)
        (transpose D.T (D.Tᘁ : C) D.vertexBar))
      (crossPair (crossPair (crossPair (crossPair (regionCross D c 0) (β_ D.T D.T).inv)
        (β_ D.T S₁).inv) (transpose D.T (D.Tᘁ : C) D.vertexBar))
          (transpose D.T (D.Tᘁ : C) D.vertexBar)),
    crossPair (crossPair (crossPair (crossPair D.vertexBar D.vertexBar) (β_ S₀ D.T).hom)
        (β_ (D.Tᘁ : C) D.T).hom)
      (crossPair (crossPair (crossPair (crossPair (regionCross D c 1) D.vertexBar)
        (β_ S₁ D.T).hom) (β_ (D.Tᘁ : C) D.T).hom) (transpose D.T (D.Tᘁ : C) D.vertex))]

/-- A coupon of a region, in its block. -/
def regionEmbed (E : regionStrands D N ⟶ regionStrands D N') :
    blockStrands D S₀ S₁ N ⟶ blockStrands D S₀ S₁ N' :=
  (((D.T ⊗ D.T) ⊗ S₀) ⊗ (D.Tᘁ : C)) ◁ ((((E ▷ D.T) ▷ S₁) ▷ (D.Tᘁ : C)) ▷ (D.Tᘁ : C))

variable {D S₀ S₁}

/-- The embedding in a block preserves composites. -/
theorem regionEmbed_comp {N'' : C} (f : regionStrands D N ⟶ regionStrands D N')
    (g : regionStrands D N' ⟶ regionStrands D N'') :
    regionEmbed D S₀ S₁ (f ≫ g) = regionEmbed D S₀ S₁ f ≫ regionEmbed D S₀ S₁ g := by
  simp [regionEmbed]

omit [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C] in
/-- A map beside the last factor passes its action. -/
theorem whiskerLeft_whiskerRight_actSecondRight {A L X Z : C} (r : Z ⊗ A ⟶ Z) (f : X ⟶ X) :
    (L ◁ f ▷ Z) ▷ A ≫ actSecondRight (actSecondRight r X) L =
      actSecondRight (actSecondRight r X) L ≫ L ◁ f ▷ Z := by
  simp only [actSecondRight]
  calc
    _ = 𝟙 _ ⊗≫ L ◁ (f ▷ (Z ⊗ A) ≫ X ◁ r) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- **A loop of a line round a region** is the loop round its block, cut down to objects of
`C_A`; and what is cut down is linear on the right. -/
theorem lineLoop_regionEmbed (i : Fin 2) {X X' Y : D.CrossingObject}
    {ι : X.X ⟶ blockStrands D S₀ S₁ Y.X} {π : blockStrands D S₀ S₁ Y.X ⟶ X'.X}
    (hι : ι ▷ D.T ≫ blockCross D S₀ S₁ Y.sigma i = X.sigma i ≫ D.T ◁ ι)
    (hπ : π ▷ D.T ≫ X'.sigma i = blockCross D S₀ S₁ Y.sigma i ≫ D.T ◁ π)
    (E : regionStrands D Y.X ⟶ regionStrands D Y.X) :
    lineLoop i (ι ≫ regionEmbed D S₀ S₁ E ≫ π) =
        ι ≫ regionEmbed D S₀ S₁ (regionLoop D Y.sigma Y.sigmaBar i E) ≫ π ∧
      (ι ≫ regionEmbed D S₀ S₁ E ≫ π) ▷ D.A ≫ X'.bimodule.actRight =
        X.bimodule.actRight ≫ ι ≫ regionEmbed D S₀ S₁ E ≫ π := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · have line := IsPartCrossing.of_inverse (isCrossing_line D 1) (isCrossingBar_line D 1)
      (line_comp_bar D 1) (line_bar_comp D 1)
    have dual := IsPartCrossing.of_inverse (isCrossing_dualLine D 1) (isCrossingBar_dualLine D 1)
      (dualLine_comp_bar D 1) (dualLine_bar_comp D 1)
    have left := ((line.pass D.T).pass S₀).pair dual
    have region := dual.pair ((isPartCrossing_sigma Y 0).pair line)
    have right₂ := (region.pass D.T).pass S₁
    have right₃ := right₂.pair dual
    have right := right₃.pair dual
    have h₁ := IsPartCrossing.loop_pass_line (i := 0) D.T (region.comp_loop E).symm
    have h₂ := IsPartCrossing.loop_pass_line (i := 0) S₁ h₁
    have h₃ := right₂.loop_pair_right (isCrossing_dualLine D 1) (dualLine_bend_fst D) h₂
    have h₄ := right₃.loop_pair_right (isCrossing_dualLine D 1) (dualLine_bend_fst D) h₃
    have h₅ := left.loop_pair_left right h₄
    have aι := (isPartCrossing_sigma X 0).absorb_target (left.pair right) hι
    have aπ := (left.pair right).absorb_source (isPartCrossing_sigma X' 0) hπ
    obtain ⟨a₁, a₂, a₃⟩ := left.absorb_glue right aι aπ
    have bar := (left.pair right).map_crossBar (isPartCrossing_sigma X' 0) aπ
      (Category.comp_id _) hπ
    have rι := (isPartCrossing_sigma X 0).map_right (left.pair right) (Category.id_comp _) hι
    have rπ := (left.pair right).map_right (isPartCrossing_sigma X' 0) aπ hπ
    refine ⟨?_, ?_⟩
    · refine (comp_loop_comp 0 hι bar (regionEmbed D S₀ S₁ E)).symm.trans ?_
      refine (congrArg (fun z => ι ≫ z ≫ π) h₅).trans ?_
      simp only [Category.assoc]
      rw [a₃, reassoc_of% a₁, reassoc_of% a₂]
      rfl
    · simp only [comp_whiskerRight, Category.assoc]
      rw [rπ]
      simp only [pairBimodule, regionEmbed] at rι ⊢
      rw [reassoc_of% whiskerLeft_whiskerRight_actSecondRight, reassoc_of% rι]
  · have line := IsPartCrossing.of_inverse (isCrossing_line D 0) (isCrossingBar_line D 0)
      (line_comp_bar D 0) (line_bar_comp D 0)
    have dual := IsPartCrossing.of_inverse (isCrossing_dualLine D 0) (isCrossingBar_dualLine D 0)
      (dualLine_comp_bar D 0) (dualLine_bar_comp D 0)
    have left := ((line.pair line).pass S₀).pass (D.Tᘁ : C)
    have region := dual.pair ((isPartCrossing_sigma Y 1).pair line)
    have right₁ := region.pair line
    have right₃ := (right₁.pass S₁).pass (D.Tᘁ : C)
    have right := right₃.pair dual
    have h₁ := region.loop_pair_right (isCrossing_line D 0) (line_bend D 0)
      (region.comp_loop E).symm
    have h₂ := IsPartCrossing.loop_pass_line (i := 1) S₁ h₁
    have h₃ := IsPartCrossing.loop_pass_line (i := 1) (D.Tᘁ : C) h₂
    have h₄ := right₃.loop_pair_right (isCrossing_dualLine D 0) (dualLine_bend_snd D) h₃
    have h₅ := left.loop_pair_left right h₄
    have aι := (isPartCrossing_sigma X 1).absorb_target (left.pair right) hι
    have aπ := (left.pair right).absorb_source (isPartCrossing_sigma X' 1) hπ
    obtain ⟨a₁, a₂, a₃⟩ := left.absorb_glue right aι aπ
    have bar := (left.pair right).map_crossBar (isPartCrossing_sigma X' 1) aπ
      (Category.comp_id _) hπ
    have rι := (isPartCrossing_sigma X 1).map_right (left.pair right) (Category.id_comp _) hι
    have rπ := (left.pair right).map_right (isPartCrossing_sigma X' 1) aπ hπ
    refine ⟨?_, ?_⟩
    · refine (comp_loop_comp 1 hι bar (regionEmbed D S₀ S₁ E)).symm.trans ?_
      refine (congrArg (fun z => ι ≫ z ≫ π) h₅).trans ?_
      simp only [Category.assoc]
      rw [a₃, reassoc_of% a₁, reassoc_of% a₂]
      rfl
    · simp only [comp_whiskerRight, Category.assoc]
      rw [rπ]
      simp only [pairBimodule, regionEmbed] at rι ⊢
      rw [reassoc_of% whiskerLeft_whiskerRight_actSecondRight, reassoc_of% rι]

/-- **Two loops of opposite sheets round a region average its coupon.** -/
theorem smul_regionEmbed_loop_loop [IsAlgClosed k] [TensorCat.IsFusion k C]
    {X X' Y : D.CrossingObject} {ι : X.X ⟶ blockStrands D S₀ S₁ Y.X}
    {π : blockStrands D S₀ S₁ Y.X ⟶ X'.X}
    (hι : ∀ i, ι ▷ D.T ≫ blockCross D S₀ S₁ Y.sigma i = X.sigma i ≫ D.T ◁ ι)
    (hπ : ∀ i, π ▷ D.T ≫ X'.sigma i = blockCross D S₀ S₁ Y.sigma i ≫ D.T ◁ π)
    (E : regionStrands D Y.X ⟶ regionStrands D Y.X) :
    ((D.phi ^ 4 : kˣ) : k) • (ι ≫ regionEmbed D S₀ S₁
        (regionLoop D Y.sigma Y.sigmaBar 0 (regionLoop D Y.sigma Y.sigmaBar 1 E)) ≫ π) =
      (averageMap (ι ≫ regionEmbed D S₀ S₁ E ≫ π)).1 := by
  rw [← smul_averageActRight_lineLoop_lineLoop, (lineLoop_regionEmbed 1 (hι 1) (hπ 1) E).1,
    (lineLoop_regionEmbed 0 (hι 0) (hπ 0) _).1,
    averageActRight_eq_self (lineLoop_regionEmbed 0 (hι 0) (hπ 0) _).2]

end FieldTheoryResults.Orbifold

end
