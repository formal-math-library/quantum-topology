/-
The faces of the edges of the totals at a unit, with the vertices of the rows of their two ends.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.EdgeExtensions

/-!
# The edges of the totals at a unit

An edge of the totals is a horizontal edge followed by a vertical edge.  Moved along the paths of
the rows of its vertical edge, its horizontal edge is two steps at a unit with strict vertices at
the rows of the two ends of the edge: the first face is the point at the start, the middle face
the square of the vertical edge at the first chain, and the last face is read on the rows.  At the
last chain the square is the point at the end.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.totalSquare`, `totalRowValue`: the squares and the value of the rows.
* `FusionFieldTheory.CosliceTwo.exists_totalFaces`: **the three faces.**
* `FusionFieldTheory.CosliceTwo.sameOver_totalSquare_finish`: **the last chain.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CartesianMonoidalCategory (lift fst snd)
open FusionFieldTheory.Codiagonal (pairIndex pairHom)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable (Z : Canon.GammaSpace.{0} 3) (m : ℕ)

/-- The rows of the totals. -/
abbrev totalRows : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  gridValue Z rowsConstant (totalEval m ⦋1⦌)

/-- The rows of the horizontal edge. -/
abbrev totalHorRows : totalRows Z m ⟶ rowsValue Z m ⦋1⦌ ⦋0⦌ :=
  gridValueMap Z rowsConstant (horEval m)

/-- The rows of the vertical edge. -/
abbrev totalVerRows : totalRows Z m ⟶ rowsValue Z m ⦋0⦌ ⦋1⦌ :=
  gridValueMap Z rowsConstant (verEval m)

variable {Z} {m}

/-- The horizontal edge of the rows ends where the vertical one starts. -/
theorem totalHorRows_end :
    totalHorRows Z m ≫ horEndRows Z m 1 = totalVerRows Z m ≫ verEndRows Z m 0 :=
  congrArg (gridValueMap Z rowsConstant) (horEval_end m)

variable (ρ : rowsValue Z m ⦋0⦌ ⦋0⦌ ⟶ stepCells Z m ⦋0⦌)

/-- The value of the rows of the two ends of an edge. -/
abbrev totalEnds : totalRows Z m ⟶ stepCells Z m ⦋0⦌ ⊗ stepCells Z m ⦋0⦌ :=
  lift (totalHorRows Z m ≫ horEndRows Z m 0 ≫ ρ) (totalVerRows Z m ≫ verEndRows Z m 1 ≫ ρ)

variable {ρ}
  {Q : rowsValue Z m ⦋0⦌ ⦋1⦌ ⟶ Canon.pathDiagram (stepCells Z m ⦋0⦌)}
  (hQ : ∀ e, Q ≫ Canon.pathDiagram.eval _ e = verEndRows Z m e ≫ ρ)
  {v : chainsTimes (resolvedValue Z (levelEval m ⦋0⦌ ⦋1⦌)) ⟶ unitResolved Z m}
  (hv' : v ≫ unitTail Z m = snd _ _ ≫ resolvedImage _ ≫ verEndRows Z m 0 ≫ ρ)
  (τ : resolved (unitTail Z m) ⟶ unitResolved Z m)

/-- **The squares of the vertical edges**, with strict end moved to the end of the edge. -/
def totalSquare : chainsTimes (resolvedValue Z (totalEval m ⦋1⦌)) ⟶ unitResolved Z m :=
  movedImage τ (chainsInto ◁ resolvedValueMap Z (verEval m) ≫ v)
    (snd _ _ ≫ resolvedImage _ ≫ totalVerRows Z m ≫ Q) (by
      rw [Category.assoc, Category.assoc, Category.assoc, hQ, Category.assoc, hv', ← Category.assoc
        (chainsInto ◁ resolvedValueMap Z (verEval m)), CartesianMonoidalCategory.whiskerLeft_snd,
        Category.assoc, resolvedValueMap_image_comp])

include hQ in
/-- The paths moving the ends of the rows. -/
theorem totalPaths_start :
    pairedPaths ((totalHorRows Z m ≫ horEndRows Z m 0 ≫ ρ) ≫ constPaths _)
        (totalVerRows Z m ≫ Q) ≫ Canon.pathDiagram.eval _ 0 =
      totalHorRows Z m ≫ lift (horEndRows Z m 0 ≫ ρ) (horEndRows Z m 1 ≫ ρ) := by
  rw [pairedPaths_eval, CartesianMonoidalCategory.comp_lift, ← Category.assoc (totalHorRows Z m)
    (horEndRows Z m 1), totalHorRows_end]
  simp only [Category.assoc, constPaths_eval, Category.comp_id, hQ]

variable {σ : rowsValue Z m ⦋1⦌ ⦋0⦌ ⟶ resolved (stepEnds Z m)}
  (hσ' : σ ≫ resolvedImage _ = lift (horEndRows Z m 0 ≫ ρ) (horEndRows Z m 1 ≫ ρ))
  (τ₀ : resolved (resolvedImage (stepEnds Z m)) ⟶ resolved (stepEnds Z m))

/-- **The value of the rows of an edge**, with ends at those of the edge. -/
def totalRowValue : totalRows Z m ⟶ resolved (stepEnds Z m) :=
  movedImage τ₀ (totalHorRows Z m ≫ σ)
    (pairedPaths ((totalHorRows Z m ≫ horEndRows Z m 0 ≫ ρ) ≫ constPaths _)
      (totalVerRows Z m ≫ Q))
    (by rw [totalPaths_start hQ, Category.assoc, hσ'])

/-- The ends of the value of the rows. -/
theorem totalRowValue_image (hτ₀' : τ₀ ≫ resolvedImage (stepEnds Z m) = resolvedImage _) :
    totalRowValue hQ hσ' τ₀ ≫ resolvedImage _ = totalEnds ρ := by
  rw [totalRowValue, movedImage_image τ₀ hτ₀', pairedPaths_eval]
  simp only [Category.assoc, constPaths_eval, Category.comp_id, hQ]

/-- The strict end of the squares. -/
theorem totalSquare_tail (hτ' : τ ≫ unitTail Z m = resolvedImage _) :
    totalSquare hQ hv' τ ≫ unitTail Z m =
      snd _ _ ≫ resolvedImage _ ≫ totalVerRows Z m ≫ verEndRows Z m 1 ≫ ρ := by
  rw [totalSquare, movedImage_image τ hτ']
  simp only [Category.assoc, hQ]

/-- A square at a constant chain, before the move. -/
theorem atChain_totalSquare_cell (e : Fin 2) :
    atChain e _ ≫ chainsInto ◁ resolvedValueMap Z (verEval m) ≫ v =
      resolvedValueMap Z (verEval m) ≫ atChain e _ ≫ v := by
  rw [← Category.assoc, atChain_naturality, Category.assoc]

/-- The paths of a square at a constant chain. -/
theorem atChain_totalSquare_path (e : Fin 2) :
    atChain e _ ≫ snd _ _ ≫ resolvedImage (projValue Z (totalEval m ⦋1⦌)) ≫ totalVerRows Z m ≫ Q =
      resolvedValueMap Z (verEval m) ≫ resolvedImage _ ≫ Q := by
  rw [resolvedValueMap_image_comp, atChain, CartesianMonoidalCategory.lift_snd_assoc,
    Category.id_comp]

variable (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  (hZ' : Canon.IsInjectivelyFibrant Z)
  (hρ : toRowsValue Z m ⦋0⦌ ⦋0⦌ ≫ ρ = pointTail Z m)
  {φ : resolvedValue Z (levelEval m ⦋0⦌ ⦋0⦌) ⟶ unitResolved Z m}
  (hφ : toResolvedValue Z m ⦋0⦌ ⦋0⦌ ≫ φ = unitPointCell Z m)
  (hφ' : φ ≫ unitTail Z m = resolvedImage _ ≫ ρ)
  (hv : chainsInto ◁ toResolvedValue Z m ⦋0⦌ ⦋1⦌ ≫ v = unitSquareCell Z m)
  (hτ : resolve (unitTail Z m) ≫ τ = 𝟙 _) (hτ' : τ ≫ unitTail Z m = resolvedImage _)
  (hσ : toRowsValue Z m ⦋1⦌ ⦋0⦌ ≫ σ = edgeRowValue Z m ≫ resolve (stepEnds Z m))
  (hτ₀ : resolve (resolvedImage (stepEnds Z m)) ≫ τ₀ = 𝟙 _)
  (hτ₀' : τ₀ ≫ resolvedImage (stepEnds Z m) = resolvedImage _)
  {K : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} {k : K ⟶ stepCells Z m ⦋0⦌}
  (hK : Canon.IsInjectivelyFibrant K)

include hZ hZ' hφ hφ' hv hτ hτ' hK in
/-- **At the last chain** the square is the point at the end of the edge. -/
theorem sameOver_totalSquare_finish
    (hQ' : toRowsValue Z m ⦋0⦌ ⦋1⦌ ≫ Q =
      rowsVertex Z m (p := sidePlace ⦋1⦌) (Codiagonal.rowCollapse.app (sidePlace ⦋0⦌)) ≫
        constPaths _) :
    SameOver (unitTail Z m) k (resolvedImage _ ≫ totalVerRows Z m ≫ verEndRows Z m 1 ≫ ρ)
      (atChain 1 _ ≫ totalSquare hQ hv' τ)
      (resolvedValueMap Z (verEval m ≫ verEndEval m 1) ≫ φ) := by
  have h := (sameOver_squareExtension_finish hZ hZ' hφ hφ' hv hv' hK hτ hτ' hQ hQ' (k := k)).precomp
    (resolvedValueMap Z (verEval m)) (resolvedValueMap_image_comp (verEval m) _)
  rw [← Category.assoc (resolvedValueMap Z (verEval m)) (resolvedValueMap Z (verEndEval m 1)),
    resolvedValueMap_comp] at h
  refine SameOver.trans (SameOver.of_eq ?_ ?_) h
  · rw [Category.assoc, totalSquare_tail hQ hv' τ hτ', atChain,
      CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp]
  · rw [totalSquare, comp_movedImage, comp_movedImage]
    exact movedImage_congr τ (atChain_totalSquare_cell 1) (atChain_totalSquare_path 1) _ _

include hZ hZ' hρ hφ hφ' hv hτ hτ' hσ hτ₀ hτ₀' hK in
/-- **The three faces of the edges of the totals.** -/
theorem exists_totalFaces :
    ∃ T : resolvedValue Z (totalEval m ⦋1⦌) ⟶ unitTriangles Z m,
      T ≫ unitTails Z m = resolvedImage _ ≫ totalEnds ρ ∧
      SameOver (unitTail Z m) k (resolvedImage _ ≫ totalHorRows Z m ≫ horEndRows Z m 0 ≫ ρ)
        (T ≫ unitFace Z m 0) (resolvedValueMap Z (horEval m ≫ horEndEval m 0) ≫ φ) ∧
      SameOver (unitTail Z m) k (resolvedImage _ ≫ totalVerRows Z m ≫ verEndRows Z m 1 ≫ ρ)
        (T ≫ unitFace Z m 1) (atChain 0 _ ≫ totalSquare hQ hv' τ) ∧
      SameOver (resolvedImage (stepEnds Z m)) (k ⊗ₘ k) (resolvedImage _ ≫ totalEnds ρ)
        (T ≫ unitLastFace Z m) (resolvedImage _ ≫ totalRowValue hQ hσ' τ₀) := by
  have h₀ := isInjectivelyFibrant_stepCells m hZ' ⦋0⦌
  have h₀₀ := Canon.isInjectivelyFibrant_tensor h₀ h₀
  have hA : ∀ q, SSet.KanComplex ((resolvedValue Z (totalEval m ⦋1⦌)).obj q) :=
    kanComplex_resolvedValue hZ hZ' fun C hC ↦ Codiagonal.kanComplex_obj hC _
  have hR₂ := isInjectivelyFibrant_unitTriangles (m := m) hZ'
  have hR₁ := isInjectivelyFibrant_unitResolved (m := m) hZ'
  obtain ⟨τ₂, hτ₂, hτ₂'⟩ := exists_imageTransport hR₂ h₀₀ (isImageExtensible_unitTails hZ')
  obtain ⟨Ψ, hΨ, hΨ'⟩ := exists_edgeExtension hZ hZ' hρ
  let a := resolvedValueMap Z (horEval m) ≫ Ψ
  let π := resolvedImage (projValue Z (totalEval m ⦋1⦌)) ≫
    pairedPaths ((totalHorRows Z m ≫ horEndRows Z m 0 ≫ ρ) ≫ constPaths _)
      (totalVerRows Z m ≫ Q)
  have ha : π ≫ Canon.pathDiagram.eval _ 0 = a ≫ unitTails Z m := by
    rw [Category.assoc, totalPaths_start hQ, Category.assoc, hΨ', resolvedValueMap_image_comp]
  have hend : π ≫ Canon.pathDiagram.eval _ 1 = resolvedImage _ ≫ totalEnds ρ := by
    rw [Category.assoc, pairedPaths_eval]
    simp only [Category.assoc, constPaths_eval, Category.comp_id, hQ]
  let T := movedImage τ₂ a π ha
  have hT : T ≫ unitTails Z m = resolvedImage _ ≫ totalEnds ρ :=
    (movedImage_image τ₂ hτ₂' a π ha).trans hend
  have hπ₀ : π ≫ Functor.whiskerRight (edgeTail Z m 0) (ihom Δ[1]) =
      (resolvedImage _ ≫ totalHorRows Z m ≫ horEndRows Z m 0 ≫ ρ) ≫ constPaths _ := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pairedPaths_fst _ _)).trans ?_)
    exact (Category.assoc _ _ _).symm
  have hπ₁ : π ≫ Functor.whiskerRight (edgeTail Z m 1) (ihom Δ[1]) =
      resolvedImage _ ≫ totalVerRows Z m ≫ Q :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pairedPaths_snd _ _))
  have hface : ∀ e, SameOver (unitTail Z m) k
      (π ≫ Canon.pathDiagram.eval _ 1 ≫ edgeTail Z m e) (T ≫ unitFace Z m e)
      (movedImage τ (a ≫ unitFace Z m e) (π ≫ Functor.whiskerRight (edgeTail Z m e) (ihom Δ[1]))
        (by rw [Category.assoc, whiskerRight_eval, ← Category.assoc, ha]
            simp only [Category.assoc, unitFace_tail])) := fun e ↦
    sameOver_movedImage_comp τ₂ (fun q ↦ hR₂.kanComplex_obj q) hR₁ h₀₀ h₀ hK hτ₂ hτ₂'
      (unitFace Z m e) (edgeTail Z m e) (unitFace_tail Z m e).symm τ hτ hτ' a π ha _
  have hface' : ∀ e, SameOver (unitTail Z m) k
      ((resolvedImage _ ≫ totalHorRows Z m) ≫ horEndRows Z m e ≫ ρ) (a ≫ unitFace Z m e)
      (resolvedValueMap Z (horEval m ≫ horEndEval m e) ≫ φ) := fun e ↦ by
    have h := (sameOver_edgeExtension_face hZ hZ' hφ hφ' hΨ hΨ' hK e (k := k)).precomp
      (resolvedValueMap Z (horEval m)) (resolvedValueMap_image_comp (horEval m) _)
    rw [← Category.assoc (resolvedValueMap Z (horEval m)) (resolvedValueMap Z (horEndEval m e)),
      resolvedValueMap_comp, ← Category.assoc (resolvedValueMap Z (horEval m)) Ψ] at h
    simpa only [a, totalHorRows, Category.assoc] using h
  refine ⟨T, hT, ?_, ?_, ?_⟩
  · have h₁ := hface 0
    have h₂ := hface' 0
    have e₁ : π ≫ Canon.pathDiagram.eval _ 1 ≫ edgeTail Z m 0 =
        resolvedImage _ ≫ totalHorRows Z m ≫ horEndRows Z m 0 ≫ ρ := by
      rw [← Category.assoc, hend, Category.assoc]
      exact congrArg (resolvedImage _ ≫ ·) (CartesianMonoidalCategory.lift_fst _ _)
    rw [e₁, movedImage_constPaths τ hτ _ _ _ (hπ₀.trans (congrArg (· ≫ constPaths _)
      ((Category.assoc _ _ _).symm.trans h₂.1.symm)))] at h₁
    exact h₁.trans ((congrArg (SameOver (unitTail Z m) k · _ _) (Category.assoc _ _ _)).mp h₂)
  · have h₁ := hface 1
    have h₂ := hface' 1
    have e₁ : π ≫ Canon.pathDiagram.eval _ 1 ≫ edgeTail Z m 1 =
        resolvedImage _ ≫ totalVerRows Z m ≫ verEndRows Z m 1 ≫ ρ := by
      rw [← Category.assoc, hend, Category.assoc]
      exact congrArg (resolvedImage _ ≫ ·) (CartesianMonoidalCategory.lift_snd _ _)
    have hs : (resolvedImage (projValue Z (totalEval m ⦋1⦌)) ≫ totalVerRows Z m ≫ Q) ≫
        Canon.pathDiagram.eval _ 0 =
        (resolvedImage _ ≫ totalHorRows Z m) ≫ horEndRows Z m 1 ≫ ρ := by
      rw [Category.assoc (resolvedImage _) (totalHorRows Z m), ← Category.assoc (totalHorRows Z m)
        (horEndRows Z m 1), totalHorRows_end]
      simp only [Category.assoc, hQ]
    rw [e₁, movedImage_congr τ rfl hπ₁ _ (hs.trans h₂.1.symm)] at h₁
    have hc := (sameOver_squareExtension_start hZ hZ' hφ hφ' hv hv' hK (k := k)).precomp
      (resolvedValueMap Z (verEval m))
      (ι' := (resolvedImage _ ≫ totalHorRows Z m) ≫ horEndRows Z m 1 ≫ ρ)
      (by rw [resolvedValueMap_image_comp, Category.assoc (resolvedImage _) (totalHorRows Z m),
        ← Category.assoc (totalHorRows Z m) (horEndRows Z m 1), totalHorRows_end, Category.assoc])
    rw [← Category.assoc (resolvedValueMap Z (verEval m)) (resolvedValueMap Z (verEndEval m 0)),
      resolvedValueMap_comp, ← horEval_end] at hc
    have h₃ := SameOver.movedImage τ hA hR₁ h₀ hK hτ hτ' (h₂.trans hc.symm)
      (resolvedImage _ ≫ totalVerRows Z m ≫ Q) (hs.trans h₂.1.symm) (hs.trans hc.1.symm)
    have e₂ : (resolvedImage (projValue Z (totalEval m ⦋1⦌)) ≫ totalVerRows Z m ≫ Q) ≫
        Canon.pathDiagram.eval _ 1 =
        resolvedImage _ ≫ totalVerRows Z m ≫ verEndRows Z m 1 ≫ ρ := by
      simp only [Category.assoc, hQ]
    rw [e₂] at h₃
    refine (h₁.trans h₃).trans (SameOver.of_eq h₃.2.1 ?_)
    rw [totalSquare, comp_movedImage]
    refine movedImage_congr τ (atChain_totalSquare_cell 0).symm ?_ _ _
    rw [atChain_totalSquare_path, resolvedValueMap_image_comp]
  · obtain h₁ := sameOver_movedImage_comp (p' := resolvedImage (stepEnds Z m)) (k := k ⊗ₘ k) τ₂
      (fun q ↦ hR₂.kanComplex_obj q) (isInjectivelyFibrant_resolvedEnds hZ') h₀₀ h₀₀
      (Canon.isInjectivelyFibrant_tensor hK hK) hτ₂ hτ₂' (unitLastFace Z m) (𝟙 _)
      ((Category.comp_id _).trans (unitLastFace_image Z m).symm) τ₀ hτ₀ hτ₀' a π ha
      (by rw [Category.assoc, whiskerRight_eval, ← Category.assoc, ha, Category.comp_id]
          simp only [Category.assoc, unitLastFace_image])
    have hw : π ≫ Functor.whiskerRight (𝟙 (stepCells Z m ⦋0⦌ ⊗ stepCells Z m ⦋0⦌)) (ihom Δ[1]) =
        π := (congrArg (π ≫ ·) (Functor.whiskerRight_id' (ihom Δ[1]))).trans (Category.comp_id π)
    rw [Category.comp_id (Canon.pathDiagram.eval _ 1), hend,
      movedImage_congr τ₀ rfl hw _ (by rw [ha]; simp only [Category.assoc, unitLastFace_image])] at h₁
    have h₂ := (sameOver_edgeExtension_last hZ hZ' hΨ hΨ'
      (Canon.isInjectivelyFibrant_tensor hK hK) hσ hσ' (k₂ := k ⊗ₘ k)).precomp
      (resolvedValueMap Z (horEval m)) (resolvedValueMap_image_comp (horEval m) _)
    have hs : π ≫ Canon.pathDiagram.eval _ 0 = resolvedImage _ ≫ totalHorRows Z m ≫
        lift (horEndRows Z m 0 ≫ ρ) (horEndRows Z m 1 ≫ ρ) := by
      rw [Category.assoc, totalPaths_start hQ]
    have h₃ := SameOver.movedImage τ₀ hA (isInjectivelyFibrant_resolvedEnds hZ') h₀₀
      (Canon.isInjectivelyFibrant_tensor hK hK) hτ₀ hτ₀' h₂ π (hs.trans h₂.1.symm)
      (hs.trans h₂.2.1.symm)
    rw [hend, movedImage_congr τ₀ (a' := a ≫ unitLastFace Z m) (Category.assoc _ _ _).symm rfl _
      (by rw [ha]; simp only [Category.assoc, unitLastFace_image])] at h₃
    refine (h₁.trans h₃).trans (SameOver.of_eq h₃.2.1 ?_)
    rw [totalRowValue, comp_movedImage]
    exact movedImage_congr τ₀ (resolvedValueMap_image_comp (horEval m) σ) rfl _ _

end FusionFieldTheory.CosliceTwo
