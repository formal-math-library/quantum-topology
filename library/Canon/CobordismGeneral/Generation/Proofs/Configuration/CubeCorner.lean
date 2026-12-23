import Canon.CobordismGeneral.Generation.Proofs.Configuration.CubePair
import Canon.CobordismLow.DimensionTwo.Proofs.Generation.PairCorner

/-!
# The corner of a cancelling pair in any dimension

The corner of a cancelling pair, times the cube of the earlier directions, is the part of the old
data in which the cap is seen. Its boundary is the boundary of the corner times the cube, with all
faces of the corner which miss an end of the cube, and the whole is the cobase change of the
boundary of the unit cell along the square of the corner.

## Main definitions

* `CobordismGeneral.Generation.cubeCorner`, `cubeCornerBoundary`, `cornerCube`.

## Main results

* `CobordismGeneral.Generation.exists_isPushout_cubeCorner`: the corner is its square attached.
-/

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace CobordismGeneral.Generation

open CobordismLow CobordismLow.Local

variable (j : ℕ)

/-- The corner, over all of the cube. -/
def cubeCorner : LowerSet (Face 1 (cubePairIndex j)) :=
  cubeFaces j pairCorner

/-- The corner without the cube times its square. -/
def cubeCornerBoundary : LowerSet (Face 1 (cubePairIndex j)) :=
  cubeWith j pairCorner cornerBoundary

/-- The boundary is part of the corner. -/
theorem cubeCornerBoundary_le : cubeCornerBoundary j ≤ cubeCorner j :=
  cubeWith_le j _ _

/-- The corner is part of the old data of a pair. -/
theorem cubeCorner_le_old : cubeCorner j ≤ cubeOld j :=
  fun _ h ↦ cubeFaces_le_cubeWith j (inf_le_left.trans pairCell_le) (pairCorner_le_old h)

/-- The corner is part of the configuration. -/
theorem cubeCorner_le_region : cubeCorner j ≤ cubeRegion j :=
  (cubeCorner_le_old j).trans ((cubeOld_le j).trans (cubeCell_le j))

/-- The cube times the square of the corner. -/
def cornerCube :
    corep (Index.mk 1 (cubeIndex (j + 2))) ⟶ corep (Index.mk 1 (cubePairIndex j)) :=
  faceMap (cubeBox j cornerVertices) (Function.Embedding.refl (Fin 1))

/-- The square of the corner lies in the corner. -/
theorem cornerVertices_mem_pairCorner :
    embFace (q := Local.unitIndex) cornerVertices (Function.Embedding.refl (Fin 1))
      (topFace 1 Local.unitIndex) ∈ pairCorner := by
  have e₀ : (Finset.univ : Finset (Fin 2)).map (cornerVertices 0).toEmbedding =
      ({1, 3} : Finset (Fin 4)) := rfl
  have e₁ : (Finset.univ : Finset (Fin 2)).map (cornerVertices 1).toEmbedding =
      ({0, 1} : Finset (Fin 3)) := rfl
  exact ⟨⟨e₀.subset.trans (by decide : ({1, 3} : Finset (Fin 4)) ⊆ {1, 2, 3}), e₁.subset⟩,
    fun h ↦ (by decide : ¬({2} : Finset (Fin 4)) ⊆ {1, 3}) (h.2.1.trans e₀.subset)⟩

/-- The faces of the corner with the square lie below it. -/
theorem le_cornerVertices {G : Face 1 pairIndex} (hG : G ∈ pairCorner)
    (hn : G ∉ avoiding (k := pairIndex) ({1, 3} : Finset (Fin 4)) ({0, 1} : Finset (Fin 3))) :
    G ≤ embFace (q := Local.unitIndex) cornerVertices (Function.Embedding.refl (Fin 1))
      (topFace 1 Local.unitIndex) := by
  obtain ⟨hl, h13, h01⟩ := not_not.1 hn
  have key := (by decide : ∀ (A : Finset (Fin 4)) (B : Finset (Fin 3)), {0, 1} ⊆ B →
    A ⊆ {1, 2, 3} → ¬({2} ⊆ A ∧ {0} ⊆ B) → A ⊆ {1, 3})
    (G.1 0) (G.1 1) h01 hG.1.1 fun h ↦ hG.2 ⟨hl, h⟩
  refine Prod.le_def.2 ⟨fun i ↦ ?_, fun β _ ↦ Finset.mem_map.2 ⟨β, Finset.mem_univ _, rfl⟩⟩
  match i with
  | 0 => exact key
  | 1 => exact hG.1.2

/-- **The corner attached**: it is the cobase change of the boundary of the unit cell along the
cube times its square. -/
theorem exists_isPushout_cubeCorner :
    ∃ (w : (part (boundary 1 (cubeIndex (j + 2)))).toDiagram ⟶
        (part (cubeCornerBoundary j)).toDiagram)
      (c : corep (Index.mk 1 (cubeIndex (j + 2))) ⟶ (part (cubeCorner j)).toDiagram),
      w ≫ (part (cubeCornerBoundary j)).ι =
          (part (boundary 1 (cubeIndex (j + 2)))).ι ≫ cornerCube j ∧
        c ≫ (part (cubeCorner j)).ι = cornerCube j ∧
          IsPushout w (part (boundary 1 (cubeIndex (j + 2)))).ι
            (Sub.homOfLE (part_mono (cubeCornerBoundary_le j))) c := by
  have key : ∀ (U : LowerSet (Face 1 (cubePairIndex j))) (hU : cubeCornerBoundary j ≤ U),
      U = cubeWith j pairCorner pairCorner →
      ∃ (w : (part (boundary 1 (cubeIndex (j + 2)))).toDiagram ⟶
          (part (cubeCornerBoundary j)).toDiagram)
        (c : corep (Index.mk 1 (cubeIndex (j + 2))) ⟶ (part U).toDiagram),
        w ≫ (part (cubeCornerBoundary j)).ι =
            (part (boundary 1 (cubeIndex (j + 2)))).ι ≫ cornerCube j ∧
          c ≫ (part U).ι = cornerCube j ∧
            IsPushout w (part (boundary 1 (cubeIndex (j + 2)))).ι
              (Sub.homOfLE (part_mono hU)) c := by
    rintro U hU rfl
    rw [boundary_cubeIndex]
    refine exists_isPushout_cubeBox cornerVertices _ le_rfl cornerBoundary_le
      cornerVertices_mem_pairCorner (SetLike.ext fun G ↦ ?_) fun G hG ↦ ?_
    · rw [mem_pullFaces, hullBoundary_eq_avoiding]
      exact Iff.trans ⟨fun h ↦ h.2, fun h ↦ ⟨embFace_mem cornerVertices_mem_pairCorner G, h⟩⟩
        (embFace_mem_avoiding (q := Local.unitIndex) cornerVertices (G := G)
          (a := ({1, 3} : Finset (Fin 4))) (b := ({0, 1} : Finset (Fin 3))) (by rfl) (by rfl))
    · by_cases h : G ∈ avoiding (k := pairIndex) ({1, 3} : Finset (Fin 4))
          ({0, 1} : Finset (Fin 3))
      · exact Or.inl ⟨hG, h⟩
      · exact Or.inr (le_cornerVertices hG h)
  exact key _ (cubeCornerBoundary_le j) (cubeWith_self j _).symm

end CobordismGeneral.Generation
