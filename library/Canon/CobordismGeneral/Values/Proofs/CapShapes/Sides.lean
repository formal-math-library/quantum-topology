import Canon.CobordismGeneral.Generation.Proofs.Configuration.CubeCorner
import Canon.CobordismGeneral.Values.Proofs.CapShapes.LastZero
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CornerEdge

/-!
# The sides of a cap as its left sides and a cube

The right short edge of the corner, times the cube of the earlier directions, is a cube of one
dimension less read in one direction more.  The sides of the cap are its left sides with that cube
attached along its boundary.

## Main definitions

* `CobordismGeneral.Values.cubeEdge`: the cube in the index of the pair.
* `CobordismGeneral.Values.cubeEdgeFace`, `cubeEdgeEnds`: it in the sides, its boundary in the
  left sides.

## Main results

* `CobordismGeneral.Values.isPushout_cubeSides`: the sides are the left sides with the cube.
-/

open CategoryTheory Simplicial Opposite Limits CobordismLow
open CobordismLow.Local (part part_mono boundary corep face pairCorner cornerLeft cornerLeft_le
  cornerSides cornerSides_le cornerBoundary_le hullBoundary avoiding)
open CobordismLow.Slices (edgeIndex edgeVertices embFace_edgeVertices_mem)
open CobordismGeneral.Slices (forgetLast)
open CobordismGeneral.Generation (prefixIndex prefixVertices cubeWith cubeWith_mono cubePairIndex
  cubeIndex boundary_cubeIndex)

noncomputable section

namespace CobordismGeneral.Values

variable {n : ℕ}

/-- The last entry of a prefixed index is that of the index. -/
theorem prefixIndex_last (p : Fin 2 → SimplexCategory) (j : ℕ) :
    prefixIndex j p (Fin.last (j + 1)) = p 1 := by
  induction j with
  | zero => rfl
  | succ j h => exact h

/-- Before the last, an edge times the cube is a cube. -/
theorem prefixIndex_edgeIndex_castSucc (j : ℕ) :
    (fun i : Fin (j + 1) ↦ prefixIndex j edgeIndex i.castSucc) = cubeIndex (j + 1) := by
  induction j with
  | zero => exact funext fun i ↦ by rw [Subsingleton.elim (α := Fin 1) i 0]; rfl
  | succ j h => exact funext (Fin.cases rfl fun i ↦ congrFun h i)

/-- The edge times the cube is the cube read in one direction more. -/
abbrev cubeEdgeCorep (n : ℕ) : corep (Local.Index.mk 1 (prefixIndex n edgeIndex)) ⟶
    forgetLast (n + 1) ⋙ corep (Local.Index.mk 1 (cubeIndex (n + 1))) :=
  initCorep (prefixIndex_edgeIndex_castSucc n)

/-- The last entry of the edge times the cube is zero. -/
theorem prefixIndex_edgeIndex_last_len :
    (prefixIndex n edgeIndex (Fin.last (n + 1))).len = 0 := by
  rw [prefixIndex_last]
  rfl

instance isIso_cubeEdgeCorep : IsIso (cubeEdgeCorep n) :=
  isIso_initCorep _ prefixIndex_edgeIndex_last_len

/-- **The right short edge times the cube**, in the index of the pair. -/
def cubeEdge (n : ℕ) : forgetLast (n + 1) ⋙ corep (Local.Index.mk 1 (cubeIndex (n + 1))) ⟶
    corep (Local.Index.mk 1 (cubePairIndex n)) :=
  inv (cubeEdgeCorep n) ≫
    Local.faceMap (prefixVertices n edgeVertices) (Function.Embedding.refl (Fin 1))

/-- The vertices of the edge times the cube are those of the map to the cube. -/
theorem exists_cubeEdge_app {d : Local.Index (n + 2)} {l : SimplexCategoryᵒᵖ}
    (z : ((forgetLast (n + 1) ⋙ corep (Local.Index.mk 1 (cubeIndex (n + 1)))).obj d).obj l) :
    ∃ g : Local.Index.mk 1 (prefixIndex n edgeIndex) ⟶ d,
      initRead (prefixIndex_edgeIndex_castSucc n) ≫ (forgetLast (n + 1)).map g = z ∧
        ((cubeEdge n).app d).app l z =
          Local.faceHom (prefixVertices n edgeVertices) (Function.Embedding.refl (Fin 1)) ≫ g :=
  ⟨((inv (cubeEdgeCorep n)).app d).app l z,
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (IsIso.inv_hom_id (cubeEdgeCorep n)) d) l) z, rfl⟩

/-- The edge pulls the left part back to the faces missing an end or the label. -/
theorem pullFaces_edgeVertices_cornerLeft :
    Local.pullFaces edgeVertices (Function.Embedding.refl (Fin 1)) cornerLeft =
      hullBoundary 1 edgeIndex := by
  rw [Local.hullBoundary_eq_avoiding]
  refine SetLike.ext fun G ↦ (Local.mem_pullFaces _ _).trans (Iff.trans
    ⟨fun h ↦ h.2, fun h ↦ ⟨embFace_edgeVertices_mem G, h⟩⟩ ?_)
  exact Local.embFace_mem_avoiding edgeVertices rfl rfl

/-- A face of the sides is in the left part or on the edge. -/
theorem cornerSides_cover {G : Local.Face 1 Local.pairIndex} (hG : G ∈ cornerSides) :
    G ∈ cornerLeft ∨ G ≤ Local.embFace edgeVertices (Function.Embedding.refl (Fin 1))
      (Local.topFace 1 edgeIndex) := by
  by_cases h : G ∈ avoiding (k := Local.pairIndex) ({2, 3} : Finset (Fin 4))
      ({1} : Finset (Fin 3))
  · exact Or.inl ⟨hG, h⟩
  obtain ⟨⟨⟨hbox, hcut⟩, -⟩, hlong⟩ := hG
  obtain ⟨hl, h23, h1⟩ := not_not.1 h
  obtain ⟨g0, g1⟩ := (by decide : ∀ (A : Finset (Fin 4)) (B : Finset (Fin 3)),
    A ⊆ {1, 2, 3} → B ⊆ {0, 1} → {2, 3} ⊆ A → {1} ⊆ B → ¬({2} ⊆ A ∧ {0} ⊆ B) →
        ¬({1, 3} ⊆ A ∧ {1} ⊆ B) → A ⊆ {2, 3} ∧ B ⊆ {1})
    (G.1 0) (G.1 1) hbox.1 hbox.2 h23 h1 (fun e ↦ hcut ⟨hl, e⟩) (fun e ↦ hlong ⟨hl, e⟩)
  refine Or.inr (Prod.le_def.2 ⟨fun i ↦ ?_, fun β _ ↦
    Finset.mem_map.2 ⟨β, Finset.mem_univ _, rfl⟩⟩)
  match i with
  | 0 =>
    exact g0.trans (by decide : ({2, 3} : Finset (Fin 4)) ⊆
      (Finset.univ : Finset (Fin 2)).map (edgeVertices 0).toEmbedding)
  | 1 =>
    exact g1.trans (by decide : ({1} : Finset (Fin 3)) ⊆
      (Finset.univ : Finset (Fin 1)).map (edgeVertices 1).toEmbedding)

/-- The edge times the cube lies in the sides. -/
theorem cubeEdge_mem {d : Local.Index (n + 2)} {l : SimplexCategoryᵒᵖ}
    (z : ((forgetLast (n + 1) ⋙ corep (Local.Index.mk 1 (cubeIndex (n + 1)))).obj d).obj l) :
    (part (cubeWith n pairCorner cornerSides)).Mem (((cubeEdge n).app d).app l z) := by
  obtain ⟨g, -, e⟩ := exists_cubeEdge_app (l := l) z
  exact (congrArg (· ∈ cubeWith n pairCorner cornerSides) ((congrArg (face (d := d)) e).trans
    (Local.face_faceHom_comp (d := d) _ _ g))).mpr
      (Generation.embFace_prefixVertices_mem _ _ (cornerSides_le.trans cornerBoundary_le)
        (embFace_edgeVertices_mem _) _)

/-- A map to the cube lies in the left sides exactly when it is in the boundary. -/
theorem cubeEdge_mem_left_iff {d : Local.Index (n + 2)} {l : SimplexCategoryᵒᵖ}
    (z : ((forgetLast (n + 1) ⋙ corep (Local.Index.mk 1 (cubeIndex (n + 1)))).obj d).obj l) :
    (part (cubeWith n pairCorner cornerLeft)).Mem (((cubeEdge n).app d).app l z) ↔
      face (d := (forgetLast (n + 1)).obj d) z ∈ boundary 1 (cubeIndex (n + 1)) := by
  obtain ⟨g, hg, e⟩ := exists_cubeEdge_app (l := l) z
  refine (iff_of_eq (congrArg (· ∈ cubeWith n pairCorner cornerLeft)
    ((congrArg (face (d := d)) e).trans (Local.face_faceHom_comp (d := d) _ _ g)))).trans
      ((Local.mem_pullFaces _ _).symm.trans ?_)
  rw [Generation.pullFaces_cubeWith_eq edgeVertices _ (cornerSides_le.trans cornerBoundary_le)
    (embFace_edgeVertices_mem _) pullFaces_edgeVertices_cornerLeft, boundary_cubeIndex, ← hg]
  exact face_mem_hullBoundary_initRead_iff _ prefixIndex_edgeIndex_last_len g

/-- The edge times the cube, in the sides. -/
def cubeEdgeFace (n : ℕ) : forgetLast (n + 1) ⋙ corep (Local.Index.mk 1 (cubeIndex (n + 1))) ⟶
    (part (cubeWith n pairCorner cornerSides)).toDiagram :=
  Local.Sub.lift (cubeEdge n) _ fun z ↦ cubeEdge_mem z

/-- The boundary of the edge times the cube, in the left sides. -/
def cubeEdgeEnds (n : ℕ) :
    forgetLast (n + 1) ⋙ (part (boundary 1 (cubeIndex (n + 1)))).toDiagram ⟶
      (part (cubeWith n pairCorner cornerLeft)).toDiagram :=
  Local.Sub.lift (Functor.whiskerLeft (forgetLast (n + 1))
    (part (boundary 1 (cubeIndex (n + 1)))).ι ≫ cubeEdge n) _ fun z ↦
      (cubeEdge_mem_left_iff z.1).2 z.2

/-- **The sides are the left sides with a cube attached along its boundary.** -/
theorem isPushout_cubeSides :
    IsPushout (cubeEdgeEnds n) (Functor.whiskerLeft (forgetLast (n + 1))
        (part (boundary 1 (cubeIndex (n + 1)))).ι)
      (Local.Sub.homOfLE (part_mono (cubeWith_mono n cornerLeft_le))) (cubeEdgeFace n) := by
  let φ := cubeEdge n
  have hinj : ∀ {d : Local.Index (n + 2)} {l : SimplexCategoryᵒᵖ},
      Function.Injective ((φ.app d).app l) := fun {d l} y y' e ↦
    (mono_iff_injective (((inv (cubeEdgeCorep n)).app d).app l)).1 inferInstance
      (Local.faceHom_comp_injective (d := d) _ _ e)
  have sq := Local.Sub.isPushout_attach φ (part_mono (cubeWith_mono n (t := pairCorner)
    cornerLeft_le)) (fun z ↦ cubeEdge_mem z) (fun {d l} z hz ↦ ?_)
    (fun {d l} y y' _ _ e ↦ hinj e)
  · let k : forgetLast (n + 1) ⋙ (part (boundary 1 (cubeIndex (n + 1)))).toDiagram ⟶
        (Local.Sub.preimage φ (part (cubeWith n pairCorner cornerLeft))).toDiagram :=
      Local.Sub.lift (Functor.whiskerLeft (forgetLast (n + 1))
        (part (boundary 1 (cubeIndex (n + 1)))).ι) _ fun z ↦ (cubeEdge_mem_left_iff z.1).2 z.2
    have : IsIso k := Local.Sub.isIso_lift _ _ _ (fun {d l} ↦ Subtype.val_injective)
      fun {d l} z hz ↦ ⟨⟨z, (cubeEdge_mem_left_iff z).1 hz⟩, rfl⟩
    exact sq.of_iso (asIso k).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by rw [Iso.symm_hom, Iso.refl_hom, Category.comp_id, asIso_inv, IsIso.eq_inv_comp]; rfl)
      (by rw [Iso.symm_hom, Iso.refl_hom, Category.comp_id, asIso_inv, IsIso.eq_inv_comp]; rfl)
      (by simp) (by rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]; rfl)
  · refine (Generation.cubeWith_cover edgeVertices _ (fun G hG ↦ cornerSides_cover hG) _ hz).imp
      id fun hle ↦ ?_
    obtain ⟨g, hg⟩ := Local.exists_faceHom_comp (d := d)
      (prefixVertices n edgeVertices) (Function.Embedding.refl (Fin 1)) (f := z) hle
    refine ⟨((cubeEdgeCorep n).app d).app l g, Eq.trans ?_ hg⟩
    exact congrArg (((Local.faceMap (prefixVertices n edgeVertices)
      (Function.Embedding.refl (Fin 1))).app d).app l)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
        (IsIso.hom_inv_id (cubeEdgeCorep n)) d) l) g)

end CobordismGeneral.Values
