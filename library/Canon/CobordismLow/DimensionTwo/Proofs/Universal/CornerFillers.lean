import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CornerUnit
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.PairExtension

/-!
# Fillers of the corner

Maps out of the corner over a map out of its boundary are the fillers of the square, so their
components are the cells between the pinned bottom and long edge.  The long edge is forced: the
boundary is local over the sides.

## Main results

* `CobordismLow.DimensionTwo.DualPart.exists_bijective_cornerFillers`
* `CobordismLow.Local.isLocal_part_of_noLabels`
* `CobordismLow.DimensionTwo.DualPart.isLocal_cornerSides_le`
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherCat.Bridge HomotopicalAlgebra
open SSet.modelCategoryQuillen
open Canon (mapSpace)

namespace CobordismLow.Local

/-- Adding faces without labels is local. -/
theorem isLocal_part_of_noLabels {N r : ℕ} {k : Fin N → SimplexCategory}
    {s t : LowerSet (Face r k)} (hle : s ≤ t)
    (h : ∀ G ∈ t, G ∉ s → (∀ i, (G.1 i).Nonempty) → G.2 = ∅) :
    IsLocal (Sub.homOfLE (part_mono hle)) :=
  isLocal_part_of_boundary hle fun G hG hGs hne =>
    isLocal_boundary (by rw [h G hG hGs hne, Finset.card_empty]; decide) _

end CobordismLow.Local

namespace CobordismLow.DimensionTwo.DualPart

variable {Z : Local.Diagram 2}

/-- The restriction of maps out of the corner to the left sides. -/
noncomputable abbrev cornerLeftMap (Z : Local.Diagram 2) :
    mapSpace (Local.part Local.pairCorner).toDiagram Z ⟶
      mapSpace (Local.part Local.cornerLeft).toDiagram Z :=
  mapSpace.precomp (Local.Sub.homOfLE (Local.part_mono
    ((Local.cornerLeft_le.trans Local.cornerSides_le).trans Local.cornerBoundary_le))) Z

/-- The restriction of maps out of the corner to its boundary. -/
noncomputable abbrev cornerBoundaryMap (Z : Local.Diagram 2) :
    mapSpace (Local.part Local.pairCorner).toDiagram Z ⟶
      mapSpace (Local.part Local.cornerBoundary).toDiagram Z :=
  mapSpace.precomp (Local.Sub.homOfLE (Local.part_mono Local.cornerBoundary_le)) Z

/-- A face of the corner which misses a vertex of its square lies in the boundary. -/
theorem pairFace_mem_cornerBoundary {a b : ℕ} {α : ⦋a⦌ ⟶ ⦋3⦌} {β : ⦋b⦌ ⟶ ⦋2⦌}
    (h₀ : ∀ x, α.toOrderHom x ≠ 0) (h₁ : ∀ x, β.toOrderHom x ≠ 2)
    (h₂ : (∀ x, α.toOrderHom x ≠ 2) ∨ ∀ x, β.toOrderHom x ≠ 0)
    (h₃ : ((∀ x, α.toOrderHom x ≠ 1) ∨ ∀ x, α.toOrderHom x ≠ 3) ∨
      (∀ x, β.toOrderHom x ≠ 0) ∨ ∀ x, β.toOrderHom x ≠ 1) :
    Local.face (d := Local.Index.mk 1 (cellIndex a b)) (pairFace α β) ∈ Local.cornerBoundary := by
  refine ⟨pairFace_mem_corner h₀ h₁ h₂, fun ⟨_, hs, ht⟩ => ?_⟩
  rcases h₃ with (h | h) | h | h
  all_goals
    first
      | (obtain ⟨q, -, hq⟩ := Finset.mem_image.1 (hs (Finset.mem_insert_self _ _)); exact h q hq)
      | (obtain ⟨q, -, hq⟩ := Finset.mem_image.1
          (hs (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))); exact h q hq)
      | (obtain ⟨q, -, hq⟩ := Finset.mem_image.1 (ht (Finset.mem_insert_self _ _)); exact h q hq)
      | (obtain ⟨q, -, hq⟩ := Finset.mem_image.1
          (ht (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))); exact h q hq)

/-- The triangle on the top of a map out of the boundary of the corner. -/
noncomputable def boundaryTop (β : (mapSpace (Local.part Local.cornerBoundary).toDiagram Z) _⦋0⦌) :
    levelPoint (diagramCells Z) 2 :=
  cellValue β (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
    (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)
    (pairFace_mem_cornerBoundary (by decide) (by decide) (Or.inr (by decide))
      (Or.inr (Or.inl (by decide))))

/-- The vertices of the triangle on the top of the corner. -/
def topVertices : ∀ i : Fin 2,
    Fin ((cellIndex 2 0 i).len + 1) ↪o Fin ((Local.pairIndex i).len + 1) := fun i => match i with
  | 0 => OrderEmbedding.ofStrictMono (β := Fin 4) (![1, 2, 3] : Fin 3 → Fin 4)
      fun i j => by revert i j; decide
  | 1 => OrderEmbedding.ofStrictMono (β := Fin 3) (fun _ : Fin 1 => (1 : Fin 3))
      fun i j => by revert i j; decide

/-- The triangle on the top lies in the boundary of the corner. -/
theorem topVertices_mem_cornerBoundary :
    Local.embFace topVertices (Function.Embedding.refl (Fin 1))
      (Local.topFace 1 (cellIndex 2 0)) ∈ Local.cornerBoundary := by
  have e₀ : (Finset.univ : Finset (Fin 3)).map (topVertices 0).toEmbedding =
      ({1, 2, 3} : Finset (Fin 4)) := rfl
  have e₁ : (Finset.univ : Finset (Fin 1)).map (topVertices 1).toEmbedding =
      ({1} : Finset (Fin 3)) := rfl
  exact ⟨⟨⟨e₀.subset, e₁.subset.trans (by decide : ({1} : Finset (Fin 3)) ⊆ {0, 1})⟩,
    fun h => (by decide : ¬ ({0} : Finset (Fin 3)) ⊆ {1}) (h.2.2.trans e₁.subset)⟩,
    fun h => (by decide : ¬ ({0, 1} : Finset (Fin 3)) ⊆ {1}) (h.2.2.trans e₁.subset)⟩

/-- A face of the boundary outside the left sides lies in the triangle on the top. -/
theorem le_topVertices {G : Local.Face 1 Local.pairIndex} (hG : G ∈ Local.cornerBoundary)
    (hG' : G ∉ Local.cornerLeft) : G ≤ Local.embFace topVertices (Function.Embedding.refl (Fin 1))
      (Local.topFace 1 (cellIndex 2 0)) := by
  obtain ⟨⟨⟨hs, ht⟩, hc⟩, hb⟩ := hG
  have h0 : (0 : Fin 3) ∉ G.1 1 := fun h0 => by
    refine hG' ⟨⟨⟨⟨⟨hs, ht⟩, hc⟩, hb⟩, fun h' => ?_⟩, fun h' => ?_⟩
    · exact hb ⟨h'.1, h'.2.1, Finset.insert_subset h0 h'.2.2⟩
    · exact hc ⟨h'.1, Finset.singleton_subset_iff.2 (h'.2.1 (Finset.mem_insert_self _ _)),
        Finset.singleton_subset_iff.2 h0⟩
  refine ⟨fun i x hx => ?_, fun γ _ => Finset.mem_map.2 ⟨γ, Finset.mem_univ _, rfl⟩⟩
  match i, x, hx with
  | 0, x, hx =>
    rcases (by decide : ∀ y : Fin 4, y ∈ ({1, 2, 3} : Finset (Fin 4)) → y = 1 ∨ y = 2 ∨ y = 3)
      x (hs hx) with rfl | rfl | rfl
    exacts [Finset.mem_map.2 ⟨(0 : Fin 3), Finset.mem_univ _, rfl⟩,
      Finset.mem_map.2 ⟨(1 : Fin 3), Finset.mem_univ _, rfl⟩,
      Finset.mem_map.2 ⟨(2 : Fin 3), Finset.mem_univ _, rfl⟩]
  | 1, x, hx =>
    rcases (by decide : ∀ y : Fin 3, y ∈ ({0, 1} : Finset (Fin 3)) → y = 0 ∨ y = 1)
      x (ht hx) with rfl | rfl
    exacts [absurd hx h0, Finset.mem_map.2 ⟨(0 : Fin 1), Finset.mem_univ _, rfl⟩]

/-- **The long edge is forced.**  Attaching the triangle on the top to the short edges and the other
sides of the corner is local. -/
theorem isLocal_cornerSides_le :
    Local.IsLocal (Local.Sub.homOfLE (Local.part_mono Local.cornerSides_le)) := by
  refine Local.isLocal_part_attach topVertices (Function.Embedding.refl (Fin 1))
    Local.cornerSides_le topVertices_mem_cornerBoundary
    (fun G hG => Classical.byCases Or.inl fun h =>
      Or.inr (le_topVertices hG fun h' => h (Local.cornerLeft_le h'))) ?_
  have e : Local.part (Local.pullFaces topVertices (Function.Embedding.refl (Fin 1))
      Local.cornerSides) = Local.part (Local.hullBoundary 1 (cellIndex 2 0)) := by
    refine Local.part_congr fun G hne => ⟨fun hG e => hG.2 ⟨?_, ?_, ?_⟩, fun hG =>
      ⟨Local.cornerBoundary.lower (Local.embFace_mono _ _ (Local.le_topFace G))
        topVertices_mem_cornerBoundary, fun ⟨hl, hs, _⟩ => hG ⟨fun i => ?_, ?_⟩⟩⟩
    · exact Finset.mem_map.2 ⟨(0 : Fin 1), e.2 ▸ Finset.mem_univ _, rfl⟩
    · exact Finset.insert_subset (Finset.mem_map.2 ⟨_, (e.1 0).1, rfl⟩)
        (Finset.singleton_subset_iff.2 (Finset.mem_map.2 ⟨_, (e.1 0).2, rfl⟩))
    · exact Finset.singleton_subset_iff.2 (Finset.mem_map.2 ⟨_, (e.1 1).1, rfl⟩)
    · match i with
      | 0 =>
        obtain ⟨x, hx, hx'⟩ := Finset.mem_map.1 (hs (Finset.mem_insert_self _ _))
        obtain ⟨y, hy, hy'⟩ := Finset.mem_map.1
          (hs (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        have key : ∀ x y : Fin 3, (![1, 2, 3] : Fin 3 → Fin 4) x = 1 →
            (![1, 2, 3] : Fin 3 → Fin 4) y = 3 → x = 0 ∧ y = 2 := by decide
        obtain ⟨rfl, rfl⟩ := key x y hx' hy'
        exact ⟨hx, hy⟩
      | 1 =>
        obtain ⟨x, hx⟩ := hne 1
        exact ⟨Subsingleton.elim (α := Fin 1) x 0 ▸ hx,
          Subsingleton.elim (α := Fin 1) x (Fin.last _) ▸ hx⟩
    · obtain ⟨x, hx, -⟩ := Finset.mem_map.1 hl
      exact Finset.eq_univ_of_forall fun y => Subsingleton.elim (α := Fin 1) x y ▸ hx
  rw [e]
  exact Local.isLocal_hullBoundary fun _ => ⟨0, le_refl 2⟩

/-- **Fillers of the corner.**  Over a map out of the boundary with pinned sides, the components of
maps out of the corner are the cells from the pinned bottom to the pinned long edge. -/
theorem exists_bijective_cornerFillers (hF : Canon.IsInjectivelyFibrant Z)
    (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
    (β : (mapSpace (Local.part Local.cornerBoundary).toDiagram Z) _⦋0⦌)
    {L : levelPoint (pinned (diagramCells Z)) 2} {P : levelPoint (pinned (diagramCells Z)) 1}
    {c : Fin 2 → ((pinned (diagramCells Z) _⦋0⦌) _⦋1⦌) _⦋0⦌}
    (hL : mapPoint (pinnedι (diagramCells Z)) L = boundaryTop β)
    (hP : mapPoint (pinnedι (diagramCells Z)) P = cellValue β
      (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)
      (pairFace_mem_cornerBoundary (by decide) (by decide) (Or.inl (by decide))
        (Or.inr (Or.inr (by decide)))))
    (hc : ∀ i : Fin 2, (((pinnedι (diagramCells Z)).app (op ⦋0⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) (c i) =
      cellValue β (SimplexCategory.const ⦋0⦌ ⦋3⦌ (![1, 3] i)) (SimplexCategory.δ (2 : Fin 3))
        (pairFace_mem_cornerBoundary (by fin_cases i <;> decide) (by decide)
          (Or.inl (by fin_cases i <;> decide))
          (Or.inl (by fin_cases i; exacts [Or.inr (by decide), Or.inl (by decide)]))))
    (hbottom : ∀ i : Fin 2, Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) P =
      ((pinned (diagramCells Z) _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) (c i))
    (htop : ∀ i : Fin 2, Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (![0, 2] i)) L =
      ((pinned (diagramCells Z) _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌)
        (c i)) :
    ∃ θ : SSet.π₀ (pullback (cornerBoundaryMap Z) (SSet.const (X := Δ[0]) β) : SSet.{0}) →
        (isPinned_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
          (isSegalSpace_cells_column hZ (1 : ℕ))).Cell (edgeOf (pinned (diagramCells Z)) P 0 1)
            (edgeOf (pinned (diagramCells Z)) L 0 2), Function.Bijective θ ∧
      ∀ z (k : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌) _⦋0⦌)
        (_ : (((pinnedι (diagramCells Z)).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) k =
          cornerBox ((pullback.fst (cornerBoundaryMap Z) _).app _ z))
        (_ : ∀ i, (Bridge.vertexApp (pinned (diagramCells Z)) (op ⦋1⦌) (op ⦋1⦌) i).app (op ⦋0⦌) k =
          c i)
        (_ : edgeSource (pinned (diagramCells Z) _⦋1⦌) k = edgeOf (pinned (diagramCells Z)) P 0 1)
        (_ : edgeTarget (pinned (diagramCells Z) _⦋1⦌) k = edgeOf (pinned (diagramCells Z)) L 0 2),
        HoPoint.arrow (θ (SSet.π₀.mk z)) = HoArrow.ofEdge k := by
  obtain ⟨w, e, hw, he, sq⟩ := Local.exists_isPushout_pairCorner
  have hγ : ∀ x, Local.cornerVertices 0 x =
      (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)).toOrderHom x := fun x => match x with
    | (0 : Fin 2) => rfl
    | (1 : Fin 2) => rfl
  have hδ : ∀ x, Local.cornerVertices 1 x = (SimplexCategory.δ (2 : Fin 3)).toOrderHom x :=
    fun x => match x with
    | (0 : Fin 2) => rfl
    | (1 : Fin 2) => rfl
  let p : Fin 2 → levelPoint (pinned (diagramCells Z)) 1 :=
    ![edgeOf (pinned (diagramCells Z)) P 0 1, edgeOf (pinned (diagramCells Z)) L 0 2]
  have hmp : ∀ i : Fin 2, Local.face (d := Local.Index.mk 1 (cellIndex 1 0))
      (pairFace (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ ((![0, 1] : Fin 2 → Fin 3) i))) ∈ Local.cornerBoundary :=
    fun i => by
      fin_cases i
      exacts [pairFace_mem_cornerBoundary (by decide) (by decide) (Or.inl (by decide))
          (Or.inr (Or.inr (by decide))),
        pairFace_mem_cornerBoundary (by decide) (by decide) (Or.inr (by decide))
          (Or.inr (Or.inl (by decide)))]
  have hedge : ∀ i : Fin 2, ![(SimplexCategory.mkOfLe (n := 1) 0 1 (by decide) ≫
        SimplexCategory.mkOfLe (n := 3) 1 3 (by decide) : ⦋1⦌ ⟶ ⦋3⦌),
      SimplexCategory.mkOfLe (n := 2) 0 2 (by decide) ≫
        SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide)] i =
      SimplexCategory.mkOfLe (n := 3) 1 3 (by decide) := by decide
  have hp : ∀ i, mapPoint (pinnedι (diagramCells Z)) (p i) = cellValue β
      (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
      (SimplexCategory.const ⦋0⦌ ⦋2⦌ ((![0, 1] : Fin 2 → Fin 3) i)) (hmp i) := fun i => by
    fin_cases i
    · refine (IsPinned.mapPoint_edgeOf _ _ _ _).trans ((congrArg (edgeOf _ · 0 1) hP).trans ?_)
      exact (map_fst_cellValue (h' := (congrArg (fun t => Local.face
          (d := Local.Index.mk 1 (cellIndex 1 0)) (pairFace t _) ∈ Local.cornerBoundary)
          (hedge 0)).mpr (hmp 0)) _ _).trans
        (cellValue_congr _ (hedge 0) rfl)
    · refine (IsPinned.mapPoint_edgeOf _ _ _ _).trans ((congrArg (edgeOf _ · 0 2) hL).trans ?_)
      exact (map_fst_cellValue (h' := (congrArg (fun t => Local.face
          (d := Local.Index.mk 1 (cellIndex 1 0)) (pairFace t _) ∈ Local.cornerBoundary)
          (hedge 1)).mpr (hmp 1)) _ _).trans
        (cellValue_congr _ (hedge 1) rfl)
  have hcorner : ∀ i j, Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) (p i) =
      ((pinned (diagramCells Z) _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌)
        (c j) := fun i j => by
    fin_cases i
    · refine Eq.trans ?_ (hbottom j)
      exact IsPinned.levelMap_levelMap (by revert j; decide) _
    · refine Eq.trans ?_ (htop j)
      exact IsPinned.levelMap_levelMap (by revert j; decide) _
  obtain ⟨θ, hθ, hθ'⟩ := exists_bijective_boxFillers hF hZ (t := Local.cornerBoundary)
    (le_refl Local.pairCorner) hw he hγ hδ β (ends := ![1, 3]) (levels := ![0, 1]) (by decide)
    (by decide) c p (hmc := fun i => pairFace_mem_cornerBoundary (by fin_cases i <;> decide)
      (by decide) (Or.inl (by fin_cases i <;> decide))
      (Or.inl (by fin_cases i; exacts [Or.inr (by decide), Or.inl (by decide)]))) (hmp := hmp)
    hc hp hcorner
  obtain ⟨r, hr, hr'⟩ := Local.exists_isWeakEquivalence_fibre_of_attached hF sq (𝟙 _)
    (by rw [Canon.mapSpace.precomp_id]; exact Canon.IsWeakEquivalence.of_isIso _) (SSet.const β)
  let k := (pullback.congrHom (show cornerBoundaryMap Z = mapSpace.precomp (_ ≫ 𝟙 _) Z by
      rw [Category.comp_id]) rfl).hom ≫ r ≫
    (pullback.congrHom (rfl : mapSpace.precomp (Local.part (Local.boundary 1 Local.unitIndex)).ι Z =
      _) (SSet.const_comp β (mapSpace.precomp w Z))).hom
  have hk : Canon.IsWeakEquivalence k :=
    (Canon.IsWeakEquivalence.of_isIso _).comp (hr.comp (Canon.IsWeakEquivalence.of_isIso _))
  have ek : k ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ mapSpace.precomp (e ≫ Local.Sub.homOfLE (Local.part_mono le_rfl)) Z := by
    dsimp [k, pullback.map]
    erw [Category.assoc, Category.assoc, pullback.lift_fst, hr', pullback.lift_fst_assoc]
    rfl
  refine ⟨θ ∘ SSet.mapπ₀ k, hθ.comp hk.bijective_mapπ₀, fun z l hl hlc hs ht => ?_⟩
  refine (congrArg (fun t => HoPoint.arrow (θ t)) (SSet.mapπ₀_mk k z)).trans ?_
  exact hθ' _ ((pullback.fst (cornerBoundaryMap Z) _).app _ z) _ l
    (ConcreteCategory.congr_hom (NatTrans.congr_app ek (op ⦋0⦌)) z) hl hlc hs ht

end CobordismLow.DimensionTwo.DualPart
