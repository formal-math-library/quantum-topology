import Canon.CobordismLow.DimensionOne.Proofs.Pairing.CellSteps
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.OuterCell

/-!
# The points and edges of the cell of the universal property

The cell of the universal property has the point at the start, the edge before the apex and the
folded triangle; its base has the point and the folded edge at the vertex `1` and the strand,
which the collapse onto the pairing datum sends to the point, the edge and a degeneracy.

## Main definitions

* `CobordismLow.DimensionOne.startPoint`, `cellBottom`, `cellTriangle`: in the start and the cell.
* `CobordismLow.DimensionOne.basePoint`, `baseEdge`, `baseStrand`: in the base.
* `CobordismLow.DimensionOne.childAttach`, `foldedAttach`: the attaching maps of the two edges.

## Main results

* The composites of these with the maps of indices, and with the collapse.
-/

open CategoryTheory Simplicial Opposite HigherCat

namespace CobordismLow.DimensionOne

open Local

/-- Maps of indices are equal when their maps of labels and of vertices are. -/
theorem indexHom_ext {r k : ℕ} {d : Index} {f g : Index.mk r k ⟶ d} (h₁ : f.1 = g.1)
    (h₂ : ∀ x, vertexMap f x = vertexMap g x) : f = g := by
  refine Prod.ext h₁ (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
  obtain rfl : i = 0 := Fin.fin_one_eq_zero i
  exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h₂))

/-- The inert map keeping one label is a map of vertices followed by the Segal morphism. -/
theorem faceHom_singleLabel_eq_comp {r k q : ℕ} (v : Fin (q + 1) ↪o Fin (k + 1)) (β : Fin r) :
    faceHom v (singleLabel β) =
      vertexIndex r (SimplexCategory.mkHom v.toOrderHom) ≫ segalIndex r q β :=
  indexHom_ext ((congrArg Prod.fst (faceHom_singleLabel (k := q) β)).trans
    (Category.id_comp _).symm) fun _ ↦ rfl

/-- The vertices before the apex, as a map of ordinals. -/
abbrev bottomHom : (⦋1⦌ : SimplexCategory) ⟶ ⦋1 + 1⦌ :=
  SimplexCategory.mkHom bottomEmb.toOrderHom

/-- The map of the part before the apex is a map of vertices. -/
theorem bottomFace_eq : bottomFace = corepMap (vertexIndex 2 bottomHom) :=
  congrArg corepMap (faceHom_refl _ _ fun _ ↦ rfl)

/-- The point at the start. -/
noncomputable def startPoint : corep (Index.mk 2 0) ⟶ startPart.toDiagram :=
  Sub.lift (faceMap (pointEmb (0 : Fin (1 + 1 + 1))) (Function.Embedding.refl (Fin 2))) startPart
    fun {d _} z ↦ Or.inr (subset_singleton_of_pointEmb (d := d) _ _ z)

/-- The point of the base. -/
noncomputable def basePoint : corep (Index.mk 2 0) ⟶ (outerBase 1).toDiagram :=
  Sub.lift (faceMap (pointEmb (1 : Fin (1 + 1 + 1))) (Function.Embedding.refl (Fin 2)))
      (outerBase 1)
    fun {d _} z ↦ by
      have h : ∀ i ∈ (face (d := d)
          (faceHom (pointEmb (1 : Fin (1 + 1 + 1))) (Function.Embedding.refl (Fin 2)) ≫ z)).1,
          i = 1 := fun i hi ↦
        Finset.mem_singleton.1 (subset_singleton_of_pointEmb (d := d) _ _ z hi)
      exact mem_outerBase.2 ⟨isOuter_of_notMem fun hl ↦ absurd (h _ hl) (by decide),
        Or.inr fun h0 ↦ absurd (h _ h0) (by decide)⟩

/-- The folded edge of the base. -/
def baseEdge : corep (Index.mk 1 1) ⟶ (outerBase 1).toDiagram :=
  Sub.lift (foldPull (pointEmb (1 : Fin (1 + 1)))) (outerBase 1) fun y ↦
    mem_outerBase.2 ⟨isOuter_foldPull _ y, Or.inr fun h ↦ by
      obtain ⟨j, -, hj⟩ := (mem_face_foldPull _ y _).1 h
      revert hj
      fin_cases j <;> decide⟩

/-- The strand of the base. -/
noncomputable def baseStrand : corep (Index.mk 1 1) ⟶ (outerBase 1).toDiagram :=
  Sub.lift (faceMap bottomEmb (singleLabel (0 : Fin 2))) (outerBase 1) fun {d _} y ↦ by
    have e := face_faceHom_comp (d := d) bottomEmb (singleLabel (0 : Fin 2)) y
    refine mem_outerBase.2 ⟨isOuter_of_notMem ((congrArg (Fin.last (1 + 1) ∉ ·)
      (congrArg Prod.fst e)).mpr (last_notMem_map_bottomEmb _)), Or.inl fun h ↦ ?_⟩
    obtain ⟨i, -, hi⟩ := Finset.mem_map.1 ((congrArg ((1 : Fin 2) ∈ ·.2) e).mp h)
    exact absurd hi (show ¬ ((0 : Fin 2) = 1) by decide)

/-- The edge of the cell before the apex. -/
noncomputable def cellBottom : corep (Index.mk 2 1) ⟶ (outerCell 1).toDiagram :=
  Sub.lift bottomFace (outerCell 1) fun {d _} z ↦
    bottomPart_le_outerCell _ (Or.inr ((congrArg (· ∈ bottomFaces)
      (face_faceHom_comp (d := d) bottomEmb (Function.Embedding.refl (Fin 2)) z)).mpr
      (last_notMem_map_bottomEmb _)))

/-- The folded triangle of the cell. -/
def cellTriangle : corep (Index.mk 1 (1 + 1)) ⟶ (outerCell 1).toDiagram :=
  Sub.lift (foldPull (OrderIso.refl (Fin (1 + 1))).toOrderEmbedding) (outerCell 1) fun y ↦
    ⟨isOuter_foldPull _ y, Or.inr (Or.inr (LowerSet.mem_Iic_iff.2 (Finset.subset_univ _)))⟩

/-- The attaching map of the child. -/
noncomputable abbrev childAttach : endsPart.toDiagram ⟶ startPart.toDiagram :=
  Sub.lift (endsPart.ι ≫ childEdge) startPart
    fun {_ _} z ↦ (preimage_childEdge.symm ▸ z.2 : (Sub.preimage childEdge startPart).Mem z.1)

/-- The attaching map of the folded edge. -/
noncomputable abbrev foldedAttach : endsPart.toDiagram ⟶ startPart.toDiagram :=
  Sub.lift (endsPart.ι ≫ foldedEdge) startPart
    fun {_ _} z ↦ (preimage_foldedEdge.symm ▸ z.2 : (Sub.preimage foldedEdge startPart).Mem z.1)

/-- The inclusion of the base in the start. -/
abbrev baseToStart : (outerBase 1).toDiagram ⟶ startPart.toDiagram :=
  Sub.homOfLE (outerBase_le_baseWith startFaces)

/-- The folded edge starts at the fold of the point at the start. -/
theorem cornerMap_zero_foldedAttach :
    cornerMap 0 ≫ foldedAttach =
      corepMap (labelsIndex (SegalGamma.ofFun (m' := 1) ![1, 1]) 0) ≫ startPoint := by
  refine (cancel_mono startPart.ι).1 ?_
  change faceMap _ _ ≫ corepMap _ = corepMap _ ≫ faceMap _ _
  simp only [faceMap, faceHom_pointEmb, corepMap_comp]
  exact congrArg corepMap (indexHom_ext rfl fun x ↦ rfl)

/-- The folded edge ends as the folded edge of the base does. -/
theorem cornerMap_one_foldedAttach :
    cornerMap 1 ≫ foldedAttach =
      corepMap (vertexIndex 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) ≫ baseEdge ≫ baseToStart := by
  refine (cancel_mono startPart.ι).1 ?_
  change faceMap _ _ ≫ corepMap _ = corepMap _ ≫ corepMap _
  simp only [faceMap, faceHom_pointEmb, corepMap_comp]
  exact congrArg corepMap (indexHom_ext rfl fun x ↦ rfl)

/-- The child starts at the second label of the point at the start. -/
theorem cornerMap_zero_childAttach :
    cornerMap 0 ≫ childAttach = corepMap (segalIndex 2 0 1) ≫ startPoint := by
  refine (cancel_mono startPart.ι).1 ?_
  change faceMap _ _ ≫ faceMap _ _ = corepMap _ ≫ faceMap _ _
  simp only [faceMap, faceHom_pointEmb, faceHom_singleLabel_eq_comp, corepMap_comp]
  exact congrArg corepMap (indexHom_ext rfl fun x ↦ rfl)

/-- The child ends at the second label of the point of the base. -/
theorem cornerMap_one_childAttach :
    cornerMap 1 ≫ childAttach = corepMap (segalIndex 2 0 1) ≫ basePoint ≫ baseToStart := by
  refine (cancel_mono startPart.ι).1 ?_
  change faceMap _ _ ≫ faceMap _ _ = corepMap _ ≫ faceMap _ _
  simp only [faceMap, faceHom_pointEmb, faceHom_singleLabel_eq_comp, corepMap_comp]
  exact congrArg corepMap (indexHom_ext rfl fun x ↦ rfl)

/-- The first label of the point at the start is the start of the strand. -/
theorem segal_zero_startPoint :
    corepMap (segalIndex 2 0 0) ≫ startPoint =
      corepMap (vertexIndex 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) ≫ baseStrand ≫ baseToStart := by
  refine (cancel_mono startPart.ι).1 ?_
  change corepMap _ ≫ faceMap _ _ = corepMap _ ≫ faceMap _ _
  simp only [faceMap, faceHom_pointEmb, faceHom_singleLabel_eq_comp, corepMap_comp]
  exact congrArg corepMap (indexHom_ext rfl fun x ↦ rfl)

/-- The edge before the apex starts at the point at the start. -/
theorem vertex_zero_cellBottom :
    corepMap (vertexIndex 2 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) ≫ cellBottom =
      startPoint ≫ Sub.homOfLE startPart_le_outerCell := by
  refine (cancel_mono (outerCell 1).ι).1 ?_
  change corepMap _ ≫ bottomFace = faceMap _ _
  simp only [bottomFace_eq, faceMap, faceHom_pointEmb, corepMap_comp]
  exact congrArg corepMap (indexHom_ext rfl fun x ↦ rfl)

/-- The edge before the apex ends at the point of the base. -/
theorem vertex_one_cellBottom :
    corepMap (vertexIndex 2 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) ≫ cellBottom =
      basePoint ≫ baseToStart ≫ Sub.homOfLE startPart_le_outerCell := by
  refine (cancel_mono (outerCell 1).ι).1 ?_
  change corepMap _ ≫ bottomFace = faceMap _ _
  simp only [bottomFace_eq, faceMap, faceHom_pointEmb, corepMap_comp]
  exact congrArg corepMap (indexHom_ext rfl fun x ↦ rfl)

/-- The strand is the first label of the edge before the apex. -/
theorem segal_zero_cellBottom :
    corepMap (segalIndex 2 1 0) ≫ cellBottom =
      baseStrand ≫ baseToStart ≫ Sub.homOfLE startPart_le_outerCell := by
  refine (cancel_mono (outerCell 1).ι).1 ?_
  change corepMap _ ≫ bottomFace = faceMap _ _
  simp only [bottomFace_eq, faceMap, faceHom_singleLabel_eq_comp, corepMap_comp]

/-- The child is the second label of the edge before the apex. -/
theorem segal_one_cellBottom :
    corepMap (segalIndex 2 1 1) ≫ cellBottom =
      Sub.lift childEdge childPart mem_childPart_childEdge ≫
        Sub.homOfLE childPart_le_outerCell := by
  refine (cancel_mono (outerCell 1).ι).1 ?_
  change corepMap _ ≫ bottomFace = faceMap _ _
  simp only [bottomFace_eq, faceMap, faceHom_singleLabel_eq_comp, corepMap_comp]

/-- The first side of the triangle is the fold of the edge before the apex. -/
theorem side_two_cellTriangle :
    corepMap (vertexIndex 1 (SimplexCategory.δ (2 : Fin 3))) ≫ cellTriangle =
      corepMap (labelsIndex (SegalGamma.ofFun (m' := 1) ![1, 1]) 1) ≫ cellBottom := by
  refine (cancel_mono (outerCell 1).ι).1 ?_
  change corepMap _ ≫ corepMap _ = corepMap _ ≫ bottomFace
  simp only [bottomFace_eq, corepMap_comp]
  exact congrArg corepMap (indexHom_ext rfl (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))

/-- The second side of the triangle is the folded edge of the base. -/
theorem side_zero_cellTriangle :
    corepMap (vertexIndex 1 (SimplexCategory.δ (0 : Fin 3))) ≫ cellTriangle =
      baseEdge ≫ baseToStart ≫ Sub.homOfLE startPart_le_outerCell := by
  refine (cancel_mono (outerCell 1).ι).1 ?_
  change corepMap _ ≫ corepMap _ = corepMap _
  simp only [corepMap_comp]
  exact congrArg corepMap (indexHom_ext rfl (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))

/-- The third side of the triangle is the folded edge at the start. -/
theorem side_one_cellTriangle :
    corepMap (vertexIndex 1 (SimplexCategory.δ (1 : Fin 3))) ≫ cellTriangle =
      Sub.lift foldedEdge (outerBoundary 1) mem_outerBoundary_foldedEdge ≫
        Sub.homOfLE (outerBoundary_le_outerCell 1) := by
  refine (cancel_mono (outerCell 1).ι).1 ?_
  change corepMap _ ≫ corepMap _ = corepMap _
  simp only [corepMap_comp]
  exact congrArg corepMap (indexHom_ext rfl (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))

/-- The collapse sends the point of the base to the point of the datum. -/
theorem basePoint_collapse : basePoint ≫ collapse 1 (LowerSet.Iic {Fin.last 1}) = cellPoint := by
  refine (cancel_mono (outerCell 0).ι).1 ?_
  change faceMap _ _ ≫ corepMap _ = corepMap _
  simp only [faceMap, faceHom_pointEmb, corepMap_comp]
  exact congrArg corepMap (indexHom_ext rfl fun x ↦ rfl)

/-- The collapse sends the folded edge of the base to the edge of the datum. -/
theorem baseEdge_collapse : baseEdge ≫ collapse 1 (LowerSet.Iic {Fin.last 1}) = cellEdge := by
  refine (cancel_mono (outerCell 0).ι).1 ?_
  change corepMap _ ≫ corepMap _ = corepMap _
  simp only [corepMap_comp]
  exact congrArg corepMap (indexHom_ext rfl (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))

/-- The collapse sends the strand to a degeneracy. -/
theorem baseStrand_collapse :
    baseStrand ≫ collapse 1 (LowerSet.Iic {Fin.last 1}) =
      corepMap (vertexIndex 1 (SimplexCategory.σ (0 : Fin 1))) ≫
        corepMap (segalIndex 2 0 0) ≫ cellPoint := by
  refine (cancel_mono (outerCell 0).ι).1 ?_
  change faceMap _ _ ≫ corepMap _ = corepMap _ ≫ corepMap _ ≫ corepMap _
  simp only [faceMap, faceHom_singleLabel_eq_comp, corepMap_comp]
  exact congrArg corepMap (indexHom_ext rfl (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))

end CobordismLow.DimensionOne
