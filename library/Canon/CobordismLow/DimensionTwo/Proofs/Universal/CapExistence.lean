import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CapSerre
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CornerAdjunction
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CornerFillers
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.PinnedPaths
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.RightAdjoints

/-!
# Existence of universal caps

The boundary of the corner arises from the sides without the right short edge by attaching the
triangle on the top along two of its short faces and a vertex, so up to a path it is given by a
triangle with that short edge and end.  With the triangle of an edge and a right adjoint, the
square of the unit gives a corner with a universal cap.

## Main results

* `CobordismLow.DimensionTwo.DualPart.exists_extend_left`: triangles extend left sides.
* `CobordismLow.DimensionTwo.DualPart.exists_isUnitCorner`: left sides with idle bottom and
  adjointable short edge are the left sides of a corner with a universal cap.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherCat.Bridge HomotopicalAlgebra
open SSet.modelCategoryQuillen
open Canon (mapSpace)

namespace CobordismLow.DimensionTwo.DualPart

variable {Z : Local.Diagram 2}

/-- A face of the left sides. -/
theorem pairFace_mem_cornerLeft_of_boundary {a b : ℕ} {α : ⦋a⦌ ⟶ ⦋3⦌} {β : ⦋b⦌ ⟶ ⦋2⦌}
    (h : Local.face (d := Local.Index.mk 1 (cellIndex a b)) (pairFace α β) ∈ Local.cornerBoundary)
    (h₁ : ((∀ x, α.toOrderHom x ≠ 1) ∨ ∀ x, α.toOrderHom x ≠ 3) ∨ ∀ x, β.toOrderHom x ≠ 1)
    (h₂ : ((∀ x, α.toOrderHom x ≠ 2) ∨ ∀ x, α.toOrderHom x ≠ 3) ∨ ∀ x, β.toOrderHom x ≠ 1) :
    Local.face (d := Local.Index.mk 1 (cellIndex a b)) (pairFace α β) ∈ Local.cornerLeft := by
  refine ⟨⟨h, fun ⟨_, hs, ht⟩ => ?_⟩, fun ⟨_, hs, ht⟩ => ?_⟩
  · rcases h₁ with (h | h) | h
    all_goals
      first
        | (obtain ⟨q, -, hq⟩ := Finset.mem_image.1 (hs (Finset.mem_insert_self _ _)); exact h q hq)
        | (obtain ⟨q, -, hq⟩ := Finset.mem_image.1
            (hs (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))); exact h q hq)
        | (obtain ⟨q, -, hq⟩ := Finset.mem_image.1 (ht (Finset.mem_singleton_self _));
           exact h q hq)
  · rcases h₂ with (h | h) | h
    all_goals
      first
        | (obtain ⟨q, -, hq⟩ := Finset.mem_image.1 (hs (Finset.mem_insert_self _ _)); exact h q hq)
        | (obtain ⟨q, -, hq⟩ := Finset.mem_image.1
            (hs (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))); exact h q hq)
        | (obtain ⟨q, -, hq⟩ := Finset.mem_image.1 (ht (Finset.mem_singleton_self _));
           exact h q hq)

/-- The left short edge of a map out of the left sides. -/
noncomputable def leftEdge (o : (mapSpace (Local.part Local.cornerLeft).toDiagram Z) _⦋0⦌) :
    levelPoint (diagramCells Z) 1 :=
  cellValue o (SimplexCategory.mkOfLe (n := 3) 1 2 (by decide)) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)
    (pairFace_mem_cornerLeft_of_boundary (pairFace_mem_cornerBoundary (by decide) (by decide)
      (Or.inr (by decide)) (Or.inl (Or.inr (by decide)))) (Or.inl (Or.inr (by decide)))
      (Or.inl (Or.inr (by decide))))

/-- The bottom of a map out of the left sides. -/
noncomputable def leftBottom (o : (mapSpace (Local.part Local.cornerLeft).toDiagram Z) _⦋0⦌) :
    levelPoint (diagramCells Z) 1 :=
  cellValue o (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)
    (pairFace_mem_cornerLeft_of_boundary (pairFace_mem_cornerBoundary (by decide) (by decide)
      (Or.inl (by decide)) (Or.inr (Or.inr (by decide)))) (Or.inr (by decide))
      (Or.inr (by decide)))

/-- The faces of the two columns of the square lie in the left sides. -/
theorem columnFace_mem_cornerLeft (i : Fin 2) {b : ℕ} {β : ⦋b⦌ ⟶ ⦋2⦌}
    (hβ : ∀ x, β.toOrderHom x ≠ 2) :
    Local.face (d := Local.Index.mk 1 (cellIndex 0 b))
      (pairFace (SimplexCategory.const ⦋0⦌ ⦋3⦌ (![1, 3] i)) β) ∈ Local.cornerLeft := by
  fin_cases i
  exacts [pairFace_mem_cornerLeft_of_boundary
      (pairFace_mem_cornerBoundary (by decide) hβ (Or.inl (by decide))
        (Or.inl (Or.inr (by decide)))) (Or.inl (Or.inr (by decide))) (Or.inl (Or.inr (by decide))),
    pairFace_mem_cornerLeft_of_boundary
      (pairFace_mem_cornerBoundary (by decide) hβ (Or.inl (by decide))
        (Or.inl (Or.inl (by decide)))) (Or.inl (Or.inl (by decide))) (Or.inl (Or.inl (by decide)))]

/-- The vertices of a face of a cell along injective maps of its two directions. -/
def faceEmbedding {k : Fin 2 → SimplexCategory} {a b : ℕ} (α : ⦋a⦌ ⟶ k 0) (β : ⦋b⦌ ⟶ k 1)
    (hα : Function.Injective α.toOrderHom) (hβ : Function.Injective β.toOrderHom) :
    ∀ i, Fin ((cellIndex a b i).len + 1) ↪o Fin ((k i).len + 1) := fun i =>
  match i with
  | 0 => OrderEmbedding.ofStrictMono α.toOrderHom (α.toOrderHom.monotone.strictMono_of_injective hα)
  | 1 => OrderEmbedding.ofStrictMono β.toOrderHom (β.toOrderHom.monotone.strictMono_of_injective hβ)

/-- The value of a restriction to a face is the value there. -/
theorem valueAt_hom_precomp {s : LowerSet (Local.Face 1 Local.pairIndex)} {a b : ℕ}
    {α : ⦋a⦌ ⟶ ⦋3⦌} {β : ⦋b⦌ ⟶ ⦋2⦌}
    {f : Local.corep (Local.Index.mk 1 (cellIndex a b)) ⟶ (Local.part s).toDiagram}
    (hf : f ≫ (Local.part s).ι = Local.corepMap (pairFace α β))
    (o : (mapSpace (Local.part s).toDiagram Z) _⦋0⦌) (h) :
    (valueAt Z (Local.Index.mk 1 (cellIndex a b))).hom.app (op ⦋0⦌)
        ((mapSpace.precomp f Z).app (op ⦋0⦌) o) = cellValue o α β h :=
  congrArg (fun t => (o.app _).app (op ⦋0⦌) (t, mapSpace.idSimplex (op ⦋0⦌))) (Subtype.ext
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hf _) _) _).trans
      (Category.comp_id (pairFace α β))))

/-- The restriction of maps out of the boundary of the corner to the left sides. -/
noncomputable abbrev boundaryLeftMap (Z : Local.Diagram 2) :
    mapSpace (Local.part Local.cornerBoundary).toDiagram Z ⟶
      mapSpace (Local.part Local.cornerLeft).toDiagram Z :=
  mapSpace.precomp (Local.Sub.homOfLE (Local.part_mono
    (Local.cornerLeft_le.trans Local.cornerSides_le))) Z

/-- The restriction of maps out of the corner to the left sides factors through the boundary. -/
theorem cornerLeftMap_eq (Z : Local.Diagram 2) :
    cornerLeftMap Z = cornerBoundaryMap Z ≫ boundaryLeftMap Z := by
  rw [← Canon.mapSpace.precomp_comp]
  rfl

theorem boundaryLeftMap_app (y : (mapSpace (Local.part Local.pairCorner).toDiagram Z) _⦋0⦌) :
    (boundaryLeftMap Z).app (op ⦋0⦌) ((cornerBoundaryMap Z).app (op ⦋0⦌) y) =
      (cornerLeftMap Z).app (op ⦋0⦌) y :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (cornerLeftMap_eq Z) (op ⦋0⦌)) y).symm

section Top

/-- The face of a cell of triangles with given vertices in the first direction. -/
def triangleFace {c : ℕ} (θ : ⦋c⦌ ⟶ ⦋2⦌) :
    Local.Index.mk 1 (cellIndex 2 0) ⟶ Local.Index.mk 1 (cellIndex c 0) :=
  Local.vertexIndex 1 ((cellIndexFunctor 1 2).map
    ((θ, 𝟙 ⦋0⦌) : ((⦋c⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋2⦌, ⦋0⦌)))

/-- The faces of the triangle on the top which lie in the left sides. -/
def topLeft : LowerSet (Local.Face 1 (cellIndex 2 0)) :=
  Local.pullFaces topVertices (Function.Embedding.refl (Fin 1)) Local.cornerLeft

/-- **The boundary of the corner is the triangle on its top attached to the left sides.** -/
theorem exists_isPushout_top :
    ∃ (w : (Local.part topLeft).toDiagram ⟶ (Local.part Local.cornerLeft).toDiagram)
      (c : Local.corep (Local.Index.mk 1 (cellIndex 2 0)) ⟶
        (Local.part Local.cornerBoundary).toDiagram),
      w ≫ (Local.part Local.cornerLeft).ι = (Local.part topLeft).ι ≫ Local.corepMap (pairFace
        (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)) ∧
      c ≫ (Local.part Local.cornerBoundary).ι = Local.corepMap (pairFace
        (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)) ∧
      IsPushout w (Local.part topLeft).ι (Local.Sub.homOfLE (Local.part_mono
        (Local.cornerLeft_le.trans Local.cornerSides_le))) c := by
  let v := topVertices
  let l := Function.Embedding.refl (Fin 1)
  let φ := Local.faceMap v l
  have eφ : φ = Local.corepMap (pairFace
      (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
      (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)) :=
    congrArg Local.corepMap (Local.faceHom_refl v _ fun i x => match i, x with
      | 0, (0 : Fin 3) => rfl
      | 0, (1 : Fin 3) => rfl
      | 0, (2 : Fin 3) => rfl
      | 1, (0 : Fin 1) => rfl)
  have hφ : ∀ {d n} (z : ((Local.corep (Local.Index.mk 1 (cellIndex 2 0))).obj d).obj n),
      (Local.part Local.cornerBoundary).Mem ((φ.app d).app n z) := fun {d _} z =>
    (congrArg (· ∈ Local.cornerBoundary) (Local.face_faceHom_comp (d := d) v l z)).mpr
      (Local.cornerBoundary.lower (Local.embFace_mono v l (Local.le_topFace _))
        topVertices_mem_cornerBoundary)
  have sq := Local.Sub.isPushout_attach φ
    (Local.part_mono (Local.cornerLeft_le.trans Local.cornerSides_le)) hφ
    (fun {d _} z hz => Classical.byCases Or.inl fun h =>
      Or.inr (Local.exists_faceHom_comp (d := d) v l (le_topVertices hz h)))
    (fun {d _} y y' _ _ e => Local.faceHom_comp_injective (d := d) v l e)
  have key : ∀ (U : Local.Sub (Local.corep (Local.Index.mk 1 (cellIndex 2 0))))
      (_ : U = Local.part topLeft) (w : U.toDiagram ⟶ (Local.part Local.cornerLeft).toDiagram)
      {c : Local.corep (Local.Index.mk 1 (cellIndex 2 0)) ⟶ _},
      w ≫ (Local.part Local.cornerLeft).ι = U.ι ≫ φ →
      IsPushout w U.ι (Local.Sub.homOfLE (Local.part_mono
        (Local.cornerLeft_le.trans Local.cornerSides_le))) c →
      ∃ w', w' ≫ (Local.part Local.cornerLeft).ι = (Local.part topLeft).ι ≫ φ ∧
        IsPushout w' (Local.part topLeft).ι (Local.Sub.homOfLE (Local.part_mono
          (Local.cornerLeft_le.trans Local.cornerSides_le))) c := by
    rintro U rfl w c hw hc
    exact ⟨w, hw, hc⟩
  obtain ⟨w, hw, hsq⟩ := key _ (Local.preimage_part v l Local.cornerLeft) _
    (Local.Sub.lift_ι _ _ _) sq
  exact ⟨w, _, hw.trans (congrArg _ eφ), (Local.Sub.lift_ι _ _ _).trans eφ, hsq⟩

/-- The index of the first short edge, or of the end, of a triangle. -/
abbrev spineIndex : Bool → ℕ := fun t =>
  match t with
  | false => 1
  | true => 0

/-- The first short edge, or the end, of a triangle. -/
def spineMap : ∀ t, ⦋spineIndex t⦌ ⟶ ⦋2⦌ := fun t =>
  match t with
  | false => SimplexCategory.δ (2 : Fin 3)
  | true => SimplexCategory.const ⦋0⦌ ⦋2⦌ 2

/-- The faces inside the first short edge or at the end of a triangle. -/
def spineFaces : LowerSet (Local.Face 1 (cellIndex 2 0)) :=
  { carrier := {G | G.1 0 ⊆ ({0, 1} : Finset (Fin 3)) ∨ G.1 0 ⊆ ({2} : Finset (Fin 3))}
    lower' := fun _ _ hle h => h.imp (hle.1 0).trans (hle.1 0).trans }

/-- On the top, the first short edge and the end lie in the left sides. -/
theorem spineFaces_le_topLeft : spineFaces ≤ topLeft := by
  let v := topVertices
  let l := Function.Embedding.refl (Fin 1)
  have e₀ : (Finset.univ : Finset (Fin 3)).map (v 0).toEmbedding =
      ({1, 2, 3} : Finset (Fin 4)) := rfl
  have e₁ : (Finset.univ : Finset (Fin 1)).map (v 1).toEmbedding = ({1} : Finset (Fin 3)) := rfl
  intro G hG
  have h1 : (Local.embFace v l G).1 1 ⊆ ({1} : Finset (Fin 3)) :=
    (Finset.map_subset_map.2 (Finset.subset_univ _)).trans e₁.subset
  refine ⟨⟨⟨⟨⟨(Finset.map_subset_map.2 (Finset.subset_univ _)).trans e₀.subset,
    h1.trans (by decide : ({1} : Finset (Fin 3)) ⊆ {0, 1})⟩,
    fun h => (by decide : ¬ ({0} : Finset (Fin 3)) ⊆ {1}) (h.2.2.trans h1)⟩,
    fun h => (by decide : ¬ ({0, 1} : Finset (Fin 3)) ⊆ {1}) (h.2.2.trans h1)⟩,
    fun h => ?_⟩, fun h => ?_⟩
  all_goals rcases hG with hG | hG
  exacts [(by decide : ¬ ({1, 3} : Finset (Fin 4)) ⊆ ({0, 1} : Finset (Fin 3)).map
      (v 0).toEmbedding) (h.2.1.trans (Finset.map_subset_map.2 hG)),
    (by decide : ¬ ({1, 3} : Finset (Fin 4)) ⊆ ({2} : Finset (Fin 3)).map
      (v 0).toEmbedding) (h.2.1.trans (Finset.map_subset_map.2 hG)),
    (by decide : ¬ ({2, 3} : Finset (Fin 4)) ⊆ ({0, 1} : Finset (Fin 3)).map
      (v 0).toEmbedding) (h.2.1.trans (Finset.map_subset_map.2 hG)),
    (by decide : ¬ ({2, 3} : Finset (Fin 4)) ⊆ ({2} : Finset (Fin 3)).map
      (v 0).toEmbedding) (h.2.1.trans (Finset.map_subset_map.2 hG))]

/-- The faces of the first short edge and the end are local in the left sides. -/
theorem isLocal_spineFaces :
    Local.IsLocal (Local.Sub.homOfLE (Local.part_mono spineFaces_le_topLeft)) := by
  let v := topVertices
  let l := Function.Embedding.refl (Fin 1)
  refine Local.isLocal_part_of_boundary spineFaces_le_topLeft fun G hG hGS hne =>
    Local.isLocal_boundary (fun hc => ?_) _
  have h0 : (0 : Fin 1) ∈ G.2 := by
    obtain ⟨x, hx⟩ := Finset.card_pos.1 (hc.symm ▸ Nat.one_pos)
    exact Subsingleton.elim x 0 ▸ hx
  have hl : (0 : Fin 1) ∈ (Local.embFace v l G).2 := Finset.mem_map.2 ⟨0, h0, rfl⟩
  have h1 : ({1} : Finset (Fin 3)) ⊆ (Local.embFace v l G).1 1 := by
    refine Finset.singleton_subset_iff.2 ?_
    obtain ⟨x, hx⟩ := hne 1
    exact Finset.mem_map.2 ⟨x, hx, rfl⟩
  have key : ∀ s : Finset (Fin 3),
      ¬(s ⊆ {0, 1} ∨ s ⊆ {2}) → ({0, 2} ⊆ s ∨ {1, 2} ⊆ s) := by decide
  rcases key (G.1 0) hGS with h02 | h12
  · exact hG.1.2 ⟨hl, (by decide : ({1, 3} : Finset (Fin 4)) ⊆
      ({0, 2} : Finset (Fin 3)).map (v 0).toEmbedding).trans (Finset.map_subset_map.2 h02), h1⟩
  · exact hG.2 ⟨hl, (by decide : ({2, 3} : Finset (Fin 4)) ⊆
      ({1, 2} : Finset (Fin 3)).map (v 0).toEmbedding).trans (Finset.map_subset_map.2 h12), h1⟩

/-- The first short edge and the end of the triangle on the top are local in the left sides. -/
theorem exists_isLocal_spine :
    ∃ j : Local.sigmaDiagram
          (fun t => Local.corep (Local.Index.mk 1 (cellIndex (spineIndex t) 0))) ⟶
        (Local.part topLeft).toDiagram, Mono j ∧ Local.IsLocal j ∧
      ∀ t, Local.sigmaι t ≫ j ≫ (Local.part topLeft).ι =
        Local.corepMap (triangleFace (spineMap t)) := by
  let l := Function.Embedding.refl (Fin 1)
  let u : ∀ t, ∀ i, Fin ((cellIndex (spineIndex t) 0 i).len + 1) ↪o
      Fin ((cellIndex 2 0 i).len + 1) := fun t =>
    faceEmbedding (k := cellIndex 2 0) (spineMap t) (𝟙 ⦋0⦌) (by cases t <;> decide) (by decide)
  let f := fun t => Local.faceMap (u t) l
  have eu₀ : (Finset.univ : Finset (Fin 2)).map (u false 0).toEmbedding =
      ({0, 1} : Finset (Fin 3)) := rfl
  have eu₁ : (Finset.univ : Finset (Fin 1)).map (u true 0).toEmbedding =
      ({2} : Finset (Fin 3)) := rfl
  have hf : ∀ {d n} (z : ((Local.sigmaDiagram fun t =>
      Local.corep (Local.Index.mk 1 (cellIndex (spineIndex t) 0))).obj d).obj n),
      (Local.part spineFaces).Mem (((Local.sigmaDesc f).app d).app n z) := by
    rintro d n ⟨t, z⟩
    refine (congrArg (· ∈ spineFaces) (Local.face_faceHom_comp (d := d) (u t) l z)).mpr ?_
    cases t
    · exact Or.inl ((Finset.map_subset_map.2 (Finset.subset_univ _)).trans eu₀.subset)
    · exact Or.inr ((Finset.map_subset_map.2 (Finset.subset_univ _)).trans eu₁.subset)
  let j := Local.Sub.lift (Local.sigmaDesc f) (Local.part spineFaces) hf
  have : IsIso j := by
    refine Local.Sub.isIso_lift _ _ _ (fun {d n} => ?_) fun {d n} z hz => ?_
    · rintro ⟨t, g⟩ ⟨t', g'⟩ e
      have hd : ∀ x y, u false 0 x ≠ u true 0 y := by decide
      have he := congrArg
        (fun z : Local.Index.mk 1 (cellIndex 2 0) ⟶ d => Local.vertexMap z 0 0) e
      cases t <;> cases t'
      exacts [congrArg _ (Local.faceHom_comp_injective (d := d) (u false) l e),
        absurd he (hd _ _), absurd he.symm (hd _ _),
        congrArg _ (Local.faceHom_comp_injective (d := d) (u true) l e)]
    · have top : ∀ t, (Local.face (d := d) z).1 0 ⊆ Finset.univ.map (u t 0).toEmbedding →
          Local.face (d := d) z ≤
            Local.embFace (u t) l (Local.topFace 1 (cellIndex (spineIndex t) 0)) := fun t h =>
        Prod.le_def.2 ⟨fun i => match i with
          | 0 => h
          | 1 => fun x _ => Finset.mem_map.2 ⟨(0 : Fin 1), Finset.mem_univ _,
              Subsingleton.elim (α := Fin 1) _ _⟩,
          fun x _ => Finset.mem_map.2 ⟨x, Finset.mem_univ _, rfl⟩⟩
      rcases hz with h | h
      · obtain ⟨g, hg⟩ := Local.exists_faceHom_comp (d := d) (u false) l (f := z)
          (top false (h.trans eu₀.symm.subset))
        exact ⟨⟨false, g⟩, hg⟩
      · obtain ⟨g, hg⟩ := Local.exists_faceHom_comp (d := d) (u true) l (f := z)
          (top true (h.trans eu₁.symm.subset))
        exact ⟨⟨true, g⟩, hg⟩
  refine ⟨j ≫ Local.Sub.homOfLE (Local.part_mono spineFaces_le_topLeft), inferInstance,
    (Local.isLocal_of_isIso j).comp isLocal_spineFaces, fun t => ?_⟩
  refine (rfl : _ = f t).trans (congrArg Local.corepMap (Local.faceHom_refl (u t) _ fun i x => ?_))
  fin_cases i <;> rfl

end Top

/-- Out of a diagram on which a disjoint union of cells is local, paths of the values at the cells
give paths of maps with given ends. -/
theorem exists_edge_of_isLocal_sigma {ι : Type} (K : ι → Local.Index 2) {X : Local.Diagram 2}
    (j : Local.sigmaDiagram (fun t => Local.corep (K t)) ⟶ X) [Mono j] (hj : Local.IsLocal j)
    (hF : Canon.IsInjectivelyFibrant Z) (hC : Local.IsTarget (Functor.curry.obj Z))
    (x : Fin 2 → (mapSpace X Z) _⦋0⦌) (e : ∀ t, (Z.obj (K t)) _⦋1⦌)
    (he : ∀ i t, (valueAt Z (K t)).hom.app (op ⦋0⦌)
      ((mapSpace.precomp (Local.sigmaι t ≫ j) Z).app (op ⦋0⦌) (x i)) = (Z.obj (K t)).δ i (e t)) :
    ∃ γ : (mapSpace X Z) _⦋1⦌, (∀ i, (mapSpace X Z).δ i γ = x i) ∧
      ∀ t, (valueAt Z (K t)).hom.app (op ⦋1⦌)
        ((mapSpace.precomp (Local.sigmaι t ≫ j) Z).app (op ⦋1⦌) γ) = e t := by
  let p := mapSpace.precomp j Z
  have := Canon.mapSpace.kanComplex hF (X := Local.sigmaDiagram fun t => Local.corep (K t))
  have : Fibration p := Canon.mapSpace.fibration_precomp j hF
  have hp : (MorphismProperty.monomorphisms SSet.{0}).rlp p :=
    (hj.isWeakEquivalence_precomp_of_fibrant hF hC).rlp_of_fibration
  let L := Pi.lift fun t =>
    mapSpace.precomp (Local.sigmaι (X := fun t => Local.corep (K t)) t) Z
  have : IsIso L := Local.isIso_mapSpace_sigma _ Z
  let τ : (Δ[1] : SSet.{0}) ⟶ mapSpace (Local.sigmaDiagram fun t => Local.corep (K t)) Z :=
    Pi.lift (fun t => SSet.yonedaEquiv.symm ((valueAt Z (K t)).inv.app (op ⦋1⦌) (e t))) ≫ inv L
  have hτ : ∀ i : Fin 2, SSet.stdSimplex.δ i ≫ τ = SSet.const (x i) ≫ p := fun i => by
    refine (cancel_mono L).1 (Pi.hom_ext _ _ fun t => ?_)
    simp only [τ, Category.assoc, IsIso.inv_hom_id, Category.comp_id, Pi.lift_π]
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
    dsimp only [L, p]
    rw [Pi.lift_π, ← Canon.mapSpace.precomp_comp, SSet.const_comp]
    refine Eq.trans (congrArg SSet.yonedaEquiv.symm ?_) (SSet.yonedaEquiv_symm_zero _)
    refine (SSet.δ_naturality_apply (valueAt Z (K t)).inv i (e t)).symm.trans
      ((congrArg ((valueAt Z (K t)).inv.app (op ⦋0⦌)) (he i t).symm).trans ?_)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (valueAt Z (K t)).hom_inv_id _) _
  obtain ⟨γ, hγ₁, hγ₀, hγ⟩ := exists_path_of_rlp hp _ _ τ (hτ 1) (hτ 0)
  refine ⟨SSet.yonedaEquiv γ, fun i => ?_, fun t => ?_⟩
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp,
      show SSet.stdSimplex.δ i ≫ γ = SSet.const (x i) by fin_cases i; exacts [hγ₀, hγ₁],
      SSet.yonedaEquiv_const]
  · have h' : γ ≫ p ≫ L ≫ Pi.π _ t =
        SSet.yonedaEquiv.symm ((valueAt Z (K t)).inv.app (op ⦋1⦌) (e t)) := by
      rw [← Category.assoc, hγ]
      simp only [τ, Category.assoc, IsIso.inv_hom_id_assoc]
      exact Pi.lift_π _ _
    have h := congrArg SSet.yonedaEquiv h'
    simp only [p, L, Pi.lift_π] at h
    rw [← Canon.mapSpace.precomp_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
    rw [h]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (valueAt Z (K t)).inv_hom_id _) _

/-- **Triangles extend left sides.**  A triangle with paths from its first short edge and its end
to those of the left sides is joined to the top of an extension of them by a path over these. -/
theorem exists_extend_left (hF : Canon.IsInjectivelyFibrant Z)
    (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
    (o : (mapSpace (Local.part Local.cornerLeft).toDiagram Z) _⦋0⦌)
    (T : levelPoint (diagramCells Z) 2) (a : ((diagramCells Z _⦋1⦌) _⦋0⦌) _⦋1⦌)
    (b : ((diagramCells Z _⦋0⦌) _⦋0⦌) _⦋1⦌)
    (ha₁ : ((diagramCells Z _⦋1⦌) _⦋0⦌).δ 1 a =
      Bridge.levelMap (SimplexCategory.δ (2 : Fin 3)) T)
    (ha₀ : ((diagramCells Z _⦋1⦌) _⦋0⦌).δ 0 a = leftEdge o)
    (hb₁ : ((diagramCells Z _⦋0⦌) _⦋0⦌).δ 1 b =
      Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) T)
    (hb₀ : ((diagramCells Z _⦋0⦌) _⦋0⦌).δ 0 b = cellValue o
      (SimplexCategory.const ⦋0⦌ ⦋3⦌ 3) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)
      (columnFace_mem_cornerLeft 1 (by decide))) :
    ∃ (β : (mapSpace (Local.part Local.cornerBoundary).toDiagram Z) _⦋0⦌)
      (Γ : ((diagramCells Z _⦋2⦌) _⦋0⦌) _⦋1⦌), (boundaryLeftMap Z).app _ β = o ∧
      ((diagramCells Z _⦋2⦌) _⦋0⦌).δ 1 Γ = T ∧
      ((diagramCells Z _⦋2⦌) _⦋0⦌).δ 0 Γ = boundaryTop β ∧
      faceAt (SimplexCategory.δ (2 : Fin 3)) Γ = a ∧
      faceAt (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) Γ = b := by
  obtain ⟨w, c, hw, hc, sq⟩ := exists_isPushout_top
  obtain ⟨j, _, hj, hjι⟩ := exists_isLocal_spine
  let K₂ := Local.Index.mk 1 (cellIndex 2 0)
  let K : Bool → Local.Index 2 := fun t => Local.Index.mk 1 (cellIndex (spineIndex t) 0)
  let q := mapSpace.precomp (Local.part topLeft).ι Z
  let T' := (valueAt Z K₂).inv.app (op ⦋0⦌) T
  have eT : (valueAt Z K₂).hom.app (op ⦋0⦌) T' = T :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (valueAt Z K₂).inv_hom_id _) _
  let oU := (mapSpace.precomp w Z).app (op ⦋0⦌) o
  let ab : ∀ t, (Z.obj (K t)) _⦋1⦌ := fun t => match t with
    | false => a
    | true => b
  have hjw : ∀ t, (Local.sigmaι t ≫ j ≫ w) ≫ (Local.part Local.cornerLeft).ι =
      Local.corepMap (pairFace (spineMap t ≫
        SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
        (𝟙 ⦋0⦌ ≫ SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)) := fun t => by
    rw [Category.assoc, Category.assoc, hw, reassoc_of% (hjι t), Local.corepMap_comp,
      triangleFace, pairFace_comp]
  obtain ⟨γ, hγ, hγt⟩ := exists_edge_of_isLocal_sigma K j hj hF
    (Local.isTarget_of_isSymmetricMonoidalComplete hZ) ![oU, q.app _ T'] ab fun i t => by
    fin_cases i
    · cases t with
      | false =>
        exact (valueAt_hom_precomp (hjw false) o (pairFace_mem_cornerLeft_of_boundary
          (pairFace_mem_cornerBoundary (by decide) (by decide)
            (Or.inr (by decide)) (Or.inl (Or.inr (by decide)))) (Or.inl (Or.inr (by decide)))
          (Or.inl (Or.inr (by decide))))).trans
            ((cellValue_congr o (by decide) (by decide)).trans ha₀.symm)
      | true =>
        exact (valueAt_hom_precomp (hjw true) o (pairFace_mem_cornerLeft_of_boundary
          (pairFace_mem_cornerBoundary (by decide) (by decide) (Or.inl (by decide))
            (Or.inl (Or.inl (by decide)))) (Or.inl (Or.inl (by decide)))
          (Or.inl (Or.inl (by decide))))).trans
            ((cellValue_congr o (by decide) (by decide)).trans hb₀.symm)
    · refine (congrArg (fun k => (valueAt Z (K t)).hom.app _ ((mapSpace.precomp k Z).app _ T'))
        (hjι t)).trans ((ConcreteCategory.congr_hom (NatTrans.congr_app
          (precomp_valueAt Z (triangleFace (spineMap t))) (op ⦋0⦌)) T').trans
            ((congrArg _ eT).trans ?_))
      cases t
      exacts [ha₁.symm, hb₁.symm]
  have : Fibration q := Canon.mapSpace.fibration_precomp (Local.part topLeft).ι hF
  obtain ⟨ψ, hψ₁, hψ⟩ := Canon.exists_lift_edge q T' 1 γ (hγ 1)
  let E := (mapSpace (Local.corep K₂) Z).δ 0 ψ
  have hE : q.app _ E = oU :=
    (SSet.δ_naturality_apply q 0 ψ).trans ((congrArg _ hψ).trans (hγ 0))
  have pb := Canon.mapSpace.isPullback_precomp sq Z
  let B : (Δ[0] : SSet.{0}) ⟶ mapSpace (Local.part Local.cornerBoundary).toDiagram Z :=
    pb.lift (SSet.const o) (SSet.const E)
      (by rw [SSet.const_comp, SSet.const_comp]; exact congrArg SSet.const hE.symm)
  obtain ⟨β, hβ⟩ : ∃ β, B = SSet.const β := ⟨_, eq_const_yonedaEquiv _⟩
  have hβo : (boundaryLeftMap Z).app (op ⦋0⦌) β = o := eq_of_const_eq (by
    rw [← SSet.const_comp, ← hβ]
    exact pb.lift_fst _ _ _)
  have hβE : (mapSpace.precomp c Z).app (op ⦋0⦌) β = E := eq_of_const_eq (by
    rw [← SSet.const_comp, ← hβ]
    exact pb.lift_snd _ _ _)
  have hface : ∀ t, (Z.map (triangleFace (spineMap t))).app (op ⦋1⦌)
      ((valueAt Z K₂).hom.app (op ⦋1⦌) ψ) = ab t := fun t =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app (precomp_valueAt Z _) (op ⦋1⦌)) ψ).symm.trans
      ((congrArg (fun k => (valueAt Z (K t)).hom.app _ ((mapSpace.precomp k Z).app _ ψ))
        (hjι t)).symm.trans ((congrArg (fun z => (valueAt Z (K t)).hom.app _
          ((mapSpace.precomp (Local.sigmaι t ≫ j) Z).app _ z)) hψ).trans (hγt t)))
  refine ⟨β, (valueAt Z K₂).hom.app (op ⦋1⦌) ψ, hβo, ?_, ?_, hface false, hface true⟩
  · exact (SSet.δ_naturality_apply (valueAt Z K₂).hom 1 ψ).symm.trans
      ((congrArg _ hψ₁).trans eT)
  · refine (SSet.δ_naturality_apply (valueAt Z K₂).hom 0 ψ).symm.trans ?_
    refine (congrArg _ hβE.symm).trans ?_
    exact valueAt_hom_precomp hc β _

/-- A path of triangles over pinned paths of its first short edge and its end, with a pinned
source, has a pinned target in the same component. -/
theorem exists_pinned_triangle_end {Y : SimplicialObject (SimplicialObject SSet.{0})}
    {Γ : ((Y _⦋2⦌) _⦋0⦌) _⦋1⦌} {γ : ((pinned Y _⦋1⦌) _⦋0⦌) _⦋1⦌}
    {δ : ((pinned Y _⦋0⦌) _⦋0⦌) _⦋1⦌} {s : levelPoint (pinned Y) 2}
    (hΓ : ((Y _⦋2⦌) _⦋0⦌).δ 1 Γ = mapPoint (pinnedι Y) s)
    (hγ : faceAt (SimplexCategory.δ (2 : Fin 3)) Γ = imageAt (pinnedι Y) γ)
    (hδ : faceAt (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) Γ = imageAt (pinnedι Y) δ)
    (hγ₁ : ((pinned Y _⦋1⦌) _⦋0⦌).δ 1 γ = edgeOf (pinned Y) s 0 1)
    (hδ₁ : ((pinned Y _⦋0⦌) _⦋0⦌).δ 1 δ =
      Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) s) :
    ∃ L : levelPoint (pinned Y) 2, mapPoint (pinnedι Y) L = ((Y _⦋2⦌) _⦋0⦌).δ 0 Γ ∧
      edgeOf (pinned Y) L 0 1 = ((pinned Y _⦋1⦌) _⦋0⦌).δ 0 γ ∧
      Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) L = ((pinned Y _⦋0⦌) _⦋0⦌).δ 0 δ ∧
      SSet.π₀.mk s = SSet.π₀.mk L := by
  let col : Fin 3 → ((pinned Y _⦋0⦌) _⦋0⦌) _⦋1⦌ := ![columnAt 0 γ, columnAt 1 γ, δ]
  obtain ⟨σ, hσ, hσv⟩ := exists_pinned_columns (a := op ⦋2⦌) (b := op ⦋0⦌) Γ col fun v => by
    fin_cases v
    exacts [(columnAt_imageAt _ 0 γ).symm.trans
        ((congrArg (columnAt (W := Y) 0) hγ.symm).trans (columnAt_faceAt _ _ Γ)),
      (columnAt_imageAt _ 1 γ).symm.trans
        ((congrArg (columnAt (W := Y) 1) hγ.symm).trans (columnAt_faceAt _ _ Γ)),
      hδ.symm]
  have hvert : ∀ (i : Fin 2) (v : Fin 3), Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ v)
      (((pinned Y _⦋2⦌) _⦋0⦌).δ i σ) = ((pinned Y _⦋0⦌) _⦋0⦌).δ i (col v) := fun i v =>
    (SSet.δ_naturality_apply _ i σ).trans (congrArg _ (hσv v))
  have hσs : ((pinned Y _⦋2⦌) _⦋0⦌).δ 1 σ = s := by
    refine pinned_point_ext ((SSet.δ_naturality_apply _ 1 σ).trans
      ((congrArg _ hσ).trans hΓ)) fun v => (hvert 1 v).trans ?_
    have he : ∀ i : Fin 2, ((pinned Y _⦋0⦌) _⦋0⦌).δ 1 (columnAt i γ) =
        Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (![0, 1] i)) s := fun i =>
      (SSet.δ_naturality_apply _ 1 γ).symm.trans
        ((congrArg (Bridge.levelMap _) hγ₁).trans
          (IsPinned.levelMap_levelMap (by revert i; decide) s))
    fin_cases v
    exacts [he 0, he 1, hδ₁]
  have hface : faceAt (SimplexCategory.δ (2 : Fin 3)) σ = γ := by
    refine pinned_columns_ext (a := op ⦋1⦌) (b := op ⦋0⦌)
      ((faceAt_imageAt _ _ σ).symm.trans ((congrArg (faceAt (W := Y) _) hσ).trans hγ)) fun v =>
        (columnAt_faceAt _ v σ).trans ((hσv _).trans ?_)
    fin_cases v <;> rfl
  refine ⟨((pinned Y _⦋2⦌) _⦋0⦌).δ 0 σ,
    (SSet.δ_naturality_apply _ 0 σ).trans (congrArg _ hσ), ?_, hvert 0 2,
    SSet.π₀.sound (SSet.Edge.mk σ hσs rfl)⟩
  exact (congrArg (fun θ : ⦋1⦌ ⟶ ⦋2⦌ => Bridge.levelMap θ (((pinned Y _⦋2⦌) _⦋0⦌).δ 0 σ))
    (by decide : _ = SimplexCategory.δ (2 : Fin 3))).trans
      ((SSet.δ_naturality_apply _ 0 σ).trans (congrArg _ hface))

/-- The cells over pinned sides are squares of corners. -/
theorem exists_corner_of_cell (hF : Canon.IsInjectivelyFibrant Z)
    (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
    (β : (mapSpace (Local.part Local.cornerBoundary).toDiagram Z) _⦋0⦌)
    {L : levelPoint (pinned (diagramCells Z)) 2} {t : levelPoint (pinned (diagramCells Z)) 1}
    {c : Fin 2 → ((pinned (diagramCells Z) _⦋0⦌) _⦋1⦌) _⦋0⦌}
    (hL : mapPoint (pinnedι (diagramCells Z)) L = boundaryTop β)
    (ht : mapPoint (pinnedι (diagramCells Z)) t = cellValue β
      (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)
      (pairFace_mem_cornerBoundary (by decide) (by decide) (Or.inl (by decide))
        (Or.inr (Or.inr (by decide)))))
    (hc : ∀ i : Fin 2, imageAt (pinnedι (diagramCells Z)) (c i) =
      cellValue β (SimplexCategory.const ⦋0⦌ ⦋3⦌ (![1, 3] i)) (SimplexCategory.δ (2 : Fin 3))
        (pairFace_mem_cornerBoundary (by fin_cases i <;> decide) (by decide)
          (Or.inl (by fin_cases i <;> decide))
          (Or.inl (by fin_cases i; exacts [Or.inr (by decide), Or.inl (by decide)]))))
    (hbot : ∀ i : Fin 2, Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) t =
      ((pinned (diagramCells Z) _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) (c i))
    (htop : ∀ i : Fin 2, Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (![0, 2] i)) L =
      ((pinned (diagramCells Z) _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) (c i))
    (w : (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ))).isPinned.Cell
        (edgeOf (pinned (diagramCells Z)) t 0 1) (edgeOf (pinned (diagramCells Z)) L 0 2)) :
    ∃ y k, (cornerBoundaryMap Z).app (op ⦋0⦌) y = β ∧
      mapPoint (pinnedι (diagramCells Z)) L = cornerTop y ∧
      imageAt (pinnedι (diagramCells Z)) k = cornerBox y ∧
      HoPoint.arrow w = HoArrow.ofEdge k := by
  obtain ⟨θ, hθ, hθ'⟩ := exists_bijective_cornerFillers hF hZ β hL ht hc hbot htop
  obtain ⟨z, rfl⟩ := hθ.2 w
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective z
  let y := (pullback.fst (cornerBoundaryMap Z) (SSet.const (X := Δ[0]) β)).app (op ⦋0⦌) z
  have hy : (cornerBoundaryMap Z).app (op ⦋0⦌) y = β :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := cornerBoundaryMap Z) (g := SSet.const (X := Δ[0]) β)) (op ⦋0⦌)) z).trans (by
        change ((mapSpace (Local.part Local.cornerBoundary).toDiagram Z).map
          (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op) β = β
        rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id,
          Functor.map_id_apply])
  have hyv : ∀ {p q : ℕ} {α : ⦋p⦌ ⟶ ⦋3⦌} {γ : ⦋q⦌ ⟶ ⦋2⦌} (h₁ h₂),
      cellValue β α γ h₁ = cellValue y α γ h₂ := fun {p q α γ} h₁ h₂ =>
    (congrArg (fun z => cellValue z α γ h₁) hy.symm).trans rfl
  have hgrid : ∀ v : Fin 2, imageAt (pinnedι (diagramCells Z)) (c v) =
      (vertexApp (diagramCells Z) (op ⦋1⦌) (op ⦋1⦌) v).app (op ⦋0⦌) (cornerBox y) := fun v => by
    refine (hc v).trans ((hyv _ (pairFace_mem_corner (by fin_cases v <;> decide) (by decide)
      (Or.inl (by fin_cases v <;> decide)))).trans ?_)
    fin_cases v <;>
      exact ((map_fst_cellValue y _ (h' := pairFace_mem_corner (by decide) (by decide)
        (Or.inl (by decide)))).trans (cellValue_congr y (by decide) rfl)).symm
  obtain ⟨k, hk, hkc⟩ := exists_pinned_grid (cornerBox y) c hgrid
  have row : ∀ (j : Fin 2) (P : levelPoint (pinned (diagramCells Z)) 1),
      mapPoint (pinnedι _) P = rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) (cornerBox y) →
      (∀ i, Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) P =
        ((pinned (diagramCells Z) _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌)
          (c i)) →
      rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) k = P := fun j P hP hPv =>
    pinned_point_ext ((rowAt_imageAt _ _ k).symm.trans
      ((congrArg (rowAt (W := diagramCells Z) _) hk).trans hP.symm)) fun i =>
        (levelMap_vertex_row k i j).trans ((congrArg _ (hkc i)).trans (hPv i).symm)
  have hsrc : edgeSource (pinned (diagramCells Z) _⦋1⦌) k =
      edgeOf (pinned (diagramCells Z)) t 0 1 :=
    (row 0 t (ht.trans ((hyv _ (pairFace_mem_corner (by decide) (by decide)
        (Or.inl (by decide)))).trans ((cellValue_congr y rfl (by decide)).trans
          (map_snd_cellValue y _ (h' := pairFace_mem_corner (by decide) (by decide)
            (Or.inl (by decide)))).symm))) hbot).trans (edgeOf_self t).symm
  have hLk : mapPoint (pinnedι (diagramCells Z)) L = cornerTop y := hL.trans (hyv _ _)
  have htgt : edgeTarget (pinned (diagramCells Z) _⦋1⦌) k =
      edgeOf (pinned (diagramCells Z)) L 0 2 :=
    row 1 _ ((IsPinned.mapPoint_edgeOf _ L 0 2).trans
      ((congrArg (edgeOf (diagramCells Z) · 0 2) hLk).trans (edgeTarget_cornerBox y).symm)) fun i =>
        (IsPinned.levelMap_levelMap (ψ := SimplexCategory.const ⦋0⦌ ⦋2⦌ (![0, 2] i))
          (by revert i; decide) L).trans (htop i)
  exact ⟨y, k, hy, hLk, hk, hθ' z k hk hkc hsrc htgt⟩

/-- The ends of the bottom are the lower ends of the two columns. -/
theorem levelMap_leftBottom (o : (mapSpace (Local.part Local.cornerLeft).toDiagram Z) _⦋0⦌)
    (i : Fin 2) :
    Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (leftBottom o) =
      ((diagramCells Z _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌)
        (cellValue o (SimplexCategory.const ⦋0⦌ ⦋3⦌ (![1, 3] i)) (SimplexCategory.δ (2 : Fin 3))
          (columnFace_mem_cornerLeft i (by decide))) := by
  have hm : Local.face (d := Local.Index.mk 1 (cellIndex 0 0)) (pairFace
      (SimplexCategory.const ⦋0⦌ ⦋3⦌ (![1, 3] i)) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)) ∈
        Local.cornerLeft := columnFace_mem_cornerLeft i (by decide)
  have e : SimplexCategory.const ⦋0⦌ ⦋1⦌ i ≫ SimplexCategory.mkOfLe (n := 3) 1 3 (by decide) =
      SimplexCategory.const ⦋0⦌ ⦋3⦌ ((![1, 3] : Fin 2 → Fin 4) i) := by
    fin_cases i <;> decide
  have hc : Local.face (d := Local.Index.mk 1 (cellIndex 0 1)) (pairFace
      (SimplexCategory.const ⦋0⦌ ⦋3⦌ (![1, 3] i)) (SimplexCategory.δ (2 : Fin 3))) ∈
        Local.cornerLeft := columnFace_mem_cornerLeft i (by decide)
  refine (map_fst_cellValue o _ (h' := e.symm ▸ hm)).trans ?_
  refine (cellValue_congr o (h' := hm) e rfl).trans ?_
  refine Eq.trans ?_ (map_snd_cellValue o (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
    (h := hc) (h' := hm)).symm
  exact cellValue_congr o rfl (by decide)

/-- The upper ends of the two columns. -/
theorem map_leftColumn (o : (mapSpace (Local.part Local.cornerLeft).toDiagram Z) _⦋0⦌)
    (i : Fin 2) :
    ((diagramCells Z _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌)
        (cellValue o (SimplexCategory.const ⦋0⦌ ⦋3⦌ (![1, 3] i)) (SimplexCategory.δ (2 : Fin 3))
          (columnFace_mem_cornerLeft i (by decide))) =
      cellValue o (SimplexCategory.const ⦋0⦌ ⦋3⦌ (![1, 3] i)) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)
        (columnFace_mem_cornerLeft i (by decide)) :=
  (map_snd_cellValue o (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
    (h := columnFace_mem_cornerLeft i (β := SimplexCategory.δ (2 : Fin 3)) (by decide))
    (h' := (show SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ SimplexCategory.δ (2 : Fin 3) =
      SimplexCategory.const ⦋0⦌ ⦋2⦌ 1 by decide) ▸ columnFace_mem_cornerLeft i (by decide))).trans
    (cellValue_congr o rfl (by decide))

/-- A pin of the bottom of left sides extends to pins of their columns. -/
theorem exists_pinned_leftColumn (hF : Canon.IsInjectivelyFibrant Z)
    (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
    (o : (mapSpace (Local.part Local.cornerLeft).toDiagram Z) _⦋0⦌)
    {t : levelPoint (pinned (diagramCells Z)) 1}
    (ht : mapPoint (pinnedι (diagramCells Z)) t = leftBottom o) (i : Fin 2) :
    ∃ c : ((pinned (diagramCells Z) _⦋0⦌) _⦋1⦌) _⦋0⦌,
      imageAt (pinnedι (diagramCells Z)) c = cellValue o (SimplexCategory.const ⦋0⦌ ⦋3⦌ (![1, 3] i))
        (SimplexCategory.δ (2 : Fin 3)) (columnFace_mem_cornerLeft i (by decide)) ∧
      Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) t =
        ((pinned (diagramCells Z) _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) c ∧
      mapPoint (pinnedι (diagramCells Z))
          (((pinned (diagramCells Z) _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app
            (op ⦋0⦌) c) = cellValue o (SimplexCategory.const ⦋0⦌ ⦋3⦌ (![1, 3] i))
          (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) (columnFace_mem_cornerLeft i (by decide)) ∧
      markOf (pinnedMark (diagramCells Z))
          (((pinned (diagramCells Z) _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app
            (op ⦋0⦌) c) =
        markOf (pinnedMark (diagramCells Z))
          (Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) t) := by
  obtain ⟨c, hc, hcb⟩ := exists_pinned_column (Y := diagramCells Z)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
    (rlp_map_column hF hZ _ (Function.injective_of_subsingleton (α := Fin 1) _))
    (cellValue o (SimplexCategory.const ⦋0⦌ ⦋3⦌ (![1, 3] i)) (SimplexCategory.δ (2 : Fin 3))
      (columnFace_mem_cornerLeft i (by decide)))
    (Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) t)
    ((levelMap_mapPoint (pinnedι (diagramCells Z)) _ t).symm.trans
      ((congrArg (Bridge.levelMap _) ht).trans (levelMap_leftBottom o i)))
  refine ⟨c, hc, hcb.symm, ?_, ?_⟩
  · exact (rowAt_imageAt (pinnedι (diagramCells Z)) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) c).symm.trans
      ((congrArg (rowAt (W := diagramCells Z) (a := 0) _) hc).trans (map_leftColumn o i))
  · exact (markOf_column (Y := diagramCells Z) c 1 0).trans
      (congrArg (markOf (pinnedMark (diagramCells Z))) hcb)

/-- The two ends of left sides with idle bottom have pins with one mark. -/
theorem exists_pinned_leftColumns (hF : Canon.IsInjectivelyFibrant Z)
    (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
    (o : (mapSpace (Local.part Local.cornerLeft).toDiagram Z) _⦋0⦌)
    {x : levelPoint (diagramCells Z) 0}
    (hbottom : SSet.π₀.mk (leftBottom o) =
      SSet.π₀.mk (Bridge.levelMap (SimplexCategory.σ (0 : Fin 1)) x)) :
    ∃ (a : MarkedBicat (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
        (isSegalSpace_cells_column hZ (1 : ℕ))))
      (t : levelPoint (pinned (diagramCells Z)) 1)
      (φ : (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
        (isSegalSpace_cells_column hZ (1 : ℕ))).isPinned.Cell t (idArr a).edge)
      (c : Fin 2 → ((pinned (diagramCells Z) _⦋0⦌) _⦋1⦌) _⦋0⦌),
      IsIso φ ∧ mapPoint (pinnedι (diagramCells Z)) t = leftBottom o ∧
      (∀ i : Fin 2, imageAt (pinnedι (diagramCells Z)) (c i) = cellValue o
        (SimplexCategory.const ⦋0⦌ ⦋3⦌ (![1, 3] i)) (SimplexCategory.δ (2 : Fin 3))
        (columnFace_mem_cornerLeft i (by decide))) ∧
      (∀ i : Fin 2, Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) t =
        ((pinned (diagramCells Z) _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app
          (op ⦋0⦌) (c i)) ∧
      (∀ i : Fin 2, mapPoint (pinnedι (diagramCells Z))
          (((pinned (diagramCells Z) _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app
            (op ⦋0⦌) (c i)) = cellValue o (SimplexCategory.const ⦋0⦌ ⦋3⦌ (![1, 3] i))
          (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) (columnFace_mem_cornerLeft i (by decide))) ∧
      ∀ i : Fin 2, markOf (pinnedMark (diagramCells Z))
          (((pinned (diagramCells Z) _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app
            (op ⦋0⦌) (c i)) = a.mark := by
  obtain ⟨a, t, φ, hφ, ht, hta, htb⟩ := exists_unit_edge (isSegalSpace_cells_row hZ (1 : ℕ))
    (isSegalSpace_cells_column hZ (1 : ℕ)) hbottom
  choose c hc hcb htop hm using exists_pinned_leftColumn hF hZ o ht
  refine ⟨a, t, φ, c, hφ, ht, hc, hcb, htop, fun i => (hm i).trans ?_⟩
  have e : ∀ i : Fin 2, SimplexCategory.const ⦋0⦌ ⦋1⦌ i =
      SimplexCategory.δ ((![1, 0] : Fin 2 → Fin 2) i) := by decide
  rw [e i]
  fin_cases i
  exacts [hta, htb]

/-- An adjointable short edge lifts to an arrow of marked pins out of a given pin of its start,
with a right adjoint. -/
theorem exists_pinned_shortEdge (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
    (o : (mapSpace (Local.part Local.cornerLeft).toDiagram Z) _⦋0⦌)
    {a : MarkedBicat (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ)))} {p : levelPoint (pinned (diagramCells Z)) 0}
    (hp : mapPoint (pinnedι (diagramCells Z)) p = cellValue o (SimplexCategory.const ⦋0⦌ ⦋3⦌ 1)
      (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) (columnFace_mem_cornerLeft 0 (by decide)))
    (hpm : markOf (pinnedMark (diagramCells Z)) p = a.mark)
    (hadj : IsAdjointable (diagramCells Z) (leftEdge o)) :
    ∃ (b : MarkedBicat _) (f : a ⟶ b) (g : b ⟶ a), Nonempty (Bicategory.Adjunction f g) ∧
      mapPoint (pinnedι (diagramCells Z)) f.edge = leftEdge o ∧
        Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) f.edge = p := by
  let h := isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
    (isSegalSpace_cells_column hZ (1 : ℕ))
  obtain ⟨y₁, hy₁⟩ := exists_pinned_vertex (isSegalSpace_cells_row hZ (1 : ℕ))
    (isSegalSpace_cells_column hZ (1 : ℕ))
    (Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)) (leftEdge o))
  obtain ⟨F, hF', hFv⟩ := exists_pinned_point (leftEdge o) ![p, y₁] fun i => by
    fin_cases i
    exacts [hp.trans (Eq.trans (cellValue_congr o (h' :=
        (congrArg (fun θ : ⦋0⦌ ⟶ ⦋3⦌ => Local.face (d := Local.Index.mk 1 (cellIndex 0 0))
          (pairFace θ _) ∈ Local.cornerLeft) (by decide : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫
            SimplexCategory.mkOfLe (n := 3) 1 2 _ =
              SimplexCategory.const ⦋0⦌ ⦋3⦌ 1)).mpr (columnFace_mem_cornerLeft 0 (by decide)))
        (show SimplexCategory.const ⦋0⦌ ⦋3⦌ ((![1, 3] : Fin 2 → Fin 4) 0) =
          SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ SimplexCategory.mkOfLe (n := 3) 1 2 (by decide)
            by decide) rfl) (map_fst_cellValue o _).symm), hy₁]
  let b : MarkedBicat h := ⟨markOf (pinnedMark (diagramCells Z)) y₁⟩
  let f : a ⟶ b := ⟨F, (congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => markOf (pinnedMark _) (Bridge.levelMap θ F))
      (by decide : SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).trans
        ((congrArg (markOf _) (hFv 0)).trans hpm),
    (congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => markOf (pinnedMark _) (Bridge.levelMap θ F))
      (by decide : SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).trans
        (congrArg (markOf _) (hFv 1))⟩
  obtain ⟨g, ⟨adj⟩⟩ := exists_rightAdjoint (isSegalSpace_cells_row hZ (1 : ℕ))
    (isSegalSpace_cells_column hZ (1 : ℕ))
    (isCompleteSegalSpace_cells_row hZ (1 : ℕ) (op ⦋2⦌)) f (hF'.symm ▸ hadj)
  exact ⟨b, f, g, ⟨adj⟩, hF', hFv 0⟩

/-- **Existence.** Left sides with idle bottom and adjointable short edge have a universal cap. -/
theorem exists_isUnitCorner (hF : Canon.IsInjectivelyFibrant Z)
    (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
    (o : (mapSpace (Local.part Local.cornerLeft).toDiagram Z) _⦋0⦌)
    {x : levelPoint (diagramCells Z) 0}
    (hbottom : SSet.π₀.mk (leftBottom o) =
      SSet.π₀.mk (Bridge.levelMap (SimplexCategory.σ (0 : Fin 1)) x))
    (hadj : IsAdjointable (diagramCells Z) (leftEdge o)) :
    ∃ y, (cornerLeftMap Z).app (op ⦋0⦌) y = o ∧ IsUnitCorner y hZ := by
  let h := isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
    (isSegalSpace_cells_column hZ (1 : ℕ))
  obtain ⟨a, t, φ, c, hφ, ht, hc, hcb, htop, htopm⟩ := exists_pinned_leftColumns hF hZ o hbottom
  let top : Fin 2 → levelPoint (pinned (diagramCells Z)) 0 := fun i =>
    ((pinned (diagramCells Z) _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) (c i)
  obtain ⟨b, f, g, ⟨adj⟩, hf, hf₀⟩ :=
    exists_pinned_shortEdge hZ o (htop 0) (htopm 0) hadj
  -- a triangle of the two, moved over the left sides
  obtain ⟨s, hs₁, hs₂⟩ := h.exists_two f.edge g.edge (f.end_eq.trans g.start_eq.symm)
  have hse : markOf (pinnedMark (diagramCells Z))
      (Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) s) =
        markOf (pinnedMark (diagramCells Z)) (top 1) :=
    ((congrArg (markOf _)
      (IsPinned.levelMap_edge_vertex s (i := 1) (j := 2) (by decide)).2).symm.trans
      ((IsMarked.mark_eq_of_π₀_eq _ (IsMarked.π₀_levelMap_eq _ hs₂)).trans g.end_eq)).trans
        (htopm 1).symm
  have := (h.row (op ⦋1⦌)).kanComplex_obj (op ⦋0⦌)
  have := (h.row (op ⦋0⦌)).kanComplex_obj (op ⦋0⦌)
  obtain ⟨e₁⟩ := nonempty_edge_of_π₀_mk_eq _ hs₁
  obtain ⟨e₂⟩ := nonempty_edge_of_π₀_mk_eq _ (h.π₀_eq_of_mark_eq hse)
  obtain ⟨β, Γ, hβ, hΓ₁, hΓ₀, hΓa, hΓb⟩ := exists_extend_left hF hZ o
    (mapPoint (pinnedι _) s) (imageAt (pinnedι _) e₁.edge) (imageAt (pinnedι _) e₂.edge)
    ((SSet.δ_naturality_apply _ 1 e₁.edge).symm.trans ((congrArg (mapPoint _) e₁.src_eq).trans
      ((IsPinned.mapPoint_edgeOf _ s 0 1).trans (congrArg (fun θ : ⦋1⦌ ⟶ ⦋2⦌ =>
        Bridge.levelMap θ (mapPoint (pinnedι _) s)) (by decide)))))
    ((SSet.δ_naturality_apply _ 0 e₁.edge).symm.trans ((congrArg (mapPoint _) e₁.tgt_eq).trans hf))
    ((SSet.δ_naturality_apply _ 1 e₂.edge).symm.trans ((congrArg (mapPoint _) e₂.src_eq).trans
      (levelMap_mapPoint _ _ s).symm))
    ((SSet.δ_naturality_apply _ 0 e₂.edge).symm.trans
      ((congrArg (mapPoint _) e₂.tgt_eq).trans (htop 1)))
  obtain ⟨L, hL, hL₀₁, hL₂, hπ⟩ :=
    exists_pinned_triangle_end hΓ₁ hΓa hΓb e₁.src_eq e₂.src_eq
  have hL₀₁' : edgeOf (pinned (diagramCells Z)) L 0 1 = f.edge := hL₀₁.trans e₁.tgt_eq
  obtain ⟨hv₀, hv₁⟩ := IsPinned.levelMap_edge_vertex L (i := (0 : Fin 3)) (j := 1) (by decide)
  let g' : b ⟶ a := ⟨edgeOf (pinned (diagramCells Z)) L 1 2,
    (congrArg (markOf _) ((IsPinned.levelMap_edge_vertex L (i := 1) (j := 2) (by decide)).1.trans
      hv₁.symm)).trans ((congrArg (fun e => markOf (pinnedMark _) (endOf e)) hL₀₁').trans f.end_eq),
    (congrArg (markOf _) ((IsPinned.levelMap_edge_vertex L (i := 1) (j := 2) (by decide)).2.trans
      (hL₂.trans e₂.tgt_eq))).trans (htopm 1)⟩
  obtain ⟨ig⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := h.isPinned.segal 1)
    (p := g.point) (q := g'.point) (hs₂.symm.trans (IsMarked.π₀_levelMap_eq _ hπ))
  let adj' := adj.ofIsoRight (isoOfCell ig)
  let i₀₁ : h.isPinned.Cell (edgeOf (pinned (diagramCells Z)) L 0 1) f.edge :=
    eqToHom (congrArg HoPoint.mk hL₀₁')
  let i₁₂ : h.isPinned.Cell (edgeOf (pinned (diagramCells Z)) L 1 2) g'.edge := 𝟙 _
  let m : h.isPinned.Cell (edgeOf (pinned (diagramCells Z)) L 0 2) (compArr f g').edge :=
    bracket (i := 0) (j := 1) (k := 2) (f := f) (g := g') (by decide) (by decide) i₀₁ i₁₂
  have : IsIso m := isIso_bracket _ _
  let u : h.isPinned.Cell (idArr a).edge (compArr f g').edge := adj'.unit
  let φ' : h.isPinned.Cell (edgeOf (pinned (diagramCells Z)) t 0 1) (idArr a).edge :=
    eqToHom (congrArg HoPoint.mk (edgeOf_self t)) ≫ φ
  -- the square
  have hrest : ∀ {p q : ℕ} {α : ⦋p⦌ ⟶ ⦋3⦌} {γ : ⦋q⦌ ⟶ ⦋2⦌} (h₁ h₂),
      cellValue o α γ h₁ = cellValue β α γ h₂ := fun {p q α γ} h₁ h₂ =>
    (congrArg (fun z => cellValue z α γ h₁) hβ.symm).trans rfl
  obtain ⟨y, k, hy, hLk, hk, hw⟩ := exists_corner_of_cell hF hZ β (L := L) (t := t) (c := c)
    (hL.trans hΓ₀) (ht.trans (hrest _ _)) (fun i => (hc i).trans (hrest _ _)) hcb (fun i => by
      fin_cases i
      · exact (hv₀.symm.trans (congrArg startOf hL₀₁')).trans
          ((congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => Bridge.levelMap θ f.edge) (by decide :
            SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).trans hf₀)
      · exact hL₂.trans e₂.tgt_eq) (φ' ≫ u ≫ inv m)
  refine ⟨y, ?_, L, t, k, φ' ≫ u ≫ inv m, a, b, f, g', i₀₁, i₁₂, φ', adj', hLk, hk, hw,
    inferInstance, inferInstance, inferInstance, ?_⟩
  · exact (boundaryLeftMap_app y).symm.trans
      ((congrArg (fun z => (boundaryLeftMap Z).app (op ⦋0⦌) z) hy).trans hβ)
  · show (φ' ≫ u ≫ inv m) ≫ m = φ' ≫ u
    simp only [φ', Category.assoc, IsIso.inv_hom_id, Category.comp_id]

end CobordismLow.DimensionTwo.DualPart
