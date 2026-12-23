/-
The pieces of a framed bordism over grids as open subsets of the manifold of its restriction.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BallsFunctor.Opens
import Canon.Bridge.Proofs.FactorizationHomology.GridValues.CutBoxes
import Canon.Bridge.Proofs.FactorizationHomology.GridValues.Pieces

/-!
# Pieces over grids and pieces over boxes

The grids subordinate to the intervals of a vertex of the framed bordisms are boxes in the
cutting intervals of its restriction, and their families of pieces are, up to the numbering of
the cells, the families of the open pieces of the manifold of the restriction.

## Main definitions

* `HigherBord.PBordFrGamma.gridToCutBoxes`: the functor from grids to boxes.
* `HigherBord.PBordFrGamma.piecesIso`: the natural isomorphism of families of pieces.
-/

universe w

open CategoryTheory Opposite Simplicial InfinityCat FactorizationHomology
open Canon (MultiSimplex OpenTuple)
open Canon.Bordism (IntervalGrid CutBoxes point₀)

noncomputable section

namespace HigherBord

namespace PBordFrGamma

variable {n : ℕ} {K : Fin n → SimplexCategory}
  (x : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌)

/-- The cutting intervals of the restriction of a vertex to the topological simplex. -/
abbrev restrictedIntervals : IntervalGrid (fun i ↦ (K i).len) 0 :=
  (FramedTuple.toOfDim (a := ⦋0⦌) x).family.intervals

/-- The left ends of a vertex are those of its restriction. -/
theorem leftEnd_eq_lo (d : Fin n) (j : Fin ((K d).len + 1)) :
    leftEnd x d j = (restrictedIntervals x d).lo j point₀ := by
  show _ = (x.1.1 d).a j (stdIncl 0 point₀)
  rw [Subsingleton.elim (stdIncl 0 point₀) (ExtSimplex.vertex 0)]
  rfl

/-- The right ends of a vertex are those of its restriction. -/
theorem rightEnd_eq_hi (d : Fin n) (j : Fin ((K d).len + 1)) :
    rightEnd x d j = (restrictedIntervals x d).hi j point₀ := by
  show _ = (x.1.1 d).b j (stdIncl 0 point₀)
  rw [Subsingleton.elim (stdIncl 0 point₀) (ExtSimplex.vertex 0)]
  rfl

/-- The grids subordinate to the intervals of a vertex as boxes in the cutting intervals of its
restriction. -/
abbrev gridToCutBoxes :
    Grid.{w} K (leftEnd x) (rightEnd x) ⥤ CutBoxes (K : MultiSimplex n) (restrictedIntervals x) :=
  Grid.toCutBoxes (restrictedIntervals x) (leftEnd_eq_lo x) (rightEnd_eq_hi x)

/-- The families of open pieces of the restriction over the boxes of grids. -/
abbrev restrictedPieces : Grid.{w} K (leftEnd x) (rightEnd x) ⥤ FrFam.{w} n :=
  gridToCutBoxes x ⋙
    CutBoxes.pieces (restrictedManifold x) (K : MultiSimplex n) (restrictedIntervals x) ⋙
    OpenTuple.piecesFunctor.{w} (restrictedManifold x) (ContinuousLinearMap.id ℝ _)
      Function.injective_id

/-- A member of the open pieces over the boxes of a grid is the part over the box of its cell. -/
theorem pieceManifold_box_eq (g : Grid.{w} K (leftEnd x) (rightEnd x))
    (i : Fin (∏ d, (g.shape d).len)) :
    pieceManifold x (g.isOpen_box (tupleRenumber n g.shape i)) =
      (restrictedManifold x).openPiece (ContinuousLinearMap.id ℝ _) Function.injective_id
        (((CutBoxes.pieces (restrictedManifold x) (K : MultiSimplex n) (restrictedIntervals x)).obj
          ((gridToCutBoxes x).obj g)).member i) := by
  rw [pieceManifold_eq_openPiece]
  refine congrArg _ (TopologicalSpace.Opens.ext ?_)
  ext p
  exact (Set.ext_iff.1 (Grid.box_toCutBoxes (restrictedIntervals x) (leftEnd_eq_lo x)
    (rightEnd_eq_hi x) g i) p.1.2).symm

end PBordFrGamma

end HigherBord

namespace FactorizationHomology.Emb1

variable {n : ℕ}

/-- Equal framed manifolds include in each other. -/
def inclOfEq {M M' : FramedManifold n} (h : M = M') :
    Emb1 (Sum.inr M : Piece n) (Sum.inr M') :=
  incl M M' (h ▸ subset_rfl) (by subst h; exact Topology.IsOpenEmbedding.id)

/-- A composite of inclusions of equal framed manifolds is one. -/
theorem inclOfEq_comp_inclOfEq {M M' M'' : FramedManifold n} (h : M = M') (h' : M' = M'') :
    (inclOfEq h').comp (inclOfEq h) = inclOfEq (h.trans h') :=
  Emb1.ext (ContinuousMap.ext fun _ ↦ rfl) (ContinuousMap.ext fun _ ↦ one_mul 1)

/-- Equal embeddings in the same member give equal slots. -/
theorem inr_mk_congr {P : Piece n} (Y : FrFam.{w} n) (j : Fin Y.card)
    {e e' : Emb1 P (Y.piece j)} (h : e = e') :
    (Sum.inr ⟨j, e⟩ : FrFam.Slot P Y) = Sum.inr ⟨j, e'⟩ :=
  congrArg (fun e ↦ Sum.inr (Sigma.mk j e)) h

/-- The inclusion of a member in itself at the same index is an identity slot. -/
theorem inr_inclOfEq_eq_inr_id {N : ℕ} (M : Fin N → FramedManifold n) {i j : Fin N} (h : j = i)
    (e : M i = M j) :
    (Sum.inr ⟨j, inclOfEq e⟩ : FrFam.Slot (Sum.inr (M i))
      (FrFam.of.{w} fun k ↦ (Sum.inr (M k) : Piece n))) = Sum.inr ⟨i, Emb1.id _⟩ := by
  subst h
  exact congrArg (fun e ↦ Sum.inr (Sigma.mk j e))
    (Emb1.ext (ContinuousMap.ext fun _ ↦ rfl) rfl)

end FactorizationHomology.Emb1

namespace HigherBord

namespace PBordFrGamma

variable {n : ℕ} {K : Fin n → SimplexCategory}
  (x : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌)

/-- The open pieces over the boxes of a grid, renumbered as its pieces. -/
def renumberHom (g : Grid.{w} K (leftEnd x) (rightEnd x)) :
    (restrictedPieces.{w} x).obj g ⟶ (pieces x).obj g :=
  ⟨fun i ↦ Sum.inr ⟨tupleRenumber n g.shape i,
      Emb1.inclOfEq (pieceManifold_box_eq x g i).symm⟩,
    fun _ _ _ _ _ hne h h' ↦ (hne ((tupleRenumber n g.shape).injective
      ((congrArg Sigma.fst (Sum.inr.inj h)).trans
        (congrArg Sigma.fst (Sum.inr.inj h')).symm))).elim⟩

/-- The part over a box of a grid is the open piece at the tuple of its cell. -/
theorem pieceManifold_eq_member (g : Grid.{w} K (leftEnd x) (rightEnd x))
    (j : Fin (DeltaN.numCells g.shape)) :
    pieceManifold x (g.isOpen_box j) =
      (restrictedManifold x).openPiece (ContinuousLinearMap.id ℝ _) Function.injective_id
        (((CutBoxes.pieces (restrictedManifold x) (K : MultiSimplex n) (restrictedIntervals x)).obj
          ((gridToCutBoxes x).obj g)).member ((tupleRenumber n g.shape).symm j)) :=
  (congrArg (fun k ↦ pieceManifold x (g.isOpen_box k))
    ((tupleRenumber n g.shape).apply_symm_apply j)).symm.trans (pieceManifold_box_eq x g _)

/-- The pieces of a grid, renumbered as the open pieces over its boxes. -/
def renumberInv (g : Grid.{w} K (leftEnd x) (rightEnd x)) :
    (pieces x).obj g ⟶ (restrictedPieces.{w} x).obj g :=
  ⟨fun j ↦ Sum.inr ⟨(tupleRenumber n g.shape).symm j,
      Emb1.inclOfEq (pieceManifold_eq_member x g j)⟩,
    fun _ _ _ _ _ hne h h' ↦ (hne ((tupleRenumber n g.shape).symm.injective
      ((congrArg Sigma.fst (Sum.inr.inj h)).trans
        (congrArg Sigma.fst (Sum.inr.inj h')).symm))).elim⟩

/-- The two renumberings are inverse. -/
def renumberIso (g : Grid.{w} K (leftEnd x) (rightEnd x)) :
    (restrictedPieces.{w} x).obj g ≅ (pieces x).obj g where
  hom := renumberHom x g
  inv := renumberInv x g
  hom_inv_id := Subtype.ext <| funext fun i ↦ by
    exact (Emb1.inr_mk_congr ((restrictedPieces.{w} x).obj g)
        ((tupleRenumber n g.shape).symm (tupleRenumber n g.shape i))
        (Emb1.inclOfEq_comp_inclOfEq (pieceManifold_box_eq x g i).symm
          (pieceManifold_eq_member x g (tupleRenumber n g.shape i)))).trans
      (Emb1.inr_inclOfEq_eq_inr_id.{w}
        (fun k ↦ (restrictedManifold x).openPiece (ContinuousLinearMap.id ℝ _)
          Function.injective_id
          (((CutBoxes.pieces (restrictedManifold x) (K : MultiSimplex n)
            (restrictedIntervals x)).obj ((gridToCutBoxes x).obj g)).member k))
        ((tupleRenumber n g.shape).symm_apply_apply i) _)
  inv_hom_id := Subtype.ext <| funext fun j ↦ by
    exact (Emb1.inr_mk_congr ((pieces x).obj g)
        (tupleRenumber n g.shape ((tupleRenumber n g.shape).symm j))
        (Emb1.inclOfEq_comp_inclOfEq (pieceManifold_eq_member x g j)
          (pieceManifold_box_eq x g ((tupleRenumber n g.shape).symm j)).symm)).trans
      (Emb1.inr_inclOfEq_eq_inr_id.{w} (fun k ↦ pieceManifold x (g.isOpen_box k))
        ((tupleRenumber n g.shape).apply_symm_apply j) _)

/-- The open pieces of the restriction over the boxes of grids are the pieces of the vertex,
naturally in the grid. -/
def piecesIso : restrictedPieces.{w} x ≅ pieces x :=
  NatIso.ofComponents (renumberIso x) fun {g g'} f ↦ Subtype.ext <| funext fun i ↦ by
    let φ := (CutBoxes.pieces (restrictedManifold x) (K : MultiSimplex n)
      (restrictedIntervals x)).map ((gridToCutBoxes x).map f)
    have hcell : Grid.cells.map f (tupleRenumber n g.shape i) =
        (φ.1.toFun i).map (tupleRenumber n g'.shape) :=
      Grid.cells_map_tupleRenumber _ _ _ f i
    change FrFam.Slot.comp (renumberHom.{w} x g').1
        (OpenTuple.pieceSlot.{w} (ContinuousLinearMap.id ℝ _) Function.injective_id φ i) =
      FrFam.Slot.comp (piecesMap x f).1 ((renumberHom.{w} x g).1 i)
    rcases hi : φ.1.toFun i with - | j
    · refine (congrArg (FrFam.Slot.comp (renumberHom.{w} x g').1)
        (OpenTuple.pieceSlot_of_none.{w} _ _ φ hi)).trans ?_
      refine Eq.symm (FrFam.Slot.comp_inr_inl (Y := pieceFam x g) (Z := pieceFam x g')
        (piecesMap x f).1 _ _ (u := PUnit.unit) ?_)
      change FrFam.Slot.ofOption (Y := pieceFam x g')
        (Grid.cells.map f (tupleRenumber n g.shape i)) _ = _
      rw [hcell, hi]
      rfl
    · refine (congrArg (FrFam.Slot.comp (renumberHom.{w} x g').1)
        (OpenTuple.pieceSlot_of_some.{w} _ _ φ hi)).trans ?_
      have hcell' : Grid.cells.map f (tupleRenumber n g.shape i) =
          some (tupleRenumber n g'.shape j) := by rw [hcell, hi]; rfl
      refine Eq.trans ?_ (FrFam.Slot.comp_inr_inr (Y := pieceFam x g) (Z := pieceFam x g')
        (piecesMap x f).1 _ _ (m := tupleRenumber n g'.shape j)
        (e' := Emb1.incl (pieceManifold x (g.isOpen_box _)) (pieceManifold x (g'.isOpen_box _))
          (pieceGraph_mono x (Grid.box_subset f hcell'))
          (isOpenEmbedding_inclusion x (Grid.box_subset f hcell') (g.isOpen_box _))) ?_).symm
      rotate_left
      · change FrFam.Slot.ofOption (Y := pieceFam x g')
          (Grid.cells.map f (tupleRenumber n g.shape i)) _ = _
        rw [hcell']
        exact FrFam.Slot.ofOption_some_of_eq_some (Y := pieceFam x g')
          (Emb1.incl?_eq_some (pieceGraph_mono x (Grid.box_subset f hcell'))
            (isOpenEmbedding_inclusion x (Grid.box_subset f hcell') (g.isOpen_box _)))
      exact Emb1.inr_mk_congr (pieceFam x g') _
        (Emb1.ext (ContinuousMap.ext fun _ ↦ rfl) (ContinuousMap.ext fun _ ↦ rfl))

end PBordFrGamma

end HigherBord
