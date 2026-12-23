/-
Cubes below a manifold as unions of split plain cubes.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.CubesBelow
import Canon.ChainFactorization.DefectTriple.Proofs.PairNerve
import Canon.Lemmas.FactorizationHomology.Properties.PieceUnion
import Canon.Lemmas.FieldTheoryResults.DefectTriple.PieceUnions
import Canon.Lemmas.FieldTheoryResults.DefectTriple.RectEmbeddings
import Canon.Lemmas.FieldTheoryResults.DefectTriple.SplitCubeHoms

/-!
# Cubes below a manifold as unions of split plain cubes

The unions of cubes below a manifold go to the formal unions of their cubes, the manifold to the
union of its one piece.  Composition with the merging of the cubes identifies the morphisms out of
unions of cubes with all embeddings, so this is a functor, natural up to merging to the inclusion
of pieces among formal unions, and a homotopy equivalence on maps out of the unions of cubes.

See more: Lurie, *Classification of topological field theories*, Construction 4.1.18.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.cubeEmbHomeomorph`: embeddings of cubes as morphisms of formal unions.
* `FieldTheoryResults.DefectTriple.cubesBelowFunctor`, `belowUnions`: the two functors.
* `FieldTheoryResults.DefectTriple.partsMap_comp_partsMerge`: naturality of the merging.
* `FieldTheoryResults.DefectTriple.exists_homotopyEquiv_cubesBelowFunctor`: maps out of the cubes.
-/

open CategoryTheory Topology Set InfinityCat FactorizationHomology ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {d n : ℕ}

variable (d) in
/-- The piece as a union: of its cubes, or of one piece for a manifold. -/
def partsUnion : Piece n → DefectUnion d n
  | Sum.inl k => splitCubes (plainUnion d n k)
  | Sum.inr X => pieceUnion d (Sum.inr X)

/-- The split plain cubes are plain split pieces. -/
theorem isPlainSplit_cube : (DefectPiece.cube d n false true).IsPlainSplit :=
  ⟨eq_empty_of_forall_notMem fun _ hp => Bool.false_ne_true hp.1, rfl, rfl⟩

variable (d) in
/-- The merging of the cubes into their union. -/
def partsMerge : ∀ P : Piece n, partsUnion d P ⟶ pieceUnion d P
  | Sum.inl k => mergeParts (S := splitCubes (plainUnion d n k))
      (fun _ => isPlainSplit_cube) (Emb1.isUnion_inclCubes (singleCubes k))
  | Sum.inr _ => 𝟙 _

/-! ### Embeddings of cubes as morphisms -/

variable {P Q : Piece n} {k : ℕ}

/-- The cubes of a morphism to a piece are disjoint. -/
theorem disjoint_range_atomEmb (g : splitCubes (plainUnion d n k) ⟶ pieceUnion d Q) (i j : Fin k)
    (hij : i ≠ j) : Disjoint (range (atomEmb g i).map) (range (atomEmb g j).map) :=
  disjoint_left.2 fun _ ⟨p, hp⟩ ⟨q, hq⟩ => hij (congrArg Sigma.fst
    (g.2 (a₁ := ⟨i, p⟩) (a₂ := ⟨j, q⟩) ((mapPts_eq_mapPts_iff _ _ _ _).2 (hp.trans hq.symm))))

/-- The embedding of a piece depends continuously on the morphism. -/
theorem continuous_atomEmb {S : DefectUnion d n} (t : Fin S.card) :
    Continuous fun g : S ⟶ pieceUnion d Q => atomEmb g t := by
  let Y : Fin (pieceUnion d Q).card → Type := fun j => S.atom t ⟶ (pieceUnion d Q).atom j
  let v : (Σ j, Y j) → Emb1 (S.atom t).piece Q := fun z => z.2.1
  have hv : Continuous v := continuous_sigma fun _ => continuous_subtype_val
  exact hv.comp ((continuous_apply t).comp continuous_subtype_val)

variable (d k Q) in
/-- **Embeddings of a union of cubes in a piece are the morphisms of the formal union of its
cubes.** -/
def cubeEmbHomeomorph :
    Emb1 (Sum.inl k : Piece n) Q ≃ₜ (splitCubes (plainUnion d n k) ⟶ pieceUnion d Q) where
  toFun e := partsMerge d (Sum.inl k) ≫ pieceHom e
  invFun g := Emb1.glueCubes (singleCubes k) (atomEmb g) (disjoint_range_atomEmb g)
  left_inv e := (Emb1.eq_glueCubes _ _ _ e fun _ => rfl).symm
  right_inv g := Subtype.ext (funext fun t => by
    obtain ⟨_, hx⟩ := eq_unionComponent ((partsMerge d (Sum.inl k) ≫ pieceHom
      (Emb1.glueCubes (singleCubes k) (atomEmb g) (disjoint_range_atomEmb g))).1 t)
    obtain ⟨ha, hg⟩ := eq_unionComponent (g.1 t)
    exact hx.trans ((congrArg (unionComponent ha)
      (Emb1.glueCubes_comp_inclCubes (singleCubes k) _ (disjoint_range_atomEmb g) t)).trans
        hg.symm))
  continuous_toFun := (FormalUnion.continuous_comp DefectPiece.continuous_comp _ _ _).comp
    (continuous_const.prodMk (continuous_pieceHom _ _))
  continuous_invFun := Emb1.continuous_glueCubes _ _ (fun g => disjoint_range_atomEmb g)
    fun i => continuous_atomEmb (S := splitCubes (plainUnion d n k)) i

/-! ### The functors -/

variable {G : FramedManifold n}

variable (k Q) in
/-- Morphisms out of a union of cubes are those that lift along the merging. -/
theorem isHomeomorph_comp_partsMerge_cubes :
    IsHomeomorph fun g : partsUnion d (Sum.inl k : Piece n) ⟶ partsUnion d Q =>
      g ≫ partsMerge d Q := by
  rcases Q with l | Y
  · have : ∀ t, PreconnectedSpace ((splitCubes (plainUnion d n k)).atom t).piece.pts := fun _ =>
      inferInstanceAs (PreconnectedSpace (Fin 1 × Cube n))
    exact isHomeomorph_comp_mergeParts (T := splitCubes (plainUnion d n k))
      (fun _ => isPlainSplit_cube) (Emb1.isUnion_inclCubes (singleCubes l))
  · exact (funext fun g => Category.comp_id g :
      (fun g : partsUnion d (Sum.inl k : Piece n) ⟶ partsUnion d (Sum.inr Y) =>
        g ≫ partsMerge d (Sum.inr Y)) = id) ▸ (Homeomorph.refl _).isHomeomorph

/-- Morphisms below the manifold are those that lift along the merging. -/
theorem isHomeomorph_comp_partsMerge (e : Emb1 P Q) (hm : IsBelow G e) :
    IsHomeomorph fun g : partsUnion d P ⟶ partsUnion d Q => g ≫ partsMerge d Q := by
  rcases P with k | X
  · exact isHomeomorph_comp_partsMerge_cubes Q k
  · rcases Q with l | Y
    · exact hm.elim
    · exact (funext fun g => Category.comp_id g :
        (fun g : partsUnion d (Sum.inr X : Piece n) ⟶ partsUnion d (Sum.inr Y) =>
          g ≫ partsMerge d (Sum.inr Y)) = id) ▸ (Homeomorph.refl _).isHomeomorph

variable (d) in
/-- The morphism of unions of cubes of an embedding below the manifold. -/
def partsMap (e : Emb1 P Q) (hm : IsBelow G e) : partsUnion d P ⟶ partsUnion d Q :=
  (isHomeomorph_comp_partsMerge e hm).homeomorph.symm (partsMerge d P ≫ pieceHom e)

/-- **The merging is natural.** -/
theorem partsMap_comp_partsMerge (e : Emb1 P Q) (hm : IsBelow G e) :
    partsMap d e hm ≫ partsMerge d Q = partsMerge d P ≫ pieceHom e :=
  (isHomeomorph_comp_partsMerge e hm).homeomorph.apply_symm_apply _

variable (d G) in
/-- The unions of cubes below the manifold as formal unions of split plain cubes. -/
def cubesBelowFunctor : EmbClass.Obj.{1} (belowClass G) ⥤ DefectUnion d n where
  obj a := partsUnion d a.down.1
  map f := partsMap d f.1 f.2
  map_id a := (isHomeomorph_comp_partsMerge (Emb1.id a.down.1) a.down.2).injective
    ((partsMap_comp_partsMerge _ _).trans ((congrArg (_ ≫ ·)
      ((pieceUnions d n).map_id ⟨⟨a.down.1, trivial⟩⟩)).trans
        ((Category.comp_id _).trans (Category.id_comp _).symm)))
  map_comp f g := (isHomeomorph_comp_partsMerge (f ≫ g).1 (f ≫ g).2).injective
    ((partsMap_comp_partsMerge _ _).trans (Eq.symm ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (partsMap_comp_partsMerge g.1 g.2)).trans
        (((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ pieceHom g.1) (partsMap_comp_partsMerge f.1 f.2))).trans
            ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
              (Subtype.ext (funext fun _ => rfl) :
                pieceHom f.1 ≫ pieceHom g.1 = pieceHom (d := d) (g.1.comp f.1)))))))))

variable (d G) in
/-- The pieces below the manifold as formal unions of one piece. -/
def belowUnions : EmbClass.Obj.{1} (belowClass G) ⥤ DefectUnion d n where
  obj a := pieceUnion d a.down.1
  map f := pieceHom f.1
  map_id a := (pieceUnions d n).map_id ⟨⟨a.down.1, trivial⟩⟩
  map_comp _ _ := Subtype.ext (funext fun _ => rfl)

/-- The unions of cubes depend continuously on the embedding. -/
theorem continuous_cubesBelowFunctor_map (a b : EmbClass.Obj.{1} (belowClass G)) :
    Continuous fun f : a ⟶ b => (cubesBelowFunctor d G).map f := by
  cases isEmpty_or_nonempty (a ⟶ b) with
  | inl h => exact continuous_of_discreteTopology
  | inr h =>
    obtain ⟨f₀⟩ := h
    exact (isHomeomorph_comp_partsMerge f₀.1 f₀.2).homeomorph.symm.continuous.comp
      ((FormalUnion.continuous_comp DefectPiece.continuous_comp _ _ _).comp
        (continuous_const.prodMk ((continuous_pieceHom _ _).comp continuous_subtype_val)))

/-- The pieces depend continuously on the embedding. -/
theorem continuous_belowUnions_map (a b : EmbClass.Obj.{1} (belowClass G)) :
    Continuous fun f : a ⟶ b => (belowUnions d G).map f :=
  (continuous_pieceHom _ _).comp continuous_subtype_val

/-- **On maps out of unions of cubes below the manifold the functor is a homotopy equivalence.** -/
theorem exists_homotopyEquiv_cubesBelowFunctor (a b : EmbClass.Obj.{1} (belowClass G))
    (ha : ∃ k, a.down.1 = Sum.inl k) :
    ∃ E : ContinuousMap.HomotopyEquiv (a ⟶ b)
        ((cubesBelowFunctor d G).obj a ⟶ (cubesBelowFunctor d G).obj b),
      ∀ f, E.toFun f = (cubesBelowFunctor d G).map f := by
  obtain ⟨⟨P, hP⟩⟩ := a
  obtain ⟨⟨Q, hQ⟩⟩ := b
  obtain ⟨k, rfl : P = Sum.inl k⟩ := ha
  have key : ∀ U : ContinuousMap.HomotopyEquiv {e : Emb1 (Sum.inl k : Piece n) Q // IsBelow G e}
      (Emb1 (Sum.inl k : Piece n) Q), (∀ e, U.toFun e = e.1) → ∃ E : ContinuousMap.HomotopyEquiv
          {e : Emb1 (Sum.inl k : Piece n) Q // IsBelow G e}
          (partsUnion d (Sum.inl k : Piece n) ⟶ partsUnion d Q),
            ∀ e, E.toFun e = partsMap d e.1 e.2 := fun U hU => by
    refine ⟨U.trans ((cubeEmbHomeomorph d Q k).trans
      (isHomeomorph_comp_partsMerge_cubes Q k).homeomorph.symm).toHomotopyEquiv, fun e => ?_⟩
    change (isHomeomorph_comp_partsMerge_cubes Q k).homeomorph.symm
      (cubeEmbHomeomorph d Q k (U.toFun e)) = _
    rw [hU]
    rfl
  rcases Q with l | X
  · obtain ⟨U, hU⟩ := exists_homotopyEquiv_rectEmb (n := n) (k := k) (l := l)
    exact key U hU
  · have hX : X = G := hQ.1
    let U : {e : Emb1 (Sum.inl k : Piece n) (Sum.inr X) // IsBelow G e} ≃ₜ
        Emb1 (Sum.inl k : Piece n) (Sum.inr X) :=
      { toFun := Subtype.val
        invFun := fun e => ⟨e, hX⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := continuous_subtype_val
        continuous_invFun := continuous_id.subtype_mk _ }
    exact key U.toHomotopyEquiv fun _ => rfl

end FieldTheoryResults.DefectTriple

end
