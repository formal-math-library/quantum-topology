/-
The collars of single cubes against the collar of their union, as seen by extended functors.
-/
import Canon.ChainFactorization.CollarAlgebra
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.CubesMerged
import Canon.Lemmas.ChainFactorization.CollarUnion
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Proofs.Tube.AlgebraCollars

/-!
# Collars of single cubes and collars of unions of cubes

The collar over a union of cubes is the union of the collars of the cubes, so these merge into it,
naturally in rectilinear embeddings.  A family of functors that inverts the merging does not
distinguish the unions of collars of single cubes from the collars of the unions.

See more: Ayala–Francis–Tanaka, *Factorization homology of stratified spaces*, Proposition 4.8.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.collarsOfUnions h`: unions of cubes as their collars, single pieces.
* `FieldTheoryResults.DefectTriple.mergeCollars h`: the collars of the cubes merged, a natural map.
* `FieldTheoryResults.DefectTriple.areNaturallyEquivalentOver_collarsMerged`: the agreement.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.OperadicNerve FactorizationHomology ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

attribute [local instance] indexQuasicategory

variable {d n : ℕ} (h : d < n)

/-- Unions of cubes as their collars, each as one piece. -/
def collarsOfUnions : CubeObj (d + 1) ⥤ DefectUnion d n where
  obj a := pieceUnion d (Sum.inr (collar h.le a.down) : Piece n)
  map f := pieceHom (collarEmbedding h.le f.1)
  map_id a := (congrArg pieceHom (Collar.emb_id a.down)).trans ((pieceUnions d n).map_id
    (⟨⟨Sum.inr (collar h.le a.down), trivial⟩⟩ : EmbClass.Obj.{1} (EmbClass.all n)))
  map_comp f g := (congrArg pieceHom (Collar.emb_comp g.1 f.1)).trans
    (Subtype.ext (funext fun _ => rfl))

/-- Collars of unions as single pieces keep embeddings disjoint. -/
theorem keepsDisjoint_collarsOfUnions :
    KeepsDisjoint (CubeObj.points (d + 1)) (FormalUnion.points (DefectPiece.points d n))
      (collarsOfUnions h) :=
  ⟨fun _ _ => FormalUnion.injective_map _,
    fun _ _ hfg => disjoint_range_pieceHom (Collar.disjoint_range_emb hfg)⟩

/-- Collars of unions as single pieces depend continuously on embeddings. -/
theorem continuous_collarsOfUnions_map (a b : CubeObj (d + 1)) :
    Continuous fun f : a ⟶ b => (collarsOfUnions h).map f :=
  (continuous_pieceHom _ _).comp (Collar.continuous_emb_val h.le a b)

/-- Families of cubes among families of pieces, through collars of unions. -/
theorem cubesAsNerve_hom_comp_collarsOfUnions :
    (cubesAsNerve (d + 1)).hom ≫ operadicNerveMap
        (hC' := FormalUnion.continuous_comp DefectPiece.continuous_comp)
        (keepsDisjoint_collarsOfUnions h) (continuous_collarsOfUnions_map h) =
      collarCubes h.le ≫ pieceUnionNerve d n := by
  have hc : IsContinuousOnHoms (Collar.famFunctor h.le ⋙ pieceFamFunctor d n) := fun X Y =>
    (continuous_pieceFamFunctor_map _ _).comp (Collar.continuous_famFunctor_map h.le X Y)
  have e : familyFunctor (hC := CubeObj.continuous_comp (n := d + 1))
      (hC' := FormalUnion.continuous_comp DefectPiece.continuous_comp)
      (keepsDisjoint_collarsOfUnions h) = Collar.famFunctor h.le ⋙ pieceFamFunctor d n :=
    CategoryTheory.Functor.hext (fun _ => rfl) fun X Y F => heq_of_eq <| Subtype.ext <|
      funext fun i => by
        change componentMap (collarsOfUnions h) (F.1 i) =
          pieceSlotMap (X := Collar.famObj h.le X) (i := i) (Collar.slotMap h.le (F.1 i))
        rcases F.1 i with c | ⟨j, f⟩ <;> rfl
  have e' : famNerveMap hc =
      CoherentNerve.mapOfEnriched (Collar.enrichedFunctor h.le) ≫ pieceUnionNerve d n :=
    (congrArg CoherentNerve.mapOfEnriched (show famEnriched hc =
      (Collar.enrichedFunctor h.le).comp SSet (pieceEnrichedFunctor d n) from rfl)).trans
      (CoherentNerve.mapOfEnriched_comp _ _)
  exact (congrArg ((cubesAsNerve (d + 1)).hom ≫ ·) ((famNerveMap_congr e
    (continuous_familyFunctor_map _ (continuous_collarsOfUnions_map h)) hc).trans e')).trans
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ pieceUnionNerve d n) (collarCubes_val h.le).symm))

/-- The collars of the cubes are plain and split. -/
theorem isPlainSplit_collarsOfCubes (a : CubeObj (d + 1)) :
    DefectUnion.All DefectPiece.IsPlainSplit ((collarsOfCubes h).obj a) :=
  fun _ => ⟨rfl, rfl, rfl⟩

/-- A rectilinear embedding on one cube is its coefficients into its target. -/
theorem cubeInUnion_comp_part {a b : CubeObj (d + 1)} (f : a ⟶ b) (c : Fin a.down) :
    (cubeInUnion b (HalfCubes.target ((HalfCubes.plain d).map f) c)).comp
        (Emb1.ofRect (HalfCubes.part ((HalfCubes.plain d).map f) c)) =
      f.1.comp (cubeInUnion a c) := by
  refine Emb1.eq_of_isRect_of_map_eq
    ((EmbClass.rect (d + 1)).comp_mem (e := Emb1.ofRect _) (e' := cubeInUnion b _)
      (Emb1.isRect_ofRect _) (Emb1.isRect_inclCubes _ _))
    ((EmbClass.rect (d + 1)).comp_mem (e := cubeInUnion a c) (e' := f.1)
      (Emb1.isRect_inclCubes _ _) f.2)
    (ContinuousMap.ext fun p => ?_)
  obtain ⟨i, y⟩ := p
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim _ _
  exact (HalfCubes.map_points ((HalfCubes.plain d).map f) c y).symm

/-- **The collars of the cubes merge into the collar of their union.** -/
def mergeCollars : collarsOfCubes h ⟶ collarsOfUnions h where
  app a := mergeParts (P := (Sum.inr (collar h.le a.down) : Piece n))
    (isPlainSplit_collarsOfCubes h a) (e := fun c => collarEmbedding h.le (cubeInUnion a c))
    (Collar.isUnion_emb_inclCubes h.le (k := fun _ : Fin a.down => 1) _)
  naturality a b f := Subtype.ext <| funext fun c => by
    refine congrArg (unionComponent (isPlainSplit_collarsOfCubes h a c)) ?_
    exact (Collar.emb_comp _ _).symm.trans
      ((congrArg (collarEmbedding h.le) (cubeInUnion_comp_part f c)).trans (Collar.emb_comp _ _))

variable {V L : SSet.{1}} {q : V ⟶ NFin.{1}}

/-- **After a family of functors extended from the disks, the collars of the cubes and the collar
of their union agree.** -/
theorem areNaturallyEquivalentOver_collarsMerged (hq : InfinityCat.IsSymmetricMonoidal q)
    (F : defectNerve d n ⊗ L ⟶ V) (hF : F ≫ q = fst _ _ ≫ defectProj d n)
    (hρ : ∀ (Y : DefectFamilies d n) (i : Fin Y.1) (l : L _⦋0⦌),
      IsCoCartesianEdge q (F.app _ ((edge (Fam.memberHom Y i), L.σ 0 l) :
        (defectNerve d n ⊗ L : SSet.{1}) _⦋1⦌)))
    (hμ : ∀ (a : CubeObj (d + 1)) (l : L _⦋0⦌),
      IsEquivalenceEdge_o (Edge.mk' (F.app _
        ((edge (singleHom (hC := FormalUnion.continuous_comp DefectPiece.continuous_comp)
          (FormalUnion.points (DefectPiece.points d n)) FormalUnion.injective_map
          ((mergeCollars h).app a)), L.σ 0 l) :
          (defectNerve d n ⊗ L : SSet.{1}) _⦋1⦌)))) :
    AreNaturallyEquivalentOver q
      (((cubesAsNerve (d + 1)).hom ≫ operadicNerveMap
          (hC' := FormalUnion.continuous_comp DefectPiece.continuous_comp)
          (keepsDisjoint_collarsOfCubes h) (continuous_collarsOfCubes_map h)) ▷ L ≫ F)
      ((collarCubes h.le ≫ pieceUnionNerve d n) ▷ L ≫ F) := by
  have h₁ := areNaturallyEquivalentOver_of_memberwise (hA := CubeObj.continuous_comp (n := d + 1))
    FormalUnion.injective_map (keepsDisjoint_collarsOfCubes h) (keepsDisjoint_collarsOfUnions h)
    (mergeCollars h) (continuous_collarsOfCubes_map h) (continuous_collarsOfUnions_map h)
    hq F hF hρ hμ
  rw [← cubesAsNerve_hom_comp_collarsOfUnions h, comp_whiskerRight_assoc,
    comp_whiskerRight_assoc]
  exact CatTransfer.areNaturallyEquivalentOver_comp_left ((cubesAsNerve (d + 1)).hom ▷ L) h₁

end FieldTheoryResults.DefectTriple

end
