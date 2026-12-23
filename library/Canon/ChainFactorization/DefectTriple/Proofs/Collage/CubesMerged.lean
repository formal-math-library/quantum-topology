/-
Families of cubes as families of unions of their split plain cubes and as families of pieces.
-/
import Canon.ChainFactorization.CubeNerve
import Canon.ChainFactorization.DefectTriple.Proofs.FunTensorDetection
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.MemberwiseTransformation
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.PieceUnionNerve
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.TaggedDefect
import Canon.Lemmas.FieldTheoryResults.DefectTriple.SplitCartesian
import Canon.Lemmas.FieldTheoryResults.DefectTriple.SplitCubeHoms
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Proofs.Biproduct.PairsNerve

/-!
# Cubes merged into pieces

A union of cubes is a formal union of its cubes, split and plain, and it is one piece; the cubes
merge into the piece.  So after a family of functors extended from the disks, families of cubes
read either way agree.

See more: Ayala–Francis–Tanaka, *Factorization homology of stratified spaces*, Proposition 4.8.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.splitPlainCubes d n`: families of cubes as split plain tagged unions.
* `FieldTheoryResults.DefectTriple.areNaturallyEquivalentOver_cubesMerged`: the agreement.
* `FieldTheoryResults.DefectTriple.isExtended_memberHom_and_mergeParts`: families of values extended from
  the disks are such families of functors.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.OperadicNerve FactorizationHomology ChainFactorization
open scoped unitInterval

noncomputable section

namespace FieldTheoryResults.DefectTriple

attribute [local instance] indexQuasicategory

variable (d n : ℕ)

/-- Unions of cubes as unions of plain cubes tagged as split. -/
def splitPlainFunctor : CubeObj n ⥤ TaggedCubes d n where
  obj a := ⟨(plainFunctor d n).obj a, fun _ => true⟩
  map f := ⟨(plainFunctor d n).map f, fun _ _ => ⟨rfl, rfl⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The split plain cubes keep embeddings disjoint. -/
theorem keepsDisjoint_splitPlainFunctor :
    KeepsDisjoint (CubeObj.points n) (TaggedCubes.points d n) (splitPlainFunctor d n) :=
  ⟨fun _ h => h, fun _ _ h => h⟩

/-- The split plain cubes depend continuously on embeddings. -/
theorem continuous_splitPlainFunctor_map (a b : CubeObj n) :
    Continuous fun f : a ⟶ b => (splitPlainFunctor d n).map f :=
  (continuous_plainFunctor_map d n a b).subtype_mk _

/-- Families of cubes as families of tagged unions of split plain cubes. -/
def splitPlainCubes : (cubeFamilies.{1} n : SSet.{1}) ⟶ taggedNerve d n :=
  (cubesAsNerve n).hom ≫ operadicNerveMap (hC' := TaggedCubes.continuous_comp)
    (keepsDisjoint_splitPlainFunctor d n) (continuous_splitPlainFunctor_map d n)

/-- Forgetting the tags of the split plain cubes gives the plain cubes. -/
theorem splitPlainCubes_forgetTags :
    splitPlainCubes d n ≫ forgetTags d n = plainCubes d n :=
  (Category.assoc _ _ _).trans
    (congrArg ((cubesAsNerve n).hom ≫ ·) (operadicNerveMap_comp_map _ _ _ _))

/-- Unions of cubes as single pieces. -/
def unionsOfCubes : CubeObj n ⥤ DefectUnion d n where
  obj a := pieceUnion d (Sum.inl a.down)
  map f := pieceHom f.1
  map_id a :=
    (pieceUnions d n).map_id
      (⟨⟨Sum.inl a.down, trivial⟩⟩ : EmbClass.Obj.{1} (EmbClass.all n))
  map_comp _ _ := Subtype.ext (funext fun _ => rfl)

/-- Unions of cubes as single pieces keep embeddings disjoint. -/
theorem keepsDisjoint_unionsOfCubes :
    KeepsDisjoint (CubeObj.points n) (FormalUnion.points (DefectPiece.points d n))
      (unionsOfCubes d n) :=
  ⟨fun _ _ => FormalUnion.injective_map _, fun _ _ h => disjoint_range_pieceHom h⟩

/-- Unions of cubes as single pieces depend continuously on embeddings. -/
theorem continuous_unionsOfCubes_map (a b : CubeObj n) :
    Continuous fun f : a ⟶ b => (unionsOfCubes d n).map f :=
  (continuous_pieceHom _ _).comp continuous_subtype_val

/-- Families of cubes among families of pieces, through unions of cubes. -/
theorem cubesAsNerve_hom_comp_unionsOfCubes :
    (cubesAsNerve n).hom ≫ operadicNerveMap
        (hC' := FormalUnion.continuous_comp DefectPiece.continuous_comp)
        (keepsDisjoint_unionsOfCubes d n) (continuous_unionsOfCubes_map d n) =
      (cubeFamilies.{1} n).ι ≫ pieceUnionNerve d n := by
  have hinv : (cubesAsNerve n).inv = (CubeObj.nerveIso n).hom ≫ RectFam.nerveIso.hom := rfl
  rw [← cancel_epi (cubesAsNerve n).inv, Iso.inv_hom_id_assoc, hinv]
  ext Δ T
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => ?_
  refine (Category.comp_id _).trans ?_
  ext k e
  refine Fam.simplexMap_injective (ContinuousMap.ext fun t => Subtype.ext (funext fun x => ?_))
  change componentMap (unionsOfCubes d n) ((Fam.simplexMap ((T.map i j).app k e) t).1 x) =
    pieceSlotMap (X := (CubeObj.toRect (T.obj i)).1) (Y := (CubeObj.toRect (T.obj j)).1)
      (i := x) (CubeObj.toSlot ((Fam.simplexMap ((T.map i j).app k e) t).1 x))
  rcases (Fam.simplexMap ((T.map i j).app k e) t).1 x with c | ⟨y, f⟩ <;> rfl

variable {d n}

/-- The cubes of a union as split plain pieces. -/
theorem isPlainSplit_splitPlain (a : CubeObj n) :
    DefectUnion.All DefectPiece.IsPlainSplit
      ((splitPlainFunctor d n ⋙ TaggedCubes.toPieces d n).obj a) :=
  fun _ => ⟨Set.eq_empty_of_forall_notMem fun _ hp => Bool.false_ne_true hp.1, rfl, rfl⟩

/-- The cubes of a union inside it. -/
abbrev cubeInUnion (a : CubeObj n) (c : Fin a.down) :
    Emb1 (Sum.inl 1 : Piece n) (Sum.inl a.down) :=
  Emb1.inclCubes (k := fun _ : Fin a.down => 1) (singleCubes a.down) c

variable (d n)

/-- **The cubes merge into their union.** -/
def mergeCubes : splitPlainFunctor d n ⋙ TaggedCubes.toPieces d n ⟶ unionsOfCubes d n where
  app a := mergeParts (P := Sum.inl a.down) (isPlainSplit_splitPlain a) (e := cubeInUnion a)
    (Emb1.isUnion_inclCubes _)
  naturality a b f := Subtype.ext <| funext fun c => by
    refine congrArg (unionComponent (isPlainSplit_splitPlain (d := d) a c)) ?_
    exact congrArg
      (fun g : TaggedCubes.one d n false true ⟶ (splitPlainFunctor d n).obj b => g.1.1)
      (TaggedCubes.component_comp_oneIncl ((splitPlainFunctor d n).map f) c)

variable {d n} {V L : SSet.{1}} {q : V ⟶ NFin.{1}}

/-- **After a family of functors extended from the disks, cubes and pieces of cubes agree.** -/
theorem areNaturallyEquivalentOver_cubesMerged (hq : InfinityCat.IsSymmetricMonoidal q)
    (F : defectNerve d n ⊗ L ⟶ V) (hF : F ≫ q = fst _ _ ≫ defectProj d n)
    (hρ : ∀ (Y : DefectFamilies d n) (i : Fin Y.1) (l : L _⦋0⦌),
      IsCoCartesianEdge q (F.app _ ((edge (Fam.memberHom Y i), L.σ 0 l) :
        (defectNerve d n ⊗ L : SSet.{1}) _⦋1⦌)))
    (hμ : ∀ (a : CubeObj n) (l : L _⦋0⦌),
      IsEquivalenceEdge_o (Edge.mk' (F.app _
        ((edge (singleHom (hC := FormalUnion.continuous_comp DefectPiece.continuous_comp)
          (FormalUnion.points (DefectPiece.points d n)) FormalUnion.injective_map
          ((mergeCubes d n).app a)), L.σ 0 l) :
          (defectNerve d n ⊗ L : SSet.{1}) _⦋1⦌)))) :
    AreNaturallyEquivalentOver q ((splitPlainCubes d n ≫ taggedPieces d n) ▷ L ≫ F)
      ((cubeFamilies.{1} n).ι ▷ L ≫ pieceUnionNerve d n ▷ L ≫ F) := by
  have h := areNaturallyEquivalentOver_of_memberwise (hA := CubeObj.continuous_comp (n := n))
    FormalUnion.injective_map
    (keepsDisjoint_comp_functor (keepsDisjoint_splitPlainFunctor d n)
      TaggedCubes.keepsDisjoint_toPieces)
    (keepsDisjoint_unionsOfCubes d n) (mergeCubes d n)
    (fun a b => (TaggedCubes.continuous_toPieces_map _ _).comp
      (continuous_splitPlainFunctor_map d n a b))
    (continuous_unionsOfCubes_map d n) hq F hF hρ hμ
  have h' := CatTransfer.areNaturallyEquivalentOver_comp_left
    ((cubesAsNerve n).hom ▷ L) h
  rw [← comp_whiskerRight_assoc, ← cubesAsNerve_hom_comp_unionsOfCubes, splitPlainCubes,
    Category.assoc, operadicNerveMap_comp_map]
  simpa only [← comp_whiskerRight_assoc] using h'

/-- The projection of a family to a member is coCartesian. -/
theorem isCoCartesianEdge_defect_memberHom (Y : DefectFamilies d n) (i : Fin Y.1) :
    IsCoCartesianEdge (defectProj d n) (edge (Fam.memberHom Y i)) :=
  CoherentNerve.isCoCartesianEdge_ofNerve_app_mk₁ (Fam.indexFunctor _ _)
    (Fam.isConstantOnEdges_indexFunctor _ _) (defectProj d n) (fun _ _ => rfl) _
    (Fam.isStrictlyCoCartesian_memberHom _ _)

/-- **A family of functors extended from the disks sends the projections to members to
coCartesian edges and inverts the merging of parts.** -/
theorem isExtended_memberHom_and_mergeParts (hq : InfinityCat.IsSymmetricMonoidal q)
    (r : L ⟶ (FunTensor (defectProj d n) q : SSet.{1}))
    (hr : ∀ l, IsExtendedFrom (defectProj d n) (piecesPart DefectPiece.IsDisk) q
      ((homVertexEquiv _ _).symm (r.app _ l).1)) :
    (∀ (Y : DefectFamilies d n) (i : Fin Y.1) (l : L _⦋0⦌), IsCoCartesianEdge q
      ((MonoidalClosed.uncurry (r ≫ (FunTensor (defectProj d n) q).ι)).app _
        ((edge (Fam.memberHom Y i), L.σ 0 l) : (defectNerve d n ⊗ L : SSet.{1}) _⦋1⦌))) ∧
    ∀ {S : DefectUnion d n} {P : Piece n} (hS : DefectUnion.All DefectPiece.IsPlainSplit S)
      {e : ∀ c, Emb1 (S.atom c).piece P} (he : Emb1.IsUnion e) (l : L _⦋0⦌),
      IsEquivalenceEdge_o (Edge.mk' ((MonoidalClosed.uncurry
        (r ≫ (FunTensor (defectProj d n) q).ι)).app _
          ((edge (singleHom (hC := FormalUnion.continuous_comp DefectPiece.continuous_comp)
            (FormalUnion.points (DefectPiece.points d n)) FormalUnion.injective_map
            (mergeParts hS he)), L.σ 0 l) : (defectNerve d n ⊗ L : SSet.{1}) _⦋1⦌))) := by
  refine ⟨fun Y i l => ?_, fun hS e he l => ?_⟩
  · rw [uncurry_app_σ]
    exact ((vertex_mem_fullSubcomplex_iff _).1 (r.app _ l).2.2).2 _
      (isCoCartesianEdge_defect_memberHom Y i)
  · rw [uncurry_app_σ]
    refine cast (congrArg (fun x => IsEquivalenceEdge_o (Edge.mk'
      (((homVertexEquiv _ _).symm (r.app _ l).1).app _ x))) ?_)
      ((hr l).isEquivalenceEdge_app_mergeParts hq hS he)
    exact singleEdge_eq_edge _ _ _

end FieldTheoryResults.DefectTriple

end
