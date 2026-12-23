/-
Families of pieces of framed manifolds as families of unions of plain split pieces.
-/
import Canon.Bridge.Proofs.InfinityCat.SingularHomotopyEquiv
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.DefectNerve
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.SingleMemberEdges
import Canon.Lemmas.ChainFactorization.OperadicNerveFunctor
import Canon.Lemmas.FieldTheoryResults.DefectTriple.PieceUnions

/-!
# Framed manifolds among unions of pieces with a marked subset

A family of pieces of framed manifolds is a family of formal unions, each of one plain split piece
or of none.  A functor extended by colimits from the unions of disks inverts the morphism merging
the parts of a piece into it, since composition with it is a homeomorphism out of unions of disks.

See more: Ayala–Francis–Tanaka, *Factorization homology of stratified spaces*, Proposition 4.8.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.pieceUnionNerve d n`: the map on families, over pointed finite sets.
* `FieldTheoryResults.DefectTriple.IsExtendedFrom.isEquivalenceEdge_app_mergeParts`: merging is inverted.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory SSet InfinityCat
open InfinityCat.OperadicNerve FactorizationHomology ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable (d n : ℕ)

/-- Families of unions of pieces with a marked subset. -/
abbrev DefectFamilies : Type 1 :=
  Fam (FormalUnion.points (DefectPiece.points d n))
    (FormalUnion.continuous_comp DefectPiece.continuous_comp)

variable {d n}

/-- The family of the unions of the members. -/
def pieceFamilyObj (X : FrFam.{1} n) : DefectFamilies d n :=
  ⟨X.card, fun i => pieceUnion d (X.piece i)⟩

/-- What the image of a morphism of families does with one member. -/
def pieceSlotMap {X Y : FrFam.{1} n} {i : Fin X.card} (c : FrFam.Slot (X.piece i) Y) :
    Fam.Component (pieceFamilyObj (d := d) X) (pieceFamilyObj Y) i :=
  Sum.map id (Sigma.map id fun _ e => pieceHom e) c

/-- An embedded member comes from an embedding. -/
theorem exists_of_pieceSlotMap_eq_inr {X Y : FrFam.{1} n} {i : Fin X.card}
    {c : FrFam.Slot (X.piece i) Y} {j : Fin Y.card}
    {g : pieceUnion d (X.piece i) ⟶ pieceUnion d (Y.piece j)}
    (hc : pieceSlotMap c = Sum.inr ⟨j, g⟩) :
    ∃ e : Emb1 (X.piece i) (Y.piece j), c = Sum.inr ⟨j, e⟩ ∧ pieceHom e = g := by
  rcases c with c | ⟨j', e⟩
  · exact absurd hc Sum.inl_ne_inr
  · obtain ⟨rfl, hg⟩ := Sigma.mk.inj (Sum.inr.inj hc)
    exact ⟨e, rfl, eq_of_heq hg⟩

/-- Embeddings with disjoint images have disjoint images on the unions. -/
theorem disjoint_range_pieceHom {P Q R : Piece n} {e : Emb1 P R} {e' : Emb1 Q R}
    (h : Disjoint (Set.range e.map) (Set.range e'.map)) :
    Disjoint (Set.range ((FormalUnion.points (DefectPiece.points d n)).map (pieceHom e)))
      (Set.range ((FormalUnion.points (DefectPiece.points d n)).map (pieceHom e'))) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  exact Set.disjoint_left.1 h ⟨p.2, rfl⟩ ⟨q.2, (mapPts_eq_mapPts_iff _ _ q p).1 hq⟩

variable (d n) in
/-- Families of pieces as families of unions. -/
def pieceFamFunctor : FrFam.{1} n ⥤ DefectFamilies d n where
  obj := pieceFamilyObj
  map {X Y} F := ⟨fun i => pieceSlotMap (F.1 i), fun i j g hg => (g.2 :),
    fun i i' j g g' hii' hg hg' => by
      obtain ⟨e, he, rfl⟩ := exists_of_pieceSlotMap_eq_inr hg
      obtain ⟨e', he', rfl⟩ := exists_of_pieceSlotMap_eq_inr hg'
      exact disjoint_range_pieceHom (F.2 i i' j e e' hii' he he')⟩
  map_id X := Subtype.ext <| funext fun i => congrArg
    (fun g => (Sum.inr ⟨i, g⟩ :
      Fam.Component (pieceFamilyObj (d := d) X) (pieceFamilyObj X) i))
    ((pieceUnions d n).map_id (⟨⟨X.piece i, trivial⟩⟩ : EmbClass.Obj.{1} (EmbClass.all n)))
  map_comp {X Y Z} F H := Subtype.ext <| funext fun i => by
    change pieceSlotMap (FrFam.Slot.comp H.1 (F.1 i)) =
      Fam.compComponent (pieceSlotMap (F.1 i)) fun j => pieceSlotMap (H.1 j)
    rcases F.1 i with c | ⟨j, e⟩
    · rfl
    · rcases hH : H.1 j with c | ⟨m, e'⟩
      · rw [FrFam.Slot.comp_inr_inl H.1 j e hH]
        exact (Fam.compComponent_inr_of_eq_inl _ (congrArg pieceSlotMap hH)).symm
      · rw [FrFam.Slot.comp_inr_inr H.1 j e hH]
        refine Eq.trans ?_
          (Fam.compComponent_inr_of_eq_inr _ (congrArg pieceSlotMap hH)).symm
        exact congrArg (fun g => (Sum.inr ⟨m, g⟩ :
          Fam.Component (pieceFamilyObj (d := d) X) (pieceFamilyObj Z) i))
          (Subtype.ext (funext fun _ => rfl))

/-- The functor is continuous. -/
theorem continuous_pieceFamFunctor_map (X Y : FrFam.{1} n) :
    Continuous fun F : X ⟶ Y => (pieceFamFunctor d n).map F := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  refine Continuous.comp (g := pieceSlotMap (d := d) (X := X) (Y := Y) (i := i)) ?_
    ((continuous_apply i).comp continuous_subtype_val)
  change Continuous (Sum.map id (Sigma.map (β₁ := fun j : Fin Y.card => Emb1 (X.piece i) (Y.piece j))
    (β₂ := fun j : Fin Y.card => pieceUnion d (X.piece i) ⟶ pieceUnion d (Y.piece j))
    id fun _ e => pieceHom e))
  exact continuous_id.sumMap (Continuous.sigma_map fun j => continuous_pieceHom _ _)

/-- The functor keeps the maps of pointed sets. -/
theorem index_pieceFamFunctor_map {X Y : FrFam.{1} n} (F : X ⟶ Y) :
    Fam.Hom.index ((pieceFamFunctor d n).map F) = FrFam.Hom.index F := by
  funext i
  change Sum.elim (fun _ => none) (fun p => some p.1) (pieceSlotMap (d := d) (F.1 i)) =
    (F.1 i).index
  rcases F.1 i with c | ⟨j, e⟩ <;> rfl

variable (d n)

/-- The simplicial functor on families. -/
def pieceEnrichedFunctor : EnrichedFunctor SSet.{0} (FrFam.{1} n) (DefectFamilies d n) where
  obj := pieceFamilyObj
  map X Y := TopCat.toSSet.map (TopCat.ofHom (X := TopCat.of (X ⟶ Y))
    (Y := TopCat.of (pieceFamilyObj (d := d) X ⟶ pieceFamilyObj Y))
    ⟨fun F => (pieceFamFunctor d n).map F, continuous_pieceFamFunctor_map X Y⟩)
  map_id X := by
    refine (Category.assoc _ _ _).trans ?_
    rw [← Functor.map_comp]
    refine congrArg (fun f => Functor.LaxMonoidal.ε TopCat.toSSet ≫ TopCat.toSSet.map f) ?_
    ext
    exact (pieceFamFunctor d n).map_id X
  map_comp X Y Z := by
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _)
    rw [Functor.LaxMonoidal.μ_natural]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    rw [← Functor.map_comp, ← Functor.map_comp]
    refine congrArg (fun f => Functor.LaxMonoidal.μ TopCat.toSSet _ _ ≫ TopCat.toSSet.map f) ?_
    ext p
    exact (pieceFamFunctor d n).map_comp p.1 p.2

/-- **Families of pieces as families of unions of plain split pieces.** -/
def pieceUnionNerve : FrOp.{1} n ⟶ defectNerve d n :=
  CoherentNerve.mapOfEnriched (pieceEnrichedFunctor d n)

variable {d n}

/-- The functor under the simplicial one. -/
theorem underlying_pieceEnrichedFunctor_map {X Y : FrFam.{1} n} (F : X ⟶ Y) :
    (CoherentNerve.underlying (pieceEnrichedFunctor d n)).map F =
      (pieceFamFunctor d n).map F := by
  rw [CoherentNerve.underlying_map, FrFam.homEquiv'_eq]
  exact (OperadicNerve.Fam.homEquiv'_symm_eq _).trans rfl

/-- The map lies over pointed finite sets. -/
theorem pieceUnionNerve_comp_proj :
    pieceUnionNerve d n ≫ defectProj d n = FrOp.proj.{1} n := by
  ext m T
  change CoherentNerve.toNerveApp (Fam.isConstantOnEdges_indexFunctor _ _) m.unop.len
    (EnrichedFunctor.comp SSet T (pieceEnrichedFunctor d n)) =
      CoherentNerve.toNerveApp (FrFam.isConstantOnEdges_indexFunctor n) m.unop.len T
  unfold CoherentNerve.toNerveApp
  refine congrArg (CoherentNerve.up m.unop.len ⋙ ·)
    (CategoryTheory.Functor.hext (fun _ => rfl) fun i j h => heq_of_eq ?_)
  refine (congrArg (Fam.indexFunctor _ _).map
    ((CoherentNerve.underlying_comp_map T (pieceEnrichedFunctor d n) _).trans
      (underlying_pieceEnrichedFunctor_map _))).trans ?_
  exact index_pieceFamFunctor_map _

/-- The points of the connected pieces. -/
theorem preconnectedSpace_pts_of_isDisk {a : DefectPiece d n} (h : DefectPiece.IsDisk a) :
    PreconnectedSpace a.piece.pts := by
  obtain ⟨m, s, ⟨φ⟩⟩ := h
  have h1 : PreconnectedSpace (DefectPiece.cube d n m s).piece.pts :=
    inferInstanceAs (PreconnectedSpace (Fin 1 × Cube n))
  have hs : Function.Surjective φ.inv.1.map := fun p => ⟨φ.hom.1.map p, by
    exact DFunLike.congr_fun (congrArg (fun g : a ⟶ a => g.1.map) φ.hom_inv_id) p⟩
  exact hs.denseRange.preconnectedSpace φ.inv.1.map.continuous

/-- **Extended functors invert the merging of parts into a piece.** -/
theorem IsExtendedFrom.isEquivalenceEdge_app_mergeParts {V : SSet.{1}} {q : V ⟶ NFin.{1}}
    (hq : InfinityCat.IsSymmetricMonoidal q) {F : defectNerve d n ⟶ V}
    (hF : IsExtendedFrom (defectProj d n) (piecesPart DefectPiece.IsDisk) q F)
    {S : DefectUnion d n} {P : Piece n} (hS : DefectUnion.All DefectPiece.IsPlainSplit S)
    {e : ∀ c, Emb1 (S.atom c).piece P} (he : Emb1.IsUnion e) :
    IsEquivalenceEdge_o (Edge.mk' (F.app _
      (singleEdge (hC := FormalUnion.continuous_comp DefectPiece.continuous_comp)
        (FormalUnion.points (DefectPiece.points d n)) FormalUnion.injective_map
        (mergeParts hS he)))) := by
  refine hF.isEquivalenceEdge_app_single _ FormalUnion.injective_map hq
    (isSymmetricMonoidal_defectProj d n).isCoCartesianFibration
    (exists_isCoCartesianEdge_piecesPart fun a b h ha => ha.of_iso h)
    (DefectUnion.All DefectPiece.IsDisk) (fun v hv => hv (0 : Fin 1)) (fun v hv _ => hv) _
    fun a ha => ?_
  have := fun t => preconnectedSpace_pts_of_isDisk (ha t)
  exact Canon.IsWeakEquivalence.toSSet_map (X := TopCat.of (a ⟶ S))
    (Y := TopCat.of (a ⟶ pieceUnion d P))
    (isHomeomorph_comp_mergeParts hS he).homeomorph.toHomotopyEquiv

end FieldTheoryResults.DefectTriple

end
