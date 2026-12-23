/-
Tagged cubes are the part of unions of disks among the unions of pieces with a marked subset.
-/
import Canon.Bridge.Proofs.Export.Higher.QuasicategoryEdges
import Canon.Bridge.Proofs.FactorizationHomology.Finality.CoherentNerve
import Canon.Bridge.Proofs.InfinityCat.SingularHomotopyEquiv
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.DefectNerve
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.ExtendedPullback
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.TaggedNerve
import Canon.ChainFactorization.DefectTriple.Proofs.CubePartRestriction
import Canon.HomologyTheories.Proofs.Currying.Invertible
import Canon.Lemmas.ChainFactorization.CubeMonoidalMaps
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.FieldTheoryResults.DefectTriple.FamilyHomEquivalence
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Proofs.Biproduct.MemberIso
import Canon.Lemmas.FieldTheoryResults.DefectTriple.TaggedPieces

/-!
# Tagged cubes among unions of pieces

Families of unions of tagged cubes map to families of formal unions of their cubes.  This is an
equivalence onto the part of the families of unions of disks, symmetric monoidal, and exactly the
split families go to unions of split disks.

See more: Ayala–Francis–Tanaka, *Factorization homology of stratified spaces*, Proposition 4.8.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.taggedPieces d n`, `toDiskPart d n`: the maps.
* `FieldTheoryResults.DefectTriple.isEquivalence_toDiskPart`: the equivalence.
* `FieldTheoryResults.DefectTriple.isSymMonFunctor_taggedPieces`: the map is symmetric monoidal.
-/

open CategoryTheory Simplicial Opposite SSet InfinityCat InfinityCat.OperadicNerve
  FactorizationHomology ChainFactorization MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace FieldTheoryResults.DefectTriple

attribute [local instance] indexQuasicategory

variable (d n : ℕ)

/-- Families of tagged unions as families of formal unions of cubes. -/
abbrev taggedPieces : taggedNerve d n ⟶ defectNerve d n :=
  operadicNerveMap (hC' := FormalUnion.continuous_comp DefectPiece.continuous_comp)
    TaggedCubes.keepsDisjoint_toPieces TaggedCubes.continuous_toPieces_map

/-- Taking the cubes is symmetric monoidal. -/
theorem isSymMonFunctor_taggedPieces :
    IsSymMonFunctor (taggedProj d n) (defectProj d n) (taggedPieces d n) :=
  isSymMonFunctor_operadicNerveMap _ _ TaggedCubes.exists_union_toPieces

/-- Taking the cubes is an equivalence on spaces of maps. -/
theorem isHomEquivalence_taggedPieces : SSet.IsHomEquivalence (taggedPieces d n) := by
  have hk : ∀ a b : Fam (TaggedCubes.points d n) TaggedCubes.continuous_comp,
      KanComplex (a ⟶[SSet.{0}] b) := fun a b =>
    inferInstanceAs (KanComplex (TopCat.toSSet.obj (TopCat.of (a ⟶ b))))
  have hk' : ∀ a b : Fam (FormalUnion.points (DefectPiece.points d n))
      (FormalUnion.continuous_comp DefectPiece.continuous_comp),
      KanComplex (a ⟶[SSet.{0}] b) := fun a b =>
    inferInstanceAs (KanComplex (TopCat.toSSet.obj (TopCat.of (a ⟶ b))))
  have hF : ∀ a b : Fam (TaggedCubes.points d n) TaggedCubes.continuous_comp,
      Canon.IsWeakEquivalence ((familyEnrichedFunctor
        (hC' := FormalUnion.continuous_comp DefectPiece.continuous_comp)
        TaggedCubes.keepsDisjoint_toPieces TaggedCubes.continuous_toPieces_map).map a b) :=
    fun a b => by
    obtain ⟨e, he⟩ := exists_homotopyEquiv_familyFunctor
      (hC' := FormalUnion.continuous_comp DefectPiece.continuous_comp)
      TaggedCubes.keepsDisjoint_toPieces
      (fun {a b : TaggedCubes d n} (f : a ⟶ b) => f.1.1.injective_map)
      FormalUnion.injective_map TaggedCubes.exists_union_toPieces
      (fun x y => let ⟨e, he⟩ := TaggedCubes.exists_homeomorph_toPieces x y
        ⟨e.toHomotopyEquiv, he⟩) a b
    have h' := Canon.IsWeakEquivalence.toSSet_map (X := TopCat.of (a ⟶ b))
      (Y := TopCat.of (familyObj (U' := FormalUnion.points (DefectPiece.points d n))
        (hC' := FormalUnion.continuous_comp DefectPiece.continuous_comp)
        (TaggedCubes.toPieces d n) a ⟶ familyObj (TaggedCubes.toPieces d n) b)) e
    rwa [show TopCat.ofHom e.toFun = TopCat.ofHom
      ⟨fun F => (familyFunctor TaggedCubes.keepsDisjoint_toPieces).map F,
        continuous_familyFunctor_map _ TaggedCubes.continuous_toPieces_map a b⟩ from
      TopCat.hom_ext (ContinuousMap.ext he)] at h'
  exact SSet.isHomEquivalence_of_enrichedFunctor _ hk hk' hF _ fun _ _ => rfl

/-- The cubes of tagged unions are disks. -/
theorem piecesPart_taggedPieces (v : (taggedNerve d n) _⦋0⦌) :
    piecesPart DefectPiece.IsDisk ((taggedPieces d n).app _ v) :=
  fun _ _ => ⟨_, _, ⟨Iso.refl _⟩⟩

variable {d n}

/-- A family of tagged unions is split exactly when its cubes are split disks. -/
theorem isSplitFamily_iff_piecesPart (v : (taggedNerve d n) _⦋0⦌) :
    IsSplitFamily v ↔ piecesPart DefectPiece.IsSplitDisk ((taggedPieces d n).app _ v) := by
  refine ⟨fun h i c => ?_, fun h i c => ?_⟩
  · exact ⟨_, ⟨eqToIso (congrArg (fun s => DefectPiece.cube d n _ s) (h i c))⟩⟩
  · obtain ⟨m, ⟨e⟩⟩ := h i c
    exact (DefectPiece.split_of_hom e.hom rfl).1

/-- A family of unions of disks has invertible edges from and to the cubes of a tagged family,
which is split when the disks are. -/
theorem exists_taggedPieces_edge (v : (defectNerve d n) _⦋0⦌)
    (hv : piecesPart DefectPiece.IsDisk v) :
    ∃ (w : (taggedNerve d n) _⦋0⦌) (ε : (defectNerve d n) _⦋1⦌),
      (piecesPart DefectPiece.IsSplitDisk v → IsSplitFamily w) ∧
        (defectNerve d n).δ 1 ε = (taggedPieces d n).app _ w ∧
        (defectNerve d n).δ 0 ε = v ∧ IsInvertibleEdge (Edge.mk' ε) ∧
        ∃ e : Edge v ((taggedPieces d n).app _ w), IsEquivalenceEdge_o e := by
  choose a hs i using fun j => TaggedCubes.exists_iso_piecesObj (hv j)
  let Y : Fam (TaggedCubes.points d n) TaggedCubes.continuous_comp := ⟨(family v).1, a⟩
  let I : familyObj (hC' := FormalUnion.continuous_comp DefectPiece.continuous_comp)
      (TaggedCubes.toPieces d n) Y ≅ family v :=
    familyIsoOfMembers FormalUnion.injective_map fun j => (i j).some
  exact ⟨vertex Y, edge I.hom, fun h j => hs j (h j),
    (δ_one_edge I.hom).trans (CoherentNerve.vertex_ext rfl),
    (δ_zero_edge _).trans (vertex_family _), isInvertibleEdge_edge_iso I,
    Edge.mk (edge I.inv) ((δ_one_edge _).trans (vertex_family _))
      ((δ_zero_edge _).trans (CoherentNerve.vertex_ext rfl)),
    (Export.Higher.isInvertibleEdge_iff _).1
      (isInvertibleEdge_of_edge_eq (f := Edge.mk' (edge I.inv)) rfl
        (isInvertibleEdge_edge_iso I.symm))⟩

variable (d n)

/-- The part of unions of disks. -/
abbrev diskPart : (defectNerve d n).Subcomplex :=
  (defectNerve d n).fullSubcomplex_o (piecesPart DefectPiece.IsDisk)

/-- Its map to pointed finite sets. -/
abbrev diskPartProj : (diskPart d n : SSet.{1}) ⟶ NFin.{1} :=
  (diskPart d n).ι ≫ defectProj d n

/-- The cubes, as a map to the part of unions of disks. -/
def toDiskPart : taggedNerve d n ⟶ (diskPart d n : SSet.{1}) :=
  Subcomplex.lift (taggedPieces d n) (by
    rintro m _ ⟨y, rfl⟩ i
    rw [← NatTrans.naturality_apply (taggedPieces d n)]
    exact piecesPart_taggedPieces d n _)

@[reassoc]
theorem toDiskPart_ι : toDiskPart d n ≫ (diskPart d n).ι = taggedPieces d n :=
  Subcomplex.lift_ι _ _

/-- The cubes lie over pointed finite sets. -/
theorem toDiskPart_proj : toDiskPart d n ≫ diskPartProj d n = taggedProj d n := by
  rw [diskPartProj, toDiskPart_ι_assoc]
  exact operadicNerveMap_comp_proj _ _

/-- The part of unions of disks is a quasicategory. -/
theorem quasicategory_diskPart : Quasicategory (diskPart d n : SSet.{1}) :=
  have : Quasicategory (defectNerve d n) :=
    inferInstanceAs (Quasicategory (OperadicNerve _ _))
  SSet.quasicategory_fullSubcomplex (X := defectNerve d n) (piecesPart DefectPiece.IsDisk)

/-- **Tagged unions are equivalent to the unions of disks.** -/
theorem isEquivalence_toDiskPart : IsEquivalence (toDiskPart d n) := by
  have : Quasicategory (taggedNerve d n) :=
    inferInstanceAs (Quasicategory (OperadicNerve _ _))
  have := quasicategory_diskPart d n
  refine isEquivalence_of_isHomEquivalence
    (SSet.IsHomEquivalence.of_comp (g := (diskPart d n).ι) ?_
      (SSet.isHomEquivalence_fullSubcomplex_ι _)) fun v => ?_
  · rw [toDiskPart_ι]
    exact isHomEquivalence_taggedPieces d n
  · have hv : piecesPart DefectPiece.IsDisk v.1 := vertexProperty_of_mem v.2
    obtain ⟨w, ε, -, h₁, h₀, hi, -⟩ := exists_taggedPieces_edge v.1 hv
    have hm : ε ∈ (diskPart d n).obj (op ⦋1⦌) :=
      edge_mem_fullSubcomplex_o
        ((congrArg (piecesPart DefectPiece.IsDisk) h₁).mpr (piecesPart_taggedPieces d n w))
        ((congrArg (piecesPart DefectPiece.IsDisk) h₀).mpr hv)
    refine ⟨w, Edge.mk ⟨ε, hm⟩ (Subtype.ext h₁) (Subtype.ext h₀), ?_⟩
    refine HomologyTheories.isInvertibleEdge_of_map (diskPart d n).ι ?_ _
      (isInvertibleEdge_of_edge_eq (f := Edge.mk' ε) rfl hi)
    refine fun z hz => ⟨⟨z, fun j => ?_⟩, rfl⟩
    obtain ⟨w, hw⟩ := hz j
    exact hw ▸ vertexProperty_of_mem w.2

/-- The cubes are symmetric monoidal into the part of unions of disks. -/
theorem isSymMonFunctor_toDiskPart :
    IsSymMonFunctor (taggedProj d n) (diskPartProj d n) (toDiskPart d n) :=
  have : Quasicategory (taggedNerve d n) :=
    inferInstanceAs (Quasicategory (OperadicNerve _ _))
  have := quasicategory_diskPart d n
  isSymMonFunctor_of_isEquivalence (isEquivalence_toDiskPart d n) (toDiskPart_proj d n)

end FieldTheoryResults.DefectTriple

end
