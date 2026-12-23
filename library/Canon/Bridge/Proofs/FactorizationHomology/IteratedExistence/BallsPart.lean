import Canon.Bridge.Proofs.FactorizationHomology.Agree.FullParts
import Canon.Bridge.Proofs.FactorizationHomology.BallsFunctor.Injective
import Canon.Bridge.Proofs.FactorizationHomology.CubesDiscs.BallSide
import Canon.Other.Proofs.Lemmas.HigherCategory.FactorizationHomology.LittleDiscsKan
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SliceQuasicategory

/-!
# Little discs among families of cubes and balls

The families whose pieces are single cubes or the ball span a full part of the families of
pieces.  Little discs map into it injectively, with equivalences on spaces of maps, and meet every
class of equivalent vertices.

## Main definitions and results

* `FactorizationHomology.Iterated.ballsPart`, `discsToPart`, `cubesToPart`
* `FactorizationHomology.Iterated.isHomEquivalence_discsToPart`
* `FactorizationHomology.Iterated.isEssentiallySurjective_discsToPart`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open Canon (LittleDiscs SegalGamma RectilinearFamily)

noncomputable section

namespace FactorizationHomology.Iterated

variable {n : ℕ}

/-- The simplices on families of single cubes and balls. -/
abbrev ballsPart (n : ℕ) : (FrOp.{0} n).Subcomplex :=
  (FrOp.{0} n).fullSubcomplex_o IsCubeOrBallVertex

theorem isCubeOrBallVertex_littleDiscs (v : (LittleDiscs.nerve n) _⦋0⦌) :
    IsCubeOrBallVertex ((LittleDiscs.toFrOp n).app _ v) :=
  fun _ ↦ Or.inr rfl

/-- Little discs as families of balls, into the part. -/
def discsToPart (n : ℕ) : LittleDiscs.nerve n ⟶ (ballsPart n : SSet.{0}) :=
  SSet.Subcomplex.lift (LittleDiscs.toFrOp n) (by
    rintro m - ⟨σ, rfl⟩ i
    rw [← NatTrans.naturality_apply]
    exact isCubeOrBallVertex_littleDiscs _)

/-- Numbers of cubes as families of single cubes, into the part. -/
def cubesToPart (n : ℕ) : (CubeCollage.cubesPart n : SSet.{0}) ⟶ (ballsPart n : SSet.{0}) :=
  SSet.Subcomplex.lift ((CubeCollage.cubesPart n).ι ≫ CubeCollage.toFrOp n) (by
    rintro m - ⟨σ, rfl⟩ i
    refine (congrArg IsCubeOrBallVertex
      (NatTrans.naturality_apply (CubeCollage.toFrOp n) _ σ.1)).mp ?_
    exact CubeCollage.isCubeOrBallVertex_toFrOp (σ.2 i))

instance mono_discsToPart : Mono (discsToPart n) := by
  have : ∀ d, Mono ((discsToPart n).app d) := fun d ↦ (mono_iff_injective _).2 fun a b h ↦
    LittleDiscs.toFrOp_injective d (congrArg Subtype.val h)
  exact NatTrans.mono_of_mono_app _

instance quasicategory_ballsPart : SSet.Quasicategory (ballsPart n : SSet.{0}) :=
  SSet.quasicategory_fullSubcomplex _

/-- Little discs map to the part by equivalences on spaces of maps. -/
theorem isHomEquivalence_discsToPart : SSet.IsHomEquivalence (discsToPart n) := by
  intro x y
  have hι := SSet.isHomEquivalence_fullSubcomplex_ι (X := FrOp.{0} n) IsCubeOrBallVertex
    (x ≫ discsToPart n) ((discsToPart n).app _ y)
  have h : SSet.IsHomEquivalence (LittleDiscs.toFrOp n) :=
    SSet.isHomEquivalence_of_enrichedFunctor
      (C := ForgetEnrichment SSet.{0} (LittleDiscs n)) (D := FrFam.{0} n) (LittleDiscs.toFrFam n)
      (fun _ _ ↦ Canon.LittleDiscs.kanComplex_homSpace n _ _)
      (fun X Y ↦ inferInstanceAs (SSet.KanComplex (TopCat.toSSet.obj (TopCat.of (X ⟶ Y)))))
      (fun a b ↦ (congrArg Canon.IsWeakEquivalence (LittleDiscs.toFrFam_map _ _)).mpr
        (LittleDiscs.isWeakEquivalence_toBallsHom n _ _))
      (LittleDiscs.toFrOp n) fun _ _ ↦ rfl
  refine (Canon.IsWeakEquivalence.comp_iff_left hι).1 ?_
  exact (congrArg Canon.IsWeakEquivalence (SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _
    fun z ↦ Subtype.ext (Subtype.ext rfl))).mpr (h x y)

/-- A number of discs as a vertex. -/
def discsVertexOf (n k : ℕ) : (LittleDiscs.nerve n) _⦋0⦌ :=
  (CoherentNerve.ofNerve (ForgetEnrichment SSet.{0} (LittleDiscs n))).app _
    (nerveEquiv.symm (ForgetEnrichment.of SSet.{0} (LittleDiscs.of ⟨k⟩)))

theorem toFrOp_discsVertexOf (k : ℕ) :
    (LittleDiscs.toFrOp n).app _ (discsVertexOf n k) =
      FrOp.vertex (FrFam.of fun _ : Fin k ↦ (Sum.inr (FramedManifold.ball n) : Piece n)) :=
  CoherentNerve.vertex_ext rfl

/-- Every family of cubes and balls is equivalent to one of discs. -/
theorem isEssentiallySurjective_discsToPart : SSet.IsEssentiallySurjective (discsToPart n) := by
  intro z
  have hz : IsCubeOrBallVertex z.1 := SSet.prop_of_mem_fullSubcomplex z.2
  obtain ⟨e, he⟩ := hz.exists_isEquivalenceEdge (Or.inr rfl)
  let a := discsVertexOf n (FrOp.family z.1).card
  obtain ⟨e, he⟩ : ∃ e : SSet.Edge z.1 ((LittleDiscs.toFrOp n).app _ a),
      SSet.IsEquivalenceEdge_o e := by
    rw [toFrOp_discsVertexOf]
    exact ⟨e, he⟩
  have hmem : e.edge ∈ (ballsPart n).obj (op ⦋1⦌) := fun i ↦ by
    fin_cases i
    · refine (congrArg IsCubeOrBallVertex ?_).mpr hz
      refine Eq.trans (congrArg (fun φ ↦ (FrOp.{0} n).map (Quiver.Hom.op φ) e.edge)
        (show SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ (1 : Fin 2) by
          ext i; fin_cases i; rfl)) e.src_eq
    · refine (congrArg IsCubeOrBallVertex ?_).mpr (isCubeOrBallVertex_littleDiscs a)
      refine Eq.trans (congrArg (fun φ ↦ (FrOp.{0} n).map (Quiver.Hom.op φ) e.edge)
        (show SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ (0 : Fin 2) by
          ext i; fin_cases i; rfl)) e.tgt_eq
  exact ⟨a, SSet.Edge.mk (⟨e.edge, hmem⟩ : (ballsPart n : SSet.{0}) _⦋1⦌)
      (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq),
    SSet.isEquivalenceEdge_fullSubcomplex _ (SSet.isEquivalenceEdge_of_edge_eq rfl he)⟩

/-- The part over pointed finite sets. -/
def partToGamma (n : ℕ) : (ballsPart n : SSet.{0}) ⟶ CategoryTheory.nerve SegalGamma :=
  (ballsPart n).ι ≫ CubeCollage.ofFrOp n ≫ (CubeCollage.toGamma n).toNerve

theorem discsToPart_partToGamma : discsToPart n ≫ partToGamma n = LittleDiscs.toGamma n :=
  SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun S ↦ by
    refine CategoryTheory.Functor.hext (fun _ ↦ rfl) fun i j f ↦ heq_of_eq ?_
    refine SegalGamma.Hom.ext ?_
    exact RectilinearFamily.index_toBalls _ _

theorem cubesToPart_partToGamma :
    cubesToPart n ≫ partToGamma n =
      (CubeCollage.cubesPart n).ι ≫ (CubeCollage.toGamma n).toNerve := by
  show (CubeCollage.cubesPart n).ι ≫ CubeCollage.toFrOp n ≫ CubeCollage.ofFrOp n ≫
    (CubeCollage.toGamma n).toNerve = _
  rw [CubeCollage.ofFrOp_toFrOp_toGamma]

end FactorizationHomology.Iterated
