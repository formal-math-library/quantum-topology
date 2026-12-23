/-
Extended functors read on collars are symmetric monoidal.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.CollarsOfUnions
import Canon.HomologyTheories.Proofs.Parametrised.Restriction
import Canon.Lemmas.ChainFactorization.CubeMonoidalMaps

/-!
# Extended functors on collars are symmetric monoidal

The collar of a disjoint union of cubes is the disjoint union of their collars, so unions of
collars of single cubes are a symmetric monoidal map to unions of pieces.  A symmetric monoidal
functor extended from the unions of disks does not tell them from collars of unions, so read on
collars it is symmetric monoidal.

See more: Ayala–Francis–Tanaka, *Factorization homology of stratified spaces*, Proposition 4.8.

## Main results

* `FieldTheoryResults.DefectTriple.isSymMonFunctor_collarsOfCubes`
* `FieldTheoryResults.DefectTriple.isSymMonFunctor_collarCubes_pieceUnionNerve_comp`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.OperadicNerve FactorizationHomology ChainFactorization HomologyTheories

noncomputable section

namespace FieldTheoryResults.DefectTriple

attribute [local instance] indexQuasicategory

variable {d n : ℕ} (h : d < n)

/-- **Unions of collars of single cubes are symmetric monoidal in the cubes.** -/
theorem isSymMonFunctor_collarsOfCubes :
    IsSymMonFunctor (cubeFamilies.proj (d + 1)) (defectProj d n)
      ((cubesAsNerve (d + 1)).hom ≫ operadicNerveMap
        (hC' := FormalUnion.continuous_comp DefectPiece.continuous_comp)
        (keepsDisjoint_collarsOfCubes h) (continuous_collarsOfCubes_map h)) := by
  refine isSymMonFunctor_trans (isSymMonFunctor_cubesAsNerve (d + 1))
    (isSymMonFunctor_operadicNerveMap _ _ fun ι _ M => ?_)
  obtain ⟨S, ⟨e⟩⟩ := exists_cubeObj_equiv M
  refine ⟨S, _, isDisjointUnion_cubeObj M S e,
    FormalUnion.isDisjointUnion_of_bijective DefectPiece.continuous_comp _ e.bijective
      fun i c => ?_⟩
  refine isIso_atomHom h rfl _ (Subtype.ext (rectCoeffs_eq _ (Emb1.isRect_inclCubes e i)
    (c' := e ⟨i, c⟩) (ρ := RectMap.one) fun y => ?_).2)
  exact Prod.ext rfl (RectMap.apply_one y).symm

/-- **A symmetric monoidal functor extended from the disks is symmetric monoidal on collars.** -/
theorem isSymMonFunctor_collarCubes_pieceUnionNerve_comp {V : SSet.{1}} {q : V ⟶ NFin.{1}}
    (hq : InfinityCat.IsSymmetricMonoidal q) {F : defectNerve d n ⟶ V}
    (hm : IsSymMonFunctor (defectProj d n) q F)
    (hF : IsExtendedFrom (defectProj d n) (piecesPart DefectPiece.IsDisk) q F) :
    IsSymMonFunctor (cubeFamilies.proj.{1} (d + 1)) q
      (collarCubes h.le ≫ pieceUnionNerve d n ≫ F) := by
  have hin : InnerFibration (show V ⟶ nerve FinPtd.{1} from q) := hq.isCoCartesianFibration.1
  have : Quasicategory V := quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{1} from q)
  let pt : (Δ[0] : SSet.{1}) _⦋0⦌ := yonedaEquiv (𝟙 _)
  have hμ := fun (a : CubeObj (d + 1)) => hF.isEquivalenceEdge_app_mergeParts hq
    (P := (Sum.inr (collar h.le a.down) : Piece n)) (isPlainSplit_collarsOfCubes h a)
    (e := fun c => collarEmbedding h.le (cubeInUnion a c))
    (Collar.isUnion_emb_inclCubes h.le (k := fun _ : Fin a.down => 1) _)
  have e := areNaturallyEquivalentOver_collarsMerged h hq (fst _ (Δ[0] : SSet.{1}) ≫ F)
    (by rw [Category.assoc, hm.1])
    (fun Y i l => hm.2 _ (isCoCartesianEdge_defect_memberHom Y i))
    (fun a l => (congrArg (fun x => IsEquivalenceEdge_o (Edge.mk' (F.app _ x))) ?_).mp (hμ a))
  · have key : ∀ g : (cubeFamilies.{1} (d + 1) : SSet.{1}) ⟶ defectNerve d n,
        atVertex pt ≫ g ▷ Δ[0] ≫ fst _ _ ≫ F = g ≫ F := fun g => by
      simp [atVertex]
    have e' := CatTransfer.areNaturallyEquivalentOver_comp_left (atVertex pt) e
    rw [key, key, Category.assoc] at e'
    exact isSymMonFunctor_of_areNaturallyEquivalentOver hin
      (isSymMonFunctor_trans (isSymMonFunctor_collarsOfCubes h) hm) e'
  · exact singleEdge_eq_edge _ _ _

end FieldTheoryResults.DefectTriple

end
