/-
The defect data of one ribbon category and those of the source.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.Proofs.CategoryLines
import Canon.Lemmas.DefectTQFT.RTDefect.Proofs.IsomorphicLines
import Canon.Lemmas.DefectTQFT.RTDefect.SourceData

/-!
# The defect data of one ribbon category are those of the source

For one ribbon category the defect data of theories with surface defects are those of Carqueville,
Runkel and Schaumann.

## Main results

* `DefectTQFT.RTDefect.exists_defectMap_sourceData`: the comparison.
-/

open CategoryTheory MonoidalCategory TensorCat FurtherTheory FurtherTheory.RTDefect
open FurtherNotions.RTDefect

noncomputable section

universe v

namespace DefectTQFT.RTDefect

open StratifiedComplex

variable {k : Type v} [Field k] {B : LinearRibbonCat.{v + 1, v} k}

variable (B) in
/-- The labels of the source with cyclic multimodules in place of modules. -/
def sourceMap : ∀ i, sourceLabel B i → categoryLabel B i
  | 0, x => x
  | 1, x => ⟨x.1, x.2.surfaces, x.2.multimodule⟩
  | 2, x => x
  | 3, x => x

theorem bijective_sourceMap : ∀ i, Function.Bijective (sourceMap B i)
  | 0 => Function.bijective_id
  | 1 => (⟨fun x => ⟨x.1, x.2.1, x.2.2⟩, fun x => ⟨x.size, x.list, x.multimodule⟩, fun _ => rfl,
      fun _ => rfl⟩ : (Σ (n : ℕ) (list : Fin n → SourceSurface B × ℤˣ),
        CyclicMultimodule B SourceSurface.algebra list) ≃ CategoryLine B).bijective.comp
          (Equiv.sigmaCongrRight fun n =>
            Equiv.ofBijective _ (SourceLine.bijective_multimodule n)).bijective
  | 2 => Function.bijective_id
  | 3 => Function.bijective_id

theorem mapLabel_sourceMap (i : Fin 3) (x : sourceLabel B i.castSucc) (ε : ℤˣ) :
    (sourceAdjacency B i x ε).mapLabel (sourceMap B) =
      categoryAdjacency B i (sourceMap B _ x) ε := by
  match i, x with
  | 0, x => exact x.elim
  | 1, x =>
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact congrArg Class.mk ((mapLabel_reverse _ _).trans
        (congrArg StratifiedComplex.reverse (mapLabel_circleSphere _ _ _)))
    · exact congrArg Class.mk (mapLabel_circleSphere _ _ _)
  | 2, x =>
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact congrArg Class.mk (mapLabel_twoPointSphere _ _ _)
    · exact congrArg Class.mk ((mapLabel_reverse _ _).trans
        (congrArg StratifiedComplex.reverse (mapLabel_twoPointSphere _ _ _)))

/-- **The defect data of one ribbon category are those of the source.**  For every split semisimple
ribbon category there are products with which the labels of regions, surfaces and lines of
`rtDefectData`, with the surfaces `A ⊠ 1` alone, are those of `sourceData`, each exactly once.  The
surface of the algebra `A` is `A ⊠ 1`, and the line of a cyclic multimodule is this multimodule over
the surfaces `A ⊠ 1`.  The comparison is a map of defect data: it keeps the regions beside a surface
and the cyclic list of surfaces around a line.  With all other products the lines are the same up to
isomorphism: `exists_defectMap_isIsomorphic`. -/
theorem exists_defectMap_sourceData {k : Type v} [Field k] (B : LinearRibbonCat.{v + 1, v} k)
    [Limits.HasFiniteBiproducts B.Obj] (hB : IsSplitSemisimple k B.Obj) :
    ∃ (P : ∀ _ _ : PUnit.{v + 2}, FoldedProduct k B.twist B.twist)
      (E : ∀ {n : ℕ} (_ : Fin n → PUnit.{v + 2}), RegionProduct k fun _ : Fin n => B.twist)
      (hP : Function.Injective (algebraWall P (fun _ => B.isRibbon) ⟨⟩))
      (W : Set (WallLabel P)) (f : DefectMap (sourceData B) (rtDefectData P E (some W))),
      W = Set.range (algebraWall P (fun _ => B.isRibbon) ⟨⟩) ∧
      (∀ i, i ≠ 0 → (f.label i).Bijective) ∧
      (∀ A : SourceSurface B, (f.label 2 A).1 = algebraWall P (fun _ => B.isRibbon) ⟨⟩ A) ∧
      ∀ x : Σ n, SourceLine B n, (f.label 1 x).1 = regionLine _ _ ((lineFunctor P E
        (fun _ => B.isRibbon) ⟨⟩ x.2.surfaces fun _ _ h => hP h).obj x.2.multimodule) := by
  let P (_ _ : PUnit.{v + 2}) : FoldedProduct k B.twist B.twist :=
    constructedFoldedProduct B.isRibbon.1 B.isRibbon.1 hB hB
  have hP : Function.Injective (algebraWall (C := fun _ => B.Obj) P (fun _ => B.isRibbon) ⟨⟩) :=
    injective_algebraWall (C := fun _ => B.Obj) P (fun _ => B.isRibbon) ⟨⟩ fun X Y e =>
      congrArg Prod.fst (congrFun (eq_of_heq (Mat_.mk.inj e).2.2) PUnit.unit)
  let f := categoryDefectMap (C := fun _ => B.Obj) (θ := fun _ => B.twist) P
    (@categoryRegions k _ B _ hB) (fun _ => B.isRibbon) ⟨⟩ hP
  exact ⟨P, @categoryRegions k _ B _ hB, hP, _, ⟨fun i x => f.label i (sourceMap B i x),
      fun i x ε S hS => (mapLabel_mapLabel (sourceMap B) _ (Class.mk S)).symm.trans
        (f.mk_mapLabel i _ ε (S.mapLabel (sourceMap B))
          ((congrArg (Class.mapLabel (sourceMap B)) hS).trans (mapLabel_sourceMap i x ε)))⟩, rfl,
    fun i hi => (bijective_categoryPart B hB P hP i hi).comp (bijective_sourceMap i),
    fun _ => rfl, fun _ => rfl⟩

end DefectTQFT.RTDefect

end
