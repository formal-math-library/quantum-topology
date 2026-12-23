import Canon.HigherFusion.Condensation.Proofs.Existence.NerveMap
import Canon.HigherFusion.Condensation.Proofs.Presheaves.SliceNaturality
import Canon.HigherFusion.Condensation.Proofs.Restriction.Pairs
import Canon.HigherFusion.Condensation.Proofs.Restriction.Transport

/-!
# Pairs of maps of slices along a map of bases

Let `h` be a map of bases and let the maps of slices of its source act on their images over the
target. In the pairs that agree along the maps of slices induced by `h` the two maps of a pair
correspond under `h`, so the two maps from the nerve of the pairs to the target are equal.

## Main results

* `HigherFusion.Condensation.sliceNerveMap_pairs`
* `HigherFusion.Condensation.sliceNerveMap_pairs_underlying`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits

universe u

namespace HigherFusion.Condensation

open Canon HigherCat

variable {n : ℕ}

/-- The counit is natural in enriched functors, on nerves. -/
theorem enrichedNerveMap_underlyingCounit_naturality {C D : Type u}
    [EnrichedCategory (NUpleSimplicialSpace.{u} n) C]
    [EnrichedCategory (NUpleSimplicialSpace.{u} n) D]
    (F : EnrichedFunctor (NUpleSimplicialSpace.{u} n) C D) :
    enrichedNerveMap (underlyingFunctor F) ≫ enrichedNerveMap (underlyingCounit (n := n) D) =
      enrichedNerveMap (underlyingCounit (n := n) C) ≫ enrichedNerveMap F := by
  rw [← enrichedNerveMap_comp, ← enrichedNerveMap_comp]
  refine enrichedNerveMap_congr _ fun k l => Functor.hext (fun _ => rfl) fun x x' f => ?_
  exact heq_of_eq (congrArg (fun t => (t.app k).app l f)
    ((underlyingSegalCounit n).naturality (F.map (x : C) (x' : C))))

variable {B B' : MultiSimplicialSpace.{u} (n + 1)} (h : B ⟶ B') {ι : Type u}
  {y : ι → (B.obj (op fun _ => ⦋0⦌)) _⦋0⦌} {y' : ι → (B'.obj (op fun _ => ⦋0⦌)) _⦋0⦌}
  (e : ∀ i, (h.app _).app _ (y i) = y' i)

/-- The maps of slices induced by `h`, over the target. -/
abbrev sliceMapsTo (i : ι) : (Over.map h).obj (slices y i) ⟶ slices y' i :=
  Over.homMk (sliceMapTo h (e i)) (sliceMapTo_sliceProj h (e i))

variable (φ : FamilyAction (n := n) (FamilyOver (slices y))
  fun i => (Over.map h).obj (slices y i))
  (hφ : ∀ i j (k : (MultiSimplex n)ᵒᵖ) (l : SimplexCategoryᵒᵖ)
    (f : ((mapsAlongLevels (slices y i) (slices y j)).obj k).obj l),
    (((φ.map i j).app k).app l f).1 = f.1)

include hφ

/-- The two maps of a pair commute with the maps of slices. -/
theorem levelMap_comm {k : (MultiSimplex n)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    {i j : LevelCat (Pairs φ (sliceMapsTo h e)) k l} (f : i ⟶ j) :
    underlyingMap ((levelFunctor (Pairs.fstFunctor φ (sliceMapsTo h e)) k l).map f) ≫
        sliceMapTo h (e j) =
      (sliceMapTo h (e i) ▷ _) ≫
        underlyingMap ((levelFunctor (Pairs.sndFunctor φ (sliceMapsTo h e)) k l).map f) := by
  have hf := congrArg (fun t => (t.app k).app l f)
    (pullback.condition (f := φ.map i j ≫ mapsAlongLevels.postcomp _ (sliceMapsTo h e j))
      (g := mapsAlongLevels.precomp (sliceMapsTo h e i) (slices y' j)))
  refine Eq.trans ?_ (congrArg Subtype.val hf)
  exact congrArg (· ≫ sliceMapTo h (e j)) (hφ i j k l _).symm

/-- **Pairs along the maps of slices correspond under the map of bases.** -/
theorem sliceNerveMap_pairs :
    enrichedNerveMap (Pairs.fstFunctor φ (sliceMapsTo h e)) ≫ sliceNerveMap B y ≫ h =
      enrichedNerveMap (Pairs.sndFunctor φ (sliceMapsTo h e)) ≫ sliceNerveMap B' y' := by
  refine NatTrans.ext (funext fun K => SSet.hom_ext fun l =>
    ConcreteCategory.hom_ext _ _ fun s => ?_)
  let c : ComposableArrows
      (LevelCat (Pairs φ (sliceMapsTo h e)) (laterIndex K) l) (K.unop 0).len := s
  refine @app_sliceNerveMap n B B' h ι ι y y' l K
    (c ⋙ levelFunctor (Pairs.fstFunctor φ (sliceMapsTo h e)) (laterIndex K) l)
    (c ⋙ levelFunctor (Pairs.sndFunctor φ (sliceMapsTo h e)) (laterIndex K) l)
    (fun i => e (c.obj i)) fun i => ?_
  exact levelMap_comm h e φ hφ (c.map (homOfLE (Fin.castSucc_le_succ i)))

/-- **Pairs along the maps of slices correspond under the map of bases**, after the passage to
underlying objects of morphisms. -/
theorem sliceNerveMap_pairs_underlying :
    enrichedNerveMap (underlyingFunctor (Pairs.fstFunctor φ (sliceMapsTo h e))) ≫
        (enrichedNerveMap (underlyingCounit (n := n) (FamilyOver (slices y))) ≫
          sliceNerveMap B y) ≫ h =
      enrichedNerveMap (underlyingFunctor (Pairs.sndFunctor φ (sliceMapsTo h e))) ≫
        enrichedNerveMap (underlyingCounit (n := n) (FamilyOver (slices y'))) ≫
          sliceNerveMap B' y' := by
  have comm := @enrichedNerveMap_underlyingCounit_naturality.{u} n
  calc _ = (enrichedNerveMap (underlyingFunctor (Pairs.fstFunctor φ (sliceMapsTo h e))) ≫
          enrichedNerveMap (underlyingCounit (n := n) (FamilyOver (slices y)))) ≫
        sliceNerveMap B y ≫ h := by simp only [Category.assoc]
    _ = (enrichedNerveMap (underlyingCounit (n := n) (Pairs φ (sliceMapsTo h e))) ≫
          enrichedNerveMap (Pairs.fstFunctor φ (sliceMapsTo h e))) ≫ sliceNerveMap B y ≫ h :=
        congrArg (· ≫ _) (comm _)
    _ = enrichedNerveMap (underlyingCounit (n := n) (Pairs φ (sliceMapsTo h e))) ≫
          enrichedNerveMap (Pairs.sndFunctor φ (sliceMapsTo h e)) ≫ sliceNerveMap B' y' :=
        (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (sliceNerveMap_pairs h e φ hφ))
    _ = _ := (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ sliceNerveMap B' y') (comm _).symm).trans (Category.assoc _ _ _))

end HigherFusion.Condensation
