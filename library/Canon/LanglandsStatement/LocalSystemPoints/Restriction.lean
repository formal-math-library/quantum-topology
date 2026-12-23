import Canon.Lemmas.InfinityCat.MappingRestriction
import Canon.Lemmas.LanglandsStatement.ColourSupports

/-!
# Local systems on formal neighbourhoods as spectral spaces of Hecke actions

An operation of Hecke actions whose output is a colour of the factorisation operad gives an
operation of that operad.  A point of the spectral spaces of the factorisation operad over the
latter, a tuple with a map to `W` on its formal neighbourhood, is one of the spectral spaces of
Hecke actions over the former.  This is the map that restricts families on correspondences of the
Hecke actions to those of the factorisation operad.

## Main definitions

* `LanglandsStatement.representationPointsToLocalSystemPoints`: the map of spaces.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement.HeckeActionOperad

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- The incidence of a support over a tuple of the factorisation operad: the one with the same
point of the curve. -/
def keptIncidence : (Over.map (pullback.snd _ _)).obj
    ((Over.pullback (keptTuples.toHecke X)).obj (heckeSupport X)) ⟶ operationIncidence X :=
  (existsUnique_incidence X).choose

variable (W : Prestack k)

/-- **Maps on formal neighbourhoods of tuples, seen among Hecke actions.**  An operation of Hecke
actions whose output is a colour of the factorisation operad gives an operation of that operad with
the same output.  A point of the spectral spaces over the latter is a tuple with a map to `W` on its
formal neighbourhood, and it becomes the point over the former with the same tuple and map.  `X` is
any scheme over any field `k`; in the source it is a smooth and complete curve over an algebraically
closed field of characteristic zero.

See more: gaitsgory-outline-gl2 p.32
Convention: auxiliary, the identity on the pairs (x, y) that are the points of Y_Ran(X), for Y = W any prestack; the library has these pairs twice, over the operations of the factorisation operad and over those of Hecke actions with the same colour as output, and this map takes the one form to the other. -/
def representationPointsToLocalSystemPoints :
    pullback (nerveMap (KeptOperation.toKept HeckeActionOperad.algebraEmbedding.{u + 1}))
      (representationPoints.toOperation X W) ⟶ (localSystemPoints X W).left :=
  let q := Over.homMk (pullback.fst (heckeSupport X).hom (keptTuples.toHecke X)) pullback.condition
  have := mappingFibration.isIso_comap q rfl (keptTuples.isDiscreteLeftFibration_toHecke X)
    ((Over.pullback (heckeTuples.toAlgebras X)).obj W.obj)
  pullback.lift (pullback.snd _ _)
      (pullback.lift
        (lift (pullback.fst _ _) (pullback.snd _ _ ≫ representationPoints.toAlgebras X W))
        (pullback.snd _ _ ≫ (representationPoints X W).hom)
        (CartesianMonoidalCategory.hom_ext _ _
          (by simpa [colourBaseToFactorisation] using! pullback.condition)
          (by simp [colourBaseToFactorisation, representationPoints.toAlgebras])))
      (pullback.lift_snd _ _ _).symm ≫
    (mappingFibration.comap (pullback.snd _ _) (keptIncidence X) _ ≫
      mappingFibration.postcomp _ ((Over.mapPullbackAdj _).homEquiv _ _
        ((Over.mapPullbackAdj _).homEquiv _ _ (Over.homMk (pullback.fst _ _ ≫ pullback.fst _ _) (by
          refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) pullback.condition).trans ?_)
          refine (pullback.condition_assoc _).trans ?_
          exact congrArg (_ ≫ ·) (keptTuples.toHecke_toAlgebras X).symm)))) ≫
        inv (mappingFibration.comap (keptTuples.toHecke X) q _)).left ≫ pullback.fst _ _

/-- The target on tuples over colours, from the spaces of the factorisation operad to those of
Hecke actions. -/
def colourTarget :
    (Over.map (colourTuples.toHecke X)).obj ((Over.pullback (colourTuples.toOperationTuples X)).obj
      ((Over.pullback (operationTuples.toAlgebras X)).obj W.obj)) ⟶
      (Over.pullback (heckeTuples.toAlgebras X)).obj W.obj :=
  Over.homMk (pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _)
    (pullback.snd _ _ ≫ colourTuples.toHecke X)
    (by
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) pullback.condition).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) pullback.condition).trans ?_)
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      rw [colourTuples.toHecke_toAlgebras, colourTuples.toOperationTuples_toAlgebras]))
    (pullback.lift_snd _ _ _)

/-- The tuple at colours of a point over a kept operation. -/
def keptPointTuple :
    pullback (nerveMap (KeptOperation.toKept HeckeActionOperad.algebraEmbedding.{u + 1}))
      (representationPoints.toOperation X W) ⟶ (colourTuples X).left :=
  let b := lift
    (pullback.fst (nerveMap (KeptOperation.toKept HeckeActionOperad.algebraEmbedding.{u + 1}))
      (representationPoints.toOperation X W))
    (pullback.snd _ _ ≫ representationPoints.toAlgebras X W)
  pullback.lift b
    ((isPullback_nerveMap_elements_of_iso colourToFactorisation (operationTupleFunctor X)
      (colourTupleIso X)).lift
        ((pullback.snd _ _ ≫ (representationPoints X W).hom) ≫ pullback.snd _ _)
        (b ≫ reducedColourChains) (by
          have hT : (operationTuples X).hom ≫ reducedChains =
              pullback.snd _ _ ≫ nerveMap (CategoryOfElements.π (operationTupleFunctor X)) :=
            pullback.condition
          refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hT.symm).trans ?_)
          refine Eq.trans ?_ ((Category.assoc _ _ _).trans
            (congrArg (b ≫ ·) reducedColourChains_toFactorisation)).symm
          refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
          refine congrArg (· ≫ reducedChains) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
          · simp only [colourBaseToFactorisation, b, Category.assoc, lift_fst, lift_fst_assoc]
            exact (pullback.condition (f := nerveMap (KeptOperation.toKept
              HeckeActionOperad.algebraEmbedding.{u + 1}))
              (g := representationPoints.toOperation X W)).symm
          · simp only [colourBaseToFactorisation, b, Category.assoc, lift_snd]
            rfl))
    ((isPullback_nerveMap_elements_of_iso colourToFactorisation (operationTupleFunctor X)
      (colourTupleIso X)).lift_snd _ _ _).symm

/-- It lies under the tuple of the point. -/
theorem keptPointTuple_toOperationTuples :
    keptPointTuple X W ≫ colourTuples.toOperationTuples X =
      pullback.snd _ _ ≫ (representationPoints X W).hom := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    refine (pullback.lift_fst_assoc _ _ _ _).trans ?_
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [colourBaseToFactorisation, Category.assoc, lift_fst, lift_fst_assoc]
      exact pullback.condition
    · simp only [colourBaseToFactorisation, Category.assoc, lift_snd]
      rfl
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
    refine (pullback.lift_snd_assoc _ _ _ _).trans ?_
    exact (isPullback_nerveMap_elements_of_iso colourToFactorisation (operationTupleFunctor X)
      (colourTupleIso X)).lift_fst _ _ _

/-- The incidence of a support goes through the tuples at colours. -/
theorem keptIncidence_eq : keptIncidence X = keptSupportToIncidence X :=
  (existsUnique_incidence X).unique (existsUnique_incidence X).choose_spec.1
    (keptSupportToIncidence_points X)

/-- **The map through the tuples at colours**: maps on formal neighbourhoods are restricted to these
tuples, and their triples are those of Hecke actions. -/
theorem representationPointsToLocalSystemPoints_eq :
    representationPointsToLocalSystemPoints X W =
      pullback.lift (pullback.snd _ _) (keptPointTuple X W)
          (keptPointTuple_toOperationTuples X W).symm ≫
        (mappingFibration.comap (colourTuples.toOperationTuples X)
          (colourSupportToOperationIncidence X)
          ((Over.pullback (operationTuples.toAlgebras X)).obj W.obj)).left ≫
        (mappingFibration.pushBase (colourTuples.isDiscreteLeftFibration_toHecke X)
          (heckeSupportToColourSupport X) (colourTarget X W)).left := by
  have := mappingFibration.isIso_comap
    (Over.homMk (pullback.fst (heckeSupport X).hom (keptTuples.toHecke X)) pullback.condition) rfl
    (keptTuples.isDiscreteLeftFibration_toHecke X)
    ((Over.pullback (heckeTuples.toAlgebras X)).obj W.obj)
  refine (mappingFibration.lift_comap_pushBase_eq (colourTuples.isDiscreteLeftFibration_toHecke X)
    (heckeSupportToColourSupport X) (colourSupportToOperationIncidence X) (colourTarget X W)
    (i := (colourTuples.isPullback_toOperationTuples X).isoPullback.inv)
    (s₀ := keptTuples.toHecke X) (t₀ := pullback.snd _ _) rfl (IsPullback.isoPullback_inv_snd _)
    _ rfl (keptIncidence X) (congrArg CommaMorphism.left (keptIncidence_eq X)) _ ?_
    (pullback.snd _ _) _ (pullback.lift_snd _ _ _).symm).symm.trans
      (congrArg (· ≫ _) (pullback.hom_ext ?_ ?_))
  · simp only [Over.mapPullbackAdj, Adjunction.mkOfHomEquiv_homEquiv, Equiv.coe_fn_mk,
      Over.homMk_left, pullback.lift_fst]
    refine pullback.hom_ext ?_ ?_
    · refine (pullback.lift_fst _ _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))).symm)
      exact (pullback.lift_fst_assoc _ _ _ _).symm
    · refine (pullback.lift_snd _ _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))).symm)
      exact ((pullback.lift_snd_assoc _ _ _ _).trans (Category.assoc _ _ _)).symm
  · exact (pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm
  · refine (pullback.lift_snd _ _ _).trans (Eq.trans ?_ (pullback.lift_snd _ _ _).symm)
    refine (Iso.comp_inv_eq _).2 (pullback.hom_ext ?_ ?_)
    · refine (pullback.lift_fst _ _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (IsPullback.isoPullback_hom_fst _))).symm)
      exact (pullback.lift_fst _ _ _).symm
    · refine (pullback.lift_snd _ _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (IsPullback.isoPullback_hom_snd _))).symm)
      exact (keptPointTuple_toOperationTuples X W).symm

/-- The tuple of a value is the tuple of the point, seen at a colour. -/
theorem representationPointsToLocalSystemPoints_hom :
    representationPointsToLocalSystemPoints X W ≫ (localSystemPoints X W).hom =
      keptPointTuple X W ≫ colourTuples.toHecke X := by
  let Φ := mappingFibration.comap (colourTuples.toOperationTuples X)
    (colourSupportToOperationIncidence X)
    ((Over.pullback (operationTuples.toAlgebras X)).obj W.obj)
  let Ψ := mappingFibration.pushBase (colourTuples.isDiscreteLeftFibration_toHecke X)
    (heckeSupportToColourSupport X) (colourTarget X W)
  have hΦ : Φ.left ≫ (mappingFibration (colourSupport X)
      ((Over.pullback (colourTuples.toOperationTuples X)).obj
        ((Over.pullback (operationTuples.toAlgebras X)).obj W.obj))).hom =
      pullback.snd _ _ := Over.w Φ
  have hΨ : Ψ.left ≫ (localSystemPoints X W).hom =
      (mappingFibration (colourSupport X) ((Over.pullback (colourTuples.toOperationTuples X)).obj
        ((Over.pullback (operationTuples.toAlgebras X)).obj W.obj))).hom ≫
          colourTuples.toHecke X := Over.w Ψ
  rw [representationPointsToLocalSystemPoints_eq]
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (Φ.left ≫ ·) hΨ).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ colourTuples.toHecke X) hΦ))))).trans ?_)
  exact pullback.lift_snd_assoc _ _ _ _

/-- It lies over the operations of Hecke actions. -/
theorem representationPointsToLocalSystemPoints_toOperation :
    representationPointsToLocalSystemPoints X W ≫ localSystemPoints.toOperation X W =
      pullback.fst _ _ ≫
        nerveMap (KeptOperation.toWhole HeckeActionOperad.algebraEmbedding.{u + 1}) := by
  have eH : colourTuples.toHecke X ≫ (heckeTuples X).hom =
      (colourTuples X).hom ≫ colourBaseToHecke := pullback.lift_fst _ _ _
  rw [localSystemPoints.toOperation,
    reassoc_of% representationPointsToLocalSystemPoints_hom, reassoc_of% eH]
  refine (congrArg (keptPointTuple X W ≫ ·) (congrArg ((colourTuples X).hom ≫ ·)
    (lift_fst _ _))).trans ?_
  refine (pullback.lift_fst_assoc _ _ _ _).trans ?_
  exact lift_fst_assoc _ _ _

/-- It keeps the algebras. -/
theorem representationPointsToLocalSystemPoints_toAlgebras :
    representationPointsToLocalSystemPoints X W ≫ localSystemPoints.toAlgebras X W =
      pullback.snd _ _ ≫ representationPoints.toAlgebras X W := by
  rw [localSystemPoints.toAlgebras, reassoc_of% representationPointsToLocalSystemPoints_hom,
    colourTuples.toHecke_toAlgebras]
  refine (pullback.lift_fst_assoc _ _ _ _).trans ?_
  exact lift_snd _ _

end LanglandsStatement

end
