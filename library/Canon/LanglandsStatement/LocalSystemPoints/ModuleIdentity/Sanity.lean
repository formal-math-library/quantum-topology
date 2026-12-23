import Canon.LanglandsStatement.LocalSystemPoints.ModuleIdentity
import Canon.Lemmas.InfinityCat.MappingRestriction
import Canon.Lemmas.LanglandsTheory.LocalSystem.Exponential
import Canon.Lemmas.LanglandsTheory.SpectralFibre.PointsFibration
import Canon.Lemmas.StatementNotions.SpectralLocalisation.ComapEvaluation

/-!
# Tests for the spectral points over the module without labels

* The local system of a point lies over the algebra that the dg algebra of the point presents.
* The map stays: at a point of `X_dR` the local system has the value of the spectral point there.
* The points with their dg algebras are equivalent to the local systems over dg algebras, and every
  local system over a dg algebra comes from a point.
* Over every dg algebra the identity of `X_dR` is the local system of a point: its value at each
  point is this point.
-/

namespace LanglandsStatement.ModuleIdentitySanity

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement.HeckeActionOperad SSet

noncomputable section

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- The local system of a point lies over the algebra that the dg algebra of the point presents. -/
theorem image_algebra :
    identityPointsToLocalSystems X W ≫ (localSystems X W).proj =
      identityPoints.toDGAlgebra X W ≫ toAnimated k :=
  (identityPointsToLocalSystems_proj X W).trans (identityPoints.toPoints_toAlgebras X W)

/-- **The map stays**: at a point of the de Rham stack of `X` the local system has the value of the
spectral point at this point, seen as a support. -/
theorem value_image {n : SimplexCategoryᵒᵖ} (p : (identityPoints X W).obj n)
    (z : SSet.stdSimplex.obj n.unop ⟶ (schemeDeRham X).points) (h) :
    ∃ h', mappingFibration.evalSimplex (N := (schemeDeRham X).obj) (W := W.obj)
        ((identityPointsToLocalSystems X W).app n p) z h =
      (pullback.fst W.obj.hom (heckeTuples.toAlgebras X)).app n
        (mappingFibration.evalSimplex (N := heckeSupport X)
          (W := (Over.pullback (heckeTuples.toAlgebras X)).obj W.obj)
          ((identityPoints.toPoints X W).app n p) (z ≫ (schemeDeRhamToSupport X).left) h') := by
  let σ := yonedaEquiv.symm
    ((identityPoints.toPoints X W ≫ localSystemPoints.toAlgebras X W).app n p)
  let x : MappingSimplex (heckeSupport X)
      ((Over.pullback (heckeTuples.toAlgebras X)).obj W.obj) n :=
    (identityPoints.toPoints X W).app n p
  have hσ : σ ≫ moduleTuples X = x.base := yonedaEquiv.injective (by
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact (ConcreteCategory.congr_hom
      (NatTrans.congr_app (identityPoints.toPoints_hom X W) n) p).symm)
  have hy := mappingFibration.lift_comap_app (moduleTuples X) (schemeDeRhamToSupport X)
    (identityPoints.toPoints X W) (identityPoints.toPoints X W ≫ localSystemPoints.toAlgebras X W)
    (identityPoints.toPoints_hom X W) p (Equiv.apply_symm_apply yonedaEquiv _) rfl hσ
  have hI : (identityPointsToLocalSystems X W).app n p =
      (mappingFibration.postcomp (schemeDeRham X).obj
        (LanglandsTheory.SpectralFibre.targetsToPrestack X W)).left.app n
          (mappingFibration.comapSimplex (moduleTuples X) (schemeDeRhamToSupport X) σ x hσ) :=
    congrArg (fun q => (mappingFibration.postcomp (schemeDeRham X).obj
      (LanglandsTheory.SpectralFibre.targetsToPrestack X W)).left.app n q) hy
  have hz : z ≫ (schemeDeRham X).obj.hom = σ := h.trans (congrArg MappingSimplex.base hI)
  have h' : (z ≫ (schemeDeRhamToSupport X).left) ≫ (heckeSupport X).hom = x.base :=
    (Category.assoc _ _ _).trans ((congrArg (z ≫ ·) (Over.w (schemeDeRhamToSupport X))).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ moduleTuples X) hz).trans hσ)))
  refine ⟨h', (mappingFibration.evalSimplex_congr (h' := hz) hI rfl).trans
    ((LanglandsTheory.evalSimplex_postcomp _ _ z hz).trans ?_)⟩
  exact congrArg ((pullback.fst W.obj.hom (heckeTuples.toAlgebras X)).app n)
    (mappingFibration.evalSimplex_comapSimplex (moduleTuples X) (schemeDeRhamToSupport X) σ x hσ z
      hz h')

/-- **The points are the local systems over dg algebras**: the map to the pairs of a local system
and a dg algebra that presents its algebra is a trivial fibration. -/
theorem hasLiftingProperty_image (n : ℕ) :
    HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u + 1}).Subcomplex).ι
      (identityPointsToDgPoints X W) :=
  LanglandsTheory.SpectralFibre.hasLiftingProperty_identityPointsToDgPoints X W n

/-- Every local system over a dg algebra comes from a point. -/
theorem exists_image_eq (y : (localSystems X W).points _⦋0⦌) (D : (DGAlgebra k) _⦋0⦌)
    (h : (localSystems X W).proj.app _ y = (toAnimated k).app _ D) :
    ∃ p : (identityPoints X W) _⦋0⦌, (identityPointsToLocalSystems X W).app _ p = y ∧
      (identityPoints.toDGAlgebra X W).app _ p = D := by
  have := hasLiftingProperty_image X W 0
  let v : (Prestack.dgPoints (localSystems X W) : SSet.{u + 1}) _⦋0⦌ := ⟨(y, D), h⟩
  have sq : CommSq (Subcomplex.homOfLE boundary_zero.le ≫
      Subcomplex.isInitialBot.to (identityPoints X W)) (∂Δ[0] : (Δ[0] : SSet.{u + 1}).Subcomplex).ι
      (identityPointsToDgPoints X W) (yonedaEquiv.symm v) :=
    ⟨NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x =>
      (boundary_zero.le d x.2).elim)⟩
  have e : (identityPointsToDgPoints X W).app _ (yonedaEquiv sq.lift) = v :=
    (yonedaEquiv_comp _ _).symm.trans ((congrArg _ sq.fac_right).trans (Equiv.apply_symm_apply _ _))
  exact ⟨_, congrArg (fun w => w.1.1) e, congrArg (fun w => w.1.2) e⟩

/-- **The identity of `X_dR` is a local system**: over every dg algebra a spectral point with
values in the de Rham stack of `X` has it as its local system, whose value at each point is this
point. -/
theorem exists_identity (D : (DGAlgebra k) _⦋0⦌) :
    ∃ p : (identityPoints X (schemeDeRham X)) _⦋0⦌,
      (identityPoints.toDGAlgebra X (schemeDeRham X)).app _ p = D ∧
      ∀ z h, mappingFibration.evalSimplex (N := (schemeDeRham X).obj) (W := (schemeDeRham X).obj)
        ((identityPointsToLocalSystems X (schemeDeRham X)).app _ p) z h = yonedaEquiv z := by
  let y : MappingSimplex (schemeDeRham X).obj (schemeDeRham X).obj (op ⦋0⦌) :=
    MappingSimplex.mk (yonedaEquiv.symm ((toAnimated k).app _ D))
      (Over.homMk (pullback.snd _ _) rfl)
  obtain ⟨p, hp, hD⟩ := exists_image_eq X (schemeDeRham X) y D
    (Equiv.apply_symm_apply yonedaEquiv ((toAnimated k).app _ D))
  refine ⟨p, hD, fun z h => (mappingFibration.evalSimplex_congr
    (h' := h.trans (congrArg MappingSimplex.base hp)) hp rfl).trans (congrArg yonedaEquiv ?_)⟩
  exact (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans (pullback.lift_snd _ _ _)

end

end LanglandsStatement.ModuleIdentitySanity
