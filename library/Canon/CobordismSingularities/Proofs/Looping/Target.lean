import Canon.CobordismLow.Powers.Proofs.Completeness
import Canon.CobordismSingularities.Proofs.Looping.Cells
import Canon.CobordismSingularities.Proofs.Looping.Labels
import Canon.Lemmas.HigherCat.DeloopingSegal
import Canon.Lemmas.HigherCat.GammaLevelwise
import Canon.Lemmas.HigherCat.LoopGammaMonoidal
import Canon.Lemmas.HigherCat.LoopingCompletion

/-!
# The looped target is symmetric monoidal complete

The looping at a unit is symmetric monoidal complete and maps by levelwise weak equivalences to
the looping with no base point, as the value at `⟨0⟩` is contractible.  The looped target
satisfies the Segal condition of `Γ`; so as soon as its comparison with the looping with no base
point is a weak equivalence at `⟨1⟩`, it is one at every `⟨m⟩` and the looped target is symmetric
monoidal complete.

## Main definitions

* `CobordismSingularities.Looping.loopGammaToLoopCells A e`: the looping at a unit, mapped to
  the looping with no base point.

## Main results

* `CobordismSingularities.Looping.isSymmetricMonoidalComplete_loopCells`
* `CobordismSingularities.Looping.isSymmetricMonoidalComplete_loopTarget_of_one`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits HigherCat
  CobordismLow
open HigherCat.NUpleSimplicialSpace (homSpaceMapOfEq homSpaceToRelHom relHomMap objMap)

noncomputable section

namespace CobordismSingularities.Looping

variable {d : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (d + 1)}

/-- The looping at an object of the value at `⟨0⟩`, mapped to the looping with no base point. -/
def loopGammaToLoopCells (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (d + 1))
    (e : (A.obj (0 : ℕ)).Obj) : loopGamma 1 A e ⟶ loopCells A where
  app m := homSpaceToRelHom (A.map (SegalGamma.unitHom m)) e e
  naturality _ _ f := homSpaceMapOfEq_comp_homSpaceToRelHom _ _ (map_unitHom_comp A f) e e
    (objMap_map_gammaBase A e f) (objMap_map_gammaBase A e f)

/-- Symmetric monoidal Segal spaces in at least one direction are targets for locality. -/
theorem isTarget_of_isSymmetricMonoidal (hA : IsSymmetricMonoidal A) : Local.IsTarget A :=
  ⟨fun i ↦ (hA.1 i.1).1.kanComplex_obj 0 i.2.unop, hA.2, fun m ↦ (hA.1 (m : ℕ)).1⟩

/-- The looping at the unit is levelwise weakly equivalent to the looping with no base point. -/
theorem isWeakEquivalence_loopGammaToLoopCells_app (hA : IsSymmetricMonoidal A)
    (e : (A.obj (0 : ℕ)).Obj) (m : SegalGamma) (K : (Fin d → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence (((loopGammaToLoopCells A e).app m).app K) :=
  have kA := fun m M ↦ (isTarget_of_isSymmetricMonoidal hA).kan (m, M)
  NUpleSimplicialSpace.isWeakEquivalence_homSpaceToRelHom_app _ e e (kA _) (kA _)
    hA.isWeakEquivalence_toUnit_obj_zero K

/-- The levels of the looping with no base point are Kan complexes. -/
theorem kanComplex_loopCells_obj_obj (hA : IsSymmetricMonoidal A) (m : SegalGamma)
    (K : (Fin d → SimplexCategory)ᵒᵖ) : SSet.KanComplex (((loopCells A).obj m).obj K) :=
  have kA := fun m M ↦ (isTarget_of_isSymmetricMonoidal hA).kan (m, M)
  NUpleSimplicialSpace.kanComplex_relHom_obj _ (kA _) (kA _) K

/-- The value of a symmetric monoidal Segal space at `⟨0⟩` has an object. -/
theorem nonempty_obj_zero (hA : IsSymmetricMonoidal A) : Nonempty (A.obj (0 : ℕ)).Obj := by
  obtain ⟨p, -⟩ := (hA.isWeakEquivalence_toUnit_obj_zero
    (op (zeroIndex (d + 1)))).bijective_mapπ₀.2 (SSet.π₀.mk (PUnit.unit : (𝟙_ SSet.{0}) _⦋0⦌))
  exact ⟨(SSet.π₀.mk_surjective p).choose⟩

/-- **The looping with no base point is symmetric monoidal.** -/
theorem isSymmetricMonoidal_loopCells (hA : IsSymmetricMonoidal A) :
    IsSymmetricMonoidal (loopCells A) := by
  obtain ⟨e⟩ := nonempty_obj_zero hA
  have kA := fun m M ↦ (isTarget_of_isSymmetricMonoidal hA).kan (m, M)
  exact (isSymmetricMonoidal_iff_of_levelwise (loopGammaToLoopCells A e)
    (fun _ ↦ kanComplex_homSpace_obj (kA _) _ _)
    (kanComplex_loopCells_obj_obj hA) (isWeakEquivalence_loopGammaToLoopCells_app hA e)).1
      (hA.loopGamma e)

/-- The looping with no base point of a symmetric monoidal complete object is one. -/
theorem isSymmetricMonoidalComplete_loopCells (hA : IsSymmetricMonoidalComplete A) :
    IsSymmetricMonoidalComplete (loopCells A) := by
  obtain ⟨e⟩ := nonempty_obj_zero hA.1
  exact Local.isSymmetricMonoidalComplete_of_levelwise (loopGammaToLoopCells A e)
    ⟨hA.1.loopGamma e, fun m ↦ (hA.2 m).iteratedLooping 1 _⟩ (kanComplex_loopCells_obj_obj hA.1)
    (isWeakEquivalence_loopGammaToLoopCells_app hA.1 e)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (d + 1)}

/-- The comparison of the looped target with the looping with no base point. -/
def loopTargetToLoopCells (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (d + 1)) :
    loopTarget C ⟶ loopCells (Functor.curry.obj (Local.model C)) :=
  loopRanToLoopCells (Local.model C)

/-- The levels of the looped target are Kan complexes. -/
theorem kanComplex_loopTarget_obj_obj (hC : Local.IsTarget C) (m : SegalGamma)
    (K : (Fin d → SimplexCategory)ᵒᵖ) : SSet.KanComplex (((loopTarget C).obj m).obj K) :=
  (isInjectivelyFibrant_loopRan_model hC).kanComplex_obj (m, K)

variable (C) in
/-- A `Γ`-object mapped to its cobar construction. -/
def toModel : C ⟶ Functor.curry.obj (Local.model C) :=
  curryHom (Canon.InjectiveReplacement.unit (Functor.uncurry.obj C))

/-- The map to the cobar construction is a levelwise weak equivalence. -/
theorem isWeakEquivalence_toModel_app (m : SegalGamma) (k : (Fin (d + 1) → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence (((toModel C).app m).app k) :=
  (Bridge.isWeakEquivalence_iff _).1
    (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ (m, k))

/-- The cobar construction on a symmetric monoidal Segal space is one. -/
theorem isSymmetricMonoidal_curry_model (hC : IsSymmetricMonoidal C) :
    IsSymmetricMonoidal (Functor.curry.obj (Local.model C)) :=
  have hT := isTarget_of_isSymmetricMonoidal hC
  (isSymmetricMonoidal_iff_of_levelwise (toModel C) (fun m k ↦ hT.kan (m, k))
    (fun m k ↦ (Local.isInjectivelyFibrant_model hT).kanComplex_obj (m, k))
      isWeakEquivalence_toModel_app).1 hC

/-- The comparison is a weak equivalence at every `⟨m⟩` when it is one at `⟨1⟩`. -/
theorem isWeakEquivalence_loopTargetToLoopCells_app (hC : IsSymmetricMonoidal C)
    (h : ∀ k, HigherCat.IsWeakEquivalence (((loopTargetToLoopCells C).app (1 : ℕ)).app k))
    (m : SegalGamma) (k : (Fin d → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence (((loopTargetToLoopCells C).app m).app k) :=
  have hT := isTarget_of_isSymmetricMonoidal hC
  have hM := isSymmetricMonoidal_curry_model hC
  isWeakEquivalence_app_of_one _ (kanComplex_loopTarget_obj_obj hT _)
    (kanComplex_loopCells_obj_obj hM _) (isWeakEquivalence_segalMap_loopTarget hT)
    (isSymmetricMonoidal_loopCells hM).2 h m k

/-- **The looped target is symmetric monoidal complete**, when its comparison with the looping
with no base point is a weak equivalence at `⟨1⟩`. -/
theorem isSymmetricMonoidalComplete_loopTarget_of_one (hC : IsSymmetricMonoidalComplete C)
    (h : ∀ k, HigherCat.IsWeakEquivalence (((loopTargetToLoopCells C).app (1 : ℕ)).app k)) :
    IsSymmetricMonoidalComplete (loopTarget C) :=
  have hM := Local.isSymmetricMonoidalComplete_curry_model hC
  have hY := isSymmetricMonoidalComplete_loopCells hM
  have kX := kanComplex_loopTarget_obj_obj (isTarget_of_isSymmetricMonoidal hC.1)
  have kY := kanComplex_loopCells_obj_obj hM.1
  have hf := isWeakEquivalence_loopTargetToLoopCells_app hC.1 h
  ⟨(isSymmetricMonoidal_iff_of_levelwise _ kX kY hf).2 hY.1, fun m ↦
    (isCompleteNFoldSegal_iff_of_levelwise ((loopTargetToLoopCells C).app m) (kX _) (kY _)
      (hf _)).2 (hY.2 m)⟩

end CobordismSingularities.Looping
