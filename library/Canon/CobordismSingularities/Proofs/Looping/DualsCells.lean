import Canon.CobordismSingularities.Proofs.Looping.Cells
import Canon.CobordismSingularities.Proofs.Looping.FibreCells

/-!
# Adjoints of the higher cells of the looped target

The looping of `C` at `⟨1⟩` is the space of arrows between two images of an object of the
contractible value at `⟨0⟩`, so its cells have adjoints when those of `C⟨1⟩` have them, one
degree up.  They are carried to the looped target along the comparison with the looping.

## Main results

* `CobordismSingularities.Looping.admitsAdjointCells_cells_loopCells`
* `CobordismSingularities.Looping.hasAdjoints_loopTarget_of_comparison`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.Bridge CobordismLow
open HigherCat.NUpleSimplicialSpace (homSpaceToRelHom kanComplex_relHom_obj
  isWeakEquivalence_homSpaceToRelHom_app isWeakEquivalence_relHomMap_app)

noncomputable section

namespace CobordismSingularities.Looping

variable {d : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (d + 1)}

/-- The looping of a symmetric monoidal complete `C` has adjoints of cells up to paths when
`C⟨1⟩` has adjoints one degree up. -/
theorem admitsAdjointCells_cells_loopCells (hC : IsSymmetricMonoidalComplete C) {j : ℕ}
    (hj : 0 < j) (hjd : j < d) (hA : AdmitsAdjoints (j + 1) (C.obj (1 : ℕ))) :
    AdmitsAdjointCells (((loopCells C).obj (1 : ℕ)).cells j) := by
  have hkan : ∀ (m : SegalGamma) M, SSet.KanComplex ((C.obj m).obj M) :=
    fun m M => (hC.2 m).2.1 M.unop
  have hu : ∀ M, HigherCat.IsWeakEquivalence
      (toUnit ((C.obj (0 : ℕ)).obj M)) :=
    fun M => hC.1.isWeakEquivalence_toUnit_obj_zero M
  obtain ⟨c, -⟩ := (hu (op (zeroIndex (d + 1)))).bijective_mapπ₀.2
    (SSet.π₀.mk ((toUnit (Δ[0] : SSet.{0})).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 Δ[0]))))
  obtain ⟨e, -⟩ := SSet.π₀.mk_surjective c
  let u := C.map (SegalGamma.unitHom (1 : ℕ))
  exact (admitsAdjointCells_cells_iff j (homSpaceToRelHom u e e)
    (fun K => kanComplex_homSpace_obj (fun M => hkan _ M) _ _ K)
    (fun K => kanComplex_relHom_obj u (hkan _) (hkan _) K)
    (isWeakEquivalence_homSpaceToRelHom_app u e e (hkan _) (hkan _) hu)).1
    (admitsAdjointCells_cells_homSpace (hC.2 _) _ _ hj hjd hA)

/-- **Adjoints of the higher cells of the looped target.**  For `C` symmetric monoidal complete
with adjoints, the looped target has adjoints of all cells below the top, the comparison with
the looping of the model being a weak equivalence at `⟨1⟩`. -/
theorem hasAdjoints_loopTarget_of_comparison (hC : IsSymmetricMonoidalComplete C)
    (hA : HasAdjoints (C.obj (1 : ℕ)))
    (hθ : ∀ K, HigherCat.IsWeakEquivalence
      (((loopRanToLoopCells (Local.model C)).app (1 : ℕ)).app K)) :
    HasAdjoints ((loopTarget C).obj (1 : ℕ)) := fun j hj hjd => by
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  have kM : ∀ (m : SegalGamma) M,
      SSet.KanComplex (((Functor.curry.obj (Local.model C)).obj m).obj M) :=
    fun m M => (Local.isInjectivelyFibrant_model hT).kanComplex_obj (m, M)
  have kC : ∀ (m : SegalGamma) M, SSet.KanComplex ((C.obj m).obj M) :=
    fun m M => (hC.2 m).2.1 M.unop
  have kR : ∀ K, SSet.KanComplex (((loopTarget C).obj (1 : ℕ)).obj K) :=
    fun K => (isInjectivelyFibrant_loopRan_model hT).kanComplex_obj ((1 : ℕ), K)
  let F : C ⟶ Functor.curry.obj (Local.model C) :=
    Functor.currying.unitIso.hom.app C ≫
      Functor.curry.map (Canon.InjectiveReplacement.unit (Functor.uncurry.obj C))
  have hF : ∀ m k, HigherCat.IsWeakEquivalence ((F.app m).app k) := fun m k =>
    (isWeakEquivalence_of_isIso _).comp ((Bridge.isWeakEquivalence_iff _).1
      (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ (m, k)))
  have h₁ := (admitsAdjointCells_cells_iff j ((loopCellsMap F).app (1 : ℕ))
    (kanComplex_relHom_obj _ (kC _) (kC _)) (kanComplex_relHom_obj _ (kM _) (kM _))
    (isWeakEquivalence_relHomMap_app _ _ (F.naturality _) (kC _) (kC _) (kM _) (kM _) (hF _)
        (hF _))).1
    (admitsAdjointCells_cells_loopCells hC hj hjd (hA (j + 1) j.succ_pos (by omega)))
  exact AdmitsAdjointCells.admitsAdjoints kR ((admitsAdjointCells_cells_iff j
    ((loopRanToLoopCells (Local.model C)).app (1 : ℕ)) kR
    (kanComplex_relHom_obj _ (kM _) (kM _)) hθ).2 h₁)

end CobordismSingularities.Looping
