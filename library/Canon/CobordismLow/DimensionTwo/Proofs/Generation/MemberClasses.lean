import Canon.CobordismLow.DimensionTwo.Proofs.Generation.Connected
import Canon.CobordismLow.DimensionTwo.Proofs.Generation.Cylinder

/-!
# Classes of families read at one member

The member of a family at a parameter is its restriction along the inclusion of the parameter.
So when the parameters are connected and a chosen condition on members is a condition on one cell,
the families whose members satisfy it are those satisfying it on that cell at one parameter; and
a cell may be moved along paths of cells without changing the condition.

## Main definitions

* `CobordismLow.Local.insertParam X s`: the inclusion of a parameter.

## Main results

* `CobordismLow.Local.member_eq_precomp_insertParam`
* `CobordismLow.Local.classesOver_pointClasses`, `classesOver_pointClasses_eq`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open Canon (mapSpace)

namespace CobordismLow.Local

variable {N : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N} {X Y : Diagram N} {L : SSet.{0}}

/-- A parameter, as a map of a diagram into its product with the parameters. -/
def insertParam (X : Diagram N) (s : L _⦋0⦌) : X ⟶ X ⋙ tensorRight L where
  app d := CartesianMonoidalCategory.lift (𝟙 (X.obj d)) (SSet.const s)
  naturality d d' a := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp

/-- The member of a family at a parameter is its restriction along the parameter. -/
theorem member_eq_precomp_insertParam {Z : Diagram N} (s : L _⦋0⦌)
    (y : (mapSpace (X ⋙ tensorRight L) Z) _⦋0⦌) :
    (member X Z L).app (op ⦋0⦌) (s, y) =
      (mapSpace.precomp (insertParam X s) Z).app (op ⦋0⦌) y := by
  refine NatTrans.ext (funext fun j ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ ?_)
  rintro ⟨x, t⟩
  obtain ⟨a, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective t
  rw [member, mapSpace.tensorEquiv]
  dsimp [mapSpace.homEquiv, mapSpace.assocEquiv, mapSpace.precomp, insertParam]
  refine congrArg (fun q ↦ (y.app j).app l q) ?_
  exact Prod.ext (Prod.ext rfl (congrArg (fun b ↦ L.map b s)
    (Quiver.Hom.unop_inj (Subsingleton.elim _ _))))
    (SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _))

/-- A map is over families with members in `T` exactly when its restriction at each parameter is
over `T`. -/
theorem classesOver_pointClasses (w : X ⋙ tensorRight L ⟶ Y)
    (T : Set (SSet.π₀ (mapSpace X (model C)))) :
    classesOver w (pointClasses T L) = ⋂ s : L _⦋0⦌, classesOver (insertParam X s ≫ w) T := by
  ext z
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective z
  simp only [Set.mem_iInter, classesOver_comp, mk_mem_classesOver, mk_mem_pointClasses,
    member_eq_precomp_insertParam]

/-- **Families with a condition on one piece.** Over connected parameters the families whose
members have their restriction along `p` in `U` are those whose restriction at one parameter is,
read through any map with the same classes over `U`. -/
theorem classesOver_pointClasses_eq (hL : ∀ s t : L _⦋0⦌, SSet.π₀.mk s = SSet.π₀.mk t)
    (w : X ⋙ tensorRight L ⟶ Y) {D : Diagram N} (p : D ⟶ X) (c : D ⟶ Y) (s : L _⦋0⦌)
    {U : Set (SSet.π₀ (mapSpace D (model C)))}
    (h : classesOver (p ≫ insertParam X s ≫ w) U = classesOver c U) :
    classesOver w (pointClasses (classesOver p U) L) = classesOver c U := by
  rw [← h, classesOver_comp p, classesOver_pointClasses]
  refine subset_antisymm (Set.iInter_subset _ s) fun z hz ↦ Set.mem_iInter.2 fun t ↦ ?_
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective z
  simp only [classesOver_comp, mk_mem_classesOver, ← member_eq_precomp_insertParam] at hz ⊢
  rw [← mk_mem_classesOver (α := p)] at hz ⊢
  rwa [π₀_mk_member_eq _ (hL t s)]

end CobordismLow.Local
