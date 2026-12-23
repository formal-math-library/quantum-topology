import Canon.CobordismLow.DimensionTwo.Proofs.Generation.MemberClasses
import Canon.CobordismLow.DimensionTwo.Proofs.Generation.PairBoundary
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.IdleEdge

/-!
# The classes of the families of pairs

The chosen components of the old data of a cancelling pair are a condition on its lower right
corner among the data with regular boxes.  In a family of pairs over connected parameters the
regular boxes of every member have values in degenerate components, as do its edges without
turns, so the maps whose restriction to the family is chosen at each parameter are those with the
lower right corner, read at one parameter, in the given classes.

## Main results

* `CobordismLow.Local.classesOver_pointClasses_eq_of_inter`
* `CobordismLow.DimensionTwo.Generation.exists_π₀_mk_value_idle`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open Canon (mapSpace)
open Canon.Bordism (StructuredFamily SurjectsOntoTimesFrom verticalTangent)

namespace CobordismLow.Local

variable {N : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N} {X Y : Diagram N} {L : SSet.{0}}

/-- **Families with regular data.** When all members of the family given by `w` lie in `R`, and
the chosen components are among these those with their restriction along `p` in `U`, the maps
over chosen families are those with that restriction, read at one parameter, in `U`. -/
theorem classesOver_pointClasses_eq_of_inter (hL : ∀ s t : L _⦋0⦌, SSet.π₀.mk s = SSet.π₀.mk t)
    (w : X ⋙ tensorRight L ⟶ Y) {D : Diagram N} (p : D ⟶ X) (c : D ⟶ Y) (s : L _⦋0⦌)
    {U : Set (SSet.π₀ (mapSpace D (model C)))}
    (h : classesOver (p ≫ insertParam X s ≫ w) U = classesOver c U)
    {R T : Set (SSet.π₀ (mapSpace X (model C)))} (hT : T ∩ R = classesOver p U ∩ R)
    (hR : ∀ t, classesOver (insertParam X t ≫ w) R = Set.univ) :
    classesOver w (pointClasses T L) = classesOver c U := by
  rw [← classesOver_pointClasses_eq hL w p c s h, classesOver_pointClasses,
    classesOver_pointClasses]
  refine Set.iInter_congr fun t ↦ ?_
  have hinter : ∀ A B : Set (SSet.π₀ (mapSpace X (model C))),
      classesOver (insertParam X t ≫ w) (A ∩ B) =
        classesOver (insertParam X t ≫ w) A ∩ classesOver (insertParam X t ≫ w) B :=
    fun _ _ ↦ rfl
  have e := congrArg (classesOver (insertParam X t ≫ w)) hT
  rwa [hinter, hinter, hR, Set.inter_univ, Set.inter_univ] at e

end CobordismLow.Local

namespace CobordismLow.DimensionTwo.Generation

variable {X Y Z : Local.Diagram 2} {L : SSet.{0}} {d : Local.Index 2}

/-- **The edges without turns are idle.** A bordism of any class whose members submerse onto the
times everywhere has, under every map out of that class, its value in the component of a
degeneracy in the first direction. -/
theorem exists_π₀_mk_value_idle (Q : Framed.CriticalData → Prop)
    (f : (Framed.criticalSub Q).toDiagram ⟶ X) (y : (mapSpace X Z) _⦋0⦌) {r : ℕ}
    {k k₀ : Fin 2 → SimplexCategory} (e : ∀ i, k₀ i ⟶ k i) (g : ∀ i, k i ⟶ k₀ i)
    (he : ∀ i, i ≠ 0 → g i ≫ e i = 𝟙 _)
    (z : ((Framed.criticalSub Q).toDiagram.obj (Local.Index.mk r k)) _⦋0⦌)
    (hz : ∀ p ∈ (z.1 : StructuredFamily (Canon.Bordism.fieldStructure Framed.labelType) _ _
        _).family.total,
      SurjectsOntoTimesFrom (verticalTangent (z.1 : StructuredFamily
        (Canon.Bordism.fieldStructure Framed.labelType) _ _ _).family.total p) 0) :
    ∃ c : (Z.obj (Local.Index.mk r k₀)) _⦋0⦌,
      SSet.π₀.mk ((Z.map ((𝟙 _, Quiver.Hom.op g) :
        Local.Index.mk r k₀ ⟶ Local.Index.mk r k)).app (op ⦋0⦌) c) =
          SSet.π₀.mk ((vertexApp y _).app (op ⦋0⦌) ((f.app _).app (op ⦋0⦌) z)) := by
  let v : Local.Index.mk r k₀ ⟶ Local.Index.mk r k := (𝟙 _, Quiver.Hom.op g)
  obtain ⟨x, hx⟩ := Sites.exists_π₀_mk_idle Q e g he z hz
  refine ⟨(vertexApp y _).app _ ((f.app _).app _ x), ?_⟩
  have h := congrArg (SSet.mapπ₀ (f.app _ ≫ vertexApp y _)) hx
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
  refine Eq.trans (congrArg SSet.π₀.mk ?_) h
  have h' := congrArg (fun t ↦ t.app (op ⦋0⦌))
    (show (f.app _ ≫ vertexApp y _) ≫ Z.map v =
        (Framed.criticalSub Q).toDiagram.map v ≫ f.app _ ≫ vertexApp y _ by
      rw [Category.assoc, ← vertexApp_naturality, ← Category.assoc, ← f.naturality,
        Category.assoc])
  exact ConcreteCategory.congr_hom h' x

end CobordismLow.DimensionTwo.Generation
