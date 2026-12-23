import Canon.Lemmas.DerivedGeometry.RanContractible.CoefficientConstants
import Canon.Lemmas.DerivedGeometry.RanContractible.MapConstants
import Canon.Lemmas.InfinityCat.NerveBarProductSections

/-!
# Constant maps exhaust the sections of the maps between base changes

Let the derived limits of `A ⊗ W` over the points of `G` vanish in positive degrees, let the
natural families be constant, and let `V` have zero differential.  Then the maps over the ground
field from `V` to `W` are, up to weak equivalence, the sections over the nerve of the points of
the maps between the base changes to the resolutions: this is checked one generator of `V` at a
time.

## Main results

* `DerivedGeometry.RanContractible.isWeakEquivalence_constantsOver_mapConstants`
-/

universe u

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology CategoryTheory.SimplicialObject
  InfinityCat.RelativeNerve

noncomputable section

namespace DerivedGeometry.RanContractible

open DGModule (LevelHom)

variable {k : Type u} [Field k]

attribute [local instance 2000] CommRing.toRing Functor.hasLimits_moduleCat_succ

variable [Algebra ℚ k] (G : Algebras k ⥤ Type u) {V : SemifreeModule (groundAlgebra k).obj}
  (W : SemifreeModule (groundAlgebra k).obj) (hV : ∀ i, V.differential i = 0)

/-- The value at a generator, from the maps between the base changes to the maps from a cell. -/
def cellEvaluation (i : V.basis) :
    mapDiagram V W (pointResolution G) ⟶ valueDiagram (cellDiagram G W (V.degree i)) where
  app _ :=
    { app := fun _ => ↾fun g => ULift.up (cellValue W (hV i) g.down)
      naturality := fun _ _ θ => by
        ext g
        exact congrArg ULift.up (Subtype.ext (DGModule.pullbackMap_gen θ g.down i)) }
  naturality a a' f := by
    ext d g
    exact congrArg ULift.up (Subtype.ext
      (changeMap_gen ((pointResolution G).map (ULiftHom.down.map f)) g.down i))

omit [Algebra ℚ k] in
/-- The values of a map over the ground field at the generators. -/
def groundEvaluation :
    groundMaps V W ⟶ setOf (familyGroup fun i : V.basis =>
      groupOf.{u, u + 1} (cellGround W (V.degree i))) where
  app _ := ↾fun g i => ULift.up (cellValue W (hV i) g.down)
  naturality _ _ θ := by
    ext g
    exact funext fun i => congrArg ULift.up (Subtype.ext (DGModule.pullbackMap_gen θ g.down i))

omit [Algebra ℚ k] in
/-- A map over the ground field is the family of its values. -/
theorem isIso_groundEvaluation : IsIso (groundEvaluation W hV) := by
  have : ∀ d, IsIso ((groundEvaluation W hV).app d) := fun d => by
    refine (isIso_iff_bijective _).2 ⟨fun g g' h => ULift.ext _ _ ?_, fun c => ?_⟩
    · exact eq_of_cellValue_eq hV fun i => congrArg ULift.down (congrFun h i)
    · obtain ⟨g, hg⟩ := exists_cellValue_eq hV fun i => (c i).down
      exact ⟨ULift.up g, funext fun i => ULift.ext _ _ (hg i)⟩
  exact NatIso.isIso_of_isIso_app _

/-- A map between base changes is the family of its values. -/
theorem cellEvaluation_bijective (a : SmallPoints G) (d : SimplexCategoryᵒᵖ) :
    Function.Bijective fun (g : ((mapDiagram V W (pointResolution G)).obj a).obj d) i =>
      ((cellEvaluation G W hV i).app a).app d g := by
  refine ⟨fun g g' h => ULift.ext _ _ ?_, fun c => ?_⟩
  · exact eq_of_cellValue_eq hV fun i => congrArg ULift.down (congrFun h i)
  · obtain ⟨g, hg⟩ := exists_cellValue_eq hV fun i => (c i).down
    exact ⟨ULift.up g, funext fun i => ULift.ext _ _ (hg i)⟩

/-- The constants correspond to the scalars, one generator at a time. -/
theorem cellEvaluation_mapConstants (i : V.basis) (a : SmallPoints G) (d : SimplexCategoryᵒᵖ)
    (g : (groundMaps V W).obj d) :
    ((cellEvaluation G W hV i).app a).app d
        (((mapConstants V W (pointResolution G)).app a).app d g) =
      (constantValue (cellConstants G W (V.degree i)) a).app d
        ((groundEvaluation W hV).app d g i) :=
  congrArg ULift.up (Subtype.ext
    (changeMap_gen (fromGround ((pointResolution G).obj a.objDown)) g.down i))

variable {G}

include hV in
/-- **The constants are a weak equivalence to the sections of the maps between base changes.** -/
theorem isWeakEquivalence_constantsOver_mapConstants (hG : HasConstantFamilies G) (a₀ : Points G)
    [Nontrivial a₀.1.1]
    (hvanish : ∀ (M : ModuleCat.{u + 1} k) (q : ℕ), Subsingleton (Cohomology G M (q + 1))) :
    HigherCat.IsWeakEquivalence
      (InfinityCat.RelativeNerve.constantsOver (mapConstants V W (pointResolution G))) := by
  have := isIso_groundEvaluation W hV
  exact isWeakEquivalence_constantsOver_of_values (I := SmallPoints G) (cellEvaluation G W hV)
    (cellEvaluation_bijective G W hV) (cellEvaluation_mapConstants G W hV)
    (fun i => isAcyclicAt_cellDiagram W (V.degree i) hG a₀ hvanish)
    fun i => isConstantAt_cellConstants W (V.degree i) hG a₀

end DerivedGeometry.RanContractible

end
