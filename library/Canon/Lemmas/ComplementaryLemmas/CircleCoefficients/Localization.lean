import Canon.Topology.Category.DeltaGenerated.ModelCategory
import Mathlib.AlgebraicTopology.ModelCategory.FundamentalLemma
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# The identity of the circle in the homotopy category

Two maps to a fibrant object that agree in the homotopy category of a model category are both weak
equivalences or neither of them is. For Delta-generated spaces, all of which are fibrant, the
identity of the circle and a constant map of the circle therefore differ in the homotopy category.

## Main results

* `ComplementaryLemmas.weakEquivalence_iff_of_map_eq`: maps that agree in the homotopy category.
* `ComplementaryLemmas.isFibrant_deltaGenerated`: Delta-generated spaces are fibrant.
* `ComplementaryLemmas.map_id_circle_ne_map_const`: the identity of the circle is not homotopic to a
  constant map in the homotopy category.
-/

universe u

open CategoryTheory Limits HomotopicalAlgebra DeltaGeneratedQuillen
open scoped DeltaGenerated.modelCategoryQuillen

namespace ComplementaryLemmas

/-- Of two maps to a fibrant object that agree in the homotopy category, one is a weak equivalence
if the other is. -/
theorem weakEquivalence_iff_of_map_eq {M : Type*} [Category* M] [ModelCategory M] {X Y : M}
    [IsFibrant Y] {f g : X ⟶ Y}
    (h : (weakEquivalences M).Q.map f = (weakEquivalences M).Q.map g) :
    WeakEquivalence f ↔ WeakEquivalence g := by
  let r := MorphismProperty.factorizationData (cofibrations M) (trivialFibrations M) (initial.to X)
  have : IsCofibrant r.Z :=
    (isCofibrant_iff_of_isInitial r.i initialIsInitial).2 ((cofibration_iff _).2 r.hi)
  obtain ⟨_, _⟩ := (mem_trivialFibrations_iff r.p).1 r.hp
  obtain ⟨P, ⟨H⟩⟩ : LeftHomotopyRel (r.p ≫ f) (r.p ≫ g) :=
    (LeftHomotopyRel.iff_map_eq (weakEquivalences M).Q _ _).2 (by simp [h])
  rw [← weakEquivalence_precomp_iff r.p f, ← weakEquivalence_precomp_iff r.p g]
  exact H.weakEquivalence_iff

/-- Delta-generated spaces are fibrant. -/
theorem isFibrant_deltaGenerated (X : DeltaGenerated.{u}) : IsFibrant X := by
  refine (fibration_iff _).2 fun n g H _ => ⟨⟨fun y => g y.1, by fun_prop⟩, fun _ => rfl, ?_⟩
  exact (homEquiv _ _).symm.injective (terminal.hom_ext _ _)

/-- The fundamental group of the circle is not trivial. -/
theorem nontrivial_fundamentalGroup_circle : Nontrivial (FundamentalGroup Circle 1) := by
  have h := Circle.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite_surjective
    (⟨0, by simp⟩ : Circle.exp ⁻¹' {1})
  have : Nontrivial (AddSubgroup.zmultiples (2 * Real.pi)) :=
    ⟨⟨2 * Real.pi, 1, by simp⟩, 0, fun h => by simpa using congrArg Subtype.val h⟩
  have : Nontrivial (Multiplicative (AddSubgroup.zmultiples (2 * Real.pi)))ᵐᵒᵖ := inferInstance
  exact h.nontrivial

instance deltaGeneratedSpace_real : DeltaGeneratedSpace ℝ :=
  (Homeomorph.funUnique (Fin 1) ℝ).isQuotientMap.isGeneratedBy

/-- The covering of the circle by the line is an open quotient map. -/
theorem isOpenQuotientMap_circleExp : IsOpenQuotientMap Circle.exp :=
  ⟨Circle.exp_surjective, Circle.exp.continuous, Circle.isCoveringMap_exp.isOpenMap⟩

instance deltaGeneratedSpace_circle : DeltaGeneratedSpace Circle :=
  isOpenQuotientMap_circleExp.isQuotientMap.isGeneratedBy

/-- In the homotopy category of Delta-generated spaces the identity of the circle is not a constant
map. -/
theorem map_id_circle_ne_map_const (f : DeltaGenerated.of Circle ⟶ DeltaGenerated.of Circle)
    (hf : ∀ z, f.hom.hom z = f.hom.hom 1) :
    (weakEquivalences DeltaGenerated.{0}).Q.map f ≠
      (weakEquivalences DeltaGenerated.{0}).Q.map (𝟙 _) := by
  intro h
  have := isFibrant_deltaGenerated (DeltaGenerated.of Circle)
  have hw : WeakEquivalence f := (weakEquivalence_iff_of_map_eq h).2 inferInstance
  have hi := (((weakEquivalence_iff _).1 hw).2 1 1).1
  have : Subsingleton (HomotopyGroup.Pi 1 Circle 1) := by
    refine ⟨fun x y => hi ?_⟩
    induction x using Quotient.inductionOn'
    induction y using Quotient.inductionOn'
    refine congrArg (Quotient.mk _) (Subtype.ext (ContinuousMap.ext fun t => ?_))
    exact (hf _).trans (hf _).symm
  have : Subsingleton (FundamentalGroup Circle 1) :=
    (HomotopyGroup.pi1EquivFundamentalGroup (X := Circle) (x := 1)).symm.subsingleton
  exact not_nontrivial_iff_subsingleton.2 this nontrivial_fundamentalGroup_circle

end ComplementaryLemmas
