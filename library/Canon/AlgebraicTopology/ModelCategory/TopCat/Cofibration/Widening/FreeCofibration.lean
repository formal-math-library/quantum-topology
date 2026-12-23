import Canon.AlgebraicTopology.ModelCategory.TopCat.Cofibration
import Mathlib.Algebra.Group.Action.Option

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra TopCat Opposite

namespace WideningFreeCofibration

/-- The infinite cyclic group, written multiplicatively. -/
abbrev Z := Multiplicative ℤ

/-- The dropped assumption fails: the infinite cyclic group is not finite. -/
theorem not_finite_Z : ¬ Finite Z := fun _ =>
  haveI : Finite ℤ := Finite.of_equiv Z Multiplicative.toAdd
  not_finite ℤ

/-- The constant based `Z`-simplicial set on the point. -/
def ptSSet : PointedGSSet Z :=
  Under.mk (Y := ((Functor.const SimplexCategoryᵒᵖ).mapAction Z).obj (Action.ofMulAction Z PUnit))
    { hom := { app := fun _ => TypeCat.ofHom fun _ => PUnit.unit }
      comm := fun _ => by ext n x; rfl }

/-- The constant based `Z`-simplicial set on `Z₊ = {∗} ⊔ Z`, based at `∗`, `Z` acting by
translation on `Z` and fixing `∗`. -/
def plusSSet : PointedGSSet Z :=
  Under.mk (Y := ((Functor.const SimplexCategoryᵒᵖ).mapAction Z).obj
      (Action.ofMulAction Z (Option Z)))
    { hom := { app := fun _ => TypeCat.ofHom fun _ => (none : Option Z) }
      comm := fun _ => by ext n x; rfl }

/-- The basepoint inclusion `∗ ⟶ Z₊`. -/
def ptToPlus : ptSSet ⟶ plusSSet :=
  Under.homMk
    { hom := { app := fun _ => TypeCat.ofHom fun _ => (none : Option Z) }
      comm := fun _ => by ext n x; rfl }
    (by ext n x; rfl)

/-- Fact (1), simplicial clause, not degenerate: at the infinite group `Z`, the basepoint
inclusion `∗ ⟶ Z₊` is a free `Z`-cofibration: it is injective, and `Z` acts freely on the
simplices `Z` outside its image. -/
theorem freeCofibrations_ptToPlus : PointedGSSet.freeCofibrations ptToPlus := by
  intro n
  refine ⟨fun _ _ _ => rfl, ?_⟩
  rintro (_ | h) hy g hg
  · exact (hy ⟨PUnit.unit, rfl⟩).elim
  · exact mul_right_cancel ((Option.some_injective _ hg).trans (one_mul h).symm)

/-- Fact (2) beside fact (1): the group at which `∗ ⟶ Z₊` is a free `Z`-cofibration is not
finite, so Schwede's standing assumption excludes it. -/
theorem freeCofibrations_ptToPlus_and_not_finite :
    PointedGSSet.freeCofibrations ptToPlus ∧ ¬ Finite Z :=
  ⟨freeCofibrations_ptToPlus, not_finite_Z⟩

/-- Attaching the single cell `g i` along `a` (a pushout square) is a one-step relative cell
complex. -/
noncomputable def oneCell {C : Type*} [Category C] {α : Type*} {A B : α → C}
    (g : (i : α) → A i ⟶ B i) {X Y : C} {f : X ⟶ Y} (i : α) {a : A i ⟶ X} {b : B i ⟶ Y}
    (sq : IsPushout a (g i) f b) : RelativeCellComplex.{0} (fun (_ : Fin 2) => g) f :=
  have hf : (MorphismProperty.coproducts.{0} (MorphismProperty.ofHoms g)).pushouts f :=
    ⟨_, _, _, _, _, MorphismProperty.le_coproducts _ _ (MorphismProperty.ofHoms.mk i), sq⟩
  let t := MorphismProperty.TransfiniteCompositionOfShape.ofMem _ hf
  { toTransfiniteCompositionOfShape := t.toTransfiniteCompositionOfShape
    attachCells := fun j hj => ((nonempty_attachCells_iff _ _).mpr (t.map_mem j hj)).some }

/-- An identity is a relative cell complex with no cells. -/
def noCells {C : Type*} [Category C] {α : Type*} {A B : α → C} (g : (i : α) → A i ⟶ B i)
    (X : C) : RelativeCellComplex.{0} (fun (_ : Fin 1) => g) (𝟙 X) where
  toTransfiniteCompositionOfShape :=
    (MorphismProperty.TransfiniteCompositionOfShape.id (W := ⊤) X).toTransfiniteCompositionOfShape
  attachCells j hj := (hj fun b _ => (Subsingleton.elim b j).le).elim

/-- Fact (1), topological clause, not degenerate: at the infinite group `Z`, the free cell
`Z × ∂D¹ ⟶ Z × D¹` is a relative free `Z`-cell complex (one cell, attached along the
identity). -/
theorem relativeFreeCellComplexes_cell :
    Action.relativeFreeCellComplexes (Action.copowerMap (G := Z) Z (diskBoundaryInclusion.{0} 1)) :=
  ⟨Fin 2, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨oneCell (fun n : ℕ => Action.copowerMap (G := Z) Z (diskBoundaryInclusion.{0} n)) 1
      (IsPushout.id_horiz _)⟩⟩

/-- Fact (2) beside fact (1): the group is not finite. -/
theorem relativeFreeCellComplexes_cell_and_not_finite :
    Action.relativeFreeCellComplexes (Action.copowerMap (G := Z) Z (diskBoundaryInclusion.{0} 1)) ∧
      ¬ Finite Z :=
  ⟨relativeFreeCellComplexes_cell, not_finite_Z⟩

/-- The set `Z₊ = {∗} ⊔ Z` (`none` is `∗`). -/
def ZPlus := Option Z

/-- `Z₊` carries the discrete topology. -/
instance : TopologicalSpace ZPlus := ⊥

/-- The topology of `Z₊` is discrete. -/
instance : DiscreteTopology ZPlus := ⟨rfl⟩

/-- `Z` acts on `Z₊` by translation on `Z`, fixing `∗`. -/
instance : MulAction Z ZPlus := inferInstanceAs (MulAction Z (Option Z))

/-- The based `Z`-space `Z₊ = {∗} ⊔ Z`, discrete, based at `∗`, `Z` acting by translation on `Z`
and fixing `∗`. -/
def plusSpace : Under (𝟙_ (Action TopCat.{0} Z)) :=
  Under.mk (Y := (
    { V := TopCat.of ZPlus
      ρ :=
        { toFun g := TopCat.ofHom ⟨fun t : ZPlus => g • t, continuous_of_discreteTopology⟩
          map_one' := TopCat.ext fun t => one_smul Z t
          map_mul' g h := TopCat.ext fun t => mul_smul g h t } } : Action TopCat.{0} Z))
    { hom := TopCat.ofHom (ContinuousMap.const _ (none : Option Z))
      comm := fun _ => TopCat.ext fun _ => rfl }

/-- Fact (1), based topological clause, degenerate (the identity, no cells; a non-identity
free `Z`-cofibration of based `Z`-spaces needs a pushout in `Action TopCat Z` that is not
written here): the identity of `Z₊` is a free `Z`-cofibration. -/
theorem basedFreeCofibrations_id_plusSpace : Action.basedFreeCofibrations (𝟙 plusSpace) :=
  MorphismProperty.le_retracts _ _ ⟨Fin 1, inferInstance, inferInstance, inferInstance,
    inferInstance, ⟨noCells
      (fun n : ℕ => Action.copowerMap (G := Z) Z (diskBoundaryInclusion.{0} n)) plusSpace.right⟩⟩

/-- Fact (2) beside fact (1): the group is not finite. -/
theorem basedFreeCofibrations_id_plusSpace_and_not_finite :
    Action.basedFreeCofibrations (𝟙 plusSpace) ∧ ¬ Finite Z :=
  ⟨basedFreeCofibrations_id_plusSpace, not_finite_Z⟩

/-- The printed case comes back: at a finite group, here the trivial group `Unit`, the free
cell `Unit × ∂D¹ ⟶ Unit × D¹` is a relative free cell complex too. -/
theorem relativeFreeCellComplexes_cell_finite :
    Action.relativeFreeCellComplexes (Action.copowerMap (G := Multiplicative Unit)
      (Multiplicative Unit) (diskBoundaryInclusion.{0} 1)) ∧ Finite (Multiplicative Unit) :=
  ⟨⟨Fin 2, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨oneCell (fun n : ℕ => Action.copowerMap (G := Multiplicative Unit) (Multiplicative Unit)
      (diskBoundaryInclusion.{0} n)) 1 (IsPushout.id_horiz _)⟩⟩,
    Finite.of_equiv Unit Multiplicative.ofAdd⟩

end WideningFreeCofibration
