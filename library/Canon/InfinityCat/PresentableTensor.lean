import Canon.InfinityCat.BiCocontinuousFunctors
import Canon.InfinityCat.PrLTensor
import Canon.InfinityCat.UnitTransformation
import Mathlib.AlgebraicTopology.SimplicialSet.Op

/-!
# Tensor products of presentable infinity-categories

A functor of two variables between presentable infinity-categories that preserves colimits in
each variable is an edge of the operad `InfinityCat.PrLTensor` over the fold map of two points,
and an object of one is an edge over the map that adds a point; when the first is coCartesian
its target is the tensor product, when the second is, a unit.

## Main definitions

* `InfinityCat.rightAdjointFunctors X Y`: the functors with a left adjoint.
* `InfinityCat.PrLTensor.bilinearEdge`: the edge given by a functor of two variables.
* `InfinityCat.PrLTensor.objectEdge`: the edge given by an object.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

namespace InfinityCat

/-- The infinity-category `RFun(X, Y)`: the full subcategory of `Fun(X, Y)` on the functors that
have a left adjoint.

See more: lurie-ha p.13 ; lurie-ha p.714
Convention: X and Y are any simplicial sets of one universe, quasicategories in the source; a left adjoint is one in the sense of IsLeftAdjoint. -/
noncomputable def rightAdjointFunctors (X Y : SSet.{u}) : ((ihom X).obj Y).Subcomplex :=
  fullSubcomplex _ {v | ∃ L : Y ⟶ X, IsLeftAdjoint L ((homVertexEquiv X Y).symm v)}

/-- A functor of two variables that preserves small colimits in each, after the two projections
of the product of a family with two members, preserves them separately in each variable. -/
theorem preservesColimitsSeparately_lift_pair {ι : Type} [DecidableEq ι] {X : ι → SSet.{u}}
    {T : SSet.{u}} (a b : ι) (hab : a ≠ b) (hcases : ∀ i, i = a ∨ i = b) (P : X a ⊗ X b ⟶ T)
    (hP : PreservesColimitsInEachVariable.{w} P) :
    PreservesColimitsSeparately.{w}
      (lift (piSSetProj (X := X) a) (piSSetProj (X := X) b) ≫ P) := by
  intro i x
  rw [← Category.assoc, comp_lift]
  rcases hcases i with rfl | rfl
  · rw [piSSetInsert_proj_self, piSSetInsert_proj_of_ne _ _ hab.symm]
    exact hP.1 _
  · rw [piSSetInsert_proj_self, piSSetInsert_proj_of_ne _ _ hab]
    exact hP.2 _

namespace PrLTensor

/-- A presentable infinity-category, as an object of the category of families. -/
abbrev member {C : SSet.{u}} [C.Quasicategory] (hC : IsPresentable.{w} C) :
    PresentableObj.{w, u} :=
  ⟨C, inferInstance, hC⟩

/-- The functor out of the inputs with index `j` of the fold map that a functor of two variables
gives. -/
noncomputable def bilinearOperation {C D T : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (hC : IsPresentable.{w} C) (hD : IsPresentable.{w} D) (P : C ⊗ D ⟶ T) (j : Fin 1) :
    piSSet (fun i : {i : Fin 2 // (fun _ : Fin 2 => some (0 : Fin 1)) i = some j} =>
      (![member hC, member hD] i.1).carrier) ⟶ T :=
  lift (piSSetProj (X := fun i : {i : Fin 2 // (fun _ : Fin 2 => some (0 : Fin 1)) i = some j} =>
        (![member hC, member hD] i.1).carrier)
      ⟨0, congrArg some (Subsingleton.elim _ _)⟩)
    (piSSetProj (X := fun i : {i : Fin 2 // (fun _ : Fin 2 => some (0 : Fin 1)) i = some j} =>
        (![member hC, member hD] i.1).carrier)
      ⟨1, congrArg some (Subsingleton.elim _ _)⟩) ≫ P

theorem preservesColimitsSeparately_bilinearOperation {C D T : SSet.{u}} [C.Quasicategory]
    [D.Quasicategory] (hC : IsPresentable.{w} C) (hD : IsPresentable.{w} D) {P : C ⊗ D ⟶ T}
    (hP : PreservesColimitsInEachVariable.{w} P) (j : Fin 1) :
    PreservesColimitsSeparately.{w} (bilinearOperation hC hD P j) :=
  preservesColimitsSeparately_lift_pair
    (X := fun i : {i : Fin 2 // (fun _ : Fin 2 => some (0 : Fin 1)) i = some j} =>
      (![member hC, member hD] i.1).carrier)
    ⟨0, congrArg some (Subsingleton.elim _ _)⟩ ⟨1, congrArg some (Subsingleton.elim _ _)⟩
    (fun h => absurd (congrArg Subtype.val h) Fin.zero_ne_one)
    (fun i => by
      obtain ⟨i, hi⟩ := i
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl)
    P hP

/-- The edge of the operad of presentable infinity-categories given by a functor
`P : C × D ⟶ T` that preserves small colimits in each variable: it runs from the pair `(C, D)` to
`T` over the map of `{*, 1, 2}` to `{*, 1}` that sends both points to `1`.  The edge being
coCartesian is `P` exhibiting `T` as the tensor product `C ⊗ D`.

See more: lurie-ha p.708 ; lurie-ha p.712
Convention: as for PrLTensor, with small meaning w-small. -/
noncomputable def bilinearEdge {C D T : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    [T.Quasicategory] (hC : IsPresentable.{w} C) (hD : IsPresentable.{w} D)
    (hT : IsPresentable.{w} T) (P : C ⊗ D ⟶ T)
    (hP : SimplicialCategory.homEquiv' (C ⊗ D) T P ∈
      (biCocontinuousFunctors.{w} C D T).obj (op ⦋0⦌)) :
    PrLTensor.{w, u} _⦋1⦌ :=
  edge ![member hC, member hD] (fun _ : Fin 1 => member hT) (FinPtd.fold.{u} 2)
    (bilinearOperation hC hD P) fun j => preservesColimitsSeparately_bilinearOperation hC hD (by
      have h := hP (𝟙 _)
      simp only [op_id, CategoryTheory.Functor.map_id, Set.mem_ofPred_eq] at h
      exact (congrArg PreservesColimitsInEachVariable.{w}
        ((homVertexEquiv (C ⊗ D) T).symm_apply_apply P)).mp h) j

/-- The edge of the operad of presentable infinity-categories given by an object `x` of `T`: it
runs from the empty family to `T` over the map of `{*}` to `{*, 1}`, an operation of no inputs.

See more: lurie-ha p.708 ; lurie-ha p.715
Convention: as for PrLTensor, with small meaning w-small; the empty product is a point, so a functor out of it is an object of T. -/
noncomputable def objectEdge {T : SSet.{u}} [T.Quasicategory] (hT : IsPresentable.{w} T)
    (x : T _⦋0⦌) : PrLTensor.{w, u} _⦋1⦌ :=
  edge (Fin.elim0 : Fin 0 → PresentableObj.{w, u}) (fun _ : Fin 1 => member hT)
    (FinPtd.fold.{u} 0) (fun _ => SSet.const x) fun _ i => i.1.elim0

end PrLTensor

end InfinityCat
