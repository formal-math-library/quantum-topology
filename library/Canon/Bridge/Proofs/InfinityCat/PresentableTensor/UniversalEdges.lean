import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.CoCartesianFibration
import Canon.InfinityCat.PresentableTensor

/-!
# CoCartesian edges from universal maps

The edge of a universal map of two variables and the edge of an object that generates freely are
coCartesian in the operad of presentable quasicategories.

See more: Lurie, *Higher algebra*, Propositions 4.8.1.15 and 4.8.1.17.

## Main results

* `InfinityCat.PrLTensor.isCoCartesianEdge_bilinearEdge`
* `InfinityCat.PrLTensor.isCoCartesianEdge_objectEdge`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed SimplicialCategory
  Simplicial Opposite SSet
open CobordismGeneral.Localisation

noncomputable section

namespace InfinityCat

namespace PrLTensor

variable {C D T : SSet.{u}} [C.Quasicategory] [D.Quasicategory] [T.Quasicategory]

/-- The edge of a universal map of two variables is coCartesian. -/
theorem isCoCartesianEdge_bilinearEdge (hC : IsPresentable.{w} C) (hD : IsPresentable.{w} D)
    (hT : IsPresentable.{w} T) (P : C ⊗ D ⟶ T)
    (hP : SimplicialCategory.homEquiv' (C ⊗ D) T P ∈
      (biCocontinuousFunctors.{w} C D T).obj (op ⦋0⦌))
    (hu : ∀ (E : SSet.{u}) [Quasicategory E],
      (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) →
        RestrictsToEquivalence P (cocontinuousMaps.{w} T E)
          (separatelyCocontinuousMaps.{w} C D E)) :
    IsCoCartesianEdge PrLTensor.proj.{w, u} (bilinearEdge hC hD hT P hP) := by
  refine isCoCartesianEdge_of_isUniversalHom _ fun j => ?_
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  have hu' := isUniversalMultilinear_pair.{w} (T := T)
    (X := fun i : {i : Fin 2 // (fun _ : Fin 2 => some (0 : Fin 1)) i = some 0} =>
      (![member hC, member hD] i.1).carrier)
    (a := ⟨0, rfl⟩) (b := ⟨1, rfl⟩)
    (fun h => absurd (congrArg Subtype.val h) Fin.zero_ne_one)
    (fun i => by
      obtain ⟨i, hi⟩ := i
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl) P hu
  refine cast (congrArg (fun r => IsUniversalMultilinear.{w} r) ?_) hu'
  exact congrArg piSSetLift (funext fun _ => (CatFamily.operation_homMk
    (X := PresentableFamily.toCatFamily ⟨2, ![member hC, member hD]⟩)
    (Y := PresentableFamily.toCatFamily ⟨1, fun _ => member hT⟩)
    (FinPtd.fold.{u} 2) (bilinearOperation hC hD P) (0 : Fin 1)).symm)

/-- The edge of an object that generates freely is coCartesian. -/
theorem isCoCartesianEdge_objectEdge (hT : IsPresentable.{w} T) (x : T _⦋0⦌)
    (hu : ∀ (E : SSet.{u}) [Quasicategory E],
      (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) →
        RestrictsToEquivalence (SSet.const x : Δ[0] ⟶ T) (cocontinuousMaps.{w} T E) Set.univ) :
    IsCoCartesianEdge PrLTensor.proj.{w, u} (objectEdge hT x) := by
  refine isCoCartesianEdge_of_isUniversalHom _ fun j => ?_
  have : IsEmpty {i : Fin 0 // FinPtd.fold.{u} 0 i = some j} := ⟨fun i => i.1.elim0⟩
  refine cast (congrArg (fun r => IsUniversalMultilinear.{w} r) ?_)
    (isUniversalMultilinear_empty.{w} (X := fun i : {i : Fin 0 // FinPtd.fold.{u} 0 i = some j} =>
      ((Fin.elim0 : Fin 0 → PresentableObj.{w, u}) i.1).carrier) x hu)
  exact congrArg piSSetLift (funext fun _ => (CatFamily.operation_homMk
    (X := PresentableFamily.toCatFamily ⟨0, (Fin.elim0 : Fin 0 → PresentableObj.{w, u})⟩)
    (Y := PresentableFamily.toCatFamily ⟨1, fun _ => member hT⟩)
    (FinPtd.fold.{u} 0) (fun _ => SSet.const x) j).symm)

end PrLTensor

end InfinityCat
