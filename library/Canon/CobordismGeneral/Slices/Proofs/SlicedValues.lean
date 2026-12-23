import Canon.CobordismGeneral.Slices.Proofs.Contractible
import Canon.CobordismGeneral.Slices.Proofs.Point
import Canon.CobordismGeneral.Slices.Proofs.SlicedClasses
import Canon.CobordismGeneral.Slices.Proofs.TruncationDuals

/-!
# Theories of sliced bordisms over a contractible set of directions

Over a contractible set of directions with a section, evaluation at the point with the value of
any stable frame over the set is an equivalence from theories of sliced bordisms to objects, in
both components of the stable frames.

## Main definitions

* `CobordismGeneral.Slices.slicedPointOver S hA`: the point of a stable frame over a set.

## Main results

* `CobordismGeneral.Slices.slicedMapOver_app_pointOver`: it is the image of the framed point.
* `CobordismGeneral.Slices.isWeakEquivalence_evalAt_slicedPointOver_forgetLast`: evaluation there.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord Canon.Bordism CobordismLow

noncomputable section

namespace CobordismGeneral.Slices

variable {n : ℕ} (S : Set (Directions n)) {A : StableFrames n}

/-- The point with the value of a stable frame, over a set containing its direction. -/
def slicedPointOver (hA : StableFrames.direction A ∈ S) :
    ((slicedOver S).toDiagram.obj (objectIndex n)) _⦋0⦌ :=
  ⟨slicedPoint A, fun _ ↦ Set.mem_of_eq_of_mem (toDirections_toLastTimes _) hA⟩

/-- The framed point at a stable frame goes to the point with the value of the frame. -/
theorem slicedMapOver_app_pointOver (hA : StableFrames.direction A ∈ S) :
    ((slicedMapOver S).app (objectIndex n)).app (op ⦋0⦌)
        (pointOver StableFrames.direction StableFrames.direction_smul hA) =
      slicedPointOver S hA := by
  have key : ∀ τ : StructuredFamily (framingStructure n) 1 (fun _ : Fin n ↦ 0) ⦋0⦌,
      τ = continuousPoint n →
      ((slicedMap n).app (objectIndex n)).app (op ⦋0⦌)
        (frameFamily (stdRestrict (ContinuousMap.const (ExtSimplex 0) A)) τ) = slicedPoint A := by
    rintro τ rfl
    exact StructuredFamily.eq_of_value_eq rfl fun p _ _ ↦ rfl
  exact Subtype.ext (key _ (toContinuousBord_app_point n))

/-- **Theories of sliced bordisms over a contractible set of directions are objects.** -/
theorem isWeakEquivalence_evalAt_slicedPointOver [ContractibleSpace S]
    (hsec : ∃ s : S → StableFrames n, Continuous s ∧ ∀ b, StableFrames.direction (s b) = b)
    (hA : StableFrames.direction A ∈ S)
    {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (hD : IsSymmetricMonoidalComplete D)
    (hev : HigherCat.IsWeakEquivalence (PBordFrGamma.evalPoint n D)) :
    HigherCat.IsWeakEquivalence (coherentNat.evalAt (F := (slicedOver S).toDiagram)
      (G := Functor.uncurry.obj D) (objectIndex n) (slicedPointOver S hA)) := by
  have hpre : HigherCat.IsWeakEquivalence
      (coherentNat.precomp (slicedMapOver S) (Functor.uncurry.obj D)) :=
    Bridge.isWeakEquivalence_precomp (isWeakEquivalence_slicedMapOver_app S)
      fun d ↦ (hD.2 d.1).2.1 d.2.unop
  rw [← slicedMapOver_app_pointOver, ← coherentNat.precomp_evalAt]
  exact hpre.comp
    (isWeakEquivalence_evalAt_pointOver _ _ hA isPrincipalBundle_direction hsec hD hev)

/-- **Theories of sliced bordisms over a contractible set of directions, read in one more
direction, are objects**, for targets with duals, given the framed theorem in dimension `n`. -/
theorem isWeakEquivalence_evalAt_slicedPointOver_forgetLast (hn : 1 ≤ n)
    (hframed : ∀ D : SegalGamma ⥤ NUpleSimplicialSpace.{0} n, IsSymmetricMonoidalComplete D →
      HasDuals D → HigherCat.IsWeakEquivalence (PBordFrGamma.evalPoint n D))
    [ContractibleSpace S]
    (hsec : ∃ s : S → StableFrames n, Continuous s ∧ ∀ b, StableFrames.direction (s b) = b)
    (hA : StableFrames.direction A ∈ S)
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)} (hC : IsSymmetricMonoidalComplete C)
    (hd : HasDuals C) :
    HigherCat.IsWeakEquivalence
      (coherentNat.evalAt (F := forgetLast n ⋙ (slicedOver S).toDiagram)
        (G := Functor.uncurry.obj C) (objectIndex (n + 1)) (slicedPointOver S hA)) :=
  isWeakEquivalence_evalAt_forgetLast (W := (slicedOver S).toDiagram) _ hC
    (isWeakEquivalence_evalAt_slicedPointOver S hsec hA
      (isSymmetricMonoidalComplete_truncation hC)
      (hframed _ (isSymmetricMonoidalComplete_truncation hC) (hasDuals_truncation hn hd)))

end CobordismGeneral.Slices
