import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Bridge.Proofs.DerivedGeometry.ReducedPoints.LimitClauses
import Canon.Bridge.Proofs.DerivedGeometry.ReducedPoints.ResolutionLocality
import Canon.Bridge.Proofs.DerivedGeometry.ReducedPoints.SliceCofinal
import Canon.Bridge.Proofs.DerivedGeometry.ReducedPoints.UniversalTransport
import Canon.DerivedGeometry.DeRham.Statements
import Canon.Lemmas.DerivedGeometry.ReducedPoints.RestrictedDeRham

/-!
# De Rham prestacks see reduced points: proof

The clauses are assembled from those on dg algebras, as these are a model of the animated algebras.

## Main results

* `DerivedGeometry.deRham_sees_reducedPoints_proved`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat

namespace DerivedGeometry

/-- D-modules depend only on reduced points.

Route: the dg algebras are a model of the animated algebras (`isEquivalence_toAnimated`).  The
result that the source cites, its Lemma 3.1.4 (Gaitsgory–Rozenblyum, *Crystals and D-modules*,
Proposition 1.3.3), is the first conjunct on each prestack and is proved here rather than quoted:
`Prestack.isUniversalMapTo_restrictedPoints_of_dgPoints` moves it to dg algebras, where it is
locality along the semifree resolutions (`ReducedPoints.isLocalAlong_deRham_resolutionPoints`), by
cofinality of the slices of the resolutions over the reduced algebras of finite type
(`ReducedPoints.isCofinal_sliceToIndex`; departure: formal completions and Koszul complexes stand
in for the convergence argument) and contractibility of the points over those from almost finite
type.  The restriction is `Prestack.exists_isEquivalenceOver_restrictedPoints_deRham`; the
consequence for D-modules that the source draws, and invariance, are
`ReducedPoints.dmodToLimit_clauses` and `ReducedPoints.dmodPullback_clauses`. -/
theorem deRham_sees_reducedPoints_proved (k : Type u) [Field k] [CharZero k] :
    let fg : ObjectProperty (CommAlgCat.{u} k) := fun B => Algebra.FiniteType k B
    let fgRed : ObjectProperty (CommAlgCat.{u} k) := fun B => Algebra.FiniteType k B ∧ IsReduced B
    let i := nerveMap fg.ι ≫ animatedAlgebras.ofAlgebraFunctor k
    let iRed := nerveMap (fg.ι ⋙ CommAlgCat.nilradicalReduction k) ≫
      animatedAlgebras.ofAlgebraFunctor k
    let j := nerveMap fgRed.ι ≫ animatedAlgebras.ofAlgebraFunctor k
    InfinityCat.IsEquivalence (toAnimated k) ∧
    (∀ Y : Prestack k, Prestack.IsLocallyAlmostOfFiniteType Y →
      IsUniversalMapTo (B := animatedAlgebras k) ⊤
        (Over.homMk (Prestack.restrictedPoints.point (Prestack.deRham Y) i)
            (Prestack.restrictedPoints.point_proj _ i) :
          Over.mk (Prestack.restrictedPoints.base (Prestack.deRham Y) i ≫ i) ⟶
            Over.mk (Prestack.deRham Y).proj) ∧
      (∃ e, IsEquivalenceOver (Prestack.restrictedPoints.base (Prestack.deRham Y) i)
        (Prestack.restrictedPoints.base Y iRed) e) ∧
      let f := Prestack.restrictedPoints.point Y j
      (∃ ev, Prestack.IsPointExtension f ev) ∧
      ∀ (ev : (arrowsFrom (f ≫ Y.proj) : SSet.{u + 1}) ⟶ Y.points)
        (h : Prestack.IsPointExtension f ev),
        IsSymmetricMonoidal (Prestack.dmodProj Y) ∧
        IsSymmetricMonoidal (dmodLimitProj (f ≫ Y.proj)) ∧
        IsSymMonFunctor (Prestack.dmodProj Y) (dmodLimitProj (f ≫ Y.proj))
          (Prestack.dmodToLimit f ev h) ∧
        InfinityCat.IsEquivalence (Prestack.dmodToLimit f ev h)) ∧
    ∀ (X Y : Prestack k) (f : X ⟶ Y), Prestack.IsLocallyAlmostOfFiniteType X →
      Prestack.IsLocallyAlmostOfFiniteType Y →
      (∀ B, SSet.IsWeakEquivalence
        (Prestack.pointsAtMap f (j.app _ B))) →
      IsSymMonFunctor (Prestack.dmodProj Y) (Prestack.dmodProj X) (Prestack.dmodPullback f) ∧
        InfinityCat.IsEquivalence (Prestack.dmodPullback f) := by
  intro fg fgRed i iRed j
  have hT := isEquivalence_toAnimated k
  refine ⟨hT, fun Y hY => ⟨?_, ?_, ?_⟩, fun X Y f hX hY hf => ?_⟩
  · exact Prestack.isUniversalMapTo_restrictedPoints_of_dgPoints hT _
      (ReducedPoints.isLocalAlong_deRham_resolutionPoints (hY.2 0)
        ReducedPoints.isCofinal_sliceToIndex)
  · exact Prestack.exists_isEquivalenceOver_restrictedPoints_deRham Y fg.ι
  · exact ReducedPoints.dmodToLimit_clauses hY
  · exact ReducedPoints.dmodPullback_clauses f hX hY hf

end DerivedGeometry
