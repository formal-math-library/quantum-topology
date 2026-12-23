import Canon.HigherFusion.Condensation.Proofs.ShapePoints.Backward
import Canon.HigherFusion.Condensation.Proofs.ShapePoints.Strict

/-!
# Functors out of the presentation are condensations

In an n-fold Segal space of Kan complexes some functor out of the presentation of the walking
condensation sends `X` to the path component of `x` and `Y` to that of `y` exactly when `x`
condenses onto `y`.  With a free model of the walking condensation this says that condensations are
the values of functors out of it.

## Main results

* `HigherFusion.Condensation.exists_shapePoint_iff_condenses`
-/

universe u

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

variable {n : ℕ}

/-- A condensation is, up to paths of its ends, a functor out of the presentation of the walking
condensation. -/
theorem exists_shapePoint_iff_condenses {C : NUpleSimplicialSpace.{u} n} (hC : IsNFoldSegal C)
    (kC : ∀ K, SSet.KanComplex (C.obj K)) (x y : C.Obj) :
    (∃ φ : (coherentNat (condensationPresentation.{u} n) C) _⦋0⦌,
      SSet.π₀.mk ((coherentNat.evalAt (op (zeroIndex n)) (condensationPresentationX n)).app (op ⦋0⦌)
          φ) =
          SSet.π₀.mk x ∧
        SSet.π₀.mk ((coherentNat.evalAt (op (zeroIndex n)) (condensationPresentationY n)).app (op
            ⦋0⦌) φ) =
          SSet.π₀.mk y) ↔ Condenses C x y := by
  let R : NUpleSimplicialSpace.{u} n := Canon.InjectiveReplacement.obj C
  let w : C ⟶ R := Canon.InjectiveReplacement.unit C
  have hw : ∀ K, IsWeakEquivalence (w.app K) := fun K =>
    (Bridge.isWeakEquivalence_iff _).1
      (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit C K)
  have hI : Canon.IsInjectivelyFibrant R := Canon.InjectiveReplacement.isInjectivelyFibrant kC
  have kR : ∀ K, SSet.KanComplex (R.obj K) := fun K =>
    have := Canon.mapSpace.kanComplex (X := Canon.mapSpace.uliftCorep K) hI
    kanComplex_of_isIso (Canon.mapSpace.evalUliftCorep K R).inv
  have hR : IsNFoldSegal R := (isNFoldSegal_iff_of_levelwise w kC kR hw).1 hC
  constructor
  · rintro ⟨φ, hx, hy⟩
    rw [π₀_mk_evalAt_eq_iff] at hx hy
    exact condenses_of_levelwise w hC hR kC kR hw (condenses_congr hR kR hx hy
      (condenses_map (toStrict φ) (condenses_condensationShape n)))
  · intro h
    obtain ⟨ψ, hψx, hψy⟩ := exists_shapeMap hI hR kR (condenses_map w h)
    refine ⟨ofStrict ψ, (π₀_mk_evalAt_eq_iff _ _ _ _).2 ?_, (π₀_mk_evalAt_eq_iff _ _ _ _).2 ?_⟩
    · rw [toStrict_ofStrict]
      exact congrArg SSet.π₀.mk hψx
    · rw [toStrict_ofStrict]
      exact congrArg SSet.π₀.mk hψy

end HigherFusion.Condensation
