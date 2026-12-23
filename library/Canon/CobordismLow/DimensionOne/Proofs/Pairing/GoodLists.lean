import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.Exact
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.ModelDual
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.ListPairing

/-!
# Lists restrict to good pairings

A coherent transformation out of the diagram of lists becomes, in the cobar construction, a map
whose restriction along the pairing of two points and a cap is exact.  So the positive point goes
to a dualizable object and the cap to a universal arrow.

## Main results

* `CobordismLow.DimensionOne.isGoodPairing_precomp_baseToList`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open HigherCat.Bridge (coherentNatIso)

namespace CobordismLow.DimensionOne

open Local

open Lists

/-- The two sides of a commutative square of simplicial sets agree at vertices. -/
theorem app_zero_square {A B B' C' : SSet.{0}} {f : A ⟶ B} {g : B ⟶ C'} {h : A ⟶ B'}
    {k : B' ⟶ C'} (e : f ≫ g = h ≫ k) (x : A _⦋0⦌) :
    g.app (op ⦋0⦌) (f.app (op ⦋0⦌) x) = k.app (op ⦋0⦌) (h.app (op ⦋0⦌) x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) x

/-- Restriction in the source commutes with the passage to the cobar construction, at vertices. -/
theorem coherentNatIso_precomp_apply {F F' Y : Diagram} (α : F' ⟶ F)
    (Z : (coherentNat F Y) _⦋0⦌) :
    (coherentNatIso F' Y).hom.app (op ⦋0⦌) ((coherentNat.precomp α Y).app (op ⦋0⦌) Z) =
      (Canon.mapSpace.precomp α (Canon.InjectiveReplacement.obj Y)).app (op ⦋0⦌)
        ((coherentNatIso F Y).hom.app (op ⦋0⦌) Z) :=
  app_zero_square (HigherCat.Bridge.precomp_coherentNatIso α Y) Z

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}

/-- Every coherent transformation out of the diagram of lists restricts to a good pairing. -/
theorem isGoodPairing_precomp_baseToList (hC : IsSymmetricMonoidalComplete C)
    (Z : (coherentNat listsDiagram (Functor.uncurry.obj C)) _⦋0⦌) :
    IsGoodPairing hC
      ((coherentNat.precomp baseToList (Functor.uncurry.obj C)).app (op ⦋0⦌) Z) := by
  let hG := isSymmetricMonoidal_model hC
  obtain ⟨⟨m, s⟩, ⟨h⟩⟩ := exists_inducedComparisons hG
  let W := (coherentNat.precomp baseToList (Functor.uncurry.obj C)).app (op ⦋0⦌) Z
  let φ := (coherentNatIso listsDiagram (Functor.uncurry.obj C)).hom.app (op ⦋0⦌) Z
  have hW : (coherentNatIso dualBase (Functor.uncurry.obj C)).hom.app (op ⦋0⦌) W =
      (Canon.mapSpace.precomp baseToList (model C)).app (op ⦋0⦌) φ :=
    coherentNatIso_precomp_apply baseToList Z
  have hu : SegalGamma.unitHom (1 : ℕ) = SegalGamma.ofFun (m' := 1) ![] :=
    SegalGamma.hom_ext (by decide)
  let υ := h.unitIso.app (hoCat.mk (X := (levelsOf (model C)).obj (0 : ℕ))
      (pairingUnit ((Canon.mapSpace.precomp baseToList (model C)).app (op ⦋0⦌) φ))) ≪≫
    eqToIso (congrArg (fun f => (hoCat.map ((levelsOf (model C)).map f)).obj _) hu)
  obtain ⟨q, hq⟩ := exists_exactPairing_precomp_baseToList hG h φ υ
  refine ⟨(isDualizable_iff_map_modelUnit hC h).2 ?_, ?_⟩
  · obtain ⟨e⟩ := nonempty_iso_pairingPoints W
    rw [hW] at e
    exact (nonempty_hasRightDual_congr e).2
      ((nonempty_hasRightDual_iff_hasLeftDual _).2 ⟨{ leftDual := _, exact := q }⟩)
  · rw [show (coherentNatIso dualBase (Functor.uncurry.obj C)).hom.app (op ⦋0⦌) W = _ from hW]
    exact isUniversalArrow_of_exactPairing h υ.symm hG q hq

end CobordismLow.DimensionOne
