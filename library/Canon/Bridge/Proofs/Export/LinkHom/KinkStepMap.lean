/-
The map of a first move between the disoriented complexes of link diagrams.
-/
import Canon.Bridge.Proofs.Export.LinkHom.KinkColours
import Canon.Bridge.Proofs.Export.LinkHom.KinkLift
import Canon.Bridge.Proofs.Export.LinkHom.MoveDegree
import Canon.Bridge.Proofs.Export.LinkHom.OlderComparisons
import Canon.Bridge.Proofs.Export.LinkHom.StateEntries

/-!
# The map of a first move

Let colourings of the diagrams before and after a curl is put in be canonical and agree at the
step, and let comparisons be coloured by them at every state.  The step has one map; it has degree
zero and an inverse of degree zero and is a lift up to a unit of the formal map.

## Main results

* `Export.exists_kinkStepMap`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Export

open CategoryTheory ClarkMorrisonWalker
open BarNatan BarNatan.OrientedPlanarArcCode
open BarNatan.OrientedTangleDiagram (kink strand)

attribute [local instance] ClarkMorrisonWalker.DisorientedSmoothing.circleFintype
  ClarkMorrisonWalker.DisorientedSmoothing.sourceFintype
  ClarkMorrisonWalker.DisorientedSmoothing.sinkFintype

variable {d : ℕ} {ss : Fin d → List Bool} {b a : Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, !a] ss) [])
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive (strand a) T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive (strand a) T))) ≃
    D.SeamLoop (withActive (strand a) T))
  (hJ : D.IsRegionGluing (withActive (strand a) T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive (kink b a) T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive (kink b a) T))) ≃
    D.SeamLoop (withActive (kink b a) T))
  (hJ' : D.IsRegionGluing (withActive (kink b a) T) J')
  {R : Type} [CommRing R] {ω : Rˣ}

/-- **Putting a curl in has one map**, of degree zero, with an inverse of degree zero, and a lift
up to a unit of the formal map. -/
theorem exists_kinkStepMap (hω : (ω : R) ^ 2 = -1)
    (k : CodePoint (D.composite (withActive (strand a) T) J ν hJ).toCode → Bool)
    (k' : CodePoint (D.composite (withActive (kink b a) T) J' ν' hJ').toCode → Bool)
    (hkk : ColoursAgreeOutside (MovieStep.act D (.r1Inv b a) T J ν hJ J' ν' hJ') k k')
    (κ : FormalComparison R ω (D.composite (withActive (strand a) T) J ν hJ))
    (κ' : FormalComparison R ω (D.composite (withActive (kink b a) T) J' ν' hJ'))
    (hκ : κ.IsColouredBy k) (hκ' : κ'.IsColouredBy k') :
    ∃ φ, (∀ φ', IsStepMap (.act D (.r1Inv b a) T J ν hJ J' ν' hJ') φ' ↔ φ' = φ) ∧
      IsHomogeneous φ (recordShifts R ω (D.composite (withActive (strand a) T) J ν hJ))
        (recordShifts R ω (D.composite (withActive (kink b a) T) J' ν' hJ')) 0 ∧
      (∃ ψ, IsStepMap (.act D (.r1 b a) T J' ν' hJ' J ν hJ) ψ ∧
        IsHomogeneous ψ (recordShifts R ω (D.composite (withActive (kink b a) T) J' ν' hJ'))
          (recordShifts R ω (D.composite (withActive (strand a) T) J ν hJ)) 0) ∧
      IsLiftUpToUnit κ κ' φ fun s t =>
        (MovieStep.act D (.r1Inv b a) T J ν hJ J' ν' hJ').entry s t := by
  obtain ⟨κ₀, hκ₀, he⟩ := κ.exists_codeComparison hω (isPlanar_linkTangle _) k hκ
  obtain ⟨κ₀', hκ₀', he'⟩ := κ'.exists_codeComparison hω (isPlanar_linkTangle _) k' hκ'
  have hag := fun x => colour_kinkImage_of_actJoin D T J ν hJ J' ν' hJ'
    (k := fun p => k (codePoint _ p)) (k' := fun p => k' (codePoint _ p))
    hκ'.isCanonicalColour.toIsColoured (fun p q h => (hkk _ _ h).symm) x
  obtain ⟨φ, hφ, hd, hψ, v, hv⟩ := exists_kinkMap_of_isColouredAt D T J ν hJ J' ν' hJ' hω
    hκ.isCanonicalColour hκ'.isCanonicalColour hag κ₀ κ₀' hκ₀ hκ₀'
  refine ⟨φ, hφ, hd, hψ, v, fun s t => (recordHom R ω _ _ s t).injective ?_⟩
  refine (hv s t).trans ((Canon.ClarkMorrisonWalker.dottedMap_smul (v : R) _).trans ?_)
  refine Eq.trans ?_ ((recordHom R ω _ _ s t).map_smul (v : R) _).symm
  refine congrArg ((v : R) • ·) ?_
  rw [← he s, ← he' t]
  exact (recordHom_conj_stateComparisonIso κ₀ κ₀' s t _).symm

end Export

end
