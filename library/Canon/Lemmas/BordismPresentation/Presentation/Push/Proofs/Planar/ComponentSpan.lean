/-
The planar loops of a component are standard twists.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.HandleFacts
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.RunLoop
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.StandardSteps

/-!
# The planar loops of a component

All intervals of the ends of the pairs of a component are products of the twists of the second
ends, of the loops and of the tubes joining neighbours, by the relations along the pairs.  On the
surface these are standard twists, so the twists of segments of the ends are products of them.

## Main results

* `Push.segments_map_componentFront_le`: the planar loops of a component.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalComputad (LayerReading)
open BordismPresentation.Generation

noncomputable section

namespace BordismPresentation.Push

open MappingClass Planar

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} {q : ℕ}

/-- The number of ends and letters. -/
theorem length_newestEnds : ∀ (g : ℕ) (L : List PUnit.{u + 1}),
    (newestEnds q g L).length = 2 * g + L.length
  | 0, L => (Nat.zero_add _).symm
  | g + 1, L => (length_newestEnds g (PUnit.unit :: PUnit.unit :: L)).trans (by simp; omega)

/-- The tube joining two handles, with all pairs put in. -/
theorem pull_pairsMove_joinElement (g j : ℕ) (L : List PUnit.{u + 1}) :
    joinElement (runInterval D q g L) j =
      (pairsMove D q g L).pull (joinElement (newestInterval D (newestEnds q g L)) j) := by
  simp only [joinElement, skipElement, runInterval, map_mul, map_inv]

variable {h : D.RigidityLaw}

/-- **The twists of segments of the ends of a component are products of its standard twists**,
when the relations at a pair and at two neighbours hold, the loop of a pair is the scan of the
twist of a circle and the tubes joining neighbours are their intervals. -/
theorem segments_map_componentFront_le (hR : D.IsRibbon) (he : HasEndsLaws.{w, v, u₁, u} D)
    (hl : HasPlanarColourLaws D (q + 1)) {b : Aut (torus D)} (hb : b.hom = D.dehnTwistA)
    (hhead : ∀ L : List PUnit.{u + 1},
      IsHandle (frontInterval D q L) (loopBehind D q b L) 0 (2 + L.length))
    (htwo : ∀ L : List PUnit.{u + 1},
      IsLinked (twoInterval D q L) (loopTwo D q b L) 0 (4 + L.length))
    {z : Aut (pathValue D (torusPath.{w, v, u₁, u} D h))}
    (hy : carryHom (torusScan D h q) (afterHom _ _ z) = beforeHom _ _ (torusLoopHom D q b))
    (hz : (ribbonReading D h).Matches (f := toLayered.{u} (RibbonGen₁.m.comp RibbonGen₁.Δ))
      (g := toLayered (RibbonGen₁.m.comp RibbonGen₁.Δ)) b.hom [] z.hom)
    (g : ℕ) (ps : List (Fin q × Fin q))
    (hjoin : ∀ j, j + 1 < g →
      componentFront.{w, v, u₁, u} h q g ps
          (joinElement (newestInterval D (newestEnds q g ([] : List PUnit.{u + 1}))) j) =
        afterHom (surface D g) _ (surfaceHom D g (joinAt D g (g - 1 - j) (joinTube D hR)))) :
    (segments D (constNest (0 : Fin (q + 1)) (newestEnds q g ([] : List PUnit.{u + 1})))).map
        (componentFront h q g ps) ≤
      (componentTwists D hR g).map
        (afterHom (surface D g) ((⟨q, PUnit.unit, ps⟩ : State.{u} []).value D)) := by
  let T := (componentTwists D hR g).map
    (afterHom (surface D g) ((⟨q, PUnit.unit, ps⟩ : State.{u} []).value D))
  let H := T.comap (runFront D h g ps)
  have h₀ := isHandleRow_run (b := b) hl hhead htwo g ([] : List PUnit.{u + 1})
  have hend : ∀ i, i < g →
      runInterval D q g ([] : List PUnit.{u + 1}) (2 * i + 1) (2 * i + 2) ∈ H :=
    fun i hi => by
      show runFront D h g ps _ ∈ T
      rw [← componentFront_eq, show i = g - (g - i) by omega,
        componentFront_rightTube he hl ps g (by omega) (by omega)]
      exact ⟨_, Subgroup.subset_closure ⟨_, Or.inr (Or.inl rfl)⟩, rfl⟩
  have hloop : ∀ i, i < g → runLoop D q b g ([] : List PUnit.{u + 1}) i ∈ H := fun i hi => by
    show runFront D h g ps _ ∈ T
    rw [runFront_loopsAt h ps (show g - 1 - i < g by omega) hy hz]
    exact ⟨_, Subgroup.subset_closure ⟨_, Or.inr (Or.inr (Or.inr ⟨b, hb, rfl⟩))⟩, rfl⟩
  have hlink : ∀ i, i + 1 < g → joinElement (runInterval D q g ([] : List PUnit.{u + 1})) i ∈ H :=
    fun i hi => by
      show runFront D h g ps _ ∈ T
      rw [pull_pairsMove_joinElement, ← componentFront_eq, hjoin i hi]
      exact ⟨_, Subgroup.subset_closure ⟨_, Or.inr (Or.inr (Or.inl rfl))⟩, rfl⟩
  refine segmentSubgroup_map_le _ _ T fun s t hst ht => ?_
  rw [componentFront_eq]
  exact h₀.interval_mem hend hloop (Nat.le_add_right _ _) hlink s t hst
    (by simpa [length_newestEnds] using ht)

end BordismPresentation.Push
