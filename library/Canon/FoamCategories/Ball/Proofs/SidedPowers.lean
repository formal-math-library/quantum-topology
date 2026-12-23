/-
Powers of the root value that maps without deaths, or without births, carry.
-/
import Canon.FoamCategories.Ball.Proofs.LocalMapsLaws
import Canon.FoamCategories.Ball.Proofs.WindowHeld
import Canon.Lemmas.FloerLinks.TangleMaps.Carried

/-!
# Powers carried from one side

A birth or a saddle carries the monochrome functional, a death or a saddle the monochrome cycle,
with the power of the root value that its degree fixes.  Either property composes, the degrees
adding, so it holds of a composite of several events that all are of one side, where root values
alone would not multiply, and it gives the root value at the end.

## Main definitions

* `FloerLinks.LocalMaps.IsSidedNormal`: the functional, or the cycle, is carried with the power.
* `FloerLinks.LocalMaps.sidedNormal`, `flatPower`: this as a property of maps over a disc, also
  with no crossing inside.

## Main results

* `FloerLinks.LocalMaps.IsSidedNormal.compose`: **the sided powers compose.**
* `FloerLinks.LocalMaps.IsPowerNormal.isSidedNormal`: in degree zero both sides hold.
* `FloerLinks.LocalMaps.IsSidedNormal.exists_isRootNormal`: the root value is the power.
-/

noncomputable section

open CategoryTheory FoamCat

namespace FloerLinks.LocalMaps

open Monochrome

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {D D' D'' E E' : GlFoam.DrawnDiagram} {d d' : ℤ} {side : Bool} {e e' p q : ℤ}

/-- At every pigment the map carries the monochrome functional, for the side without deaths, or
the monochrome cycle, for the side without births, with the power of the root value that the
degree `e` fixes. -/
def IsSidedNormal (side : Bool) (e : ℤ) (f : GradedChainMap N D D' d) : Prop :=
  ∃ p, 2 * p = e + (rootLevel D' - rootLevel D) ∧
    ∀ (hD : D.IsUncoloured) (hD' : D'.IsUncoloured) (a : Fin N),
      if side then CarriesFunctional (monochromeFunctional D a) (monochromeFunctional D' a)
        (f.toFun 0) (TangleMaps.rootFactor p D D' a)
      else CarriesVector (monochromeCycle hD a) (monochromeCycle hD' a) (f.toFun 0)
        (TangleMaps.rootFactor p D D' a)

/-- **The sided powers compose.** -/
theorem IsSidedNormal.compose (hD' : D'.IsUncoloured) {f : GradedChainMap N D D' d}
    {g : GradedChainMap N D' D'' d'} (hf : IsSidedNormal side e f)
    (hg : IsSidedNormal side e' g) : IsSidedNormal side (e + e') (FoamKom.compose f g) := by
  obtain ⟨p, hp, hf⟩ := hf
  obtain ⟨q, hq, hg⟩ := hg
  refine ⟨p + q, by omega, fun hD hD'' a => ?_⟩
  have hf' := hf hD hD' a
  have hg' := hg hD' hD'' a
  rw [← TangleMaps.rootFactor_mul hD' p q a]
  cases side <;> simp only [Bool.false_eq_true, if_true, if_false] at hf' hg' ⊢
  · exact hf'.comp hg'
  · exact hf'.comp hg'

/-- A balanced map has the powers of both sides in degree zero. -/
theorem IsPowerNormal.isSidedNormal {f : GradedChainMap N D D' d} (h : IsPowerNormal 0 f)
    (side : Bool) : IsSidedNormal side 0 f := by
  obtain ⟨p, hp, -, hb⟩ := h
  refine ⟨p, hp, fun hD hD' a => ?_⟩
  obtain ⟨h₁, h₂⟩ := hb rfl hD hD' a
  cases side <;> simp only [Bool.false_eq_true, if_true, if_false]
  exacts [h₂, h₁]

/-- The root value of a map with a sided power is that power. -/
theorem IsSidedNormal.exists_isRootNormal (hD : D.IsUncoloured) (hD' : D'.IsUncoloured)
    {f : GradedChainMap N D D' d} (h : IsSidedNormal side e f) :
    ∃ p, 2 * p = e + (rootLevel D' - rootLevel D) ∧ TangleMaps.IsRootNormal p f := by
  obtain ⟨p, hp, h⟩ := h
  refine ⟨p, hp, ?_⟩
  cases side
  · exact TangleMaps.isRootNormal_of_carriesVector hD' fun hD a => by simpa using h hD hD' a
  · exact TangleMaps.isRootNormal_of_carriesFunctional fun a => by simpa using h hD hD' a

/-- A map homotopic to one with a sided power has it. -/
theorem IsSidedNormal.of_isHomotopic {d' : ℤ} {f : GradedChainMap N D D' d}
    {g : GradedChainMap N D D' d'} (h : FoamKom.IsHomotopic f g)
    (hg : IsSidedNormal side e g) : IsSidedNormal side e f := by
  obtain rfl := h.1
  obtain ⟨p, hp, hg⟩ := hg
  refine ⟨p, hp, fun hD hD' a => ?_⟩
  have hz := TangleMaps.homotopicInZero_of_isHomotopic h.symm
  have hg' := hg hD hD' a
  cases side <;> simp only [Bool.false_eq_true, if_true, if_false] at hg' ⊢
  · exact hg'.of_homotopicInZero (extendedDifferential_monochromeCycle hD a) hz
  · exact hg'.of_homotopicInZero (monochromeFunctional_differential hD' a) hz

variable (N) in
/-- The sided power of the degree, as a property. -/
def sidedNormal (side : Bool) : MapProperty N := fun _ _ _ _ e f => IsSidedNormal side e f

variable (N) in
/-- The sided power of the degree, of a map between diagrams without crossings in the disc. -/
def flatPower (side : Bool) : MapProperty N := fun D D' _ m e f =>
  D.numCrossings = m ∧ D'.numCrossings = m ∧ IsSidedNormal side e f

end FloerLinks.LocalMaps

end
