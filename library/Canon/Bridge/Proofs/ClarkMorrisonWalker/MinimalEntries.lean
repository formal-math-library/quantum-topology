/-
Minimal entries inside a diagram, read on relabelled codes.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ReversedMinimal
import Canon.Lemmas.ClarkMorrisonWalker.MoveThreeNormal

/-!
# Minimal entries inside a diagram and between the copies

Where the allowed multiples of surfaces between two copies of states are those of the surfaces
with minimal seams by coefficients that a minimal entry allows, up to the signs of the
relabellings, the entries between the copies are entries of the other kind, also upside down.

## Main results

* `ClarkMorrisonWalker.isMinimalEntry_of_isEntryOf`;
* `ClarkMorrisonWalker.isMinimalEntry_of_isReverseEntryOf`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open scoped Classical

namespace ClarkMorrisonWalker

open BarNatan BarNatan.ArcDiagram BarNatan.OrientedPlanarArcCode CategoryTheory
open Canon.ClarkMorrisonWalker (EndPoint IsMinimalSeamSurface StateHom dottedMap dottedMap_zero
  disorientedSmoothing)
open Canon.ClarkMorrisonWalker.Triangle (IsEntryOf IsReverseEntryOf)

/-- A sign squared. -/
theorem intCast_mul_mul_self {R : Type} [CommRing R] {z : ℤ} (h : z * z = 1) (k : R) :
    (z : R) * ((z : R) * k) = k := by
  rw [← mul_assoc, ← Int.cast_mul, h, Int.cast_one, one_mul]

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) []}
  {L L' : OrientedTangleDiagram s₀} {φ : L.DartTransfer L'}
  {T : ∀ j, OrientedTangleDiagram (ss j)}
  {m : ℕ} {J : D.PieceRegion (withActive L T) → Fin m}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T)}
  {hJ : D.IsRegionGluing (withActive L T) J}
  {m' : ℕ} {J' : D.PieceRegion (withActive L' T) → Fin m'}
  {ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T)}
  {hJ' : D.IsRegionGluing (withActive L' T) J'}
  {P Q : Canon.LinkDiagram} {M : (D.composite (withActive L T) J ν hJ).linkCode.Relabelling P}
  {N : (D.composite (withActive L' T) J' ν' hJ').linkCode.Relabelling Q}
  {e : Fin P.numCrossings → Fin Q.numCrossings} {K : Set (Fin P.numCrossings)}
  {join : EndPoint P Q → EndPoint P Q → Prop}
  (hG : IsHoleCopy D φ T J ν hJ J' ν' hJ' M N e K join) (h0 : L.arcs.loops = 0)
  (hend : ∀ q, ∃ x, L.arcs.pair (Sum.inl q) = Sum.inr x)
  {a : (D.composite (withActive L T) J ν hJ).State}
  {a' : (D.composite (withActive L' T) J' ν' hJ').State}
  {R : Type} [CommRing R] {ω : Rˣ}
  {allowed : R → Canon.ClarkMorrisonWalker.DisorientedSurface
    (disorientedSmoothing P (imageState M a))
    (disorientedSmoothing Q (imageState N a')) → Prop}

include hG h0 hend

section Forward

variable {step : L.State → L'.State → R → Prop}
  (hall : ∀ k f, allowed k f ↔ (AgreesOutside L L' T a a' ∧
      step (holeState L T a) (holeState L' T a') ((copySign M N a a' : R) * k)) ∧
    IsMinimalSeamSurface e K join (imageState M a) (imageState N a') f)
include hall

/-- **An entry between the copies is a minimal entry inside the diagram.** -/
theorem isMinimalEntry_of_isEntryOf {x : StateHom R ω (imageState M a) (imageState N a')}
    (hx : IsEntryOf R ω allowed x) :
    IsRuledMultiple D T J ν hJ J' ν' hJ' step a a'
      ((relabelledHom R ω M N a a').symm (dottedMap x)) := by
  rcases hx with ⟨k, f, hkf, hu, rfl⟩ | ⟨hno, rfl⟩
  · obtain ⟨⟨hout, hk⟩, hf⟩ := (hall k f).1 hkf
    obtain ⟨mate, hs, hp, he, hval⟩ := exists_of_isMinimalSeamSurface hG h0 hend hout hf
    refine .inl ⟨_, _, ⟨hk, hout, mate, ⟨hs, hp, he⟩, hp, rfl⟩,
      (relabelledHom R ω M N a a').symm_apply_eq.2 ?_⟩
    rw [hval _ hu, intCast_mul_mul_self (copySign_mul_self M N a a')]
  · refine .inr ⟨fun k y hk' => ?_, by rw [dottedMap_zero, map_zero]⟩
    obtain ⟨hk, hout, mate, ⟨hs, hp, he⟩, hp', rfl⟩ := hk'
    obtain ⟨f, hf, -⟩ := exists_isMinimalSeamSurface hG hp h0 hend hout hs he
    exact hno ((copySign M N a a' : R) * k) f ((hall _ f).2
      ⟨⟨hout, by rwa [intCast_mul_mul_self (copySign_mul_self M N a a')]⟩, hf⟩)

end Forward

section Reverse

variable {step : L'.State → L.State → R → Prop}
  (hall : ∀ k f, allowed k f ↔ (AgreesOutside L L' T a a' ∧
      step (holeState L' T a') (holeState L T a) ((copySign M N a a' : R) * k)) ∧
    IsMinimalSeamSurface e K join (imageState M a) (imageState N a') f)
include hall

/-- **An entry upside down between the copies is a minimal entry backwards.** -/
theorem isMinimalEntry_of_isReverseEntryOf {x : StateHom R ω (imageState N a') (imageState M a)}
    (hx : IsReverseEntryOf R ω allowed x) :
    IsRuledMultiple D T J' ν' hJ' J ν hJ step a' a
      ((relabelledHom R ω N M a' a).symm (dottedMap x)) := by
  rcases hx with ⟨k, f, hkf, hu, rfl⟩ | ⟨hno, rfl⟩
  · obtain ⟨⟨hout, hk⟩, hf⟩ := (hall k f).1 hkf
    obtain ⟨mate, hs, hp, he, hval⟩ :=
      exists_of_isMinimalSeamSurface_reverse hG h0 hend (fun y => (hout y).symm) hf
    refine .inl ⟨_, _, ⟨hk, fun y => (hout y).symm, mate, ⟨hs, hp, he⟩, hp, rfl⟩,
      (relabelledHom R ω N M a' a).symm_apply_eq.2 ?_⟩
    rw [hval _ hu, intCast_mul_mul_self (copySign_mul_self M N a a')]
  · refine .inr ⟨fun k y hk' => ?_, by rw [dottedMap_zero, map_zero]⟩
    obtain ⟨hk, hout, mate, ⟨hs, hp, he⟩, hp', rfl⟩ := hk'
    obtain ⟨f, hf, -⟩ := exists_isMinimalSeamSurface_reverse hG h0 hend hp hout hs he
    exact hno ((copySign M N a a' : R) * k) f ((hall _ f).2
      ⟨⟨fun y => (hout y).symm, by rwa [intCast_mul_mul_self (copySign_mul_self M N a a')]⟩, hf⟩)

end Reverse

end ClarkMorrisonWalker

end
