/-
The chord between two strands in degree one of `Ž(T)` and the linking number.
-/
import Canon.Aarhus.Proofs.FramingLift
import Canon.Lemmas.Kontsevich.LinkingCoefficient
import Mathlib.Geometry.Manifold.Sheaf.Basic

/-!
# Degree one of `Ž(T)` gives the linking numbers

The coefficient of a chord between two circles in degree one of the Kontsevich integral of a link
is their linking number (`Aarhus.feetValue_toFramed_finalIntegral_one`).  The connected sums with
`exp (wΘ/2)` and `ν` keep this coefficient, so by the framing lift it is the coefficient of the
chord between the two strands in `Ž(T)`.

## Main results

* `Aarhus.feetValue_modifiedIntegral_one`: degree one of the modified integral of a link.
* `Aarhus.chordCount_checkedStringLinkIntegral_one`: degree one of `Ž(T)`.
-/

open scoped Manifold

noncomputable section

open Jacobi Finset

namespace Aarhus

open Kontsevich Kontsevich.stringLinkIntegral StrandChord StrandChord.CompletedChordAlgebra
open GradedCompletion (component)

variable {m : ℕ}

/-- The coefficient of a chord between two circles in degree one of the modified framed integral
of a Morse link is their linking number. -/
theorem feetValue_modifiedIntegral_one
    {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (hL : L.toLink.IsMorse)
    {a b : Fin m} (hab : a ≠ b) :
    ChordDiagram.feetValue ℂ (crossValue a b) (LMO.modifiedIntegral L 1 : ChordDiagram.Space ℂ m)
      = (L.toLink.linkingNumber a b : ℂ) := by
  obtain ⟨h0, h1⟩ := feetValue_toFramed_finalIntegral_one L hab
  have hexp : ∀ i, ((framedIntegral.expTheta ((L.framing i : ℂ) / 2)) 0
      : ChordDiagram.Space ℂ 1) = 1 := fun i => by
    change ((((L.framing i : ℂ) / 2) ^ 0 / ((0 : ℕ).factorial : ℂ))) • _ ^ 0 = (1 : _)
    rw [pow_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul]
  have hnu : (LMO.modifiedIntegral.nu 0 : ChordDiagram.Space ℂ 1) = 1 :=
    inverse_framedIntegral_hump_apply_zero
  obtain ⟨g0, g1⟩ := ChordDiagram.feetValue_foldr_connectedSum_one ℂ
    (crossValue_eq_zero_of_only hab) hexp h0 (List.finRange m)
  obtain ⟨-, e1⟩ := ChordDiagram.feetValue_foldr_connectedSum_one ℂ
    (crossValue_eq_zero_of_only hab) (fun _ : Fin m => hnu) g0 (List.finRange m)
  rw [FurtherNotions.ModifiedIntegral.eq_foldr_of_isMorse hL, finalFramedIntegral_eq_foldr_toFramed,
    ← finalIntegral_of_isMorse hL, e1, g1, h1]

/-- The functionals of the numbers of legs and of feet agree on pairs. -/
theorem legCount_of_mem_closurePairs (g : (Fin m → ℕ) → ℂ) {x X}
    (h : (x, X) ∈ closurePairs m) :
    TangleSpace.legCount ℂ (fun _ : Fin m => SiteKind.interval) g x
      = ChordDiagram.feetValue ℂ g X := by
  refine closurePairs_induction (P := fun x X =>
    TangleSpace.legCount ℂ (fun _ : Fin m => SiteKind.interval) g x
      = ChordDiagram.feetValue ℂ g X) ?_ ?_ ?_ ?_ h
  · rw [map_zero, map_zero]
  · intro x X y Y hx hy
    rw [map_add, map_add, hx, hy]
  · intro r x X hx
    rw [map_smul, map_smul, hx]
  · intro D hV c hc
    rw [TangleSpace.legCount_of, if_pos Fintype.card_eq_zero,
      ChordDiagram.feetValue_ofWords ℂ g (isCode_map_legs D hc)]
    exact congrArg g (funext fun i => List.length_map _).symm

/-- **Degree one gives the linking matrix**: the coefficient of the chord between two strands in
degree one of `Ž(T)` is the entry of the linking matrix of the closed link. -/
theorem chordCount_checkedStringLinkIntegral_one {T : TangleB m 0}
    {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (hL : L.toLink.IsMorse)
    (h : IsReducedClosure T L.toLink) {a b : Fin m} (hab : a ≠ b) :
    TangleSpace.chordCount ℂ (fun _ : Fin m => SiteKind.interval) a b
        (component _ 1 (checkedStringLinkIntegral T L.framing))
      = ((L.toSphere.toLink.linkingMatrix L.framing a b : ℤ) : ℂ) := by
  rw [show L.toSphere.toLink.linkingMatrix L.framing a b = L.toLink.linkingNumber a b from
    (Knot.Link.linkingMatrix_apply_of_ne _ _ hab).trans
      (Knot.Link.sphereLinkingNumber_toSphere L.toLink a b),
    ← feetValue_modifiedIntegral_one hL hab]
  exact legCount_of_mem_closurePairs (crossValue a b)
    (mk_checkedStringLinkIntegral_mem_closurePairs hL h 1)

end Aarhus

end
