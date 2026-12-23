/-
Proof that a split strand framed by a sign keeps the surgery class of a framed closure.
-/
import Canon.Bridge.Proofs.Export.FiniteType.ClosureSurgery.Inclusion
import Canon.Bridge.Proofs.Export.FiniteType.FramedClosure
import Canon.Bridge.Proofs.Export.FiniteType.StrandLoops
import Canon.Export.FiniteType.FramedClosureStrandInclusion.Statements

/-!
# Blowing up a framed braid: proof
-/

open scoped Manifold
open Metric (sphere)

namespace Export

open Braid

/-- A split strand framed `±1` keeps the Kirby class of a framed closure.

Route: the new strand closes to a circle that bounds a disc away from the rest, so it is a blow-up
(`Export.ClosureSurgery.presented_inclusion`, from the older proof of `closureClass_inclusion`, here
for all closed oriented manifolds); links that present the same manifolds are Kirby equivalent by
Kirby's theorem (`Export.kirbyEquivalent_of_presented_eq`). -/
theorem framedBraidClosure_strandInclusion_proved {n : ℕ} (β : BraidGroup n) (φ : Fin n → ℤ)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    (∀ (m m' : ℕ) (g : Fin n → Fin m) (g' : Fin (n + 1) → Fin m')
        (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
        (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m'),
      (IsBraidClosureThrough β g L.toLink ∧
         ∀ p, L.framing (g p) = φ p) →
        (IsBraidClosureThrough (strandInclusion n β) g' L'.toLink ∧
           ∀ p, L'.framing (g' p) = (Fin.snoc φ ε : Fin (n + 1) → ℤ) p) →
          Kirby.Equivalent L' L) ∧
      ∀ M : BordismB.ClosedOrientedManifold 3,
        (∃ (m' : ℕ) (g' : Fin (n + 1) → Fin m')
            (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m'),
          (IsBraidClosureThrough (strandInclusion n β) g' L'.toLink ∧
             ∀ p, L'.framing (g' p) = (Fin.snoc φ ε : Fin (n + 1) → ℤ) p) ∧
            Kirby.IsSurgery L' M.carrier M.orientation) ↔
          ∃ (m : ℕ) (g : Fin n → Fin m)
            (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
            (IsBraidClosureThrough β g L.toLink ∧
               ∀ p, L.framing (g p) = φ p) ∧ Kirby.IsSurgery L M.carrier M.orientation := by
  have h : ClosureSurgery.presented (Bridge.Braid.groupEquiv (n + 1) (strandInclusion n β))
      (Fin.snoc φ ε) = ClosureSurgery.presented (Bridge.Braid.groupEquiv n β) φ := by
    rw [strandInclusion, groupEquiv_inclSucc]
    exact ClosureSurgery.presented_inclusion _ φ hε
  exact ⟨fun _ _ _ _ _ _ hL hL' => kirbyEquivalent_of_presented_eq hL' hL h, fun M => by
    rw [exists_isFramedBraidClosure_isSurgery_iff, exists_isFramedBraidClosure_isSurgery_iff, h]⟩

end Export
