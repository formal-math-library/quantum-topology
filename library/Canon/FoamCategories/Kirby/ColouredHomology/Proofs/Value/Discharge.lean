/-
Kirby-coloured homology as sums of cabled homologies, in gl₂ homology.
-/
import Canon.Bridge.Proofs.Lasagna.CableBraid.Assembly.Factorisation
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Discharge
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Value.Assembly
import Canon.FoamCategories.Kirby.LasagnaModule.Proofs.Cables.Halves
import Canon.Lasagna.SphereProduct.Proofs.Shapes.SweptFields

/-!
# The value of Kirby-coloured `gl₂` homology

Given the value of the standard handle, the operators of the parallels are those of a cabling
functor.  So the value at the halves of a parity is the cabled homology at its class, and
Kirby-coloured homology is their sum.

## Main results

* `FoamCat.KirbyColour.hasCabledValue_of`: the value.
-/

noncomputable section

open Lasagna
open scoped Manifold

namespace FoamCat.KirbyColour

variable {k : Type} [Field k] [CharZero k] {n : ℕ} {A : Theory.{0} k 2}

/-- **Kirby-coloured homology is the sum over parities of cabled homologies**, given the value of
the standard handle. -/
theorem hasCabledValue_of (hA : A.IsKhRTwo) (hcap : ∃ x, A.IsDot x ∧ IsHandleValue A x)
    (d : (Fin n → ZMod 2) → ℤ × ℤ)
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    HasCabledValue A L d := by
  obtain ⟨x, hx, hv⟩ := hcap
  exact hasCabledValue_of_halves A L d fun K T Φ hΦ Ψ hΨ a p =>
    nonempty_halves_equiv_cabledPiece hA
      (fun q => hA.factorsThroughSymmetricGroups T.toSphere q)
      (Theory.ignoresSweptFields_of_ignoresFraming hA.ignoresFraming T.toSphere)
      (hasUniqueGeneratorShells_of_cap hA hv T) hx
      (fun _ b => exists_handledShell_dot A (hA.ignoresFraming _) x 2 hv b) hΦ hΨ a p

end FoamCat.KirbyColour

end
