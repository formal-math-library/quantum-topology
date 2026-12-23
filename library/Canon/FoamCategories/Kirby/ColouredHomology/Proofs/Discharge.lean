/-
Cabling functors for Khovanov–Rozansky algebras.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Handle.DottedShell
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.HandleValue
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Circle
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Existence
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Neck

/-!
# Cabling functors for Khovanov–Rozansky algebras

An algebra of `gl₂` Khovanov–Rozansky homology over a field of characteristic zero gives the
standard handle the value of two dots; with the circle and neck relations of parallels, cabling
functors exist along all tubes of space.

## Main results

* `FoamCat.KirbyColour.exists_isCablingFunctor_isKhRTwo`: cabling functors.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set

noncomputable section

namespace FoamCat.KirbyColour

variable {k : Type} [Field k] [CharZero k] {A : Lasagna.Theory.{0} k 2}

/-- **Cabling functors exist** along every tube of space. -/
theorem exists_isCablingFunctor_isKhRTwo (hA : A.IsKhRTwo)
    {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (T : Knot.Tube L)
    (d : (Fin n → ZMod 2) → ℤ × ℤ) :
    ∃ Φ : MultilinearFunctor k n, IsCablingFunctor A T Φ d := by
  obtain ⟨x, hx, hcap⟩ := exists_isHandleValue hA
  exact exists_isCablingFunctor_of_relations T A x hA
    (fun _ a => exists_handledShell_dot A (hA.ignoresFraming _) x 2 hcap a)
    (fun hj hm => deathMap_comp_birthMap hA hx hj hm)
    (fun hj hm h₀ h₁ => parallelDot_add_eq A T hA hx hj hm h₀ h₁) d

end FoamCat.KirbyColour

end
