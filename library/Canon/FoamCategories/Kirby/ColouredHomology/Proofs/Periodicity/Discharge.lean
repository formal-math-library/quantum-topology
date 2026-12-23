/-
Periodicity of cabled homology for Khovanov–Rozansky algebras.
-/
import Canon.Bridge.Proofs.Lasagna.CableBraid.Assembly.Factorisation
import Canon.Bridge.Proofs.Lasagna.Flips.Turns
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.HandleValue
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Periodicity.Assembly
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Periodicity.SaddleLocal.Discharge

/-!
# Periodicity of cabled homology for Khovanov–Rozansky algebras

An algebra of `gl₂` Khovanov–Rozansky homology over a field of characteristic zero ignores
framings, its braids act on cables through permutations, its parallels satisfy the neck relation
and it has turns, so its cabled homology is periodic.

## Main results

* `FoamCat.KirbyColour.hasPeriodicity_isKhRTwo`: periodicity.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set

noncomputable section

namespace FoamCat.KirbyColour

variable {k : Type} [Field k] [CharZero k] {A : Lasagna.Theory.{0} k 2}

/-- **The cabled homology is periodic modulo `2`.** -/
theorem hasPeriodicity_isKhRTwo (hA : A.IsKhRTwo)
    {n : ℕ} (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    HasPeriodicity A L := by
  obtain ⟨x₀, hx₀, hcap⟩ := exists_isHandleValue hA
  refine hasPeriodicity_of hA L (fun T l => hA.factorsThroughSymmetricGroups T l)
    (fun T x hx => hA.hasSaddleRelation hx T)
    fun _ hT _ hx => hA.hasTurns ⟨x₀, hx₀, hcap⟩ L hT hx

end FoamCat.KirbyColour

end
