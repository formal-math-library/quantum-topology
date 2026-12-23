/-
The ranks of the periodic domains of the vertices at one pair.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.VertexDomains
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Noetherian.Basic

/-!
# The ranks of the periodic domains at one pair

The periodic domains without twist are the same in both resolutions of a pair, and the twist maps
the others to the integers.  So the resolution with more periodic domains has one with a twist and
the other none.

## Main results

* `FloerAnalysis.Gadget.exists_twist_of_finrank_lt`: the dichotomy.
-/

open Finset Function HeegaardFloer Module

namespace FloerAnalysis.Gadget

variable {m : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {P : Finset (Fin m × ZMod 4)}

/-- **The resolution with more periodic domains has one with a twist, the other none.** -/
theorem exists_twist_of_finrank_lt {a b : Fin 1 → Fin m} {s t : Fin 1 → Bool}
    (hlt : finrank ℤ (periodicDomains edge P a b s) <
      finrank ℤ (periodicDomains edge P a b t)) :
    (∃ q c, IsVertexDomain edge P a b t q ∅ ∅ c ∧ c 0 ≠ 0) ∧
      ∀ q c, IsVertexDomain edge P a b s q ∅ ∅ c → c 0 = 0 := by
  let π : ∀ u : Fin 1 → Bool, periodicDomains edge P a b u →ₗ[ℤ] ℤ := fun u =>
    ((LinearMap.proj 0).comp (LinearMap.snd ℤ _ (Fin 1 → ℤ))).comp
      (periodicDomains edge P a b u).subtype
  have hπ : ∀ u (p : periodicDomains edge P a b u), π u p = p.1.2 0 := fun u p => rfl
  have swap : ∀ {u v : Fin 1 → Bool} {p : (Fin m × ZMod 4 → ℤ) × (Fin 1 → ℤ)},
      p ∈ periodicDomains edge P a b u → p.2 0 = 0 → p ∈ periodicDomains edge P a b v :=
    fun {u v p} hp h0 => ⟨hp.1, fun j => by
      rw [Subsingleton.elim j 0, hp.2, h0, mul_zero, mul_zero]⟩
  have hker : finrank ℤ (LinearMap.ker (π t)) ≤ finrank ℤ (LinearMap.ker (π s)) :=
    LinearMap.finrank_le_finrank_of_injective
      (f := { toFun := fun p => ⟨⟨p.1.1, swap p.1.2 ((hπ t p.1).symm.trans p.2)⟩,
                (hπ s _).trans ((hπ t p.1).symm.trans p.2)⟩
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl })
      fun p q h => Subtype.ext (Subtype.ext (congrArg (fun z => z.1.1) h :))
  have hdim : ∀ u, finrank ℤ (LinearMap.range (π u)) + finrank ℤ (LinearMap.ker (π u)) =
      finrank ℤ (periodicDomains edge P a b u) := fun u => by
    rw [← (π u).quotKerEquivRange.finrank_eq, Submodule.finrank_quotient_add_finrank]
  have hle : finrank ℤ (LinearMap.range (π t)) ≤ 1 :=
    (Submodule.finrank_le _).trans_eq (finrank_self ℤ)
  have h1 := hdim s
  have h2 := hdim t
  refine ⟨?_, fun q c hq => ?_⟩
  · by_contra hne
    push Not at hne
    have h0 : π t = 0 := LinearMap.ext fun p => (hπ t p).trans (hne _ _ p.2)
    rw [h0, LinearMap.range_zero, finrank_bot] at h2
    rw [h0] at hker
    omega
  · by_contra hc
    have hne : LinearMap.range (π s) ≠ ⊥ := fun hbot =>
      hc ((Submodule.mem_bot ℤ).1 (hbot ▸ ⟨⟨(q, c), hq⟩, rfl⟩))
    have : 0 < finrank ℤ (LinearMap.range (π s)) :=
      Module.finrank_pos_iff.2 ((Submodule.nontrivial_iff_ne_bot).2 hne)
    omega

end FloerAnalysis.Gadget
