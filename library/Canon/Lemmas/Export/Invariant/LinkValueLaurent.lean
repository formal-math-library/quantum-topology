/-
The quantum invariant of a coloured framed link as an integral Laurent polynomial.
-/
import Canon.Lemmas.QuantumInvariant.HighestWeightLattice
import Canon.Lemmas.QuantumInvariant.LinkValueExists
import Canon.Lemmas.QuantumInvariant.ClassicalLimitEval
import Canon.Lemmas.QuantumInvariant.Sl2ClassicalLimit
import Canon.QuantumInvariant.WRT

/-!
# Values of the quantum link invariant at a complex parameter

Over `ℂ(s)` the quantum invariant of a framed link coloured by highest weight modules, for any
Cartan datum of finite type, is a Laurent polynomial in `s` with integer coefficients. So it can
be specialised at every nonzero complex number.

## Main results

* `Export.LinkValueLaurent.braidValue_mem_laurentRing`: the state sum of a braid word.
* `Export.LinkValueLaurent.isLinkValue_mem_laurentRing`: every value is a Laurent polynomial.
-/

noncomputable section

open scoped Manifold
open QuantumGroup QuantumInvariant QuantumInvariant.IsLinkValue WRT.Lie

namespace Export

namespace LinkValueLaurent

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- The state sum of a closed braid, coloured with Laurent polynomial coefficients, is a Laurent
polynomial in the variable. -/
theorem braidValue_mem_laurentRing {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
      Matrix ι ι (RatFunc ℂ)}
    {col : ι → I → ℤ} (hρ : IsHighestWeightSum C ratParam ρ col)
    {w₀ : List I} (hw₀ : C.IsLongestWord w₀) {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (ω : ReshetikhinTuraev.Component w → (I → ℤ) → RatFunc ℂ)
    (hω : ∀ k μ, ω k μ ∈ laurentRing ℂ) :
    braidValue C ratParam ρ col (braiding C ratParam ρ ρ w₀) w ω ∈ laurentRing ℂ := by
  have hC : C.IsFiniteType := CartanDatum.IsLongestWord.isFiniteType C hw₀
  have hA : ∀ μ ν : I → ℤ,
      (((ratParam : (RatFunc ℂ)ˣ) ^ C.scaledWeightForm μ ν : (RatFunc ℂ)ˣ) : RatFunc ℂ) ∈
        (algebraMap ↥(laurentRing ℂ) (RatFunc ℂ)).range := fun μ ν =>
    ⟨⟨_, zpow_mem_laurentRing (C.scaledWeightForm μ ν)⟩, by
      rw [Units.val_zpow_eq_zpow_val]; rfl⟩
  obtain ⟨a, ha⟩ := braidValue_mem_range (A := ↥(laurentRing ℂ)) Subtype.val_injective hC
    (pow_index_pow_ne_one C ratParam hC not_isOfFinOrder_ratFuncX) hA hρ.1
    (fun a => (hρ.2 a).1) (fun a => (hρ.2 a).2) hw₀ w ω fun k μ => ⟨⟨_, hω k μ⟩, rfl⟩
  exact ha ▸ a.2

variable {m : ℕ} {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {wt : Fin m → I → ℤ}

/-- Every value over `ℂ(s)` of the invariant of a coloured framed link is a Laurent polynomial. -/
theorem isLinkValue_mem_laurentRing {x : RatFunc ℂ} (hx : IsLinkValue C ratParam L wt x) :
    x ∈ laurentRing ℂ := by
  obtain ⟨-, n, w, e, -, N, ρ, col, hρ, -, w₀, hw₀, rfl⟩ := hx
  exact braidValue_mem_laurentRing hρ hw₀ w _ fun k μ => by
    split_ifs
    exacts [Subring.one_mem _, Subring.zero_mem _]

end LinkValueLaurent

end Export

end
