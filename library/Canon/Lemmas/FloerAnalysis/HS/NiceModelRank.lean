/-
The homology of the nice model is as large as the number of generators of the original one.
-/
import Canon.Lemmas.FloerAnalysis.HS.NiceModelProduct
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The rank of the nice model

Modulo boundaries the core has four independent cycles, one in the top degree, two in the middle
one and one in the bottom one, so with `n` thin pairs the nice model has `2 ^ (n + 2)`.  A complex
on so few generators that is homotopy equivalent to it therefore has zero differential: its
generators are all cycles, the top one among them.

## Main results

* `FloerAnalysis.NiceModel.eq_zero_of_homotopyInverse`: the zero differential.
-/

open Finsupp

namespace FloerAnalysis.NiceModel

/-- Four cycles of the core, by their supports. -/
def cycleSupport : Fin 4 → Finset Gen :=
  ![{genPF true true, genQE false true}, {genQE true true},
    {genPF false true, genQE false false}, {genPF false false}]

/-- Four functionals that kill the boundaries of the core, by their supports. -/
def dualSupport : Fin 4 → Finset Gen :=
  ![{genPF true true}, {genQE true true, genPF true false}, {genQE false false},
    {genPF false false, genQE true false}]

set_option maxRecDepth 100000 in
/-- The supports give cycles and functionals that kill boundaries, dual to one another. -/
theorem cycle_dual_spec :
    (∀ a g, ∑ h ∈ cycleSupport a, matrix h g = 0) ∧ (∀ b g, ∑ h ∈ dualSupport b, matrix g h = 0) ∧
      ∀ a b, (((cycleSupport a ∩ dualSupport b).card : ℕ) : ZMod 2) = if a = b then 1 else 0 := by
  simp only [ncard_indexOne]
  decide +kernel

variable {ι : Type*} [Fintype ι]
  {D : (Gen × (ι → Bool) →₀ ZMod 2) →ₗ[ZMod 2] (Gen × (ι → Bool) →₀ ZMod 2)}
  (hD : ∀ x y, D (single x 1) y = if x.2 = y.2 then matrix x.1 y.1 else 0)
include hD

/-- A map into a complex on `2 ^ (n + 2)` generators that commutes with the differentials and
is a homotopy inverse on one side of a map back from it forces the differential to be zero. -/
theorem eq_zero_of_homotopyInverse {G' : Type*} [Fintype G']
    (hcard : Fintype.card G' = 2 ^ (Fintype.card ι + 2))
    {d' : (G' →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)}
    (f : (Gen × (ι → Bool) →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2))
    (g : (G' →₀ ZMod 2) →ₗ[ZMod 2] (Gen × (ι → Bool) →₀ ZMod 2))
    (k : (Gen × (ι → Bool) →₀ ZMod 2) →ₗ[ZMod 2] (Gen × (ι → Bool) →₀ ZMod 2))
    (hfd : f ∘ₗ D = d' ∘ₗ f) (hk : D ∘ₗ k + k ∘ₗ D = g ∘ₗ f - LinearMap.id) : d' = 0 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨hcyc, hdual, hpair⟩ := cycle_dual_spec
  let z : Fin 4 × (ι → Bool) → (Gen × (ι → Bool) →₀ ZMod 2) := fun p =>
    ∑ e ∈ cycleSupport p.1, single (e, p.2) 1
  let L : (Gen × (ι → Bool) →₀ ZMod 2) →ₗ[ZMod 2] (Fin 4 × (ι → Bool) → ZMod 2) :=
    LinearMap.pi fun p => ∑ e ∈ dualSupport p.1, Finsupp.lapply (e, p.2)
  have hz : ∀ p, D (z p) = 0 := fun p => by
    ext ⟨e, t⟩
    simp only [z, map_sum, Finsupp.finsetSum_apply, hD, Finsupp.coe_zero, Pi.zero_apply]
    by_cases ht : p.2 = t
    · simp only [ht, if_true]
      exact hcyc p.1 e
    · simp [ht]
  have hL : ∀ v, L (D v) = 0 := fun v => funext fun p => by
    simp only [L, LinearMap.pi_apply, LinearMap.coe_sum, Finset.sum_apply, Finsupp.lapply_apply,
      Pi.zero_apply]
    exact functional_comp_eq_zero hD (dualSupport p.1) p.2 (hdual p.1) v
  have hLz : ∀ p, L (z p) = Pi.single p 1 := fun p => funext fun q => by
    simp only [L, z, LinearMap.pi_apply, LinearMap.coe_sum, Finset.sum_apply, Finsupp.lapply_apply,
      Finsupp.finsetSum_apply, Pi.single_apply]
    obtain ⟨a, s⟩ := p
    obtain ⟨b, t⟩ := q
    by_cases hst : s = t
    · subst hst
      simp only [Finsupp.single_apply, Prod.mk.injEq, and_true]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, eq_comm (a := b)]
      rw [← hpair a b, Finset.sum_boole]
      congr 2
    · simp [Ne.symm hst, Prod.ext_iff]
  have hLg : ∀ p, L (g (f (z p))) = Pi.single p 1 := fun p => by
    have h1 := congrArg L (LinearMap.congr_fun hk (z p))
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      hz, map_zero, add_zero, map_sub, hL] at h1
    rw [← hLz p]
    exact sub_eq_zero.1 h1.symm
  have hind : LinearIndependent (ZMod 2) fun p => f (z p) := by
    refine LinearIndependent.of_comp (L ∘ₗ g) ?_
    have he : (⇑(L ∘ₗ g) ∘ fun p => f (z p)) = fun p => Pi.single p (1 : ZMod 2) := funext hLg
    rw [he]
    exact Pi.linearIndependent_single_one _ _
  have hspan : Submodule.span (ZMod 2) (Set.range fun p => f (z p)) = ⊤ := by
    refine hind.span_eq_top_of_card_eq_finrank' ?_
    rw [Module.finrank_finsupp_self, hcard, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_bool]
    ring
  refine LinearMap.ext_on_range hspan fun p => ?_
  rw [LinearMap.zero_apply, ← LinearMap.comp_apply, ← hfd, LinearMap.comp_apply, hz, map_zero]

end FloerAnalysis.NiceModel
