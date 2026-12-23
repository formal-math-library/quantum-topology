/-
The homology over the integers of the nice model with given signs is free.
-/
import Canon.Lemmas.FloerApplications.Signs.Nice.Cycle
import Canon.Lemmas.FloerApplications.Signs.Nice.ZeroDifferential
import Mathlib.LinearAlgebra.Projection

/-!
# The free homology of the nice model

Let the differential of the nice model over the integers have signs that are opposite on two
domains between the same generators, and let the cycles modulo two of the core lift to cycles.
The boundaries of the two top generators of each position have a single entry, a unit, on two
other generators, so all boundaries are a direct summand and the homology is free, of rank
`2 ^ (n + 2)` for `n` thin pairs.

## Main results

* `FarFloer.Signs.free_niceHomology`: the homology.
-/

open Finsupp FloerAnalysis.NiceModel

namespace FarFloer.Signs

set_option maxRecDepth 100000 in
/-- The domains from the top generators to two others. -/
theorem indexOne_top : ∀ b b' : Bool,
    indexOne (genPF true b) (bif b' then genQE true true else genPF false false) =
      if b = b' then {bif b then ⟨0, 0, 0, 0, 0, 1, 0⟩ else ⟨1, 0, 0, 0, 0, 0, 0⟩} else ∅ := by
  simp only [indexOne_eq]
  decide +kernel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The homology of the nice model with given signs** is free of rank `2 ^ (n + 2)`. -/
theorem free_niceHomology
    {σ : Gen × (ι → Bool) → Gen × (ι → Bool) → Coeff × (ι → ℤ × ℤ) → ℤˣ}
    (hbigons : ∀ x y c c', IsIndexOne x y c → IsIndexOne x y c' → c ≠ c' → σ x y c = -σ x y c')
    {D : (Gen × (ι → Bool) →₀ ℤ) →ₗ[ℤ] (Gen × (ι → Bool) →₀ ℤ)}
    (hD : ∀ x y, D (single x 1) y = niceEntry σ x y)
    (hcycle : ∀ (r : ι → Bool) (i : Fin 4), ∃ co : Gen → ℤ,
      (∀ g, (co g : ZMod 2) = if g ∈ cycleSupport i then 1 else 0) ∧
        D (∑ g, single (g, r) (co g)) = 0)
    (hsq : D ∘ₗ D = 0) :
    Module.Free ℤ (LinearMap.ker D ⧸ (LinearMap.range D).submoduleOf (LinearMap.ker D)) ∧
      Module.finrank ℤ (LinearMap.ker D ⧸ (LinearMap.range D).submoduleOf (LinearMap.ker D)) =
        2 ^ (Fintype.card ι + 2) := by
  have hker := le_finrank_ker (fun x y => by rw [hD, cast_niceEntry]) hcycle hsq
  let bot : Bool → Gen := fun b => bif b then genQE true true else genPF false false
  let u : Bool × (ι → Bool) → ℤˣ := fun p => σ (genPF true p.1, p.2) (bot p.1, p.2)
    (bif p.1 then ⟨0, 0, 0, 0, 0, 1, 0⟩ else ⟨1, 0, 0, 0, 0, 0, 0⟩, 0)
  have hu : ∀ p q : Bool × (ι → Bool),
      D (single (genPF true p.1, p.2) 1) (bot q.1, q.2) = if p = q then (u p : ℤ) else 0 := by
    rintro ⟨b, s⟩ ⟨b', s'⟩
    rw [hD]
    rcases eq_or_ne s s' with rfl | hs
    · rw [niceEntry_core, indexOne_top]
      rcases eq_or_ne b b' with rfl | hb
      · simp [u]
      · simp [hb]
    · rw [niceEntry_eq_zero hbigons _ _ hs, if_neg fun h => hs (congrArg Prod.snd h)]
  let π : (Gen × (ι → Bool) →₀ ℤ) →ₗ[ℤ] (Bool × (ι → Bool) → ℤ) :=
    LinearMap.pi fun p => Finsupp.lapply (bot p.1, p.2)
  let r : (Bool × (ι → Bool) → ℤ) → (Gen × (ι → Bool) →₀ ℤ) := fun f =>
    ∑ p, (f p * u p : ℤ) • D (single (genPF true p.1, p.2) 1)
  have hr : ∀ f, π (r f) = f := fun f => funext fun q => by
    simp [π, r, hu, mul_assoc]
  have hrange : ∀ f, r f ∈ LinearMap.range D := fun f =>
    Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (LinearMap.mem_range_self D _)
  have hrank := Submodule.finrank_quotient_add_finrank (LinearMap.ker D)
  rw [(LinearMap.quotKerEquivRange D).finrank_eq] at hrank
  -- no boundary but zero is in the kernel of `π`
  let π' := π.domRestrict (LinearMap.range D)
  have hrank' := Submodule.finrank_quotient_add_finrank (LinearMap.ker π')
  rw [(LinearMap.quotKerEquivRange π').finrank_eq, LinearMap.range_eq_top.2 fun f =>
    ⟨⟨r f, hrange f⟩, hr f⟩, finrank_top] at hrank'
  simp only [Module.finrank_finsupp_self, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_fun] at hrank hrank'
  have hinj : LinearMap.ker π' = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
  have hcompl : IsCompl ((LinearMap.range D).submoduleOf (LinearMap.ker D))
      ((LinearMap.ker π).submoduleOf (LinearMap.ker D)) := by
    refine ⟨Submodule.disjoint_def.2 fun z hz hz' => Subtype.ext ?_,
      codisjoint_iff.2 (eq_top_iff.2 fun z _ => Submodule.mem_sup.2 ?_)⟩
    · exact congrArg (fun w : LinearMap.range D => (w : Gen × (ι → Bool) →₀ ℤ))
        (LinearMap.ker_eq_bot'.1 hinj ⟨z.1, hz⟩ hz')
    · have hz : r (π z) ∈ LinearMap.ker D := LinearMap.range_le_ker_iff.2 hsq (hrange _)
      refine ⟨⟨_, hz⟩, hrange _, z - ⟨_, hz⟩, ?_, by simp⟩
      show π (z - r (π z)) = 0
      rw [map_sub, hr, sub_self]
  have e := Submodule.quotientEquivOfIsCompl _ _ hcompl
  refine ⟨Module.Free.of_equiv e.symm, ?_⟩
  have h := Submodule.finrank_quotient_add_finrank
    ((LinearMap.range D).submoduleOf (LinearMap.ker D))
  rw [(Submodule.submoduleOfEquivOfLe (LinearMap.range_le_ker_iff.2 hsq)).finrank_eq] at h
  rw [hinj, finrank_bot] at hrank'
  have : (2 : ℕ) ^ (Fintype.card ι + 2) = 4 * 2 ^ Fintype.card ι := by ring
  omega

end FarFloer.Signs
