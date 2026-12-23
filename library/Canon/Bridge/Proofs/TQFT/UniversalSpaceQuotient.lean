/-
A space of the universal construction of this library as one of the other part of the library.
-/
import Canon.Other.Proofs.TQFT.UniversalConstruction
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Quotients by the common kernel of a family of pairings

The formal combinations of a set of states modulo the common kernel of a family of functions on
the states are a universal space of the other part of the library, when a map of states carries the functions
of the family to the tests and reaches every vector.

## Main results

* `Canon.universalSpace.exists_equiv_iInf_ker`
-/

noncomputable section

namespace Canon.universalSpace

universe u v w

variable {k : Type u} [CommRing k] {ι : Sort*} {B : Type*} {A' : Type v} {B' : Type w}

/-- The quotient by the common kernel of a family of functions is the universal space of a pairing
with the same functions along a map of states. -/
theorem exists_equiv_iInf_ker (z : ι → B → k) (Z : A' → B' → k) (Φ : B → B')
    (hz : ∀ i, ∃ a, ∀ b, z i b = Z a (Φ b)) (hZ : ∀ a, ∃ i, ∀ b, z i b = Z a (Φ b))
    (hΦ : ∀ b', ∃ b, ∀ a, Z a (Φ b) = Z a b') :
    ∃ e : ((B →₀ k) ⧸ ⨅ i, LinearMap.ker (Finsupp.linearCombination k (z i))) ≃ₗ[k]
        universalSpace Z,
      ∀ b, e (Submodule.Quotient.mk (Finsupp.single b 1)) = vector Z (Φ b) := by
  set K := ⨅ i, LinearMap.ker (Finsupp.linearCombination k (z i)) with hK
  have key : ∀ (a : A') (x : B →₀ k),
      evaluate (Z := Z) a (Submodule.Quotient.mk (Finsupp.mapDomain Φ x)) =
        Finsupp.linearCombination k (fun b => Z a (Φ b)) x := fun a x => by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      rw [Finsupp.mapDomain_add, Submodule.Quotient.mk_add, map_add, map_add, hf, hg]
    | single b c =>
      rw [Finsupp.mapDomain_single, ← mul_one c, ← Finsupp.smul_single',
        Submodule.Quotient.mk_smul, map_smul, ← vector, evaluate_vector,
        Finsupp.linearCombination_single, smul_eq_mul, mul_one, smul_eq_mul]
  have hker : ∀ x : B →₀ k,
      x ∈ K ↔ (Submodule.Quotient.mk (Finsupp.mapDomain Φ x) : universalSpace Z) = 0 := fun x => by
    rw [hK, Submodule.mem_iInf]
    refine ⟨fun h => ext_evaluate fun a => ?_, fun h i => ?_⟩
    · obtain ⟨i, hi⟩ := hZ a
      rw [key, map_zero, ← funext hi]
      exact h i
    · obtain ⟨a, ha⟩ := hz i
      rw [LinearMap.mem_ker, funext ha, ← key, h, map_zero]
  let T : (B →₀ k) →ₗ[k] universalSpace Z :=
    (Submodule.mkQ _).comp (Finsupp.lmapDomain k k Φ)
  have hT : LinearMap.ker T = K :=
    Submodule.ext fun x => LinearMap.mem_ker.trans (hker x).symm
  have hsurj : LinearMap.range T = ⊤ := by
    rw [eq_top_iff, ← span_vector, Submodule.span_le]
    rintro _ ⟨b', rfl⟩
    obtain ⟨b, hb⟩ := hΦ b'
    refine ⟨Finsupp.single b 1, ext_evaluate fun a => ?_⟩
    show evaluate a (Submodule.Quotient.mk (Finsupp.mapDomain Φ _)) = _
    rw [Finsupp.mapDomain_single, ← vector, evaluate_vector, evaluate_vector, hb]
  refine ⟨(Submodule.quotEquivOfEq _ _ hT.symm).trans
    (T.quotKerEquivOfSurjective (LinearMap.range_eq_top.1 hsurj)), fun b => ?_⟩
  show Submodule.Quotient.mk (Finsupp.mapDomain Φ (Finsupp.single b 1)) = _
  rw [Finsupp.mapDomain_single]
  rfl

end Canon.universalSpace

end
