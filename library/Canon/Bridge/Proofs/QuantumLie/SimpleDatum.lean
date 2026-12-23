/-
Simple normalised Cartan data and lacing numbers in the two parts of the library.
-/
import Canon.Bridge.Proofs.QuantumLie.Datum
import Canon.Lemmas.RootSystem.LacingNumberOne
import Canon.Other.Proofs.Lemmas.QuantumGroup.Alcove.Representatives
import Canon.Other.Proofs.Lemmas.QuantumGroup.NormalisedSimple
import Canon.Other.Proofs.Lemmas.QuantumGroup.SimplyLacedAlcove

/-!
# Simple data in the two parts of the library

A Cartan datum of a simple Lie algebra with short roots of square length two is a normalised
simple datum of the other part of the library, with the same lacing number.

## Main statements

* `QuantumGroup.CartanDatum.isNormalisedSimple_toOther`
* `QuantumGroup.CartanDatum.lacingNumber_toOther`
* `QuantumGroup.CartanDatum.mem_range_rootHom_toOther_iff`: the root lattices inside the weight
  lattices agree.
-/

noncomputable section

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- An indecomposable datum cannot be split in the other part of the library either. -/
theorem isSimple_toOther (hC : C.IsSimple) : C.toOther.IsSimple := by
  classical
  refine ⟨C.isFiniteType_toOther hC.1, hC.2.1.1, fun s hs hne => ?_⟩
  by_contra h
  push Not at h
  have hu := hC.2.1.2 s.toFinite.toFinset (by simpa using hs) fun i hi j hj => by
    simpa using h i (by simpa using hi) j (by simpa using hj)
  exact hne (by simpa using congrArg (fun t : Finset I => (t : Set I)) hu)

/-- A simple datum with a symmetriser one is normalised simple in the other part of the library. -/
theorem isNormalisedSimple_toOther (hC : C.IsSimple) : C.toOther.IsNormalisedSimple :=
  (C.isSimple_toOther hC).isNormalisedSimple_of_exists hC.2.2

/-- The lacing numbers agree. -/
theorem lacingNumber_toOther (hC : C.IsSimple) : C.toOther.lacingNumber = C.lacingNumber := by
  classical
  have hne : Nonempty I := hC.2.1.1
  have hD := C.isSimple_toOther hC
  obtain ⟨j, hj⟩ := hC.2.2
  obtain ⟨i, hi⟩ := Finite.exists_max C.d
  have hg : C.toOther.symmetriserGcd = 1 := Canon.CartanDatum.symmetriserGcd_eq_one j hj
  have hd : ∀ k, C.d k = 1 ∨ C.d k = C.toOther.lacingNumber := fun k => by
    simpa [hg] using hD.d_eq_or_eq k
  rw [hC.lacingNumber_eq_d C hi]
  by_cases hall : ∀ k, C.d k = 1
  · rw [hall i]
    exact hD.lacingNumber_eq_one hall
  · push Not at hall
    obtain ⟨k, hk⟩ := hall
    have hpos := (C.isFiniteType_toOther hC.1).lacingNumber_mem.1
    refine le_antisymm (((hd k).resolve_left hk).symm.trans_le (hi k)) ?_
    rcases hd i with h | h <;> omega

/-- A weight lies in the root lattice in one library when it does in the other. -/
theorem mem_range_rootHom_toOther_iff (x : I → ℤ) :
    x ∈ LinearMap.range C.toOther.weightLattice.rootHom ↔ ∃ β, C.toWeight β = x := by
  classical
  have key : ∀ β : I →₀ ℤ, C.toOther.weightLattice.rootHom β = C.toWeight β := fun β => by
    funext k
    simp [Canon.RootDatum.rootHom, Canon.CartanDatum.weightLattice, toWeight, simpleRoot,
      Finsupp.linearCombination_apply, Finsupp.sum_fintype, mul_comm]
  refine ⟨fun ⟨β, hβ⟩ => ⟨β, (key β).symm.trans hβ⟩, fun ⟨β, hβ⟩ => ?_⟩
  exact ⟨Finsupp.equivFunOnFinite.symm β, by rw [key, Finsupp.coe_equivFunOnFinite_symm, hβ]⟩

end CartanDatum

end QuantumGroup

end
