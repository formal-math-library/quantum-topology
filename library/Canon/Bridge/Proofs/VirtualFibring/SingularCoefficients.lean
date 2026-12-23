/-
Integral singular chains as finitely supported functions of singular simplices.
-/
import Canon.Lemmas.SingularHomology.Subdivision
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Chains

/-!
# Coefficients of integral singular chains

The singular chains of Mathlib's singular simplicial set and the finitely supported functions on
singular simplices correspond, compatibly with the boundaries and with the chains in a subset.

* `Canon.chainCoeff`: the coefficients of a chain.
* `Canon.chainOfCoeff`: the chain with given coefficients.
-/

open Finsupp SingularSubdivision

noncomputable section

namespace Canon

variable {X : Type} [TopologicalSpace X] {n : ℕ}

/-- The coefficients of a singular chain. -/
def chainCoeff (n : ℕ) : singularChains X n →+ SChain X n :=
  evalChain fun σ => single σ 1

/-- The singular chain with given coefficients. -/
def chainOfCoeff (n : ℕ) : SChain X n →+ singularChains X n :=
  Finsupp.liftAddHom fun σ => zmultiplesHom _ (SingularSimplex.toChain σ)

/-- The coefficients of a simplex. -/
@[simp]
theorem chainCoeff_toChain (σ : SingularSimplex X n) : chainCoeff n σ.toChain = single σ 1 :=
  evalChain_toChain _ σ

/-- The chain of a multiple of a simplex. -/
@[simp]
theorem chainOfCoeff_single (σ : SingularSimplex X n) (a : ℤ) :
    chainOfCoeff n (single σ a) = a • σ.toChain := by
  simp [chainOfCoeff]

/-- The chain with given coefficients has these coefficients. -/
@[simp]
theorem chainCoeff_chainOfCoeff (c : SChain X n) : chainCoeff n (chainOfCoeff n c) = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single σ a => simp [map_zsmul]

/-- The coefficients commute with the boundary. -/
theorem chainCoeff_singularBoundary (c : singularChains X (n + 1)) :
    chainCoeff n (singularBoundary X n c) = sbdry X n (chainCoeff (n + 1) c) :=
  DFunLike.congr_fun (singularChains_addHom_ext
    (f := (chainCoeff n).comp (singularBoundary X n))
    (g := (sbdry X n).toAddMonoidHom.comp (chainCoeff (n + 1))) fun σ => by
      simp [singularBoundary_toChain, sbdry_single, map_sum, map_zsmul]
      rfl) c

/-- The chains with given coefficients commute with the boundary. -/
theorem singularBoundary_chainOfCoeff (c : SChain X (n + 1)) :
    singularBoundary X n (chainOfCoeff (n + 1) c) = chainOfCoeff n (sbdry X n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single σ a =>
    rw [chainOfCoeff_single, ← smul_single_one σ a, map_zsmul, map_zsmul, map_zsmul, sbdry_single,
      map_sum, singularBoundary_toChain]
    simp only [map_zsmul, chainOfCoeff_single, one_smul]
    rfl

/-- The simplices of a chain in a subset lie in it. -/
theorem range_subset_of_mem_support_chainCoeff {A : Set X} {c : singularChains X n}
    (hc : c ∈ chainsWithin A n) {σ : SingularSimplex X n} (hσ : σ ∈ (chainCoeff n c).support) :
    Set.range σ ⊆ A := by
  by_contra h
  refine Finsupp.mem_support_iff.1 hσ (map_mem_of_mem_chainsOf (H := ⊥)
    ((Finsupp.applyAddHom σ).comp (chainCoeff n)) (fun τ hτ => ?_) hc)
  have hne : τ ≠ σ := fun he => h (he ▸ hτ)
  simp [Finsupp.single_eq_of_ne (Ne.symm hne)]

/-- A chain whose simplices lie in a subset lies in it. -/
theorem chainOfCoeff_mem_chainsWithin {A : Set X} {c : SChain X n}
    (hc : ∀ σ ∈ c.support, Set.range σ ⊆ A) : chainOfCoeff n c ∈ chainsWithin A n := by
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
  refine sum_mem fun σ hσ => ?_
  rw [chainOfCoeff_single]
  exact zsmul_mem (toChain_mem_chainsOf (hc σ hσ)) _

end Canon
