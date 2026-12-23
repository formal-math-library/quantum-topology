/-
A group–subgroup subfactor of a pair of index `n` is an irreducible inclusion of factors of type
II₁ whose Jones index is `n`.
-/
import Canon.Lemmas.Subfactor.FixedPoint.Index
import Canon.Lemmas.Subfactor.Transport.Image
import Canon.Lemmas.Subfactor.Transport.Index
import Canon.Lemmas.Subfactor.Transport.Normality
import Canon.Subfactor.GroupSubgroup

/-!
# Group–subgroup subfactors have the index of the subgroup

The definition `Subfactor.IsGroupSubgroupSubfactor N M n` fixes the inclusion `N ⊆ M` only up to a
star-isomorphism of `M`, and `n` is the index of a subgroup of a finite group.  The source lists
these inclusions among the irreducible subfactors whose index is `n`.  That they belong there is
proved here: both algebras are factors of type II₁, only scalars of `M` commute with `N`, and the
Jones index of the inclusion is `n`, on whatever Hilbert space `M` acts.

## Main results

* `Checks.isIIOneFactor_of_isGroupSubgroupSubfactor`
* `Checks.isIrreducible_of_isGroupSubgroupSubfactor`
* `Checks.jonesIndex_of_isGroupSubgroupSubfactor`
-/

universe u

namespace Checks

open Subfactor VonNeumannAlgebra

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {n : ℕ}

/-- Both algebras of a group–subgroup subfactor are factors of type II₁. -/
theorem isIIOneFactor_of_isGroupSubgroupSubfactor (h : IsGroupSubgroupSubfactor N M n) :
    N.IsIIOneFactor ∧ M.IsIIOneFactor := by
  obtain ⟨hNM, G, _, _, S, K, _, _, _, R, P, Q, α, -, hR, -, hα, hP, hQ, θ, hθ⟩ := h
  have hM : M.IsIIOneFactor := (hP.isIIOneFactor hα hR hQ).of_starAlgEquiv θ.symm
  refine ⟨isIIOneFactor_of_starAlgEquiv hM θ.symm (hP.le_of_univ hQ) hNM (fun x => ?_)
    (hP.isIIOneFactor_univ hα hR), hM⟩
  rw [← hθ, θ.apply_symm_apply]

/-- A group–subgroup subfactor is irreducible. -/
theorem isIrreducible_of_isGroupSubgroupSubfactor (h : IsGroupSubgroupSubfactor N M n) :
    IsIrreducible N M := by
  obtain ⟨hNM, G, _, _, S, K, _, _, _, R, P, Q, α, -, hR, -, hα, hP, hQ, θ, hθ⟩ := h
  refine ⟨hNM, fun x hx hxN => ?_⟩
  have hθx : (θ ⟨x, hx⟩ : K →L[ℂ] K) ∈ P.commutant := by
    rw [mem_commutant_iff]
    intro y hy
    have hyQ : y ∈ Q := hP.le_of_univ hQ hy
    have hyN : (θ.symm ⟨y, hyQ⟩ : H →L[ℂ] H) ∈ N := by
      rw [← hθ, θ.apply_symm_apply]
      exact hy
    have h3 : θ.symm ⟨y, hyQ⟩ * ⟨x, hx⟩ = ⟨x, hx⟩ * θ.symm ⟨y, hyQ⟩ :=
      Subtype.ext (mem_commutant_iff.mp hxN _ hyN)
    have h4 := congrArg θ h3
    rw [map_mul, map_mul, θ.apply_symm_apply] at h4
    exact congrArg Subtype.val h4
  obtain ⟨c, hc⟩ := (hP.isIrreducible hα hR hQ).2 _ (θ ⟨x, hx⟩).2 hθx
  have h1 : θ ⟨x, hx⟩ = θ (c • 1) := by
    rw [map_smul, map_one]
    exact Subtype.ext hc
  exact ⟨c, congrArg Subtype.val (θ.injective h1)⟩

/-- **The Jones index of a group–subgroup subfactor is the index of the subgroup.** -/
theorem jonesIndex_of_isGroupSubgroupSubfactor (h : IsGroupSubgroupSubfactor N M n) :
    jonesIndex N M = n := by
  have hM := (isIIOneFactor_of_isGroupSubgroupSubfactor h).2
  obtain ⟨hNM, G, _, _, S, K, _, _, _, R, P, Q, α, hS, hR, -, hα, hP, hQ, θ, hθ⟩ := h
  rw [jonesIndex_eq_of_starAlgEquiv (hP.isIIOneFactor hα hR hQ) hM θ.symm (hP.le_of_univ hQ) hNM
    (fun x => by rw [← hθ, θ.apply_symm_apply]) (hP.isIIOneFactor_univ hα hR),
    hP.jonesIndex_eq_index hα hR hQ, hS]

end Checks
