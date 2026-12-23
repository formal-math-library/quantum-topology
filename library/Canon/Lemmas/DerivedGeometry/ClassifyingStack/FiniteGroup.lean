import Canon.Lemmas.DerivedGeometry.ClassifyingStack.EtaleGroup
import Canon.Lemmas.GroupScheme.ConstantGroup
import Mathlib.RingTheory.Etale.Pi

/-!
# The stack of torsors under a finite group

The constant group scheme of a finite group `Γ` is étale, so its torsors, the étale coverings with
group `Γ`, form an Artin stack in characteristic zero.  The elements of `Γ` are automorphisms of the
trivial torsor, so the stack is no scheme unless `Γ` is trivial.

## Main definitions

* `DerivedGeometry.finiteGroupTorsors K Γ`: the stack of torsors under `Γ`.

## Main results

* `DerivedGeometry.isArtinStack_finiteGroupTorsors`,
  `DerivedGeometry.not_isQuasiCompactScheme_finiteGroupTorsors`: an Artin stack that is no scheme.
-/

universe u

open HopfAlgebra AlgebraicGeometry.GroupScheme

noncomputable section

namespace AlgebraicGeometry.GroupScheme.FiniteGroupFunctions

variable (K : Type u) [Field K] (Γ : Type)

/-- The functions on a finite set form an étale algebra. -/
instance [Finite Γ] : Algebra.Etale K (FiniteGroupFunctions K Γ) := by
  have : Algebra.FormallyEtale K (Γ → K) :=
    (Algebra.FormallyEtale.pi_iff _).2 fun _ => inferInstance
  have : Algebra.FinitePresentation K (Γ → K) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  exact inferInstanceAs (Algebra.Etale K (Γ → K))

/-- The constant group scheme of a nontrivial group has a point besides the unit. -/
theorem exists_point_ne_one [Fintype Γ] [DecidableEq Γ] [Group Γ] [Nontrivial Γ] :
    ∃ g : Points K (FiniteGroupFunctions K Γ) K, g ≠ 1 := by
  obtain ⟨σ, hσ⟩ := exists_ne (1 : Γ)
  refine ⟨Points.ofAlgHom K _ (evalAt σ), fun h => one_ne_zero (α := K) ?_⟩
  have h' : evalAt σ (delta σ) = evalAt 1 (delta σ) :=
    congrArg (fun g : Points K (FiniteGroupFunctions K Γ) K =>
      (g : WithConv (FiniteGroupFunctions K Γ →ₐ[K] K)).ofConv (delta σ)) h
  rwa [evalAt_delta, evalAt_delta, if_pos rfl, if_neg hσ.symm] at h'

end AlgebraicGeometry.GroupScheme.FiniteGroupFunctions

namespace DerivedGeometry

variable (K : Type u) [Field K] (Γ : Type) [Fintype Γ] [DecidableEq Γ] [Group Γ]

/-- The stack of torsors under the constant group scheme of a finite group. -/
abbrev finiteGroupTorsors : Prestack K :=
  torsorPrestack K (FiniteGroupFunctions K Γ)

/-- **The torsors under a finite group form an Artin stack.** -/
theorem isArtinStack_finiteGroupTorsors [Algebra ℚ K] :
    Prestack.IsArtinStack (finiteGroupTorsors K Γ) :=
  torsorPrestack.isArtinStack K _

/-- The torsors under a nontrivial finite group do not form a scheme. -/
theorem not_isQuasiCompactScheme_finiteGroupTorsors [Nontrivial Γ] :
    ¬ Prestack.IsQuasiCompactScheme (finiteGroupTorsors K Γ) :=
  have ⟨_, hg⟩ := FiniteGroupFunctions.exists_point_ne_one K Γ
  torsorPrestack.not_isQuasiCompactScheme K _ hg

end DerivedGeometry
