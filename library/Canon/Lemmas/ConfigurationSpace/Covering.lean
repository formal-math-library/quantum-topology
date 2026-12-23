import Canon.Lemmas.ConfigurationSpace.Asphericity
import Canon.Lemmas.Topology.UnorderedConfiguration
import Canon.Topology.ConfigurationSpace.Maps
import Mathlib.Topology.Covering.Quotient

/-!
# Ordered configurations cover the unordered ones

In a Hausdorff space distinct points have disjoint neighbourhoods, so the permutations of the
labels act on the ordered configurations of finitely many points as a covering action, and
forgetting the order is a covering map. For the plane both configuration spaces are path connected
and have trivial higher homotopy groups.

## Main results

* `UnorderedConfigurationSpace.isQuotientCoveringMap_mk`, `isCoveringMap_mk`: the covering.
* `UnorderedConfigurationSpace.pathConnectedSpace_complex`,
  `UnorderedConfigurationSpace.subsingleton_homotopyGroup_complex`: the case of the plane.
-/

universe u v

open Function Set Topology

namespace UnorderedConfigurationSpace

variable {ι : Type u} {M : Type v} [TopologicalSpace M]

/-- The action of the permutations of the labels on the ordered configurations. -/
abbrev permAction : MulAction (Equiv.Perm ι) (TopCat.configurationSpace ι M) where
  smul σ w := permute σ⁻¹ w
  one_smul _ := Subtype.ext rfl
  mul_smul _ _ _ := Subtype.ext (funext fun _ => rfl)

/-- Forgetting the order is a covering with the permutations of the labels as deck
transformations. -/
theorem isQuotientCoveringMap_mk [T2Space M] [Finite ι] :
    letI := permAction (ι := ι) (M := M)
    IsQuotientCoveringMap (mk : TopCat.configurationSpace ι M → _) (Equiv.Perm ι) := by
  let := permAction (ι := ι) (M := M)
  refine {
    toIsQuotientMap := isQuotientMap_mk
    continuous_const_smul := fun σ => continuous_permute σ⁻¹
    apply_eq_iff_mem_orbit := fun {e₁ e₂} => ?_
    disjoint := fun e => ?_ }
  · refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨σ, hσ⟩ := mk_eq_mk_iff.1 h.symm
      refine ⟨σ⁻¹, Subtype.ext ?_⟩
      show e₂.1 ∘ ⇑(σ⁻¹)⁻¹ = e₁.1
      rw [inv_inv, hσ]
    · rintro ⟨σ, rfl⟩
      exact mk_permute _ _
  · obtain ⟨U, hU, hdisj⟩ := (Set.finite_range e.1).t2_separation
    let A : ι → Set M := fun i => U (e.1 i)
    have hA : Pairwise (Function.onFun Disjoint A) := fun i j hij =>
      hdisj (mem_range_self i) (mem_range_self j) fun h => hij (e.2 h)
    refine ⟨{w | ∀ i, w.1 i ∈ A i},
      (isOpen_slotTuples fun i => (hU (e.1 i)).2).mem_nhds fun i => (hU (e.1 i)).1, fun σ => ?_⟩
    rintro ⟨-, ⟨w, hw, rfl⟩, hw'⟩
    refine Equiv.ext fun i => ?_
    have h := congrArg Subtype.val (eq_of_mk_eq hA hw hw' (mk_permute σ⁻¹ w).symm)
    have h' : w.1 i = w.1 (σ⁻¹ i) := congrFun h i
    have hi := w.2 h'
    rw [Equiv.Perm.one_apply]
    exact (Equiv.Perm.inv_eq_iff_eq.1 hi.symm).symm

/-- Forgetting the order is a covering map. -/
theorem isCoveringMap_mk [T2Space M] [Finite ι] :
    IsCoveringMap (mk : TopCat.configurationSpace ι M → _) :=
  letI := permAction (ι := ι) (M := M)
  isQuotientCoveringMap_mk.isCoveringMap

/-- The unordered configurations of points of the plane form a path connected space. -/
theorem pathConnectedSpace_complex (n : ℕ) :
    PathConnectedSpace (UnorderedConfigurationSpace (Fin n) ℂ) :=
  have : PathConnectedSpace (TopCat.configurationSpace (Fin n) ℂ) :=
    ConfigurationSpace.pathConnectedSpace n
  mk_surjective.pathConnectedSpace continuous_mk

/-- The homotopy groups of dimension at least two of the unordered configurations of points of
the plane are trivial. -/
theorem subsingleton_homotopyGroup_complex (n : ℕ) (N : Type*) [Fintype N] [DecidableEq N]
    [Nontrivial N] (x : UnorderedConfigurationSpace (Fin n) ℂ) :
    Subsingleton (HomotopyGroup N (UnorderedConfigurationSpace (Fin n) ℂ) x) :=
  ConfigurationSpace.subsingleton_homotopyGroup_of_isCoveringMap
    (isCoveringMap_mk (ι := Fin n) (M := ℂ)) mk_surjective N x

end UnorderedConfigurationSpace
