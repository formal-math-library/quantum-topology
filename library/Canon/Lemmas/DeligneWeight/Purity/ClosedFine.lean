/-
The forms on a closed complex manifold over a space can be glued.
-/
import Canon.Lemmas.DeligneWeight.Comparison.Fine
import Canon.Lemmas.DeligneWeight.Forms.FunctionSMul
import Canon.Lemmas.DeligneWeight.Purity.Closed
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Gluing of the forms on a complex manifold over a compact manifold

The smooth forms on a complex manifold over a compact manifold `X` can be glued with the partitions
of unity of `X`.  This keeps the Hodge filtration, and the forms that change by signs under a group
that acts over `X`.

## Main results

* `FurtherNotions.DeligneWeight.isFine_step_hodgeOver`: gluing in the steps of the Hodge filtration.
-/

open Filter Set Topology TopologicalSpace
open scoped ContDiff Manifold
open FurtherNotions.WeightFiltration (complexStructure CommutesWithCharts)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.DeligneWeight

open openForms (funSMul)

universe u v

variable {d : ℕ} {N : Type v} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * d))) N] [IsManifold (𝓡 (2 * d)) ∞ N]

variable {f : N → ℝ} {hf : ContMDiff (𝓡 (2 * d)) 𝓘(ℝ, ℝ) ∞ f} {S : Set N}
  {α : openForms (𝓡 (2 * d)) (⊤ : Opens N)}

/-- The sum of the products with functions whose sum is one. -/
theorem sum_funSMul {ι : Type*} {t : Finset ι} {f : ι → N → ℝ}
    (hf : ∀ i, ContMDiff (𝓡 (2 * d)) 𝓘(ℝ, ℝ) ∞ (f i)) (h : ∀ p, ∑ i ∈ t, f i p = 1)
    (α : openForms (𝓡 (2 * d)) (⊤ : Opens N)) : ∑ i ∈ t, funSMul ⊤ (hf i) α = α := by
  refine Subtype.ext <| funext fun k => funext fun p => ?_
  rw [Submodule.coe_sum, Finset.sum_apply, Finset.sum_apply]
  refine (Finset.sum_smul (s := t) (f := fun i => f i p) (x := α.1 k p)).symm.trans ?_
  rw [h]
  exact one_smul ℝ _

/-- The product belongs near `S` to a step of the Hodge filtration if the form does so near the
points of `S` in the support of the function. -/
theorem funSMul_mem_hodgeNear {a : ℕ → ℤ} (h : α ∈ hodgeNear (S ∩ tsupport f) a) :
    funSMul ⊤ hf α ∈ hodgeNear S a := fun k p hp => by
  by_cases hpf : p ∈ tsupport f
  · filter_upwards [h k p ⟨hp, hpf⟩] with q hq
    exact (holFiltration (complexStructure d) (a k) k).smul_mem (f q : ℂ) hq
  · filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hpf] with q hq
    have h1 : (funSMul ⊤ hf α).1 k q = 0 := (congrArg (· • α.1 k q) hq).trans (zero_smul ℝ _)
    rw [h1]
    exact zero_mem (holFiltration (complexStructure d) (a k) k)

/-- The product vanishes near `S` if the form does so near the points of `S` in the support of the
function. -/
theorem funSMul_mem_vanishing (h : α ∈ openForms.vanishing (𝓡 (2 * d)) ⊤ (S ∩ tsupport f)) :
    funSMul ⊤ hf α ∈ openForms.vanishing (𝓡 (2 * d)) ⊤ S := by
  rw [← hodgeNear_of_lt (a := fun k => k + 1) fun k => by simp] at h ⊢
  exact funSMul_mem_hodgeNear h

section

variable {G : Type*} [Group G] [MulAction G N] [IsHolomorphicAction d G N] {χ : G →* ℤˣ}

/-- The product with a function that is kept by the group. -/
theorem funSMul_mem_signForms (hfG : ∀ (g : G) p, f (g • p) = f p) (h : α ∈ signForms d χ) :
    funSMul ⊤ hf α ∈ signForms d χ := fun g => by
  have h1 : smulForm d g (funSMul ⊤ hf α) = funSMul ⊤ hf (smulForm d g α) :=
    Subtype.ext <| funext fun k => funext fun p => by
      show (f (g • p) • α.1 k (g • p)).compContinuousLinearMap _ = f p • _
      rw [hfG]
      rfl
  rw [h1, h g, map_smul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type u} [TopologicalSpace X]
  [ChartedSpace H X] [IsManifold I ∞ X] [CompactSpace X] [T2Space X] {π : N → X}

/-- **The smooth forms on a complex manifold over a compact manifold can be glued**, in each step of
the Hodge filtration. -/
theorem isFine_step_hodgeOver (hN : CommutesWithCharts (complexStructure d) N)
    (hπ : ContMDiff (𝓡 (2 * d)) I ∞ π) (hπG : ∀ (g : G) p, π (g • p) = π p) (m : ℕ) (a : ℤ) :
    ((hodgeOver π χ m hN).step a).IsFine := by
  refine LocalComplex.isFine_of_sum fun W hW => ?_
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ
    (fun x => interior (W x)) (fun _ => isOpen_interior) fun x _ =>
      mem_iUnion.2 ⟨x, mem_interior_iff_mem_nhds.2 (hW x)⟩
  have hf (y : X) : ContMDiff (𝓡 (2 * d)) 𝓘(ℝ, ℝ) ∞ (ρ y ∘ π) := (ρ y).contMDiff.comp hπ
  have ht := ρ.locallyFinite.finite_nonempty_of_compact
  refine ⟨ht.toFinset, fun y =>
    ((funSMul ⊤ (hf y)).restrict fun _ => funSMul_mem_signForms fun g p =>
      congrArg (ρ y) (hπG g p)).toAddMonoidHom, fun α => ?_, fun y _ V n k α hα => ?_⟩
  · refine Subtype.ext <| (map_sum (signForms d χ).subtype _ _).trans ?_
    refine sum_funSMul hf (fun p => ?_) α.1
    rw [← ρ.sum_eq_one (mem_univ (π p))]
    exact (finsum_eq_sum_of_support_subset _ fun y hy => ht.mem_toFinset.2 ⟨π p, hy⟩).symm
  · have h1 : π ⁻¹' V ∩ tsupport (ρ y ∘ π) ⊆ π ⁻¹' (V ∩ W y) := fun p hp =>
      ⟨hp.1, interior_subset (hρ y (tsupport_comp_subset_preimage (ρ y) hπ.continuous hp.2))⟩
    refine ⟨funSMul_mem_hodgeNear (hf := hf y) (hodgeNear_anti h1 hα.1),
      openForms.funSMul_mem_ofDegree (hf y) hα.2.1, fun hk =>
        funSMul_mem_vanishing (hf := hf y) fun k p hp => hα.2.2 hk k p (h1 hp)⟩

end

end FurtherNotions.DeligneWeight

end
