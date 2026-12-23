/-
The pairing of an observable with a section, by smooth arrays that agree with the section.
-/
import Canon.FieldTheory.BV.Observables
import Canon.Lemmas.FieldTheory.BV.ObservableMul

/-!
# The pairing of an observable with a section over an open set

`BVTheory.observableValue` is the value that a coefficient takes at the smooth arrays equal to the
section near the support. By locality all these arrays give one value, so any one of them computes
the pairing. The pairing depends on the open set only through its containing the support.

## Main results

* `BVTheory.observableValue_eq_apply`: the pairing by one array.
* `BVTheory.observableValue_restrict`: the pairing with the restriction of a section.
-/

open scoped Manifold ContDiff Topology
open Filter Set

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k : ℕ} {U V : Set M} {d : ℤ} {O : Jet E}

/-- A functional has compact support in `U` exactly if its support is a compact set of arrays of
points of `U`. -/
theorem hasCompactSupportIn_iff {F : Functional E k} : HasCompactSupportIn F U ↔
    IsCompact (distSupport F) ∧ distSupport F ⊆ univ.pi fun _ => U := by
  refine ⟨fun h => ⟨h.isCompact_distSupport, ?_⟩, fun ⟨hc, hF⟩ => ?_⟩
  · obtain ⟨C, hCU, -, hFC⟩ := h
    exact fun x hx i hi => hCU (hFC hx i hi)
  · refine ⟨⋃ i, Function.eval i '' distSupport F, iUnion_subset fun i => ?_,
      isCompact_iUnion fun i => hc.image (continuous_apply i),
      fun x hx i _ => mem_iUnion_of_mem i (mem_image_of_mem _ hx)⟩
    exact image_subset_iff.2 fun x hx => hF hx i trivial

/-- When a coefficient takes one value only at the smooth arrays that agree with the section near
its support, the pairing is this value. -/
theorem observableValue_eq_of_image_eq (hU : IsOpen U) (a : SectionOver E U)
    (hD : IsDistribution (O a.degree)) (hF : HasCompactSupportIn (O a.degree) U) {c : ℝ}
    (hc : O a.degree '' {t | IsSmoothKernel t ∧ t =ᶠ[𝓝ˢ (distSupport (O a.degree))] a.kernel} =
      {c}) : observableValue U a O = c := by
  have h : ∃ b, O a.degree '' {t | IsSmoothKernel t ∧
      t =ᶠ[𝓝ˢ (distSupport (O a.degree))] a.kernel} = {b} := ⟨c, hc⟩
  refine (dif_pos ⟨hU, hD, hF, h⟩).trans (singleton_eq_singleton_iff.1 ?_)
  rw [← hc, ← h.choose_spec]

/-- The pairing with an observable is zero in the degrees where the observable has no
coefficient. -/
theorem observableValue_of_coeff_eq_zero {a : SectionOver E U} (h : O a.degree = 0) :
    observableValue U a O = 0 := by
  rw [observableValue]
  split_ifs with H
  · obtain ⟨t, -, ht⟩ := H.2.2.2.choose_spec.superset rfl
    rw [← ht, h, Pi.zero_apply]
  · rfl

/-- **The pairing by one array**: the value of the coefficient at any smooth array that agrees with
the section near the support. -/
theorem observableValue_eq_apply (hU : IsOpen U) (a : SectionOver E U)
    (hD : IsDistribution (O a.degree)) (hF : HasCompactSupportIn (O a.degree) U)
    {t : Kernel E a.degree} (ht : IsSmoothKernel t)
    (he : t =ᶠ[𝓝ˢ (distSupport (O a.degree))] a.kernel) :
    observableValue U a O = O a.degree t := by
  refine observableValue_eq_of_image_eq hU a hD hF
    (Subset.antisymm ?_ (singleton_subset_iff.2 (mem_image_of_mem _ ⟨ht, he⟩)))
  rintro _ ⟨s, ⟨hs, hsa⟩, rfl⟩
  exact hD.apply_congr hF.isCompact_distSupport hs ht
    (eventually_nhdsSet_iff_forall.1 (hsa.trans he.symm))

/-- **Restriction.** An observable with compact support in `U` has the same pairing with a section
over a larger open set as with its restriction to `U`. -/
theorem observableValue_restrict (hU : IsOpen U) (hV : IsOpen V) (hUV : U ⊆ V)
    (hO : IsClassicalObservable U d O) (a : SectionOver E V) :
    observableValue V a O = observableValue U ⟨a.degree, a.kernel,
      a.contMDiffOn.mono (pi_mono fun _ _ => hUV)⟩ O := by
  classical
  have hF := hO.hasCompactSupportIn a.degree
  have hF' : HasCompactSupportIn (O a.degree) V := by
    obtain ⟨C, hC, h⟩ := hF
    exact ⟨C, hC.trans hUV, h⟩
  exact dite_congr (by simp only [hU, hV, hF, hF', true_and]) (fun _ => rfl) fun _ => rfl

end BVTheory
