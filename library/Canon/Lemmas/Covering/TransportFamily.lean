/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Covering.Transport

/-!
# Families of path transports

A property of the values of a family of path transports that passes to products holds for all paths
if it holds for the small ones.

## Main result

* `PathTransport.mem_of_forall_nhds`
-/

open Set Topology unitInterval

namespace PathTransport

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G] {ι : Type*}
  {τ : ι → PathTransport X G} {H : Submonoid (ι → G)}

/-- If the values of a family of path transports on small paths lie in a submonoid of the functions
of the parameter, then so do the values on all paths. -/
theorem mem_of_forall_nhds (h : ∀ x, ∃ U ∈ 𝓝 x, ∀ ⦃a b : X⦄ (γ : Path a b), (∀ t, γ t ∈ U) →
      (fun i => (τ i).toFun γ) ∈ H) {a b : X} (γ : Path a b) : (fun i => (τ i).toFun γ) ∈ H := by
  choose U hU hτ using h
  obtain ⟨t, ht0, htmono, ⟨n, hn⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (fun x => isOpen_interior.preimage γ.continuous) fun s _ =>
      mem_iUnion.2 ⟨γ s, mem_interior_iff_mem_nhds.2 (hU (γ s))⟩
  have key : ∀ m, (fun i => (τ i).toFun (γ.subpath 0 (t m))) ∈ H := by
    intro m
    induction m with
    | zero =>
      rw [ht0, Path.subpath_self]
      simp only [map_refl]
      exact H.one_mem
    | succ m ih =>
      obtain ⟨x, hx⟩ := ht m
      have h1 := H.mul_mem ih (hτ x (γ.subpath (t m) (t (m + 1))) fun s => by
        have hmem : γ.subpath (t m) (t (m + 1)) s ∈ range (γ.subpath (t m) (t (m + 1))) := ⟨s, rfl⟩
        rw [Path.range_subpath_of_le γ _ _ (htmono (Nat.le_succ m))] at hmem
        obtain ⟨r, hr, hrs⟩ := hmem
        rw [← hrs]
        exact interior_subset (hx hr))
      exact (congrArg (· ∈ H) (funext fun i => (τ i).map_subpath_mul γ 0 (t m) (t (m + 1)))).mp h1
  refine (congrArg (· ∈ H) (funext fun i => ?_)).mp (key n)
  rw [hn n le_rfl, Path.subpath_zero_one, map_cast]

end PathTransport
