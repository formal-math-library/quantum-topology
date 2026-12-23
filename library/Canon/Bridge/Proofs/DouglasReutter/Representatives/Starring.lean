/-
Independence of the representatives chosen on edges and triangles, by starring edges.
-/
import Canon.Bridge.Proofs.CraneYetter.Moves.Good
import Mathlib.Data.Fintype.EquivFin

/-!
# Independence of the representatives on edges and triangles

A quantity attached to signed 4-simplices and to a choice of representatives for every set of two
or three vertices sees the choice only on the edges and triangles of the complex.  Starring an
edge removes it with all triangles on it, so a quantity that is kept by starrings does not depend
on the representatives on that edge and on these triangles, and hence on none of them.  This
replaces the comparison of equivalent states in Section 4.1 of Douglas and Reutter.

## Main results

* `DouglasReutter.SingularPachner.not_pair_subset_of_mem_starFacets`: a starred edge is in no
  4-simplex.
* `DouglasReutter.SingularPachner.eq_of_starFacets_invariant`: independence of the
  representatives.
-/

open Canon Canon.Pachner

namespace DouglasReutter.SingularPachner

variable {V : Type*} [LinearOrder V] {F : Finset (Finset V)} {u v w : V}

/-- After starring the edge `uv` at a new vertex no 4-simplex contains `u` and `v`. -/
theorem not_pair_subset_of_mem_starFacets (hwu : w ≠ u) (hwv : w ≠ v)
    {g : Finset V} (hg : g ∈ starFacets F u v w) : ¬({u, v} : Finset V) ⊆ g := by
  intro hsub
  have hu : u ∈ g := hsub (Finset.mem_insert_self u _)
  have hv : v ∈ g := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
  simp only [starFacets, Finset.mem_union, Finset.mem_filter, Finset.mem_image] at hg
  obtain ((⟨-, hno⟩ | ⟨f, -, rfl⟩) | ⟨f, -, rfl⟩) := hg
  · exact hno hsub
  · simp [hwu.symm] at hu
  · simp [hwv.symm] at hv

/-- **Independence of the representatives.**  Let `Z R F σ` depend on the choice `R` only at the
pairs and triples of vertices that lie in a 4-simplex of `F`, and be kept when an edge of good
facets is starred at a vertex outside `S`.  Then it does not depend on `R`. -/
theorem eq_of_starFacets_invariant [Infinite V] {X β : Type*}
    (Z : (Finset V → X) → Finset (Finset V) → (Finset V → ℤˣ) → β) (S : Finset V)
    (hlocal : ∀ (R R' : Finset V → X) F σ,
      (∀ s : Finset V, s.card = 2 ∨ s.card = 3 → (∃ f ∈ F, s ⊆ f) → R s = R' s) →
        Z R F σ = Z R' F σ)
    (hstar : ∀ (R : Finset V → X) F σ u v w, IsGoodFacets F → IsCoherent F σ →
      (∀ z ∈ S, ∀ f ∈ F, z ∉ f) → u ≠ v → (∀ f ∈ F, w ∉ f) → w ∉ S →
      (∃ f ∈ F, {u, v} ⊆ f) → Z R (starFacets F u v w) (starSign σ u v w) = Z R F σ)
    {σ : Finset V → ℤˣ} (hF : IsGoodFacets F) (hσ : IsCoherent F σ)
    (hS : ∀ z ∈ S, ∀ f ∈ F, z ∉ f) (R R' : Finset V → X) :
    Z R F σ = Z R' F σ := by
  classical
  suffices key : ∀ (D : Finset (Finset V)) (R₀ : Finset V → X),
      (∀ s : Finset V, s.card = 2 ∨ s.card = 3 → (∃ f ∈ F, s ⊆ f) → R₀ s ≠ R' s → s ∈ D) →
        Z R₀ F σ = Z R' F σ from
    key (F.biUnion Finset.powerset) R fun s _ ⟨f, hf, hsf⟩ _ =>
      Finset.mem_biUnion.2 ⟨f, hf, Finset.mem_powerset.2 hsf⟩
  intro D
  induction D using Finset.strongInduction with
  | _ D ih =>
    intro R₀ hD
    by_cases hsame : ∀ s : Finset V, s.card = 2 ∨ s.card = 3 → (∃ f ∈ F, s ⊆ f) → R₀ s = R' s
    · exact hlocal R₀ R' F σ hsame
    push Not at hsame
    obtain ⟨s, hs, ⟨f, hf, hsf⟩, hne⟩ := hsame
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.1 (show 1 < s.card by omega)
    have huvs : ({u, v} : Finset V) ⊆ s := by simp [Finset.insert_subset_iff, hu, hv]
    obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset (F.biUnion id ∪ S)
    simp only [Finset.mem_union, Finset.mem_biUnion, id_eq, not_or, not_exists, not_and] at hw
    obtain ⟨hwF, hwS⟩ := hw
    have hwu : w ≠ u := fun e => hwF f hf (e ▸ hsf hu)
    have hwv : w ≠ v := fun e => hwF f hf (e ▸ hsf hv)
    let R₁ : Finset V → X := fun t => if {u, v} ⊆ t then R' t else R₀ t
    have h01 : Z R₀ F σ = Z R₁ F σ := by
      rw [← hstar R₀ F σ u v w hF hσ hS huv hwF hwS ⟨f, hf, huvs.trans hsf⟩,
        ← hstar R₁ F σ u v w hF hσ hS huv hwF hwS ⟨f, hf, huvs.trans hsf⟩]
      refine hlocal _ _ _ _ fun t _ ⟨g, hg, htg⟩ => (if_neg fun hsub => ?_).symm
      exact not_pair_subset_of_mem_starFacets hwu hwv hg (hsub.trans htg)
    have hsD : s ∈ D := hD s hs ⟨f, hf, hsf⟩ hne
    refine h01.trans (ih (D.erase s) (Finset.erase_ssubset hsD) R₁ fun t ht htF htne => ?_)
    have hsub : ¬({u, v} : Finset V) ⊆ t := fun hsub => htne (if_pos hsub)
    refine Finset.mem_erase.2 ⟨fun e => hsub (e ▸ huvs), hD t ht htF ?_⟩
    simpa only [R₁, if_neg hsub] using htne

end DouglasReutter.SingularPachner
