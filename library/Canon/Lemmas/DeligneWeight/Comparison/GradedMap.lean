/-
Maps of complexes with local conditions that are bijective on a graded piece near each point.
-/
import Canon.Lemmas.DeligneWeight.Comparison.LocalMap

/-!
# Isomorphisms of graded pieces

If a map of complexes with local conditions is bijective near each point on the graded piece `m`, it
is a local quasi-isomorphism there.

## Main results

* `FurtherNotions.DeligneWeight.LocalComplex.Hom.isLocalQuasiIso_of_bijective`
-/

open Topology Set

namespace FurtherNotions.DeligneWeight.LocalComplex

universe u v v'

variable {X : Type u} [TopologicalSpace X] {F : LocalComplex.{u, v} X} {G : LocalComplex.{u, v'} X}
  {φ : F.Hom G} {m : ℤ}

/-- **A map that is bijective on the graded piece `m` near each point** is a local
quasi-isomorphism there. -/
theorem Hom.isLocalQuasiIso_of_bijective
    (hs : ∀ (x : X), ∀ N ∈ 𝓝 x, ∀ (n : ℤ), ∀ b ∈ G.P N n m,
      ∃ N' ∈ 𝓝 x, ∃ a ∈ F.P N' n m, b - φ.f a ∈ G.P N' n (m - 1))
    (hi : ∀ (x : X), ∀ N ∈ 𝓝 x, ∀ (n : ℤ), ∀ a ∈ F.P N n m, φ.f a ∈ G.P N n (m - 1) →
      ∃ N' ∈ 𝓝 x, a ∈ F.P N' n (m - 1)) : φ.IsLocalQuasiIso m := by
  rintro x N hN n ⟨p, v⟩ ⟨hp, hv⟩ ⟨-, hpv⟩
  have hp : p ∈ F.P N (n + 1) m := hp
  have hpv : φ.f p + G.d v ∈ G.P N (n + 1) (m - 1) := hpv
  obtain ⟨N₁, hN₁, a, ha, hva⟩ := hs x N hN n v hv
  have hle : N ∩ N₁ ⊆ N := inter_subset_left
  have hle₁ : N ∩ N₁ ⊆ N₁ := inter_subset_right
  obtain ⟨N₂, hN₂, h⟩ := hi x (N ∩ N₁) (Filter.inter_mem hN hN₁) (n + 1) (p + F.d a)
    (add_mem (F.anti hle hp) (F.d_mem (F.anti hle₁ ha))) <| by
      have := sub_mem (G.anti hle hpv) (G.d_mem (G.anti hle₁ hva))
      rwa [map_sub, ← φ.f_d, ← sub_add, add_sub_cancel_right, ← map_add] at this
  refine ⟨N₁ ∩ N₂, Filter.inter_mem hN₁ hN₂, (a, 0),
    ⟨F.anti inter_subset_left (by rwa [sub_add_cancel]), zero_mem _⟩, ?_, ?_⟩
  · show p - -F.d a ∈ F.P _ _ _
    rw [sub_neg_eq_add]
    exact F.anti inter_subset_right h
  · show v - (φ.f a + G.d 0) ∈ G.P _ _ _
    rw [map_zero, add_zero]
    exact G.anti inter_subset_left hva

end FurtherNotions.DeligneWeight.LocalComplex
