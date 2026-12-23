import Canon.Lemmas.LatticeDynamics.OperatorNet
import Canon.Quantum.CommutingProjectors
import Canon.Quantum.GraphLocal

/-!
# Sums of commuting local projectors on a graph

Rowell and Wang (Definition 4.5) consider a many-body system on a graph. An operator is `k`-local
if it is `A ⊗ Id` with `A` on a disk of radius `k` about a vertex, and a Hamiltonian `∑ Hᵢ` is a sum
of commuting local projectors if the `Hᵢ` are local projectors with `[Hᵢ, Hⱼ] = 0`. With these disks
as regions, these are the families of `Quantum.IsCommutingLocalProjectors`.

## Main results

* `Checks.exists_isCommutingLocalProjectors_disk_iff`: the definition of the page.
* `Checks.exists_sum_eq_isCommutingLocalProjectors_iff`: the same for the Hamiltonian.
-/

open Quantum LatticeDynamics

namespace Checks

variable {V : Type*} (Γ : SimpleGraph V) {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ι → Type*}
  [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)] (pos : ι → V ⊕ Γ.edgeSet) (k : ℕ)

/-- **The definition of Rowell and Wang.** The operators `H j` are commuting local projectors, for
the disks of radius `k` about some vertices as their regions, exactly when each is a `k`-local
orthogonal projection and all the commutators `[H i, H j]` vanish. -/
theorem exists_isCommutingLocalProjectors_disk_iff {J : Type*}
    (H : J → EuclideanSpace ℂ (∀ i, L i) →L[ℂ] EuclideanSpace ℂ (∀ i, L i)) :
    (∃ c : J → V, IsCommutingLocalProjectors (fun j => disk Γ pos (c j) k) H) ↔
      (∀ j, IsStarProjection (H j) ∧ IsGraphLocal Γ pos k (H j)) ∧
        ∀ i j, H i * H j - H j * H i = 0 := by
  constructor
  · rintro ⟨c, h⟩
    exact ⟨fun j => ⟨h.isStarProjection j, c j,
      mem_operatorNet.1 (mem_operatorNet_iff_support_subset.2 (h.support_subset j))⟩,
      fun i j => sub_eq_zero.2 (h.commute i j)⟩
  · rintro ⟨h, hc⟩
    choose hp c hA using h
    exact ⟨c, hp, fun j => mem_operatorNet_iff_support_subset.1 (mem_operatorNet.2 (hA j)),
      fun i j => sub_eq_zero.1 (hc i j)⟩

/-- **The Hamiltonian.** An operator is a sum of commuting `k`-local projectors in the sense of the
page exactly when it is the Hamiltonian of a finite family of the library's notion. -/
theorem exists_sum_eq_isCommutingLocalProjectors_iff
    (H : EuclideanSpace ℂ (∀ i, L i) →L[ℂ] EuclideanSpace ℂ (∀ i, L i)) :
    (∃ (n : ℕ) (Q : Fin n → EuclideanSpace ℂ (∀ i, L i) →L[ℂ] EuclideanSpace ℂ (∀ i, L i))
        (c : Fin n → V), H = ∑ j, Q j ∧
          IsCommutingLocalProjectors (fun j => disk Γ pos (c j) k) Q) ↔
      ∃ (n : ℕ) (Q : Fin n → EuclideanSpace ℂ (∀ i, L i) →L[ℂ] EuclideanSpace ℂ (∀ i, L i)),
        H = ∑ j, Q j ∧ (∀ j, IsStarProjection (Q j) ∧ IsGraphLocal Γ pos k (Q j)) ∧
          ∀ i j, Q i * Q j - Q j * Q i = 0 := by
  refine exists₂_congr fun n Q => ?_
  rw [← exists_isCommutingLocalProjectors_disk_iff Γ pos k Q]
  exact exists_and_left

end Checks
