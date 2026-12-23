import Canon.Lemmas.Checks.PointedMorita.Morphisms
import Canon.Lemmas.Checks.PointedMorita.Proofs.OpenRestriction
import Canon.Lemmas.Checks.Proofs.PointedMorita.GridAlgebras
import Canon.Lemmas.Checks.Proofs.PointedMorita.HyperplaneBoxes

/-!
# Euclidean space with two parallel marked hyperplanes

An open box in `ℝⁿ`, stratified by the hyperplanes on which the first coordinate is zero or one, is
a basic neighbourhood of one of its points if it meets at most one of the hyperplanes.

## Main definitions and results

* `Topology.parallelStrata`: the strata of Euclidean space with two parallel marked hyperplanes.
* `Topology.exists_isStratifiedBasicNbhd_parallel`: boxes that meet at most one of the hyperplanes
  are basic neighbourhoods.
* `FactorizationHomology.ParallelGrid`: grids of boxes in this space.
-/

open TopologicalSpace

noncomputable section

namespace Topology

/-- The strata of Euclidean space with the marked hyperplanes on which the first coordinate is zero
or one: the hyperplanes, and the rest. -/
def parallelStrata (k : ℕ) (x : ULift.{0} (Fin (k + 1) → ℝ)) : ℕ :=
  if x.down 0 = 0 ∨ x.down 0 = 1 then k else k + 1

variable {k : ℕ} {lo hi : Fin (k + 1) → ℝ} {U : Opens (ULift.{0} (Fin (k + 1) → ℝ))}

/-- A box that one hyperplane cuts is a basic neighbourhood of any of its points there. -/
theorem isStratifiedBasicNbhd_of_cut {s : ULift.{0} (Fin (k + 1) → ℝ) → ℕ}
    (hU : ∀ x, x ∈ U ↔ ∀ d, lo d < x.down d ∧ x.down d < hi d) {x : ULift.{0} (Fin (k + 1) → ℝ)}
    (hx : x ∈ U) (hs : ∀ y ∈ U, s y = if y.down 0 = x.down 0 then k else k + 1) :
    IsStratifiedBasicNbhd (k + 2) s U x := by
  obtain ⟨φ, hφ⟩ := exists_homeomorph_box hU hx
  obtain ⟨e, he₀, he⟩ := exists_homeomorph_cone.{0} k
  refine ⟨hx, ULift.{0} Bool, inferInstance, inferInstance, fun _ => 0, ?_⟩
  rw [show s x = k from (hs x hx).trans (if_pos rfl)]
  let ψ := (φ.trans (Fin.consEquivL ℝ fun _ : Fin (k + 1) => ℝ).symm.toHomeomorph).trans
    ((Homeomorph.prodComm _ _).trans
      ((EuclideanSpace.equiv (Fin k) ℝ).symm.toHomeomorph.prodCongr e))
  have hψ : φ ⟨x, hx⟩ = 0 := funext fun d => (hφ _ d).2 rfl
  refine ⟨ψ, ?_, fun y => ?_, Prod.ext ?_ ?_⟩
  · change IsFilteredStratification (k + 2 - (k + 1)) _ _
    rw [show k + 2 - (k + 1) = 1 by omega]
    exact isFilteredStratification_discrete
  · exact (hs y.1 y.2).trans ((if_congr (hφ y 0).symm rfl rfl).trans (he (φ y 0)).symm)
  · change (EuclideanSpace.equiv (Fin k) ℝ).symm (fun i => φ ⟨x, hx⟩ i.succ) = 0
    rw [hψ]
    exact (EuclideanSpace.equiv (Fin k) ℝ).symm.map_zero
  · change e (φ ⟨x, hx⟩ 0) = _
    rw [hψ]
    exact he₀

/-- A box that meets at most one of the marked hyperplanes is a basic neighbourhood of one of its
points, on the hyperplane if it meets one. -/
theorem exists_isStratifiedBasicNbhd_parallel
    (hU : ∀ x, x ∈ U ↔ ∀ d, lo d < x.down d ∧ x.down d < hi d) (h : ∀ d, lo d < hi d) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ i + 1) (hj₂ : j ≤ 2) (hi₁ : (i : ℝ) - 1 < lo 0) (hi₂ : lo 0 < i)
    (hj₁ : (j : ℝ) - 1 < hi 0) (hj₃ : hi 0 < j) :
    ∃ x, IsStratifiedBasicNbhd (k + 2) (parallelStrata k) U x ∧
      parallelStrata k x = if i = j then k + 1 else k := by
  have hmid (d : Fin (k + 1)) : lo d < (lo d + hi d) / 2 ∧ (lo d + hi d) / 2 < hi d := by
    constructor <;> linarith [h d]
  obtain rfl | hne := eq_or_ne i j
  · have h' : ∀ y ∈ U, parallelStrata k y = k + 1 := fun y hy => by
      have hy := (hU y).1 hy 0
      have h₁ : (i : ℝ) - 1 < y.down 0 := hi₁.trans hy.1
      have h₂ : y.down 0 < i := hy.2.trans hj₃
      refine if_neg (not_or.2 ⟨fun e => ?_, fun e => ?_⟩)
      · rw [e] at h₁ h₂
        have h₂ : 0 < i := by exact_mod_cast h₂
        have h₁ : (i : ℝ) < 1 := by linarith
        have h₁ : i < 1 := by exact_mod_cast h₁
        omega
      · rw [e] at h₁ h₂
        have h₂ : 1 < i := by exact_mod_cast h₂
        have h₁ : (i : ℝ) < 2 := by linarith
        have h₁ : i < 2 := by exact_mod_cast h₁
        omega
    have hx : ULift.up (fun d => (lo d + hi d) / 2) ∈ U := (hU _).2 hmid
    obtain ⟨φ, -⟩ := exists_homeomorph_box hU hx
    exact ⟨_, isStratifiedBasicNbhd_of_homeomorph φ h' hx, (h' _ hx).trans (if_pos rfl).symm⟩
  · obtain rfl : j = i + 1 := by omega
    have hlo : lo 0 < i := hi₂
    have hhi : (i : ℝ) < hi 0 := by
      rw [Nat.cast_add, Nat.cast_one] at hj₁
      linarith
    let x : ULift.{0} (Fin (k + 1) → ℝ) := ⟨fun d => if d = 0 then i else (lo d + hi d) / 2⟩
    have hx₀ : x.down 0 = i := by simp only [x, if_true]
    have hx : x ∈ U := (hU _).2 fun d => by
      rcases eq_or_ne d 0 with rfl | hd
      · rw [hx₀]
        exact ⟨hlo, hhi⟩
      · rw [show x.down d = _ from if_neg hd]
        exact hmid d
    have hs : ∀ y ∈ U, parallelStrata k y = if y.down 0 = x.down 0 then k else k + 1 := fun y hy => by
      have hy := (hU y).1 hy 0
      have h₁ : (i : ℝ) - 1 < y.down 0 := hi₁.trans hy.1
      have h₂ : y.down 0 < i + 1 := by
        rw [Nat.cast_add, Nat.cast_one] at hj₃
        exact hy.2.trans hj₃
      refine if_congr ?_ rfl rfl
      rw [hx₀]
      have hi' : i = 0 ∨ i = 1 := by omega
      constructor
      · rintro (e | e)
        · rw [e] at h₁ h₂ ⊢
          have h₁ : (i : ℝ) < 1 := by linarith
          have h₁ : i < 1 := by exact_mod_cast h₁
          rw [show i = 0 by omega, Nat.cast_zero]
        · rw [e] at h₁ h₂ ⊢
          have h₂ : (0 : ℝ) < i := by linarith
          have h₂ : 0 < i := by exact_mod_cast h₂
          rw [show i = 1 by omega, Nat.cast_one]
      · intro e
        rcases hi' with rfl | rfl
        · exact .inl (e.trans Nat.cast_zero)
        · exact .inr (e.trans Nat.cast_one)
    exact ⟨x, isStratifiedBasicNbhd_of_cut hU hx hs, ((hs x hx).trans (if_pos rfl)).trans
      (if_neg hne).symm⟩

end Topology

namespace FactorizationHomology

open CategoryTheory Opposite SSet Simplicial InfinityCat Topology Checks.PointedMorita

/-- The lower ends of the intervals to which grids with two marked hyperplanes are subordinate:
`-1`, `0` and `1` in the first direction and `-1` in the others. -/
def parallelLower (k : ℕ) (d : Fin (k + 1)) (j : Fin ((chainIndex 2 (k + 1) d).len + 1)) : ℝ :=
  (j : ℕ) - 1

/-- The upper ends of the intervals to which grids with two marked hyperplanes are subordinate:
`0`, `1` and `2` in the first direction and `1` in the others. -/
def parallelUpper (k : ℕ) (d : Fin (k + 1)) (j : Fin ((chainIndex 2 (k + 1) d).len + 1)) : ℝ :=
  if d = 0 then (j : ℕ) else 1

theorem parallelLower_lt_parallelUpper (k : ℕ) (d : Fin (k + 1)) (j) :
    parallelLower k d j < parallelUpper k d j := by
  rw [parallelLower, parallelUpper]
  split_ifs with hd
  · linarith
  · have : (chainIndex 2 (k + 1) d).len = 0 :=
      congrArg SimplexCategory.len (if_neg fun h => hd (Fin.ext h))
    have hj : (j : ℕ) = 0 := by omega
    rw [hj]
    norm_num

theorem parallelUpper_le_parallelLower (k : ℕ) (d : Fin (k + 1)) (i j) (h : i < j) :
    parallelUpper k d i ≤ parallelLower k d j := by
  rw [parallelLower, parallelUpper]
  split_ifs with hd
  · exact le_sub_iff_add_le.2 (by exact_mod_cast Nat.succ_le_of_lt h)
  · have : (chainIndex 2 (k + 1) d).len = 0 :=
      congrArg SimplexCategory.len (if_neg fun h => hd (Fin.ext h))
    have hj : (i : ℕ) < j := h
    omega

/-- The grids of boxes in Euclidean space with the marked hyperplanes on which the first coordinate
is zero or one. -/
abbrev ParallelGrid (k : ℕ) : Type :=
  Grid.{0} (chainIndex 2 (k + 1)) (parallelLower k) (parallelUpper k)

end FactorizationHomology
