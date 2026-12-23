/-
Lemmas only: the degrees of the classes of a staircase.
-/
import Canon.Lemmas.FloerApplications.LensSpace.RegionClass
import Canon.Lemmas.FloerAnalysis.ALG.StaircaseCount

/-!
# The degrees of a staircase

In a staircase one of the column `C{i = 0, j ≤ m}` and the row `C{i < 0, j = m}` is acyclic and
the other has one class; its degree is the degree at `m`.  Going from `m` down to `m - 1` it drops
by two when the column below `m` is acyclic and is kept otherwise, and the point `(0, m)` has its
class in the degree at `m`, or one above when the column up to `m` is acyclic.  So two staircases
with the same signed counts by level and the same degree far up have the same degrees everywhere.

## Main results

* `FarFloer.LensSpace.levelSum_le_eq_regionRank`: the signed count is the rank of the column.
* `FarFloer.LensSpace.hasRegionClass_point_iff_of_levelSum_eq`: two staircases.
-/

noncomputable section

namespace FarFloer.LensSpace

open Finsupp Module HeegaardFloer KnotFloer FloerAnalysis

variable {G : Type*} {D : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2)} {A M : G → ℤ}

/-- The degree at `m`: the class of the column up to `m` or of the row at `m` left of the axis. -/
def HasStepClass (D : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2)) (A M : G → ℤ) (m k : ℤ) :
    Prop :=
  HasRegionClass D A M {p | p.1 = 0 ∧ p.2 < m + 1} k ∨
    HasRegionClass D A M {p | p.1 < 0 ∧ p.2 = m} k

variable [Fintype G] (hD : D ∘ₗ D = 0)
  (hfil : ∀ p q, D (single p 1) q ≠ 0 → q.2 ≤ p.2 ∧ q.2 + A q.1 ≤ p.2 + A p.1)
  (hU : ∀ x y a b, D (single (x, a + 1) 1) (y, b + 1) = D (single (x, a) 1) (y, b))
  (hdeg : ∀ p q, D (single p 1) q ≠ 0 → M q.1 + 2 * q.2 = M p.1 + 2 * p.2 - 1)
  (hA : ∀ s, regionRank D A {p : ℤ × ℤ | max p.1 (p.2 - s) = 0} = 1)
  (hχ : ∑ x : G, ((M x).negOnePow : ℤ) = 1)

include hD hfil hdeg in
/-- An acyclic region has signed count zero on the levels it meets. -/
theorem levelSum_eq_zero_of_regionRank {S : Set (ℤ × ℤ)} (a : G → ℤ) (P : ℤ → Prop)
    [DecidablePred P] (hS : ∀ x b, ((b, b + A x) ∈ S ↔ P (A x) ∧ b = a x))
    (hconv : ∀ p ∈ S, ∀ q ∈ S, ∀ t : ℤ × ℤ, q.1 ≤ t.1 → q.2 ≤ t.2 → t.1 ≤ p.1 → t.2 ≤ p.2 → t ∈ S)
    (h : regionRank D A S = 0) : levelSum M A P = 0 := by
  classical
  let e : {x // P (A x)} ≃ (regionBasis A S : Set (G × ℤ)) :=
    ⟨fun x => ⟨(x, a x), (hS _ _).2 ⟨x.2, rfl⟩⟩,
      fun p => ⟨(p : G × ℤ).1, ((hS (p : G × ℤ).1 (p : G × ℤ).2).1 p.2).1⟩, fun x => rfl,
      fun p => Subtype.ext (Prod.ext rfl ((hS (p : G × ℤ).1 (p : G × ℤ).2).1 p.2).2.symm)⟩
  let _ : Fintype (regionBasis A S : Set (G × ℤ)) := Fintype.ofEquiv _ e
  rw [levelSum, Finset.sum_subtype (p := fun x => P (A x)) _ (fun x => by simp)]
  exact (Equiv.sum_comp e fun p => ((M (p : G × ℤ).1).negOnePow : ℤ)).trans
    (sum_negOnePow_eq_zero (projection_comp_self hD fun p hp r hr y h1 h2 =>
      hconv _ hp _ hr (y.2, y.2 + A y.1) (hfil _ _ h2).1 (hfil _ _ h2).2 (hfil _ _ h1).1
        (hfil _ _ h1).2) hdeg h)

include hD hfil hU hdeg hA hχ in
/-- **The signed count of the levels up to `m` is the rank of the column up to `m`.** -/
theorem levelSum_le_eq_regionRank (m : ℤ) :
    levelSum M A (· ≤ m) = regionRank D A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < m + 1} := by
  classical
  rcases Nat.add_eq_one_iff.1 (regionRank_row_add_column_eq_one hD hfil hU hA m) with h | h
  · have h1 := levelSum_eq_zero_of_regionRank hD hfil hdeg (fun x => m - A x) (fun i => ¬i ≤ m)
      (S := {p : ℤ × ℤ | p.1 < 0 ∧ p.2 = m})
      (fun x b => by simp only [Set.mem_ofPred_eq]; omega)
      (fun p hp q hq t _ _ _ _ => by simp only [Set.mem_ofPred_eq] at hp hq ⊢; omega) h.1
    have h2 : levelSum M A (· ≤ m) + levelSum M A (fun i => ¬i ≤ m) = 1 := by
      rw [levelSum, levelSum, Finset.sum_filter_add_sum_filter_not]
      exact hχ
    rw [h.2]
    omega
  · rw [h.2]
    exact levelSum_eq_zero_of_regionRank hD hfil hdeg (fun _ => 0) (· ≤ m)
      (fun x b => by simp only [Set.mem_ofPred_eq]; omega)
      (fun p hp q hq t _ _ _ _ => by simp only [Set.mem_ofPred_eq] at hp hq ⊢; omega) h.2

omit [Fintype G] in
include hdeg in
/-- A map of classes between two regions of rank one is a bijection of degrees. -/
theorem hasRegionClass_iff_of_imp {S T : Set (ℤ × ℤ)} [Finite (regionBasis A S : Set (G × ℤ))]
    [Finite (regionBasis A T : Set (G × ℤ))] {c : ℤ}
    (h : ∀ k, HasRegionClass D A M S k → HasRegionClass D A M T (k + c))
    (hS : regionRank D A S ≠ 0) (hT : regionRank D A T ≤ 1) (k : ℤ) :
    HasRegionClass D A M S k ↔ HasRegionClass D A M T (k + c) := by
  refine ⟨h k, fun hk => ?_⟩
  obtain ⟨k', hk'⟩ := exists_hasRegionClass hdeg hS
  have := hasRegionClass_unique hdeg hT hk (h k' hk')
  obtain rfl : k = k' := by omega
  exact hk'

include hD hfil hU hdeg hA in
/-- **One step**: the degree at `m - 1` and the class of the point `(0, m)` from the degree at
`m`. -/
theorem staircase_step (m : ℤ) :
    (∀ k, HasStepClass D A M (m - 1) k ↔ HasStepClass D A M m
      (k + if regionRank D A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < m} = 0 then 2 else 0)) ∧
    ∀ k, HasRegionClass D A M {p | p.1 = 0 ∧ p.2 = m} k ↔
      regionRank D A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < m} ≠
          regionRank D A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < m + 1} ∧
        HasStepClass D A M m
          (k - if regionRank D A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < m + 1} = 0 then 1 else 0) := by
  classical
  have := finite_closedRow (A := A) (G := G) m
  have := finite_row (A := A) (G := G) m
  have := finite_row (A := A) (G := G) (m - 1)
  have := finite_column (A := A) (G := G) 0 m
  have := finite_column (A := A) (G := G) 0 (m + 1)
  have := finite_point (A := A) (G := G) 0 m
  have k₁ := regionRank_row_add_column_eq_one hD hfil hU hA m
  have k₂ := regionRank_row_add_column hD hfil hU m (hA _) (hA _)
  have hp1 := finrank_homology_point_le_one hD hfil hU hA m
  have hset : {p : ℤ × ℤ | p.1 < 0 ∧ p.2 = m - 1} =
      {p : ℤ × ℤ | (p.1 + 1, p.2 + 1) ∈ {p : ℤ × ℤ | p.1 ≤ 0 ∧ p.2 = m}} := by
    ext p
    simp only [Set.mem_ofPred_eq]
    omega
  have hx : regionRank D A {p : ℤ × ℤ | p.1 < 0 ∧ p.2 = m - 1} =
      regionRank D A {p : ℤ × ℤ | p.1 ≤ 0 ∧ p.2 = m} := by
    rw [hset]
    exact regionRank_translate hU _
  have hshift : ∀ k, HasRegionClass D A M {p | p.1 < 0 ∧ p.2 = m - 1} k ↔
      HasRegionClass D A M {p | p.1 ≤ 0 ∧ p.2 = m} (k + 2) := fun k => by
    rw [hset]
    exact hasRegionClass_translate_iff hU _ k
  -- the closed row is the row and the point, the column up to `m` the one below and the point
  have uR : {p : ℤ × ℤ | p.1 ≤ 0 ∧ p.2 = m} =
      {p : ℤ × ℤ | p.1 < 0 ∧ p.2 = m} ∪ {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = m} := by
    ext p; simp only [Set.mem_union, Set.mem_ofPred_eq]; omega
  have uC : {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < m + 1} =
      {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < m} ∪ {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = m} := by
    ext p; simp only [Set.mem_union, Set.mem_ofPred_eq]; omega
  have dR : Disjoint {p : ℤ × ℤ | p.1 < 0 ∧ p.2 = m} {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = m} :=
    Set.disjoint_left.2 fun p h1 h2 => by simp only [Set.mem_ofPred_eq] at h1 h2; omega
  have dC : Disjoint {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < m} {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = m} :=
    Set.disjoint_left.2 fun p h1 h2 => by simp only [Set.mem_ofPred_eq] at h1 h2; omega
  have lR : ∀ s ∈ {p : ℤ × ℤ | p.1 < 0 ∧ p.2 = m}, ∀ q ∈ {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = m},
      ¬(q.1 ≤ s.1 ∧ q.2 ≤ s.2) := fun s hs q hq => by
    simp only [Set.mem_ofPred_eq] at hs hq; omega
  have lC : ∀ s ∈ {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < m}, ∀ q ∈ {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = m},
      ¬(q.1 ≤ s.1 ∧ q.2 ≤ s.2) := fun s hs q hq => by
    simp only [Set.mem_ofPred_eq] at hs hq; omega
  have vR : ∀ p ∈ {p : ℤ × ℤ | p.1 ≤ 0 ∧ p.2 = m}, ∀ q ∈ {p : ℤ × ℤ | p.1 ≤ 0 ∧ p.2 = m},
      ∀ t : ℤ × ℤ, q.1 ≤ t.1 → q.2 ≤ t.2 → t.1 ≤ p.1 → t.2 ≤ p.2 →
      t ∈ {p : ℤ × ℤ | p.1 ≤ 0 ∧ p.2 = m} := fun p hp q hq t _ _ _ _ => by
    simp only [Set.mem_ofPred_eq] at hp hq ⊢; omega
  have vC : ∀ p ∈ {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < m + 1}, ∀ q ∈ {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < m + 1},
      ∀ t : ℤ × ℤ, q.1 ≤ t.1 → q.2 ≤ t.2 → t.1 ≤ p.1 → t.2 ≤ p.2 →
      t ∈ {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < m + 1} := fun p hp q hq t _ _ _ _ => by
    simp only [Set.mem_ofPred_eq] at hp hq ⊢; omega
  obtain ⟨cR, eR⟩ := regionRank_union hD hfil uR dR lR fun q hq s hs t h1 h2 h3 h4 =>
    uR ▸ vR q (uR ▸ Or.inr hq) s (uR ▸ Or.inl hs) t h1 h2 h3 h4
  obtain ⟨cC, eC⟩ := regionRank_union hD hfil uC dC lC fun q hq s hs t h1 h2 h3 h4 =>
    uC ▸ vC q (uC ▸ Or.inr hq) s (uC ▸ Or.inl hs) t h1 h2 h3 h4
  have none : ∀ {S : Set (ℤ × ℤ)} [Finite (regionBasis A S : Set (G × ℤ))],
      regionRank D A S = 0 → ∀ k, ¬HasRegionClass D A M S k :=
    fun h k hk => hk.regionRank_ne_zero h
  simp only [HasStepClass, sub_add_cancel]
  rcases Nat.add_eq_one_iff.1 k₂ with ⟨hE', hC⟩ | ⟨hE', hC⟩ <;>
    rcases Nat.add_eq_one_iff.1 k₁ with ⟨hE, hC'⟩ | ⟨hE, hC'⟩
  · -- columns of rank one below and up to `m`
    have hP : regionRank D A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = m} = 0 := by omega
    refine ⟨fun k => ?_, fun k => ⟨fun h => (none hP k h).elim, fun h => ?_⟩⟩
    · rw [if_neg (by omega), or_iff_left (none hE' k), or_iff_left (none hE _)]
      exact hasRegionClass_iff_of_imp hdeg (fun k hk => by
        simpa using hasRegionClass_union_of_lower hD hfil uC dC lC vC hP hk) (by omega) (by omega) k
    · omega
  · -- the class moves from the column to the row
    have hP : regionRank D A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = m} = 1 := by omega
    have h1 : ∀ k, HasRegionClass D A M {p | p.1 = 0 ∧ p.2 = m} k ↔
        HasRegionClass D A M {p | p.1 = 0 ∧ p.2 < m} (k + -1) :=
      hasRegionClass_iff_of_imp hdeg (fun k hk => by
        simpa [← sub_eq_add_neg] using
          hasRegionClass_lower_of_upper hD hfil uC dC lC vC hdeg (by omega) hk)
        (by omega) (by omega)
    have h2 : ∀ k, HasRegionClass D A M {p | p.1 = 0 ∧ p.2 = m} k ↔
        HasRegionClass D A M {p | p.1 < 0 ∧ p.2 = m} (k + -1) :=
      hasRegionClass_iff_of_imp hdeg (fun k hk => by
        simpa [← sub_eq_add_neg] using
          hasRegionClass_lower_of_upper hD hfil uR dR lR vR hdeg (by omega) hk)
        (by omega) (by omega)
    refine ⟨fun k => ?_, fun k => ?_⟩
    · rw [if_neg (by omega), add_zero, or_iff_left (none hE' k), or_iff_right (none hC' _)]
      simpa using (h1 (k + 1)).symm.trans (h2 (k + 1))
    · rw [if_pos hC', or_iff_right (none hC' _), h2 k, ← sub_eq_add_neg]
      exact ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
  · -- the class moves from the row to the column
    have hP : regionRank D A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = m} = 1 := by omega
    have h1 : ∀ k, HasRegionClass D A M {p | p.1 ≤ 0 ∧ p.2 = m} k ↔
        HasRegionClass D A M {p | p.1 = 0 ∧ p.2 = m} (k + 0) :=
      hasRegionClass_iff_of_imp hdeg (fun k hk => by
        simpa using hasRegionClass_upper_of_union hD hfil uR lR vR hE hk) (by omega) (by omega)
    have h2 : ∀ k, HasRegionClass D A M {p | p.1 = 0 ∧ p.2 < m + 1} k ↔
        HasRegionClass D A M {p | p.1 = 0 ∧ p.2 = m} (k + 0) :=
      hasRegionClass_iff_of_imp hdeg (fun k hk => by
        simpa using hasRegionClass_upper_of_union hD hfil uC lC vC hC hk) (by omega) (by omega)
    refine ⟨fun k => ?_, fun k => ?_⟩
    · rw [if_pos hC, or_iff_right (none hC k), or_iff_left (none hE _), hshift, h1, h2]
    · rw [if_neg (by omega), sub_zero, or_iff_left (none hE _), h2, add_zero]
      exact ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
  · -- both columns acyclic
    have hP : regionRank D A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = m} = 0 := by omega
    refine ⟨fun k => ?_, fun k => ⟨fun h => (none hP k h).elim, fun h => ?_⟩⟩
    · rw [if_pos hC, or_iff_right (none hC k), or_iff_right (none hC' _), hshift]
      simpa using (hasRegionClass_iff_of_imp hdeg (c := 0) (fun k hk => by
        simpa using hasRegionClass_union_of_lower hD hfil uR dR lR vR hP hk) (by omega) (by omega)
        (k + 2)).symm
    · omega

end FarFloer.LensSpace

namespace FarFloer.LensSpace

open Finsupp Module HeegaardFloer KnotFloer FloerAnalysis

variable {G G' : Type*} [Fintype G] [Fintype G']
  {D : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2)} {A M : G → ℤ}
  {D' : (G' × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G' × ℤ →₀ ZMod 2)} {A' M' : G' → ℤ}
  (hD : D ∘ₗ D = 0)
  (hfil : ∀ p q, D (single p 1) q ≠ 0 → q.2 ≤ p.2 ∧ q.2 + A q.1 ≤ p.2 + A p.1)
  (hU : ∀ x y a b, D (single (x, a + 1) 1) (y, b + 1) = D (single (x, a) 1) (y, b))
  (hdeg : ∀ p q, D (single p 1) q ≠ 0 → M q.1 + 2 * q.2 = M p.1 + 2 * p.2 - 1)
  (hA : ∀ s, regionRank D A {p : ℤ × ℤ | max p.1 (p.2 - s) = 0} = 1)
  (hχ : ∑ x : G, ((M x).negOnePow : ℤ) = 1)
  (hD' : D' ∘ₗ D' = 0)
  (hfil' : ∀ p q, D' (single p 1) q ≠ 0 → q.2 ≤ p.2 ∧ q.2 + A' q.1 ≤ p.2 + A' p.1)
  (hU' : ∀ x y a b, D' (single (x, a + 1) 1) (y, b + 1) = D' (single (x, a) 1) (y, b))
  (hdeg' : ∀ p q, D' (single p 1) q ≠ 0 → M' q.1 + 2 * q.2 = M' p.1 + 2 * p.2 - 1)
  (hA' : ∀ s, regionRank D' A' {p : ℤ × ℤ | max p.1 (p.2 - s) = 0} = 1)
  (hχ' : ∑ x : G', ((M' x).negOnePow : ℤ) = 1)

include hD hfil hU hdeg hA hχ hD' hfil' hU' hdeg' hA' hχ' in
/-- **Two staircases with the same signed counts and the same degree far up have their points'
classes in the same degrees.** -/
theorem hasRegionClass_point_iff_of_levelSum_eq
    (hsum : ∀ m, levelSum M A (· ≤ m) = levelSum M' A' (· ≤ m)) {N : ℤ}
    (htop : ∀ m, N ≤ m → ∀ k, HasStepClass D A M m k ↔ HasStepClass D' A' M' m k) (m k : ℤ) :
    HasRegionClass D A M {p | p.1 = 0 ∧ p.2 = m} k ↔
      HasRegionClass D' A' M' {p | p.1 = 0 ∧ p.2 = m} k := by
  have hr : ∀ j, regionRank D A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < j} =
      regionRank D' A' {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < j} := fun j => by
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have h1 := levelSum_le_eq_regionRank hD hfil hU hdeg hA hχ i
    have h2 := levelSum_le_eq_regionRank hD' hfil' hU' hdeg' hA' hχ' i
    have h3 := hsum i
    omega
  have hs : ∀ j k, HasStepClass D A M j k ↔ HasStepClass D' A' M' j k := fun j => by
    by_cases hj : N ≤ j
    · exact htop j hj
    · have hle : j ≤ N := by omega
      clear hj
      induction j, hle using Int.leInductionDown with
      | base => exact htop N le_rfl
      | pred i hi ih =>
        intro k
        rw [(staircase_step hD hfil hU hdeg hA i).1 k,
          (staircase_step hD' hfil' hU' hdeg' hA' i).1 k, hr]
        exact ih _
  rw [(staircase_step hD hfil hU hdeg hA m).2 k, (staircase_step hD' hfil' hU' hdeg' hA' m).2 k,
    hr, hr, hs]

end FarFloer.LensSpace

end
