/-
Types of pure elements at two strands.
-/
import Canon.Lemmas.BorderedKnot.CrossingGradings
import Canon.Lemmas.BorderedKnot.SourceCrossing.Rules

/-!
# Types of pure elements at two strands
-/

namespace BorderedKnot.SourceCrossing

open SliceState

variable {m k i : ℕ} {S : Finset ℕ}

/-- The type has the counts and the weights of the element. -/
theorem typeAt_spec (i : ℕ) (a : PureElement m k S) :
    (typeAt i a).1.shifts.left = countFrom a.left.1 i - countFrom a.right.1 i ∧
      (typeAt i a).1.shifts.right = countFrom a.left.1 (i + 1) - countFrom a.right.1 (i + 1) ∧
      (typeAt i a).1.weight₁ = a.weight i ∧ (typeAt i a).1.weight₂ = a.weight (i + 1) ∧
      (typeAt i a).1.shifts.Joins (i ∈ a.left.1) (i ∈ a.right.1) := by
  have hc : Close a.left.1 a.right.1 := not_not.1 fun h => a.not_vanishes (Or.inl h)
  have h1 := hc i
  have h2 := hc (i + 1)
  have h3 := countFrom_eq_succ_add_ind a.left.1 i
  have h4 := countFrom_eq_succ_add_ind a.right.1 i
  have h5 := countFrom_eq_succ_add_ind a.left.1 (i + 1)
  have h6 := countFrom_eq_succ_add_ind a.right.1 (i + 1)
  have h7 := Int.even_iff.1 (a.parity i)
  have h8 := Int.even_iff.1 (a.parity (i + 1))
  have hb : ∀ x : Finset ℕ, 0 ≤ ind x (i + 1) ∧ ind x (i + 1) ≤ 1 := fun x => by
    unfold ind; split_ifs <;> omega
  have h9 := hb a.left.1
  have h10 := hb a.right.1
  have h11 := a.min_le i
  have h12 := a.min_le (i + 1)
  rw [abs_le] at h11 h12
  clear hb hc
  simp only [typeAt, Nat.odd_iff]
  by_cases hl : i ∈ a.left.1 <;> by_cases hr : i ∈ a.right.1 <;>
    simp only [ind, hl, hr, if_true, if_false] at h3 h4 <;> split_ifs <;>
    simp only [Elementary.weight₁, Elementary.weight₂, Shifts.left, Shifts.right, Shifts.Joins, hl,
      hr, not_true_eq_false, not_false_eq_true, and_true, and_false, iff_self] <;> omega

/-- The type of a pure element from its data at the two strands. -/
theorem typeAt_eq {b : PureElement m k S} {e : Elementary} {K : Finset ℕ}
    (h₁ : e.shifts.left = countFrom b.left.1 i - countFrom b.right.1 i)
    (h₂ : e.shifts.right = countFrom b.left.1 (i + 1) - countFrom b.right.1 (i + 1))
    (h₃ : e.weight₁ = b.weight i) (h₄ : e.weight₂ = b.weight (i + 1))
    (h₅ : K = pairPoints i b.gens) : typeAt i b = (e, K) := by
  obtain ⟨k₁, k₂, k₃, k₄, -⟩ := typeAt_spec i b
  exact Prod.ext (Elementary.ext_weight (k₁.trans h₁.symm) (k₂.trans h₂.symm) (k₃.trans h₃.symm)
    (k₄.trans h₄.symm)) h₅.symm

/-- The points of a set at the two strands. -/
theorem mem_pairPoints {J : Finset ℕ} {j : ℕ} :
    j ∈ pairPoints i J ↔ (j = 1 ∨ j = 2) ∧ i + j - 1 ∈ J := by
  simp [pairPoints]

/-- The two strands have the numbers `1` and `2`. -/
theorem pairPoints_subset (i : ℕ) (J : Finset ℕ) : pairPoints i J ⊆ {1, 2} :=
  Finset.filter_subset _ _

/-- Two sets agree if they do at the two strands and elsewhere. -/
theorem eq_iff_pairPoints {J K : Finset ℕ} :
    J = K ↔ pairPoints i J = pairPoints i K ∧ ∀ t, t ≠ i → t ≠ i + 1 → (t ∈ J ↔ t ∈ K) := by
  refine ⟨fun h => h ▸ ⟨rfl, fun _ _ _ => Iff.rfl⟩, fun ⟨h, h'⟩ => Finset.ext fun t => ?_⟩
  by_cases h1 : t = i
  · have := Finset.ext_iff.1 h 1
    simpa [mem_pairPoints, h1] using this
  by_cases h2 : t = i + 1
  · have := Finset.ext_iff.1 h 2
    simpa [mem_pairPoints, h2] using this
  exact h' t h1 h2

/-- Exchange of the two strands. -/
theorem pairPoints_image (i : ℕ) (J : Finset ℕ) :
    pairPoints i (J.image (Equiv.swap i (i + 1))) = (pairPoints i J).image (Equiv.swap 1 2) := by
  ext j
  rw [mem_pairPoints, mem_image_swap, mem_image_swap (i := 1), mem_pairPoints]
  refine ⟨fun ⟨hj, h⟩ => ?_, fun ⟨hj, h⟩ => ?_⟩
  · obtain rfl | rfl := hj
    · simpa using h
    · simpa using h
  · obtain h1 | h1 := hj
    · obtain rfl : j = 2 := by rw [← Equiv.swap_apply_self 1 (1 + 1) j, h1]; rfl
      simpa using h
    · obtain rfl : j = 1 := by rw [← Equiv.swap_apply_self 1 (1 + 1) j, h1]; rfl
      simpa using h

/-- The points of a union. -/
theorem pairPoints_union (i : ℕ) (J K : Finset ℕ) :
    pairPoints i (J ∪ K) = pairPoints i J ∪ pairPoints i K := by
  ext j
  simp only [mem_pairPoints, Finset.mem_union]
  tauto

/-- The points after one of them is taken away. -/
theorem pairPoints_sdiff {j : ℕ} (hj : j = 1 ∨ j = 2) (J : Finset ℕ) :
    pairPoints i (J \ {i + j - 1}) = pairPoints i J \ {j} := by
  ext l
  simp only [mem_pairPoints, Finset.mem_sdiff, Finset.mem_singleton, and_assoc]
  refine and_congr_right fun hl => and_congr_right fun _ => not_congr ?_
  omega

/-- Two sets are disjoint if they are so at the two strands and elsewhere. -/
theorem disjoint_iff_pairPoints {J K : Finset ℕ} :
    Disjoint J K ↔ Disjoint (pairPoints i J) (pairPoints i K) ∧
      ∀ t, t ≠ i → t ≠ i + 1 → t ∈ J → t ∉ K := by
  simp only [Finset.disjoint_left, mem_pairPoints]
  refine ⟨fun h => ⟨fun j hj hj' => h hj.2 hj'.2, fun t _ _ => @h t⟩, fun ⟨h, h'⟩ t ht ht' => ?_⟩
  by_cases h1 : t = i
  · exact @h 1 (by simpa [h1] using ht) (by simpa [h1] using ht')
  by_cases h2 : t = i + 1
  · exact @h 2 (by simpa [h2] using ht) (by simpa [h2] using ht')
  exact h' t h1 h2 ht ht'

/-- The points of a larger set. -/
theorem pairPoints_mono {J K : Finset ℕ} (h : J ⊆ K) : pairPoints i J ⊆ pairPoints i K :=
  fun _ hj => mem_pairPoints.2 ((mem_pairPoints.1 hj).imp_right fun hj => h hj)

/-- Sets of exterior generators below a crossing. -/
theorem eq_image_iff {J G : Finset ℕ} :
    J = G.image (Equiv.swap i (i + 1)) ↔
      pairPoints i J = (pairPoints i G).image (Equiv.swap 1 2) ∧
        ∀ t, t ≠ i → t ≠ i + 1 → (t ∈ G ↔ t ∈ J) := by
  rw [eq_iff_pairPoints (i := i), pairPoints_image]
  refine and_congr_right fun _ => forall_congr' fun t => forall_congr' fun h =>
    forall_congr' fun h' => ?_
  rw [mem_image_swap, Equiv.swap_apply_of_ne_of_ne h h']
  exact iff_comm

/-! ### Weights -/

/-- The doubled weight at the left strand, with the exterior generator there. -/
def total₁ (a : Elementary × Finset ℕ) : ℕ := a.1.weight₁ + if 1 ∈ a.2 then 2 else 0

/-- The doubled weight at the right strand, with the exterior generator there. -/
def total₂ (a : Elementary × Finset ℕ) : ℕ := a.1.weight₂ + if 2 ∈ a.2 then 2 else 0

/-- The left point after the exchange. -/
theorem mem_image_swap₁ {J : Finset ℕ} : 1 ∈ J.image (Equiv.swap 1 2) ↔ 2 ∈ J :=
  mem_image_swap (i := 1)

/-- The right point after the exchange. -/
theorem mem_image_swap₂ {J : Finset ℕ} : 2 ∈ J.image (Equiv.swap 1 2) ↔ 1 ∈ J :=
  mem_image_swap (i := 1)

/-- The operations respect the weights. -/
theorem Action.weight {X Y as b} (h : Action X as b Y) :
    (total₁ b : ℤ) = (as.map total₂).sum + (X.grading.1 - Y.grading.1) / 2 ∧
      (total₂ b : ℤ) = (as.map total₁).sum + (X.grading.2 - Y.grading.2) / 2 := by
  cases h with
  | west | east => decide
  | one h J =>
    obtain ⟨⟨-, -, h₁, h₂⟩, -⟩ := h.spec
    simp only [total₁, total₂, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      mem_image_swap₁, mem_image_swap₂]
    push_cast
    constructor <;> omega
  | @exterior Y a b J K h r =>
    obtain ⟨-, -, j, hj, rfl, hu, h₁, h₂⟩ := exterior_spec h r
    simp only [total₁, total₂, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      mem_image_swap₁, mem_image_swap₂, Finset.mem_sdiff, Finset.mem_singleton]
    rw [show Corner.south.grading = (-1, -1) from rfl]
    push_cast
    obtain rfl | rfl : j = 2 ∨ j = 1 := hu.imp And.left And.left
    · simp [hj] at h₁ h₂ ⊢
      constructor <;> omega
    · simp [hj] at h₁ h₂ ⊢
      constructor <;> omega
  | @two Y a a' b h J J' hJ =>
    obtain ⟨⟨-, -, h₁, h₂⟩, -⟩ := h.spec
    have hd : ∀ j, ((if j ∈ J ∪ J' then 2 else 0 : ℕ) : ℤ) =
        (if j ∈ J then 2 else 0 : ℕ) + (if j ∈ J' then 2 else 0 : ℕ) := fun j => by
      by_cases h₁ : j ∈ J
      · simp [h₁, Finset.disjoint_left.1 hJ h₁]
      · simp [h₁]
    simp only [total₁, total₂, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      mem_image_swap₁, mem_image_swap₂, Nat.cast_add, hd]
    rw [show Corner.south.grading = (-1, -1) from rfl]
    constructor <;> omega

end BorderedKnot.SourceCrossing
