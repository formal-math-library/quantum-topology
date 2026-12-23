import Canon.KhovanovRozansky.MarkedGraph
import Canon.Lemmas.KhovanovRozansky.DiscCurves
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Tests for marked graphs in a disc
-/

namespace KhovanovRozansky.MarkedGraphSanity

open Set DiscCurves MarkedGraph

variable {a b c : ℕ}

/-! ### Properties of every marked graph -/

/-- No point of a wide edge lies on the boundary circle. -/
theorem wide_notMem_sphere (Γ : MarkedGraph a b c) (k : Fin a) (t : unitInterval) :
    Γ.wide k t ∉ Metric.sphere (0 : ℂ) 1 := by
  intro h
  have := Γ.wide_mem_ball k t
  rw [mem_ball_zero_iff] at this
  rw [mem_sphere_zero_iff_norm] at h
  linarith

/-- An oriented edge is on the boundary circle only at its ends. -/
theorem eq_zero_or_eq_one_of_mem_sphere (Γ : MarkedGraph a b c) (i : Fin b) (t : unitInterval)
    (h : Γ.edge i t ∈ Metric.sphere (0 : ℂ) 1) : t = 0 ∨ t = 1 := by
  by_contra hne
  push Not at hne
  have := Γ.edge_mem_ball i t hne.1 hne.2
  rw [mem_ball_zero_iff] at this
  rw [mem_sphere_zero_iff_norm] at h
  linarith

/-- The boundary points are marks: `∂Γ ⊆ m(Γ)`. -/
theorem boundary_subset_marks (Γ : MarkedGraph a b c) : Γ.boundary ⊆ Γ.marks := by
  rintro p ⟨hp, i, rfl | rfl⟩
  · exact Γ.boundary_mem_marks i 0 hp
  · exact Γ.boundary_mem_marks i 1 hp

/-- The boundary points are exactly the marks on the boundary circle. -/
theorem boundary_eq_marks_inter_sphere (Γ : MarkedGraph a b c) :
    Γ.boundary = (Γ.marks : Set ℂ) ∩ Metric.sphere (0 : ℂ) 1 := by
  refine Subset.antisymm (fun p hp => ⟨boundary_subset_marks Γ hp, hp.1⟩) ?_
  rintro p ⟨hm, hs⟩
  rcases Γ.marks_subset hm with h | h
  · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 h
    rcases eq_zero_or_eq_one_of_mem_sphere Γ i t hs with rfl | rfl
    · exact ⟨hs, i, Or.inl rfl⟩
    · exact ⟨hs, i, Or.inr rfl⟩
  · obtain ⟨j, z, rfl⟩ := mem_iUnion.1 h
    have := Γ.loop_mem_ball j z
    rw [mem_ball_zero_iff] at this
    rw [mem_sphere_zero_iff_norm] at hs
    linarith

/-- There are finitely many boundary points. -/
theorem finite_boundary (Γ : MarkedGraph a b c) : Γ.boundary.Finite :=
  Γ.marks.finite_toSet.subset (boundary_subset_marks Γ)

/-- An oriented edge is an injective curve: it does not pass twice through a point, and its two
ends are distinct. -/
theorem injective_edge (Γ : MarkedGraph a b c) (i : Fin b) : Function.Injective (Γ.edge i) := by
  intro s t h
  rcases Γ.edge_injective i i s t h with h' | ⟨k, t', h'⟩
  · exact h'.2
  · rcases Γ.edge_eq_wide i s k t' h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases Γ.edge_eq_wide i t k 0 (h ▸ h') with ⟨rfl, -⟩ | ⟨-, h0⟩
      · rfl
      · exact (zero_ne_one h0).elim
    · rcases Γ.edge_eq_wide i t k 1 (h ▸ h') with ⟨-, h0⟩ | ⟨rfl, -⟩
      · exact (zero_ne_one h0.symm).elim
      · rfl

/-- Every boundary point is an end of exactly one oriented edge, and it is not both the start
and the end of an edge. -/
theorem existsUnique_edge_of_mem_boundary (Γ : MarkedGraph a b c) {p : ℂ}
    (hp : p ∈ Γ.boundary) :
    (∃! i, Γ.edge i 0 = p ∨ Γ.edge i 1 = p) ∧ ¬ ((∃ i, Γ.edge i 0 = p) ∧ ∃ i, Γ.edge i 1 = p) := by
  have key : ∀ i i' s t, Γ.edge i s = p → Γ.edge i' t = p → i = i' ∧ s = t := by
    intro i i' s t h h'
    rcases Γ.edge_injective i i' s t (h.trans h'.symm) with h'' | ⟨k, t', h''⟩
    · exact h''
    · exact (wide_notMem_sphere Γ k t' (h'' ▸ h ▸ hp.1)).elim
  obtain ⟨hs, i, hi⟩ := hp
  refine ⟨⟨i, hi, fun i' hi' => ?_⟩, ?_⟩
  · rcases hi with hi | hi <;> rcases hi' with hi' | hi'
    · exact (key i' i 0 0 hi' hi).1
    · exact (key i' i 1 0 hi' hi).1
    · exact (key i' i 0 1 hi' hi).1
    · exact (key i' i 1 1 hi' hi).1
  · rintro ⟨⟨i₀, h₀⟩, i₁, h₁⟩
    exact zero_ne_one (key i₀ i₁ 0 1 h₀ h₁).2

/-- The end `wide k 0` of a wide edge is a trivalent vertex: apart from the wide edge, exactly
two ends of oriented edges lie there, and the edges arrive there. -/
theorem ncard_edge_eq_wide_zero (Γ : MarkedGraph a b c) (k : Fin a) :
    {p : Fin b × unitInterval | Γ.edge p.1 p.2 = Γ.wide k 0}.ncard = 2 ∧
      ∀ p : Fin b × unitInterval, Γ.edge p.1 p.2 = Γ.wide k 0 → p.2 = 1 := by
  have h1 : ∀ p : Fin b × unitInterval, Γ.edge p.1 p.2 = Γ.wide k 0 → p.2 = 1 := by
    intro p hp
    rcases Γ.edge_eq_wide p.1 p.2 k 0 hp with h | h
    · exact h.1
    · exact (zero_ne_one h.2).elim
  refine ⟨?_, h1⟩
  have : {p : Fin b × unitInterval | Γ.edge p.1 p.2 = Γ.wide k 0} =
      (fun i => (i, (1 : unitInterval))) '' {i | Γ.edge i 1 = Γ.wide k 0} := by
    ext p
    constructor
    · intro hp
      have h := h1 p hp
      refine ⟨p.1, ?_, Prod.ext rfl h.symm⟩
      change Γ.edge p.1 1 = Γ.wide k 0
      rw [← h]
      exact hp
    · rintro ⟨i, hi, rfl⟩
      exact hi
  rw [this, ncard_image_of_injective _ (fun i i' h => congrArg Prod.fst h)]
  exact Γ.ncard_in k

/-- The end `wide k 1` of a wide edge is a trivalent vertex: apart from the wide edge, exactly
two ends of oriented edges lie there, and the edges leave from there. -/
theorem ncard_edge_eq_wide_one (Γ : MarkedGraph a b c) (k : Fin a) :
    {p : Fin b × unitInterval | Γ.edge p.1 p.2 = Γ.wide k 1}.ncard = 2 ∧
      ∀ p : Fin b × unitInterval, Γ.edge p.1 p.2 = Γ.wide k 1 → p.2 = 0 := by
  have h1 : ∀ p : Fin b × unitInterval, Γ.edge p.1 p.2 = Γ.wide k 1 → p.2 = 0 := by
    intro p hp
    rcases Γ.edge_eq_wide p.1 p.2 k 1 hp with h | h
    · exact (zero_ne_one h.2.symm).elim
    · exact h.1
  refine ⟨?_, h1⟩
  have : {p : Fin b × unitInterval | Γ.edge p.1 p.2 = Γ.wide k 1} =
      (fun i => (i, (0 : unitInterval))) '' {i | Γ.edge i 0 = Γ.wide k 1} := by
    ext p
    constructor
    · intro hp
      have h := h1 p hp
      refine ⟨p.1, ?_, Prod.ext rfl h.symm⟩
      change Γ.edge p.1 0 = Γ.wide k 1
      rw [← h]
      exact hp
    · rintro ⟨i, hi, rfl⟩
      exact hi
  rw [this, ncard_image_of_injective _ (fun i i' h => congrArg Prod.fst h)]
  exact Γ.ncard_out k

/-- No mark is a vertex, and every oriented edge with both ends at vertices has a mark strictly
between its ends. -/
theorem exists_mark_of_internal (Γ : MarkedGraph a b c) (i : Fin b)
    (h0 : Γ.edge i 0 ∉ Metric.sphere (0 : ℂ) 1) (h1 : Γ.edge i 1 ∉ Metric.sphere (0 : ℂ) 1) :
    ∃ t, t ≠ 0 ∧ t ≠ 1 ∧ Γ.edge i t ∈ Γ.marks := by
  obtain ⟨t, ht⟩ := Γ.exists_mark i h0 h1
  refine ⟨t, ?_, ?_, ht⟩
  · rintro rfl
    obtain ⟨k, hk⟩ := (Γ.edge_zero i).resolve_left h0
    exact Γ.wide_notMem_marks k 1 (hk ▸ ht)
  · rintro rfl
    obtain ⟨k, hk⟩ := (Γ.edge_one i).resolve_left h1
    exact Γ.wide_notMem_marks k 0 (hk ▸ ht)

/-! ### The diameter -/

/-- The graph whose only edge is the diameter from `-1` to `1`, with marks `m`. -/
noncomputable def arcGraph (m : Finset ℂ) (hm₀ : (-1 : ℂ) ∈ m) (hm₁ : (1 : ℂ) ∈ m)
    (hm : ∀ z ∈ m, z.im = 0 ∧ |z.re| ≤ 1) : MarkedGraph 0 1 0 where
  wide k := k.elim0
  edge _ := diameter
  loop j := j.elim0
  marks := m
  wide_mem_ball k := k.elim0
  loop_mem_ball j := j.elim0
  edge_mem_ball _ t h0 h1 := diameter_mem_ball t h0 h1
  edge_zero _ := Or.inl ((diameter_mem_sphere_iff 0).2 (Or.inl rfl))
  edge_one _ := Or.inl ((diameter_mem_sphere_iff 1).2 (Or.inr rfl))
  wide_injective k := k.elim0
  loop_injective j := j.elim0
  edge_injective _ _ _ _ h := Or.inl ⟨Subsingleton.elim _ _, diameter_injective h⟩
  edge_eq_wide _ _ k := k.elim0
  loop_ne_wide j := j.elim0
  loop_ne_edge j := j.elim0
  ncard_in k := k.elim0
  ncard_out k := k.elim0
  marks_subset z hz := Or.inl (mem_iUnion.2 ⟨0, mem_range_diameter.2 (hm z hz)⟩)
  wide_notMem_marks k := k.elim0
  boundary_mem_marks _ t ht := by
    rcases (diameter_mem_sphere_iff t).1 ht with rfl | rfl
    · rw [diameter_zero]
      exact hm₀
    · rw [diameter_one]
      exact hm₁
  exists_mark _ h0 := absurd ((diameter_mem_sphere_iff 0).2 (Or.inl rfl)) h0

/-- The diameter is a marked graph in the disc exactly for the finite sets of marks on it that
contain its two ends: the two boundary points are marks, and further marks are allowed. -/
theorem exists_diameter_iff (m : Finset ℂ) :
    (∃ Γ : MarkedGraph 0 1 0, Γ.edge = (fun _ => diameter) ∧ Γ.marks = m) ↔
      (-1 : ℂ) ∈ m ∧ (1 : ℂ) ∈ m ∧ ∀ z ∈ m, z.im = 0 ∧ |z.re| ≤ 1 := by
  constructor
  · rintro ⟨Γ, hΓ, rfl⟩
    have h0 := Γ.boundary_mem_marks 0 0
    have h1 := Γ.boundary_mem_marks 0 1
    rw [hΓ] at h0 h1
    refine ⟨?_, ?_, fun z hz => ?_⟩
    · simpa [diameter_zero] using h0 ((diameter_mem_sphere_iff 0).2 (Or.inl rfl))
    · simpa [diameter_one] using h1 ((diameter_mem_sphere_iff 1).2 (Or.inr rfl))
    · rcases Γ.marks_subset hz with h | h
      · obtain ⟨i, hi⟩ := mem_iUnion.1 h
        rw [hΓ] at hi
        exact mem_range_diameter.1 hi
      · obtain ⟨j, -⟩ := mem_iUnion.1 h
        exact j.elim0
  · rintro ⟨h0, h1, h⟩
    exact ⟨arcGraph m h0 h1 h, rfl, rfl⟩

/-- The boundary points of the diameter are `-1` and `1`. -/
theorem boundary_diameter (Γ : MarkedGraph 0 1 0) (hΓ : Γ.edge = fun _ => diameter) :
    Γ.boundary = {-1, 1} := by
  ext p
  simp only [boundary, hΓ, diameter_zero, diameter_one, exists_const, mem_insert_iff,
    mem_singleton_iff]
  constructor
  · rintro ⟨-, h | h⟩
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  · rintro (rfl | rfl)
    · exact ⟨by simp, Or.inl rfl⟩
    · exact ⟨by simp, Or.inr rfl⟩

/-! ### A loop -/

/-- The graph whose only piece is the circle of radius `1 / 2`, with marks `m`. -/
noncomputable def loopGraph (m : Finset ℂ) (hm : ∀ z ∈ m, ‖z‖ = 1 / 2) : MarkedGraph 0 0 1 where
  wide k := k.elim0
  edge i := i.elim0
  loop _ := halfCircle
  marks := m
  wide_mem_ball k := k.elim0
  loop_mem_ball _ z := halfCircle_mem_ball z
  edge_mem_ball i := i.elim0
  edge_zero i := i.elim0
  edge_one i := i.elim0
  wide_injective k := k.elim0
  loop_injective _ _ _ _ h := ⟨Subsingleton.elim _ _, halfCircle_injective h⟩
  edge_injective i := i.elim0
  edge_eq_wide i := i.elim0
  loop_ne_wide _ _ k := k.elim0
  loop_ne_edge _ _ i := i.elim0
  ncard_in k := k.elim0
  ncard_out k := k.elim0
  marks_subset z hz := Or.inr (mem_iUnion.2 ⟨0, mem_range_halfCircle.2 (hm z hz)⟩)
  wide_notMem_marks k := k.elim0
  boundary_mem_marks i := i.elim0
  exists_mark i := i.elim0

/-- An oriented loop may carry any finite set of marks: the circle of radius `1 / 2` is a marked
graph in the disc with any finite set of its points as marks. -/
theorem exists_halfCircle_iff (m : Finset ℂ) :
    (∃ Γ : MarkedGraph 0 0 1, Γ.loop = (fun _ => halfCircle) ∧ Γ.marks = m) ↔
      ∀ z ∈ m, ‖z‖ = 1 / 2 := by
  constructor
  · rintro ⟨Γ, hΓ, rfl⟩ z hz
    rcases Γ.marks_subset hz with h | h
    · obtain ⟨i, -⟩ := mem_iUnion.1 h
      exact i.elim0
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      rw [hΓ] at hj
      exact mem_range_halfCircle.1 hj
  · intro h
    exact ⟨loopGraph m h, rfl, rfl⟩

/-- An oriented loop without marks is a marked graph in the disc, and it has no boundary
points. -/
theorem exists_loop_without_marks :
    ∃ Γ : MarkedGraph 0 0 1, Γ.marks = ∅ ∧ Γ.boundary = ∅ := by
  refine ⟨loopGraph ∅ (by simp), rfl, ?_⟩
  ext p
  simp only [boundary, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_exists]
  exact fun _ i => i.elim0

/-- A loop that crosses an edge is not allowed: the diameter and the circle of radius `1 / 2`
do not make up a marked graph in the disc. -/
theorem not_exists_diameter_halfCircle :
    ¬ ∃ Γ : MarkedGraph 0 1 1, Γ.edge = (fun _ => diameter) ∧ Γ.loop = fun _ => halfCircle := by
  rintro ⟨Γ, h1, h2⟩
  have := Γ.loop_ne_edge 0 1 0 threeQuarters
  rw [h1, h2] at this
  exact this halfCircle_one

/-- An oriented edge may not end inside the disc away from a wide edge. -/
theorem not_exists_edge_upper :
    ¬ ∃ Γ : MarkedGraph 0 1 0, Γ.edge = fun _ => upper 1 := by
  rintro ⟨Γ, h⟩
  rcases Γ.edge_zero 0 with h0 | ⟨k, -⟩
  · rw [h] at h0
    exact zero_ne_one ((upper_mem_sphere_iff (ε := 1) (by norm_num) 0).1 h0)
  · exact k.elim0

/-! ### A wide edge with four oriented edges to the boundary -/

/-- The graph of a wide edge on the imaginary axis with two oriented edges arriving at its lower
end from the boundary circle and two leaving its upper end for the boundary circle, with marks
`m`. -/
noncomputable def wideEdgeGraph (m : Finset ℂ) (hm : (m : Set ℂ) ⊆ ⋃ i, range (fourEdges i))
    (h0 : axis 0 ∉ m) (h1 : axis 1 ∉ m)
    (hb : ∀ i t, fourEdges i t ∈ Metric.sphere (0 : ℂ) 1 → fourEdges i t ∈ m) :
    MarkedGraph 1 4 0 where
  wide _ := axis
  edge := fourEdges
  loop j := j.elim0
  marks := m
  wide_mem_ball _ t := axis_mem_ball t
  loop_mem_ball j := j.elim0
  edge_mem_ball := fourEdges_mem_ball
  edge_zero i := (fourEdges_zero i).imp id fun h => ⟨0, h⟩
  edge_one i := (fourEdges_one i).imp id fun h => ⟨0, h⟩
  wide_injective _ _ _ _ h := ⟨Subsingleton.elim _ _, axis_injective h⟩
  loop_injective j := j.elim0
  edge_injective i i' s t h :=
    (fourEdges_injective i i' s t h).imp id fun ⟨t', h'⟩ => ⟨0, t', h'⟩
  edge_eq_wide i s _ t h := fourEdges_eq_axis i s t h
  loop_ne_wide j := j.elim0
  loop_ne_edge j := j.elim0
  ncard_in _ := ncard_fourEdges_one
  ncard_out _ := ncard_fourEdges_zero
  marks_subset _ hz := Or.inl (hm hz)
  wide_notMem_marks _ t ht := by
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 (hm ht)
    rcases fourEdges_eq_axis i s t hs with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact h0 ht
    · exact h1 ht
  boundary_mem_marks := hb
  exists_mark i h0' h1' := by
    have : (i = 0 ∨ i = 1) ∨ (i = 2 ∨ i = 3) := by fin_cases i <;> simp
    rcases this with h | h
    · exact absurd ((fourEdges_mem_sphere_iff i 1).2 (Or.inl ⟨h, rfl⟩)) h1'
    · exact absurd ((fourEdges_mem_sphere_iff i 0).2 (Or.inr ⟨h, rfl⟩)) h0'

/-- The wide edge with its four oriented edges is a marked graph in the disc exactly for the
finite sets of marks on the oriented edges that avoid the two vertices and contain the four
boundary points. -/
theorem exists_fourEdges_iff (m : Finset ℂ) :
    (∃ Γ : MarkedGraph 1 4 0, Γ.wide = (fun _ => axis) ∧ Γ.edge = fourEdges ∧ Γ.marks = m) ↔
      (m : Set ℂ) ⊆ (⋃ i, range (fourEdges i)) ∧ axis 0 ∉ m ∧ axis 1 ∉ m ∧
        (3 / 5 + 4 / 5 * Complex.I : ℂ) ∈ m ∧ (-(3 / 5) + 4 / 5 * Complex.I : ℂ) ∈ m ∧
        (3 / 5 - 4 / 5 * Complex.I : ℂ) ∈ m ∧ (-(3 / 5) - 4 / 5 * Complex.I : ℂ) ∈ m := by
  constructor
  · rintro ⟨Γ, hw, he, rfl⟩
    have hb := Γ.boundary_mem_marks
    rw [he] at hb
    refine ⟨fun z hz => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rcases Γ.marks_subset hz with h | h
      · rwa [he] at h
      · obtain ⟨j, -⟩ := mem_iUnion.1 h
        exact j.elim0
    · have := Γ.wide_notMem_marks 0 0
      rwa [hw] at this
    · have := Γ.wide_notMem_marks 0 1
      rwa [hw] at this
    · rw [← fourEdges_zero_one]
      exact hb 0 1 ((fourEdges_mem_sphere_iff 0 1).2 (Or.inl ⟨Or.inl rfl, rfl⟩))
    · rw [← fourEdges_one_one]
      exact hb 1 1 ((fourEdges_mem_sphere_iff 1 1).2 (Or.inl ⟨Or.inr rfl, rfl⟩))
    · rw [← fourEdges_two_zero]
      exact hb 2 0 ((fourEdges_mem_sphere_iff 2 0).2 (Or.inr ⟨Or.inl rfl, rfl⟩))
    · rw [← fourEdges_three_zero]
      exact hb 3 0 ((fourEdges_mem_sphere_iff 3 0).2 (Or.inr ⟨Or.inr rfl, rfl⟩))
  · rintro ⟨hm, h0, h1, h₁, h₂, h₃, h₄⟩
    refine ⟨wideEdgeGraph m hm h0 h1 fun i t ht => ?_, rfl, rfl, rfl⟩
    rcases (fourEdges_mem_sphere_iff i t).1 ht with ⟨rfl | rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩
    · rwa [fourEdges_zero_one]
    · rwa [fourEdges_one_one]
    · rwa [fourEdges_two_zero]
    · rwa [fourEdges_three_zero]

/-- The boundary points of the wide edge with its four oriented edges are the four ends of the
oriented edges on the unit circle. -/
theorem boundary_fourEdges (Γ : MarkedGraph 1 4 0) (hΓ : Γ.edge = fourEdges) :
    Γ.boundary = {3 / 5 + 4 / 5 * Complex.I, -(3 / 5) + 4 / 5 * Complex.I,
      3 / 5 - 4 / 5 * Complex.I, -(3 / 5) - 4 / 5 * Complex.I} := by
  ext p
  simp only [boundary, hΓ, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  rw [← fourEdges_zero_one, ← fourEdges_one_one, ← fourEdges_two_zero, ← fourEdges_three_zero]
  constructor
  · rintro ⟨hp, i, rfl | rfl⟩
    · rcases (fourEdges_mem_sphere_iff i 0).1 hp with ⟨-, h⟩ | ⟨rfl | rfl, -⟩
      · exact (zero_ne_one h).elim
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    · rcases (fourEdges_mem_sphere_iff i 1).1 hp with ⟨rfl | rfl, -⟩ | ⟨-, h⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact (zero_ne_one h.symm).elim
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨(fourEdges_mem_sphere_iff 0 1).2 (Or.inl ⟨Or.inl rfl, rfl⟩), 0, Or.inr rfl⟩
    · exact ⟨(fourEdges_mem_sphere_iff 1 1).2 (Or.inl ⟨Or.inr rfl, rfl⟩), 1, Or.inr rfl⟩
    · exact ⟨(fourEdges_mem_sphere_iff 2 0).2 (Or.inr ⟨Or.inl rfl, rfl⟩), 2, Or.inl rfl⟩
    · exact ⟨(fourEdges_mem_sphere_iff 3 0).2 (Or.inr ⟨Or.inr rfl, rfl⟩), 3, Or.inl rfl⟩

/-! ### A wide edge with two oriented edges from its upper end to its lower end -/

/-- The closed graph of a wide edge on the imaginary axis and two oriented edges from its upper
end to its lower end, with marks `m`. -/
noncomputable def thetaGraph (m : Finset ℂ) (hm : (m : Set ℂ) ⊆ ⋃ i, range (twoEdges i))
    (h0 : axis 0 ∉ m) (h1 : axis 1 ∉ m) (he : ∀ i, ∃ t, twoEdges i t ∈ m) :
    MarkedGraph 1 2 0 where
  wide _ := axis
  edge := twoEdges
  loop j := j.elim0
  marks := m
  wide_mem_ball _ t := axis_mem_ball t
  loop_mem_ball j := j.elim0
  edge_mem_ball i t _ _ := twoEdges_mem_ball i t
  edge_zero i := Or.inr ⟨0, twoEdges_zero i⟩
  edge_one i := Or.inr ⟨0, twoEdges_one i⟩
  wide_injective _ _ _ _ h := ⟨Subsingleton.elim _ _, axis_injective h⟩
  loop_injective j := j.elim0
  edge_injective i i' s t h :=
    (twoEdges_injective i i' s t h).imp id fun ⟨t', h'⟩ => ⟨0, t', h'⟩
  edge_eq_wide i s _ t h := twoEdges_eq_axis i s t h
  loop_ne_wide j := j.elim0
  loop_ne_edge j := j.elim0
  ncard_in _ := ncard_twoEdges_one
  ncard_out _ := ncard_twoEdges_zero
  marks_subset _ hz := Or.inl (hm hz)
  wide_notMem_marks _ t ht := by
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 (hm ht)
    rcases twoEdges_eq_axis i s t hs with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact h0 ht
    · exact h1 ht
  boundary_mem_marks i t ht := absurd ht (twoEdges_notMem_sphere i t)
  exists_mark i _ _ := he i

/-- The wide edge with two oriented edges from its upper to its lower end is a marked graph in
the disc exactly for the finite sets of marks on the two oriented edges that avoid the two
vertices and meet both edges: both edges are internal, so each of them needs a mark. -/
theorem exists_twoEdges_iff (m : Finset ℂ) :
    (∃ Γ : MarkedGraph 1 2 0, Γ.wide = (fun _ => axis) ∧ Γ.edge = twoEdges ∧ Γ.marks = m) ↔
      (m : Set ℂ) ⊆ (⋃ i, range (twoEdges i)) ∧ axis 0 ∉ m ∧ axis 1 ∉ m ∧
        ∀ i, ∃ t, twoEdges i t ∈ m := by
  constructor
  · rintro ⟨Γ, hw, he, rfl⟩
    refine ⟨fun z hz => ?_, ?_, ?_, fun i => ?_⟩
    · rcases Γ.marks_subset hz with h | h
      · rwa [he] at h
      · obtain ⟨j, -⟩ := mem_iUnion.1 h
        exact j.elim0
    · have := Γ.wide_notMem_marks 0 0
      rwa [hw] at this
    · have := Γ.wide_notMem_marks 0 1
      rwa [hw] at this
    · have := Γ.exists_mark i
      rw [he] at this
      exact this (twoEdges_notMem_sphere i 0) (twoEdges_notMem_sphere i 1)
  · rintro ⟨hm, h0, h1, he⟩
    exact ⟨thetaGraph m hm h0 h1 he, rfl, rfl, rfl⟩

/-- A marked graph in the disc with one wide edge and two oriented edges is closed, and it has
at least two marks, one on each oriented edge. -/
theorem two_le_card_marks (Γ : MarkedGraph 1 2 c) : Γ.boundary = ∅ ∧ 2 ≤ Γ.marks.card := by
  have hin : ∀ i, Γ.edge i 1 = Γ.wide 0 0 := by
    have h := Γ.ncard_in 0
    have : {i | Γ.edge i 1 = Γ.wide 0 0} = univ := by
      refine eq_of_subset_of_ncard_le (subset_univ _) ?_
      rw [h, ncard_univ]
      simp
    intro i
    have hi : i ∈ {i | Γ.edge i 1 = Γ.wide 0 0} := this ▸ mem_univ i
    exact hi
  have hout : ∀ i, Γ.edge i 0 = Γ.wide 0 1 := by
    have h := Γ.ncard_out 0
    have : {i | Γ.edge i 0 = Γ.wide 0 1} = univ := by
      refine eq_of_subset_of_ncard_le (subset_univ _) ?_
      rw [h, ncard_univ]
      simp
    intro i
    have hi : i ∈ {i | Γ.edge i 0 = Γ.wide 0 1} := this ▸ mem_univ i
    exact hi
  have h0 : ∀ i, Γ.edge i 0 ∉ Metric.sphere (0 : ℂ) 1 := fun i =>
    hout i ▸ wide_notMem_sphere Γ 0 1
  have h1 : ∀ i, Γ.edge i 1 ∉ Metric.sphere (0 : ℂ) 1 := fun i =>
    hin i ▸ wide_notMem_sphere Γ 0 0
  constructor
  · ext p
    simp only [boundary, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_exists]
    rintro hp i (rfl | rfl)
    · exact h0 i hp
    · exact h1 i hp
  · obtain ⟨t₀, -, -, ht₀⟩ := exists_mark_of_internal Γ 0 (h0 0) (h1 0)
    obtain ⟨t₁, -, -, ht₁⟩ := exists_mark_of_internal Γ 1 (h0 1) (h1 1)
    have hne : Γ.edge 0 t₀ ≠ Γ.edge 1 t₁ := by
      intro h
      rcases Γ.edge_injective 0 1 t₀ t₁ h with h' | ⟨k, t', h'⟩
      · exact absurd h'.1 (by decide)
      · exact Γ.wide_notMem_marks k t' (h' ▸ ht₀)
    calc 2 = ({Γ.edge 0 t₀, Γ.edge 1 t₁} : Finset ℂ).card := (Finset.card_pair hne).symm
      _ ≤ Γ.marks.card := Finset.card_le_card (by
          intro z hz
          rcases Finset.mem_insert.1 hz with rfl | hz
          · exact ht₀
          · rw [Finset.mem_singleton.1 hz]
            exact ht₁)

/-! ### Counting -/

/-- A marked graph in the disc has at least twice as many oriented edges as wide edges: the
pairs of oriented edges that arrive at the wide edges are disjoint. -/
theorem two_mul_le (Γ : MarkedGraph a b c) : 2 * a ≤ b := by
  classical
  let S : Fin a → Finset (Fin b) := fun k => Finset.univ.filter fun i => Γ.edge i 1 = Γ.wide k 0
  have hS : ∀ k, (S k).card = 2 := by
    intro k
    have h := Γ.ncard_in k
    rw [ncard_eq_toFinset_card'] at h
    rw [← h]
    congr 1
    ext i
    simp [S]
  have hd : ∀ k ∈ (Finset.univ : Finset (Fin a)), ∀ k' ∈ (Finset.univ : Finset (Fin a)),
      k ≠ k' → Disjoint (S k) (S k') := by
    intro k _ k' _ hk
    rw [Finset.disjoint_left]
    intro i hi hi'
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
    exact hk (Γ.wide_injective k k' 0 0 (hi.symm.trans hi')).1
  have h1 := Finset.card_biUnion hd
  have h2 : (Finset.univ.biUnion S).card ≤ Fintype.card (Fin b) := Finset.card_le_univ _
  simp only [hS, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1 h2
  omega

/-- Every oriented edge ends on the boundary circle or at a wide edge, two at each wide edge: the
number of oriented edges that end on the boundary circle is `b - 2 a`. -/
theorem ncard_edge_one_mem_sphere (Γ : MarkedGraph a b c) :
    {i | Γ.edge i 1 ∈ Metric.sphere (0 : ℂ) 1}.ncard + 2 * a = b := by
  classical
  let H : Finset (Fin b) := Finset.univ.filter fun i => Γ.edge i 1 ∈ Metric.sphere (0 : ℂ) 1
  let S : Fin a → Finset (Fin b) := fun k => Finset.univ.filter fun i => Γ.edge i 1 = Γ.wide k 0
  have hH : {i | Γ.edge i 1 ∈ Metric.sphere (0 : ℂ) 1}.ncard = H.card := by
    rw [ncard_eq_toFinset_card']
    congr 1
    ext i
    simp [H]
  have hS : ∀ k, (S k).card = 2 := by
    intro k
    have h := Γ.ncard_in k
    rw [ncard_eq_toFinset_card'] at h
    rw [← h]
    congr 1
    ext i
    simp [S]
  have hd : ∀ k ∈ (Finset.univ : Finset (Fin a)), ∀ k' ∈ (Finset.univ : Finset (Fin a)),
      k ≠ k' → Disjoint (S k) (S k') := by
    intro k _ k' _ hk
    rw [Finset.disjoint_left]
    intro i hi hi'
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
    exact hk (Γ.wide_injective k k' 0 0 (hi.symm.trans hi')).1
  have hdisj : Disjoint H (Finset.univ.biUnion S) := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    simp only [H, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hi hi'
    obtain ⟨k, hk⟩ := hi'
    exact wide_notMem_sphere Γ k 0 (hk ▸ hi)
  have hcover : H ∪ Finset.univ.biUnion S = Finset.univ := by
    ext i
    simp only [H, S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, iff_true]
    exact Γ.edge_one i
  have h1 := Finset.card_union_of_disjoint hdisj
  rw [hcover, Finset.card_biUnion hd] at h1
  simp only [hS, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
  rw [hH]
  omega

/-- Every oriented edge starts on the boundary circle or at a wide edge, two at each wide edge:
the number of oriented edges that start on the boundary circle is `b - 2 a`. -/
theorem ncard_edge_zero_mem_sphere (Γ : MarkedGraph a b c) :
    {i | Γ.edge i 0 ∈ Metric.sphere (0 : ℂ) 1}.ncard + 2 * a = b := by
  classical
  let H : Finset (Fin b) := Finset.univ.filter fun i => Γ.edge i 0 ∈ Metric.sphere (0 : ℂ) 1
  let S : Fin a → Finset (Fin b) := fun k => Finset.univ.filter fun i => Γ.edge i 0 = Γ.wide k 1
  have hH : {i | Γ.edge i 0 ∈ Metric.sphere (0 : ℂ) 1}.ncard = H.card := by
    rw [ncard_eq_toFinset_card']
    congr 1
    ext i
    simp [H]
  have hS : ∀ k, (S k).card = 2 := by
    intro k
    have h := Γ.ncard_out k
    rw [ncard_eq_toFinset_card'] at h
    rw [← h]
    congr 1
    ext i
    simp [S]
  have hd : ∀ k ∈ (Finset.univ : Finset (Fin a)), ∀ k' ∈ (Finset.univ : Finset (Fin a)),
      k ≠ k' → Disjoint (S k) (S k') := by
    intro k _ k' _ hk
    rw [Finset.disjoint_left]
    intro i hi hi'
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
    exact hk (Γ.wide_injective k k' 1 1 (hi.symm.trans hi')).1
  have hdisj : Disjoint H (Finset.univ.biUnion S) := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    simp only [H, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hi hi'
    obtain ⟨k, hk⟩ := hi'
    exact wide_notMem_sphere Γ k 1 (hk ▸ hi)
  have hcover : H ∪ Finset.univ.biUnion S = Finset.univ := by
    ext i
    simp only [H, S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, iff_true]
    exact Γ.edge_zero i
  have h1 := Finset.card_union_of_disjoint hdisj
  rw [hcover, Finset.card_biUnion hd] at h1
  simp only [hS, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
  rw [hH]
  omega

/-- As many oriented edges end on the boundary circle as start there: a marked graph in the disc
has as many boundary points of sign `1` as of sign `-1`. -/
theorem ncard_edge_one_eq_ncard_edge_zero (Γ : MarkedGraph a b c) :
    {i | Γ.edge i 1 ∈ Metric.sphere (0 : ℂ) 1}.ncard =
      {i | Γ.edge i 0 ∈ Metric.sphere (0 : ℂ) 1}.ncard := by
  have h1 := ncard_edge_one_mem_sphere Γ
  have h0 := ncard_edge_zero_mem_sphere Γ
  omega

/-- A wide edge alone, or with a single oriented edge, is not a marked graph in the disc. -/
theorem isEmpty_of_lt (h : b < 2 * a) : IsEmpty (MarkedGraph a b c) :=
  ⟨fun Γ => absurd (two_mul_le Γ) (by omega)⟩

/-! ### Signs -/

/-- The sign of a boundary point is `1` exactly when an oriented edge ends there, that is, when
the edge at the point is directed out of the disc. -/
theorem sign_eq_one_iff (Γ : MarkedGraph a b c) (p : Γ.boundary) :
    Γ.sign p = 1 ↔ ∃ i, Γ.edge i 1 = p := by
  unfold sign
  split_ifs with h
  · simp [h]
  · simp [h]

/-- The sign of a boundary point is `-1` exactly when an oriented edge starts there, that is,
when the edge at the point is directed into the disc. -/
theorem sign_eq_neg_one_iff (Γ : MarkedGraph a b c) (p : Γ.boundary) :
    Γ.sign p = -1 ↔ ∃ i, Γ.edge i 0 = p := by
  have h := existsUnique_edge_of_mem_boundary Γ p.2
  unfold sign
  split_ifs with h1
  · constructor
    · intro h'
      norm_num at h'
    · intro h0
      exact (h.2 ⟨h0, h1⟩).elim
  · refine ⟨fun _ => ?_, fun _ => rfl⟩
    obtain ⟨-, i, hi | hi⟩ := p.2
    · exact ⟨i, hi⟩
    · exact (h1 ⟨i, hi⟩).elim

/-- On the diameter from `-1` to `1` the sign is `1` at the end `1` and `-1` at the start
`-1`. -/
theorem sign_diameter (Γ : MarkedGraph 0 1 0) (hΓ : Γ.edge = fun _ => diameter)
    (p : Γ.boundary) : Γ.sign p = if (p : ℂ) = 1 then 1 else -1 := by
  unfold sign
  simp only [hΓ, diameter_one, exists_const, eq_comm]

/-- At the wide edge with its four oriented edges the sign is `1` at the two upper boundary
points, where the edges that leave the wide edge end, and `-1` at the two lower ones, where the
edges that arrive at the wide edge start. -/
theorem sign_fourEdges (Γ : MarkedGraph 1 4 0) (hΓ : Γ.edge = fourEdges) (p : Γ.boundary) :
    Γ.sign p = if 0 < (p : ℂ).im then 1 else -1 := by
  have hp : (p : ℂ) ∈ ({3 / 5 + 4 / 5 * Complex.I, -(3 / 5) + 4 / 5 * Complex.I,
      3 / 5 - 4 / 5 * Complex.I, -(3 / 5) - 4 / 5 * Complex.I} : Set ℂ) := by
    rw [← boundary_fourEdges Γ hΓ]
    exact p.2
  simp only [mem_insert_iff, mem_singleton_iff] at hp
  rcases hp with hp | hp | hp | hp
  · rw [if_pos (by rw [hp]; simp), sign_eq_one_iff, hΓ]
    exact ⟨0, by rw [hp, fourEdges_zero_one]⟩
  · rw [if_pos (by rw [hp]; simp), sign_eq_one_iff, hΓ]
    exact ⟨1, by rw [hp, fourEdges_one_one]⟩
  · rw [if_neg (by rw [hp]; simp; norm_num), sign_eq_neg_one_iff, hΓ]
    exact ⟨2, by rw [hp, fourEdges_two_zero]⟩
  · rw [if_neg (by rw [hp]; simp; norm_num), sign_eq_neg_one_iff, hΓ]
    exact ⟨3, by rw [hp, fourEdges_three_zero]⟩

/-! ### The rings -/

/-- The variable at a mark lies in `R′` exactly when the mark is a boundary point. -/
theorem X_mem_boundaryRing_iff (Γ : MarkedGraph a b c) (m : Γ.marks) :
    (MvPolynomial.X m : MvPolynomial Γ.marks ℚ) ∈ Γ.boundaryRing ↔ (m : ℂ) ∈ Γ.boundary := by
  unfold boundaryRing
  rw [MvPolynomial.X_mem_supported]
  rfl

/-- The subring `R′` is the polynomial ring in the variables at the boundary points: it is the
image of the polynomial ring on the boundary points in the polynomial ring on all marks. -/
theorem boundaryRing_eq_range (Γ : MarkedGraph a b c) :
    Γ.boundaryRing = (MvPolynomial.rename
      (Subtype.val : {m : Γ.marks // (m : ℂ) ∈ Γ.boundary} → Γ.marks)).range :=
  MvPolynomial.supported_eq_range_rename _

/-- The subring `R′` is isomorphic to the polynomial ring with one variable for every boundary
point. -/
theorem nonempty_boundaryRing_algEquiv (Γ : MarkedGraph a b c) :
    Nonempty (Γ.boundaryRing ≃ₐ[ℚ] MvPolynomial {m : Γ.marks // (m : ℂ) ∈ Γ.boundary} ℚ) :=
  ⟨MvPolynomial.supportedEquivMvPolynomial _⟩

/-- For a graph without boundary points `R′` consists of the constants. -/
theorem boundaryRing_eq_bot (Γ : MarkedGraph a b c) (h : Γ.boundary = ∅) :
    Γ.boundaryRing = ⊥ := by
  unfold boundaryRing
  rw [h]
  exact MvPolynomial.supported_empty

/-- If all marks are boundary points, `R′` is all of `R`. -/
theorem boundaryRing_eq_top (Γ : MarkedGraph a b c) (h : (Γ.marks : Set ℂ) ⊆ Γ.boundary) :
    Γ.boundaryRing = ⊤ := by
  unfold boundaryRing
  have : {m : Γ.marks | (m : ℂ) ∈ Γ.boundary} = Set.univ := by
    ext m
    simpa using h m.2
  rw [this, MvPolynomial.supported_univ]

/-- On the diameter with a mark at its middle, the variable at the middle is not in `R′`, and
the variables at the two ends are. -/
theorem X_mem_boundaryRing_diameter (Γ : MarkedGraph 0 1 0) (hΓ : Γ.edge = fun _ => diameter)
    (m : Γ.marks) :
    (MvPolynomial.X m : MvPolynomial Γ.marks ℚ) ∈ Γ.boundaryRing ↔
      (m : ℂ) = -1 ∨ (m : ℂ) = 1 := by
  rw [X_mem_boundaryRing_iff, boundary_diameter Γ hΓ]
  rfl

/-! ### The grading -/

/-- Every variable has degree `2`. -/
theorem X_mem_homogeneousPart (Γ : MarkedGraph a b c) (m : Γ.marks) :
    (MvPolynomial.X m : MvPolynomial Γ.marks ℚ) ∈ Γ.homogeneousPart 2 := by
  unfold homogeneousPart
  rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
  exact MvPolynomial.isWeightedHomogeneous_X ℚ _ m

/-- The `k`-th power of a variable has degree `2 k`. -/
theorem X_pow_mem_homogeneousPart (Γ : MarkedGraph a b c) (m : Γ.marks) (k : ℕ) :
    (MvPolynomial.X m ^ k : MvPolynomial Γ.marks ℚ) ∈ Γ.homogeneousPart (2 * k) := by
  unfold homogeneousPart
  rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
  have := (MvPolynomial.isWeightedHomogeneous_X ℚ (fun _ : Γ.marks => 2) m).pow k
  rwa [smul_eq_mul, mul_comm] at this

/-- The constants have degree `0`. -/
theorem C_mem_homogeneousPart (Γ : MarkedGraph a b c) (q : ℚ) :
    (MvPolynomial.C q : MvPolynomial Γ.marks ℚ) ∈ Γ.homogeneousPart 0 := by
  unfold homogeneousPart
  rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
  exact MvPolynomial.isWeightedHomogeneous_C _ q

/-- Degrees add under multiplication. -/
theorem mul_mem_homogeneousPart (Γ : MarkedGraph a b c) {d e : ℕ}
    {p q : MvPolynomial Γ.marks ℚ} (hp : p ∈ Γ.homogeneousPart d)
    (hq : q ∈ Γ.homogeneousPart e) : p * q ∈ Γ.homogeneousPart (d + e) := by
  unfold homogeneousPart at hp hq ⊢
  rw [MvPolynomial.mem_weightedHomogeneousSubmodule] at hp hq ⊢
  exact hp.mul hq

/-- The degree of a monomial, each variable having degree `2`, is twice the sum of its
exponents. -/
theorem weight_two (Γ : MarkedGraph a b c) (d : Γ.marks →₀ ℕ) :
    Finsupp.weight (fun _ : Γ.marks => 2) d = 2 * Finsupp.weight (1 : Γ.marks → ℕ) d := by
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_comm]

/-- The part of degree `2 k` consists of the homogeneous polynomials of degree `k` in the usual
sense, in which every variable has degree `1`. -/
theorem mem_homogeneousPart_two_mul_iff (Γ : MarkedGraph a b c) (p : MvPolynomial Γ.marks ℚ)
    (k : ℕ) : p ∈ Γ.homogeneousPart (2 * k) ↔ MvPolynomial.IsHomogeneous p k := by
  unfold homogeneousPart
  rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
  constructor
  · intro h d hd
    have := h hd
    rw [weight_two] at this
    exact Nat.eq_of_mul_eq_mul_left two_pos this
  · intro h d hd
    rw [weight_two, h hd]

/-- There is nothing in odd degrees. -/
theorem homogeneousPart_eq_bot_of_odd (Γ : MarkedGraph a b c) {d : ℕ} (hd : Odd d) :
    Γ.homogeneousPart d = ⊥ := by
  rw [eq_bot_iff]
  intro p hp
  unfold homogeneousPart at hp
  rw [MvPolynomial.mem_weightedHomogeneousSubmodule] at hp
  rw [Submodule.mem_bot]
  ext e
  by_contra he
  have := hp (show MvPolynomial.coeff e p ≠ 0 from he)
  rw [weight_two] at this
  exact (Nat.not_even_iff_odd.2 hd) ⟨Finsupp.weight 1 e, by omega⟩

/-- A variable does not have degree `1`. -/
theorem X_notMem_homogeneousPart_one (Γ : MarkedGraph a b c) (m : Γ.marks) :
    (MvPolynomial.X m : MvPolynomial Γ.marks ℚ) ∉ Γ.homogeneousPart 1 := by
  rw [homogeneousPart_eq_bot_of_odd Γ odd_one, Submodule.mem_bot]
  exact MvPolynomial.X_ne_zero m

/-- The ring `R` is the direct sum of its homogeneous parts. -/
theorem isInternal_homogeneousPart (Γ : MarkedGraph a b c) :
    DirectSum.IsInternal Γ.homogeneousPart := by
  classical
  let _ := MvPolynomial.weightedGradedAlgebra ℚ (fun _ : Γ.marks => 2)
  exact DirectSum.Decomposition.isInternal
    (fun d => MvPolynomial.weightedHomogeneousSubmodule ℚ (fun _ : Γ.marks => 2) d)

/-- The subring `R′` is graded: it is the sum of its intersections with the homogeneous parts of
`R`. -/
theorem boundaryRing_le_iSup (Γ : MarkedGraph a b c) :
    Subalgebra.toSubmodule Γ.boundaryRing ≤
      ⨆ d, Subalgebra.toSubmodule Γ.boundaryRing ⊓ Γ.homogeneousPart d := by
  intro p hp
  rw [p.as_sum]
  refine Submodule.sum_mem _ fun e he => ?_
  refine Submodule.mem_iSup_of_mem (Finsupp.weight (fun _ : Γ.marks => 2) e)
    (Submodule.mem_inf.2 ⟨?_, ?_⟩)
  · rw [Subalgebra.mem_toSubmodule] at hp ⊢
    unfold boundaryRing at hp ⊢
    rw [MvPolynomial.mem_supported] at hp ⊢
    refine subset_trans ?_ hp
    rw [MvPolynomial.vars_monomial (MvPolynomial.mem_support_iff.1 he)]
    intro i hi
    exact Finset.mem_coe.2
      ((MvPolynomial.mem_vars_iff_mem_support i).2 ⟨e, he, Finset.mem_coe.1 hi⟩)
  · unfold homogeneousPart
    rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
    exact MvPolynomial.isWeightedHomogeneous_monomial _ _ _ rfl

open Classical in
/-- The potential `w(Γ) = ∑ s(i) xᵢⁿ⁺¹`, the sum over the boundary points `i` of `Γ`, is a
homogeneous element of degree `2 n + 2` of the subring `R′`. -/
theorem potential_mem (Γ : MarkedGraph a b c) (n : ℕ) :
    (∑ m : Γ.marks, if h : (m : ℂ) ∈ Γ.boundary then
        (Γ.sign ⟨m, h⟩ : ℚ) • (MvPolynomial.X m : MvPolynomial Γ.marks ℚ) ^ (n + 1) else 0) ∈
      Subalgebra.toSubmodule Γ.boundaryRing ⊓ Γ.homogeneousPart (2 * (n + 1)) := by
  refine Submodule.sum_mem _ fun m _ => ?_
  split_ifs with h
  · refine Submodule.smul_mem _ _
      (Submodule.mem_inf.2 ⟨?_, X_pow_mem_homogeneousPart Γ m (n + 1)⟩)
    exact (Subalgebra.mem_toSubmodule _).2 (pow_mem ((X_mem_boundaryRing_iff Γ m).2 h) _)
  · exact Submodule.zero_mem _

end KhovanovRozansky.MarkedGraphSanity
