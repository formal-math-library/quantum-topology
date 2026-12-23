/-
The order of sections along one edge is kept by their targets.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Engulf.RimTrace
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Engulf.Sections

/-!
# The order of sections on an edge

Two sections at one edge of a disc leave it for further edges, which can be chosen different
unless the sections meet the same edges.  As chords of one disc do not cross, the order on the
edge fixes the order of the further edges, and then the sections of the second submanifold that
meet all these edges lie in the same order.

## Main results

* `SkeinStructure.Guts.DiscSystem.exists_angle_after`: the angles of an edge within one turn
  after another.
* `SkeinStructure.Guts.DiscSystem.exists_angles_alternating`.
* `SkeinStructure.Guts.DiscSystem.ThinPosition.le_or_component_eq_of_edgeAfter_lt`: the order of
  components follows that of further edges they meet.
* `SkeinStructure.Guts.DiscSystem.ThinPosition.le_or_component_eq_of_meetingEdges`.
-/

open Set Topology Metric
open scoped Real

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P C C₀ : Set X} {m : ℕ} {D : DiscSystem P m}

/-- The number of an edge, counted round the rim from the edge `j` on. -/
def edgeAfter {k : ℕ} (j a : Fin k) : ℕ :=
  if j < a then (a : ℕ) else (a : ℕ) + k

/-- A point of another edge has an angle within the turn that follows an edge, in the interval of
its number. -/
theorem exists_angle_after {i : Fin m} {j a : Fin (D.sides i)} (h : a ≠ j)
    {v : closedBall (0 : ℂ) 1} (hv : v ∈ D.edgeArc i a) :
    ∃ α, rimPoint α = v ∧
      α ∈ Icc (π * (2 * (edgeAfter j a : ℝ)) / D.sides i)
        (π * (2 * (edgeAfter j a : ℝ) + 1) / D.sides i) ∧
      π * (2 * (j : ℕ) + 1) / D.sides i < α ∧
      α < π * (2 * (j : ℕ)) / D.sides i + 2 * π := by
  obtain ⟨t, ⟨h0, h1⟩, rfl⟩ := hv
  have hk : (0 : ℝ) < D.sides i := Nat.cast_pos.2 j.pos
  have hj : ((j : ℕ) : ℝ) + 1 ≤ D.sides i := by exact_mod_cast j.isLt
  have ha : ((a : ℕ) : ℝ) + 1 ≤ D.sides i := by exact_mod_cast a.isLt
  have hπ := Real.pi_pos
  rw [div_le_iff₀ hk] at h0
  rw [le_div_iff₀ hk] at h1
  unfold edgeAfter
  split_ifs with hlt
  · have : ((j : ℕ) : ℝ) + 1 ≤ (a : ℕ) := by exact_mod_cast hlt
    refine ⟨t, rfl, ⟨(div_le_iff₀ hk).2 h0, (le_div_iff₀ hk).2 h1⟩, ?_, ?_⟩
    · rw [div_lt_iff₀ hk]
      nlinarith
    · rw [div_add' _ _ _ hk.ne', lt_div_iff₀ hk]
      nlinarith
  · have hle : ((a : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by
      exact_mod_cast lt_of_le_of_ne (not_lt.1 hlt) h
    have hkr : 2 * (((a : ℕ) + D.sides i : ℕ) : ℝ) = 2 * (a : ℕ) + 2 * D.sides i := by
      push_cast
      ring
    refine ⟨t + 2 * π, Subtype.ext (congrArg Subtype.val (Circle.exp_add_two_pi t) :), ⟨?_, ?_⟩,
      ?_, ?_⟩
    · rw [hkr, div_le_iff₀ hk]
      linarith
    · rw [hkr, le_div_iff₀ hk]
      linarith
    · rw [div_lt_iff₀ hk]
      nlinarith
    · rw [div_add' _ _ _ hk.ne', lt_div_iff₀ hk]
      nlinarith

/-- Angles in the intervals of two edges are ordered as their numbers. -/
theorem lt_of_edgeAfter_lt {i : Fin m} {n n' : ℕ} (hn : n < n') {α α' : ℝ}
    (hα : α ≤ π * (2 * (n : ℝ) + 1) / D.sides i) (hα' : π * (2 * (n' : ℝ)) / D.sides i ≤ α')
    (hk : D.sides i ≠ 0) : α < α' := by
  have hk' : (0 : ℝ) < D.sides i := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk)
  have hn' : (n : ℝ) + 1 ≤ n' := by exact_mod_cast hn
  refine hα.trans_lt (lt_of_lt_of_le ?_ hα')
  gcongr
  linarith

/-- The numbers after an edge tell the other edges apart. -/
theorem edgeAfter_injective {k : ℕ} {j a a' : Fin k} (h : edgeAfter j a = edgeAfter j a') :
    a = a' := by
  have := a.isLt
  have := a'.isLt
  refine Fin.ext ?_
  unfold edgeAfter at h
  split_ifs at h <;> omega

/-- Points of two other edges lie, in the order of the numbers of these edges, beyond two given
points of an edge and within one turn of them. -/
theorem exists_angles_alternating {i : Fin m} {j a a' : Fin (D.sides i)} (haj : a ≠ j)
    (ha'j : a' ≠ j) (hn : edgeAfter j a < edgeAfter j a') {v v' : closedBall (0 : ℂ) 1}
    (hv : v ∈ D.edgeArc i a) (hv' : v' ∈ D.edgeArc i a') {θ θ' : ℝ}
    (hθ : π * (2 * (j : ℕ)) / D.sides i ≤ θ)
    (hθ' : θ' ≤ π * (2 * (j : ℕ) + 1) / D.sides i) :
    ∃ α α', rimPoint α = v ∧ rimPoint α' = v' ∧ θ' < α ∧ α < α' ∧ α' < θ + 2 * π := by
  obtain ⟨α, rfl, hαI, hα0, -⟩ := exists_angle_after haj hv
  obtain ⟨α', rfl, hα'I, -, hα'1⟩ := exists_angle_after ha'j hv'
  exact ⟨α, α', rfl, rfl, hθ'.trans_lt hα0, lt_of_edgeAfter_lt hn hαI.2 hα'I.1 j.pos.ne',
    hα'1.trans_le (add_le_add_left hθ _)⟩

namespace ThinPosition

/-- Components meeting an edge and two further ones, in the order of these, are in the opposite
order on the first edge or are one. -/
theorem le_or_component_eq_of_edgeAfter_lt (T : D.ThinPosition C) {i : Fin m}
    {j a a' : Fin (D.sides i)} (haj : a ≠ j) (ha'j : a' ≠ j)
    (hn : edgeAfter j a' < edgeAfter j a) {z z' : closedBall (0 : ℂ) 1} {φ φ' : ℝ}
    (hφ₁ : φ ≤ π * (2 * (j : ℕ) + 1) / D.sides i)
    (hφ'₀ : π * (2 * (j : ℕ)) / D.sides i ≤ φ')
    (hφ : rimPoint φ ∈ connectedComponentIn (D.middleTrace C i) z)
    (hφ' : rimPoint φ' ∈ connectedComponentIn (D.middleTrace C i) z')
    (ha : a ∈ D.meetingEdges C i z) (ha' : a' ∈ D.meetingEdges C i z') :
    φ ≤ φ' ∨
      connectedComponentIn (D.middleTrace C i) z = connectedComponentIn (D.middleTrace C i) z' := by
  refine (le_or_gt φ φ').imp_right fun hlt => ?_
  obtain ⟨u, huc, hua⟩ := ha
  obtain ⟨u', hu'c, hu'a⟩ := ha'
  obtain ⟨β', β, rfl, rfl, h1, h2, h3⟩ :=
    exists_angles_alternating ha'j haj hn hu'a hua hφ'₀ hφ₁
  exact (T.component_eq_of_alternate hlt h1 h2 h3 hφ' hu'c hφ huc).symm

/-- **Targets keep the order of sections on an edge.** -/
theorem le_or_component_eq_of_meetingEdges [T2Space X] (T : D.ThinPosition C)
    (T₀ : D.ThinPosition C₀) (hX : IsPared P) (hD : D.IsPrime) {i : Fin m} {j : Fin (D.sides i)}
    {z z' w w' : closedBall (0 : ℂ) 1} {θ θ' φ φ' : ℝ}
    (hI : {θ, θ', φ, φ'} ⊆
      Icc (π * (2 * (j : ℕ)) / D.sides i) (π * (2 * (j : ℕ) + 1) / D.sides i))
    (hlt : θ < θ') (hθ : rimPoint θ ∈ connectedComponentIn (D.middleTrace C i) z)
    (hθ' : rimPoint θ' ∈ connectedComponentIn (D.middleTrace C i) z')
    (hw : D.meetingEdges C i z ⊆ D.meetingEdges C₀ i w)
    (hw' : D.meetingEdges C i z' ⊆ D.meetingEdges C₀ i w')
    (hsame : D.meetingEdges C i z = D.meetingEdges C i z' →
      connectedComponentIn (D.middleTrace C₀ i) w = connectedComponentIn (D.middleTrace C₀ i) w')
    (hφ : rimPoint φ ∈ connectedComponentIn (D.middleTrace C₀ i) w)
    (hφ' : rimPoint φ' ∈ connectedComponentIn (D.middleTrace C₀ i) w') :
    φ ≤ φ' ∨ connectedComponentIn (D.middleTrace C₀ i) w =
      connectedComponentIn (D.middleTrace C₀ i) w' := by
  by_cases hE : D.meetingEdges C i z = D.meetingEdges C i z'
  · exact Or.inr (hsame hE)
  simp only [insert_subset_iff, singleton_subset_iff, mem_Icc] at hI
  obtain ⟨⟨hθ0, hθ1⟩, ⟨hθ'0, hθ'1⟩, ⟨-, hφ1⟩, ⟨hφ'0, -⟩⟩ := hI
  have hj : j ∈ D.meetingEdges C i z := ⟨_, hθ, θ, ⟨hθ0, hθ1⟩, rfl⟩
  have hj' : j ∈ D.meetingEdges C i z' := ⟨_, hθ', θ', ⟨hθ'0, hθ'1⟩, rfl⟩
  -- different further edges of the two sections
  have hmore : ∀ {v ψ}, rimPoint ψ ∈ connectedComponentIn (D.middleTrace C i) v →
      ∃ a ∈ D.meetingEdges C i v, a ≠ j := fun {v ψ} hψ => by
    obtain ⟨a, ha, a', ha', hne⟩ := T.exists_meetingEdges_ne hX hD
      (connectedComponentIn_nonempty_iff.1 ⟨_, hψ⟩)
    by_cases h : a = j
    · exact ⟨a', ha', fun e => hne (h.trans e.symm)⟩
    · exact ⟨a, ha, h⟩
  obtain ⟨a, ha, a', ha', haj, ha'j, hne⟩ : ∃ a ∈ D.meetingEdges C i z,
      ∃ a' ∈ D.meetingEdges C i z', a ≠ j ∧ a' ≠ j ∧ a ≠ a' := by
    by_contra! hall
    obtain ⟨b, hb, hbj⟩ := hmore hθ
    obtain ⟨b', hb', hb'j⟩ := hmore hθ'
    refine hE (Set.ext fun e => ?_)
    by_cases he : e = j
    · simp [he, hj, hj']
    · exact ⟨fun h => (hall e h b' hb' he hb'j).symm ▸ hb',
        fun h => hall b hb e h hbj he ▸ hb⟩
  -- the order of these edges
  have hn : edgeAfter j a' < edgeAfter j a := by
    refine (not_lt.1 fun h => hE ?_).lt_of_ne fun h => hne (edgeAfter_injective h).symm
    obtain ⟨v, hvc, hva⟩ := ha
    obtain ⟨v', hv'c, hv'a⟩ := ha'
    obtain ⟨α, α', rfl, rfl, h1, h2, h3⟩ :=
      exists_angles_alternating haj ha'j h hva hv'a hθ0 hθ'1
    have := T.component_eq_of_alternate hlt h1 h2 h3 hθ hvc hθ' hv'c
    rw [meetingEdges, meetingEdges, this]
  exact T₀.le_or_component_eq_of_edgeAfter_lt haj ha'j hn hφ1 hφ'0 hφ hφ' (hw ha) (hw' ha')

end ThinPosition

end SkeinStructure.Guts.DiscSystem

end
