/-
Objects and bordisms on the line with one wall, and a circle.
-/
import Canon.DefectTQFT.Bord.Bordism
import Canon.Lemmas.DefectTQFT.Bord.Examples.Circle
import Canon.Lemmas.DefectTQFT.Bord.Examples.Line
import Mathlib.Topology.Order.IntermediateValue

/-!
# Small objects and bordisms

* `DefectTQFT.Witness.pointsObj`, `DefectTQFT.Witness.wallObj`: signed points in phases.
* `DefectTQFT.Witness.circle`: the circle of three edges as a plain one-manifold.
* `DefectTQFT.Witness.crossingBordism`: the wall from the phase `false` to the phase `true`.
-/

noncomputable section

open Finset

universe u

namespace DefectTQFT.Witness

open StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u}

/-- The points of `s` in the phases `b` with the signs `o`, as an object. -/
def pointsObj (s : Finset ℕ) (b : ℕ → Bool) (o : ℕ → ℤˣ) : DefectObj wallData where
  complex := dots (n := 1) wallLabel s (fun v => wallPhase (b v)) o
  isModelled _ hv := isModelledAt_of_shift_eq (n := 1) _ hv

/-- One point in the phase `b` with the sign `o`. -/
def wallObj (b : Bool) (o : ℤˣ) : DefectObj wallData := pointsObj {0} (fun _ => b) fun _ => o

theorem mem_vertices_wallObj {b : Bool} {o : ℤˣ} {v : ℕ} :
    v ∈ (wallObj b o).complex.vertices ↔ v = 0 := by
  change v ∈ (dots (n := 1) wallLabel {0} (fun _ => wallPhase b) fun _ => o).vertices ↔ _
  rw [mem_vertices_dots, mem_singleton]

/-- The circle of three edges as a plain one-manifold. -/
def circle : DefectObj (DefectData.closed.{0} 2) where
  complex := circleComplex
  isModelled _ hv := isModelledAt_circle hv

/-- An equivalence of zero-dimensional links is one relative to their empty ends. -/
theorem equivalentRel_of_equivalent {D : DefectData.{u} 1} (M : DefectObj D) (v : ℕ)
    {P Q : StratifiedComplex D.Label 1} (f g : ℕ → ℕ) (h : Equivalent P Q) :
    EquivalentRel (M.complex.link v).faces (P, f) (Q, g) := by
  obtain ⟨e⟩ := h
  refine ⟨e, fun s hs => ?_⟩
  rw [eq_empty_of_lt (M.complex.link v) (by omega)] at hs
  simp [mem_faces, StratifiedComplex.empty] at hs

/-- The wall from the phase `false` to the phase `true`. -/
def crossingBordism : DefectBordism (wallObj false 1) (wallObj true 1) where
  complex := crossing false true 1
  inMap _ := 1
  outMap _ := 3
  injOn_in a ha b hb _ := by
    rw [show a = 0 from mem_vertices_wallObj.1 ha,
      show b = 0 from mem_vertices_wallObj.1 hb]
  injOn_out a ha b hb _ := by
    rw [show a = 0 from mem_vertices_wallObj.1 ha,
      show b = 0 from mem_vertices_wallObj.1 hb]
  label_in s hs := by
    obtain ⟨v, rfl⟩ := exists_eq_singleton (n := 1) hs
    obtain rfl : v = 0 := mem_vertices_wallObj.1 hs
    rfl
  label_out s hs := by
    obtain ⟨v, rfl⟩ := exists_eq_singleton (n := 1) hs
    obtain rfl : v = 0 := mem_vertices_wallObj.1 hs
    rfl
  disjoint_ends := by
    refine Set.disjoint_left.2 ?_
    rintro x ⟨a, -, rfl⟩ ⟨b, -, hb⟩
    simp at hb
  isModelled v hv hi ho := by
    have h0 : (0 : ℕ) ∈ (wallObj false 1).complex.vertices :=
      mem_vertices_wallObj.2 rfl
    rcases mem_vertices_segment.1 hv with rfl | rfl | rfl
    · exact absurd ⟨0, h0, rfl⟩ hi
    · exact (isModelledAt_crossing_iff false true 1).2 (Or.inl ⟨rfl, rfl, rfl⟩)
    · exact absurd ⟨0, mem_vertices_wallObj.2 rfl, rfl⟩ ho
  cone_in v hv := by
    obtain rfl : v = 0 := mem_vertices_wallObj.1 hv
    exact equivalentRel_of_equivalent _ _ _ _ (equivalent_endCone 1 false 1 (-1)
      (Or.inl ⟨rfl, rfl, by simp⟩))
  cone_out v hv := by
    obtain rfl : v = 0 := mem_vertices_wallObj.1 hv
    exact equivalentRel_of_equivalent _ _ _ _ (equivalent_endCone 3 true 1 1
      (Or.inr ⟨rfl, rfl, by simp⟩))

/-- The negative wall from the phase `true` back to the phase `false`. -/
def backBordism : DefectBordism (wallObj true 1) (wallObj false 1) where
  complex := crossing true false (-1)
  inMap _ := 1
  outMap _ := 3
  injOn_in a ha b hb _ := by
    rw [show a = 0 from mem_vertices_wallObj.1 ha,
      show b = 0 from mem_vertices_wallObj.1 hb]
  injOn_out a ha b hb _ := by
    rw [show a = 0 from mem_vertices_wallObj.1 ha,
      show b = 0 from mem_vertices_wallObj.1 hb]
  label_in s hs := by
    obtain ⟨v, rfl⟩ := exists_eq_singleton (n := 1) hs
    obtain rfl : v = 0 := mem_vertices_wallObj.1 hs
    rfl
  label_out s hs := by
    obtain ⟨v, rfl⟩ := exists_eq_singleton (n := 1) hs
    obtain rfl : v = 0 := mem_vertices_wallObj.1 hs
    rfl
  disjoint_ends := by
    refine Set.disjoint_left.2 ?_
    rintro x ⟨a, -, rfl⟩ ⟨b, -, hb⟩
    simp at hb
  isModelled v hv hi ho := by
    rcases mem_vertices_segment.1 hv with rfl | rfl | rfl
    · exact absurd ⟨0, mem_vertices_wallObj.2 rfl, rfl⟩ hi
    · exact (isModelledAt_crossing_iff true false (-1)).2 (Or.inr ⟨rfl, rfl, rfl⟩)
    · exact absurd ⟨0, mem_vertices_wallObj.2 rfl, rfl⟩ ho
  cone_in v hv := by
    obtain rfl : v = 0 := mem_vertices_wallObj.1 hv
    exact equivalentRel_of_equivalent _ _ _ _
      (equivalent_endCone 1 true 1 (-1) (Or.inl ⟨rfl, rfl, by simp⟩))
  cone_out v hv := by
    obtain rfl : v = 0 := mem_vertices_wallObj.1 hv
    exact equivalentRel_of_equivalent _ _ _ _
      (equivalent_endCone 3 false 1 1 (Or.inr ⟨rfl, rfl, by simp⟩))

/-- The segment between two points of one simplex stays on one side: a function that is affine on
simplices and `0` or `1` at each point takes equal values at images of its ends. -/
theorem value_eq_of_edge {P Q : StratifiedComplex L c} (e : Iso P Q) {a b : ℕ} (hab : a ≠ b)
    (hedge : ({a, b} : Finset ℕ) ∈ P.faces) (φ : (ℕ → ℝ) → ℝ) (hφ : Continuous φ)
    (h01 : ∀ y : Q.Space, φ y.1 = 0 ∨ φ y.1 = 1) {x y : P.Space} (hx : x.1 = Pi.single a 1)
    (hy : y.1 = Pi.single b 1) : φ (e.toHomeomorph x).1 = φ (e.toHomeomorph y).1 := by
  let r : ℝ → ℕ → ℝ := fun t v =>
    if v = a then 1 - max 0 (min 1 t) else if v = b then max 0 (min 1 t) else 0
  have hr : ∀ t, r t ∈ P.points := fun t => by
    refine mem_points_of_mem_faces hedge (fun v => ?_) (fun v hv => ?_) ?_
    · simp only [r]
      split_ifs
      · exact sub_nonneg.2 (max_le zero_le_one (min_le_left _ _))
      · exact le_max_left _ _
      · exact le_rfl
    · simp only [mem_insert, mem_singleton, not_or] at hv
      simp [r, hv.1, hv.2]
    · rw [sum_pair hab]
      simp [r, hab.symm]
  let γ : ℝ → P.Space := fun t => ⟨r t, hr t⟩
  have hγ : Continuous γ := by
    refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
    simp only [r]
    split_ifs <;> fun_prop
  have hg : Continuous fun t => φ (e.toHomeomorph (γ t)).1 :=
    hφ.comp (continuous_subtype_val.comp (e.toHomeomorph.continuous.comp hγ))
  have e0 : γ 0 = x := Subtype.ext (by
    rw [hx]
    funext v
    simp only [γ, r, Pi.single_apply]
    split_ifs <;> simp_all)
  have e1 : γ 1 = y := Subtype.ext (by
    rw [hy]
    funext v
    simp only [γ, r, Pi.single_apply]
    split_ifs <;> simp_all)
  rw [← e0, ← e1]
  rcases h01 (e.toHomeomorph (γ 0)) with h | h <;> rcases h01 (e.toHomeomorph (γ 1)) with h' | h'
  · rw [h, h']
  · obtain ⟨t, -, ht⟩ := intermediate_value_Icc zero_le_one hg.continuousOn
      (show (1 / 2 : ℝ) ∈ Set.Icc _ _ from ⟨by rw [h]; norm_num, by rw [h']; norm_num⟩)
    rcases h01 (e.toHomeomorph (γ t)) with h'' | h'' <;> simp only [h''] at ht <;> norm_num at ht
  · obtain ⟨t, -, ht⟩ := intermediate_value_Icc' zero_le_one hg.continuousOn
      (show (1 / 2 : ℝ) ∈ Set.Icc _ _ from ⟨by rw [h']; norm_num, by rw [h]; norm_num⟩)
    rcases h01 (e.toHomeomorph (γ t)) with h'' | h'' <;> simp only [h''] at ht <;> norm_num at ht
  · rw [h, h']

end DefectTQFT.Witness

end
