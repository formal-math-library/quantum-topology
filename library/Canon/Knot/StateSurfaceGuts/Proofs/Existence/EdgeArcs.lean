/-
The edges of a disc of a disc system as separated arcs.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Chords
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.FaceTree

/-!
# The edges of a disc are `sides` arcs

The edges of a disc of a disc system are `sides i` disjoint closed arcs of the rim, each the
component of its middle point.  In a prime system different edges of one side of a disc have
different faces.

## Main definitions

* `SkeinStructure.Guts.DiscSystem.edgeArc`: the arc of an edge.

## Main results

* `SkeinStructure.Guts.DiscSystem.connectedComponentIn_edgePoint`.
* `SkeinStructure.Guts.DiscSystem.exists_face_side_eq_edgeFace`.
* `SkeinStructure.Guts.DiscSystem.IsPrime.edgeFace_injective`.
-/

open Set Topology Metric

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}

/-- The point of the rim of angle `θ`. -/
def rimPoint (θ : ℝ) : closedBall (0 : ℂ) 1 :=
  ⟨Circle.exp θ, mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩

/-- The point of the rim depends continuously on the angle. -/
theorem continuous_rimPoint : Continuous rimPoint :=
  Continuous.subtype_mk (continuous_subtype_val.comp Circle.exp.continuous) _

variable (D) in
/-- The arc of the edge `j` of the disc `i`. -/
def edgeArc (i : Fin m) (j : Fin (D.sides i)) : Set (closedBall (0 : ℂ) 1) :=
  rimPoint '' Icc (Real.pi * (2 * (j : ℕ)) / D.sides i) (Real.pi * (2 * (j : ℕ) + 1) / D.sides i)

/-- The chosen point of an edge lies on its arc. -/
theorem edgePoint_mem_edgeArc (i : Fin m) (j : Fin (D.sides i)) :
    D.edgePoint i j ∈ D.edgeArc i j :=
  ⟨_, ⟨by gcongr; norm_num, by gcongr; norm_num⟩, rfl⟩

/-- The arc of an edge is preconnected. -/
theorem isPreconnected_edgeArc (i : Fin m) (j : Fin (D.sides i)) :
    IsPreconnected (D.edgeArc i j) :=
  isPreconnected_Icc.image _ continuous_rimPoint.continuousOn

/-- The arc of an edge is closed. -/
theorem isClosed_edgeArc (i : Fin m) (j : Fin (D.sides i)) : IsClosed (D.edgeArc i j) :=
  (isCompact_Icc.image continuous_rimPoint).isClosed

/-- The arc of an edge lies in the edges of its disc. -/
theorem edgeArc_subset_edges (i : Fin m) (j : Fin (D.sides i)) : D.edgeArc i j ⊆ D.edges i := by
  rintro _ ⟨θ, ⟨h0, h1⟩, rfl⟩
  refine ⟨Circle.norm_coe _, ?_⟩
  have hk : (0 : ℝ) < D.sides i := Nat.cast_pos.2 j.pos
  rw [div_le_iff₀ hk] at h0
  rw [le_div_iff₀ hk] at h1
  have e : ((rimPoint θ : closedBall (0 : ℂ) 1) : ℂ) ^ D.sides i =
      Circle.exp (θ * D.sides i - (j : ℕ) * (2 * Real.pi)) := by
    simp only [rimPoint]
    rw [← Circle.coe_pow, ← Circle.exp_nsmul, nsmul_eq_mul,
      Circle.exp_eq_exp.2 ⟨(j : ℕ), ?_⟩]
    push_cast
    ring
  rw [e, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)

/-- A point of the edges lies on the arc of one of them. -/
theorem exists_mem_edgeArc {i : Fin m} {z : closedBall (0 : ℂ) 1} (hz : z ∈ D.edges i)
    (hk : D.sides i ≠ 0) : ∃ j, z ∈ D.edgeArc i j := by
  obtain ⟨hn, him⟩ := hz
  obtain ⟨⟨θ, hθ⟩, hu⟩ : ∃ θ : Ico (0 : ℝ) (2 * Real.pi),
      Circle.exp θ.1 = ⟨(z : ℂ), by simpa [Submonoid.unitSphere] using hn⟩ := by
    obtain ⟨t, ht⟩ := Circle.exp_surjective ⟨(z : ℂ), by simpa [Submonoid.unitSphere] using hn⟩
    refine ⟨⟨toIcoMod Real.two_pi_pos 0 t, by simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 t⟩, ?_⟩
    rw [← ht, Circle.exp_eq_exp]
    refine ⟨-toIcoDiv Real.two_pi_pos 0 t, ?_⟩
    show toIcoMod Real.two_pi_pos 0 t = _
    rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
    push_cast
    ring
  have hzθ : z = rimPoint θ := Subtype.ext (congrArg Subtype.val hu).symm
  have hk' : (0 : ℝ) < D.sides i := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk)
  have e : (z : ℂ) ^ D.sides i = Circle.exp (D.sides i * θ) := by
    rw [hzθ]
    simp only [rimPoint]
    rw [← Circle.coe_pow, ← Circle.exp_nsmul, nsmul_eq_mul]
  rw [e, Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at him
  set x : ℝ := D.sides i * θ with hx
  have hπ := Real.pi_pos
  have hx0 : 0 ≤ x := mul_nonneg hk'.le hθ.1
  have hx2 : x < D.sides i * (2 * Real.pi) := mul_lt_mul_of_pos_left hθ.2 hk'
  set j : ℕ := ⌊x / (2 * Real.pi)⌋₊ with hj
  have hjle : (j : ℝ) * (2 * Real.pi) ≤ x :=
    (le_div_iff₀ (by positivity)).1 (Nat.floor_le (by positivity))
  have hjlt : x < ((j : ℝ) + 1) * (2 * Real.pi) :=
    (div_lt_iff₀ (by positivity)).1 (Nat.lt_floor_add_one _)
  have hjk : j < D.sides i := by
    rw [← Nat.cast_lt (α := ℝ)]
    exact lt_of_mul_lt_mul_right (hjle.trans_lt hx2) (by positivity)
  refine ⟨⟨j, hjk⟩, θ, ⟨?_, ?_⟩, hzθ.symm⟩
  · rw [div_le_iff₀ hk']
    linarith
  · rw [le_div_iff₀ hk']
    by_contra! h
    have hneg : Real.sin (x - j * (2 * Real.pi) - Real.pi) > 0 :=
      Real.sin_pos_of_pos_of_lt_pi (by simp at h; linarith) (by linarith)
    rw [Real.sin_sub_pi, Real.sin_sub_nat_mul_two_pi] at hneg
    linarith

/-- The arcs of different edges are disjoint. -/
theorem eq_of_mem_edgeArc {i : Fin m} {j j' : Fin (D.sides i)} {z : closedBall (0 : ℂ) 1}
    (h : z ∈ D.edgeArc i j) (h' : z ∈ D.edgeArc i j') : j = j' := by
  obtain ⟨θ, ⟨h0, h1⟩, rfl⟩ := h
  obtain ⟨θ', ⟨h0', h1'⟩, e⟩ := h'
  have e' : Circle.exp θ' = Circle.exp θ := Subtype.ext (Subtype.ext_iff.1 e :)
  obtain ⟨l, hl⟩ := Circle.exp_eq_exp.1 e'
  have hk : (0 : ℝ) < D.sides i := Nat.cast_pos.2 j.pos
  rw [div_le_iff₀ hk] at h0 h0'
  rw [le_div_iff₀ hk] at h1 h1'
  have hπ := Real.pi_pos
  have hkey : ((2 * ((j' : ℕ) : ℤ) - 2 * (j : ℕ) - 2 * l * (D.sides i : ℤ) : ℤ) : ℝ) ≤ 1 ∧
      -1 ≤ ((2 * ((j' : ℕ) : ℤ) - 2 * (j : ℕ) - 2 * l * (D.sides i : ℤ) : ℤ) : ℝ) := by
    push_cast
    subst hl
    constructor <;> refine le_of_mul_le_mul_left ?_ hπ <;> linarith
  rw [← Int.cast_one, ← Int.cast_neg, Int.cast_le, Int.cast_le] at hkey
  have hj := j.isLt
  have hj' := j'.isLt
  have h0 : l = 0 := by
    rcases lt_trichotomy l 0 with h | h | h
    · nlinarith
    · exact h
    · nlinarith
  subst h0
  exact Fin.ext (by omega)

/-- An edge is a component of the edges of its disc. -/
theorem connectedComponentIn_edgePoint (i : Fin m) (j : Fin (D.sides i)) :
    connectedComponentIn (D.edges i) (D.edgePoint i j) = D.edgeArc i j := by
  refine Set.Subset.antisymm (fun z hz => ?_)
    ((isPreconnected_edgeArc i j).subset_connectedComponentIn (edgePoint_mem_edgeArc i j)
      (edgeArc_subset_edges i j))
  have hk : D.sides i ≠ 0 := j.pos.ne'
  obtain ⟨j', hj'⟩ := exists_mem_edgeArc (connectedComponentIn_subset _ _ hz) hk
  rcases eq_or_ne j' j with rfl | hne
  · exact hj'
  exfalso
  let U : Set (closedBall (0 : ℂ) 1) := ⋃ l ∈ {l | l ≠ j}, D.edgeArc i l
  have hU : IsClosed U := (Set.toFinite _).isClosed_biUnion fun l _ => isClosed_edgeArc i l
  have hcover : connectedComponentIn (D.edges i) (D.edgePoint i j) ⊆ D.edgeArc i j ∪ U := by
    intro w hw
    obtain ⟨l, hl⟩ := exists_mem_edgeArc (connectedComponentIn_subset _ _ hw) hk
    rcases eq_or_ne l j with rfl | hl'
    · exact Or.inl hl
    · exact Or.inr (mem_biUnion hl' hl)
  obtain ⟨w, -, hwj, hwU⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn
    _ _ (isClosed_edgeArc i j) hU hcover
    ⟨_, mem_connectedComponentIn (edgePoint_mem_edges D i j), edgePoint_mem_edgeArc i j⟩
    ⟨z, hz, mem_biUnion hne hj'⟩
  obtain ⟨l, hl, hwl⟩ := mem_iUnion₂.1 hwU
  exact hl (eq_of_mem_edgeArc hwl hwj)

/-- Every point of an edge lies in one of the `sides` edges, with its faces. -/
theorem exists_face_side_eq_edgeFace {i : Fin m} {z : closedBall (0 : ℂ) 1} (hz : z ∈ D.edges i)
    (hk : D.sides i ≠ 0) : ∃ j, z ∈ D.edgeArc i j ∧
      connectedComponentIn (D.edges i) z = D.edgeArc i j ∧
      ∀ b, D.face (D.side i b z) = D.edgeFace i b j := by
  obtain ⟨j, hj⟩ := exists_mem_edgeArc hz hk
  have h : z ∈ connectedComponentIn (D.edges i) (D.edgePoint i j) := by
    rwa [connectedComponentIn_edgePoint]
  refine ⟨j, hj, ?_, fun b => face_side_eq b (edgePoint_mem_edges D i j) h⟩
  rw [← connectedComponentIn_eq h, connectedComponentIn_edgePoint]

/-- In a prime system the edges of one side of a disc have different faces. -/
theorem IsPrime.edgeFace_injective (hD : D.IsPrime) (i : Fin m) (b : Bool) :
    Function.Injective (D.edgeFace i b) := by
  intro j j' h
  have := hD.edge_eq i b _ (edgePoint_mem_edges D i j) _ (edgePoint_mem_edges D i j') h
  rw [connectedComponentIn_edgePoint] at this
  exact eq_of_mem_edgeArc this (edgePoint_mem_edgeArc i j')

/-- A partner is determined by its side. -/
theorem IsPrime.partner_unique (hD : D.IsPrime) {c d d' : D.Chord} {b b' : Bool}
    (h : Partner c b d b') (h' : Partner c b d' b') (hdisc : d'.disc = d.disc) : d' = d := by
  obtain ⟨i, f, g, hne⟩ := d
  obtain ⟨i', f', g', hne'⟩ := d'
  obtain rfl : i' = i := hdisc
  obtain rfl := hD.edgeFace_injective i' b' (h'.2.1.symm.trans h.2.1)
  obtain rfl := hD.edgeFace_injective i' b' (h'.2.2.symm.trans h.2.2)
  rfl

end SkeinStructure.Guts.DiscSystem

end
