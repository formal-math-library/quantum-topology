/-
Tests of turns of vector fields and their degrees.
-/
import Canon.Export.Surgery.FieldTurn
import Canon.Lemmas.Export.Surgery.AxisTurn

/-!
# Tests for `Export.IsTurn`, `Export.IsHomotopyDegree` and `Export.IsTurnDegree`

* on `ℝ³` the weight `1` turns `e₀` to `(0, x₁, x₂)` relative to the first axis; no weight turns
  a field with a zero, or a field to a multiple of itself; a weight that is `1` on `C` without
  being `1` near it is none;
* the vector of a turn starts at `v`, does not vanish off `C`, and near `C` ends at `-v`;
* there is at most one degree, it adds over chains and is zero for a homotopy without zeros; the zero chain has degree `0` alone; a positive triangle across
  the axis has degree `-1`, minus its linking with the axis, and its double `-2`.
-/

namespace Export.FieldTurnTests

open CategoryTheory Simplicial Opposite AlgebraicTopology Filter Topology

noncomputable section

/-- The axis is turned: the standard example of a turn. -/
theorem isTurn_axis :
    IsTurn Set.univ (Set.range fun a : ℝ => (!₂[a, 0, 0] : EuclideanSpace ℝ (Fin 3)))
      (fun _ => EuclideanSpace.single 0 1) (fun x => !₂[0, x 1, x 2]) fun _ => 1 where
  continuousOn_field := continuousOn_const
  continuousOn_target := (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 3) =>
    (!₂[0, x 1, x 2] : EuclideanSpace ℝ (Fin 3))).continuousOn
  continuousOn_weight := continuousOn_const
  field_ne_zero := fun x _ => by simp
  linearIndependent := fun x _ hx => by
    refine linearIndependent_fin2.2 ⟨fun h => hx ⟨x 0, ?_⟩, fun a h => ?_⟩
    · have h1 := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 1) h
      have h2 := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 2) h
      simp at h1 h2
      ext j
      fin_cases j <;> simp [h1, h2]
    · simpa using congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 0) h
  weight_eq_one := fun _ _ => Eventually.of_forall fun _ => rfl

variable {E C : Set (EuclideanSpace ℝ (Fin 3))}
  {v w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {ρ : EuclideanSpace ℝ (Fin 3) → ℝ}

/-- A field with a zero is not turned. -/
theorem not_isTurn_of_eq_zero {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ E) (h : v x = 0) :
    ¬ IsTurn E C v w ρ := fun ht => ht.field_ne_zero x hx h

/-- A field is not turned to a multiple of itself off the given subset. -/
theorem not_isTurn_smul {c : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ E) (hxC : x ∉ C) :
    ¬ IsTurn E C v (fun y => c • v y) ρ := fun ht => by
  have h := linearIndependent_fin2.1 (ht.linearIndependent x hx hxC)
  rcases eq_or_ne c 0 with rfl | hc
  · exact h.1 (by simp)
  · exact h.2 c⁻¹ (by simp [smul_smul, inv_mul_cancel₀ hc])

/-- A weight must be one near the given subset, not only on it. -/
theorem not_isTurn_slope :
    ¬ IsTurn Set.univ (Set.range fun a : ℝ => (!₂[a, 0, 0] : EuclideanSpace ℝ (Fin 3)))
      (fun _ => EuclideanSpace.single 0 1) (fun x => !₂[0, x 1, x 2]) fun x => 1 + x 1 := fun ht => by
  have h := ht.weight_eq_one 0 ⟨0, by ext j; fin_cases j <;> simp⟩
  have hc : Tendsto (fun a : ℝ => (!₂[0, a, 0] : EuclideanSpace ℝ (Fin 3))) (𝓝 0) (𝓝 0) := by
    have : Continuous fun a : ℝ => (!₂[0, a, 0] : EuclideanSpace ℝ (Fin 3)) := by fun_prop
    convert this.tendsto 0 using 2
    ext j
    fin_cases j <;> simp
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 (hc.eventually h)
  have h2 := hb (show dist (ε / 2) 0 < ε by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith)
  simp at h2
  linarith

/-- The vector of a turn starts at the field turned. -/
theorem turnVector_zero (v w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    turnVector v w ρ 0 x = v x := by simp [turnVector]

/-- Off the given subset the turn has no zero. -/
theorem turnVector_ne_zero (h : IsTurn E C v w ρ) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ E)
    (hxC : x ∉ C) (t : ℝ) : turnVector v w ρ t x ≠ 0 := fun h0 => by
  have hl := linearIndependent_fin2.1 (h.linearIndependent x hx hxC)
  set θ := Real.pi * (t * ρ x)
  change Real.cos θ • v x + Real.sin θ • w x = 0 at h0
  rcases eq_or_ne (Real.cos θ) 0 with hc | hc
  · have hs : Real.sin θ ≠ 0 := fun hs => by
      simpa [hc, hs] using Real.sin_sq_add_cos_sq θ
    rw [hc, zero_smul, zero_add] at h0
    exact hl.1 ((smul_eq_zero.1 h0).resolve_left hs)
  · refine hl.2 (-(Real.cos θ)⁻¹ * Real.sin θ) ?_
    show (-(Real.cos θ)⁻¹ * Real.sin θ) • w x = v x
    have := congrArg (fun y => (Real.cos θ)⁻¹ • y) h0
    simp only [smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul, smul_zero] at this
    rw [neg_mul, neg_smul, eq_comm, ← add_eq_zero_iff_eq_neg]
    exact this

/-- Near the given subset the turn ends at the opposite field, having passed the other one. -/
theorem turnVector_near (h : IsTurn E C v w ρ) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ C) :
    ∀ᶠ y in 𝓝 x, turnVector v w ρ 1 y = -v y ∧ turnVector v w ρ (1 / 2) y = w y := by
  filter_upwards [h.weight_eq_one x hx] with y hy
  simp [turnVector, hy, show Real.pi * 2⁻¹ = Real.pi / 2 by ring]

/-- Near the given subset a turn vanishes only at half time, and there exactly where the field
turned to does: its zeros are the zeros of that field, none of them at the ends. -/
theorem turnVector_eq_zero_iff_near (h : IsTurn E C v w ρ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ E) (hxC : x ∈ C) (hw : w x = 0) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    turnVector v w ρ t x = 0 ↔ t = 1 / 2 := by
  have hρ : ρ x = 1 := (h.weight_eq_one x hxC).self_of_nhds
  rw [turnVector, hρ, hw, smul_zero, add_zero, mul_one,
    smul_eq_zero_iff_left (h.field_ne_zero x hx)]
  constructor
  · intro h0
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 h0
    have e : t = (2 * (k : ℝ) + 1) / 2 := mul_left_cancel₀ Real.pi_ne_zero (by rw [hk]; ring)
    have hk0 : k = 0 := by
      have h1 : (-1 : ℝ) < k := by linarith [ht.1]
      have h2 : (k : ℝ) < 1 := by linarith [ht.2]
      have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
      have h2' : k < 1 := by exact_mod_cast h2
      omega
    simp [e, hk0]
  · rintro rfl
    rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two]

section

variable {X : Type} [TopologicalSpace X] {H : C(unitInterval × X, EuclideanSpace ℝ (Fin 3))}
  {S S' : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌ →₀ ℤ} {d d' : ℤ}

/-- A homotopy has at most one degree on a chain. -/
theorem eq_of_isHomotopyDegree (h : IsHomotopyDegree H S d) (h' : IsHomotopyDegree H S d') :
    d = d' :=
  AxisTurn.eq_of_single_homologousRel ⟨1, AxisTurn.isLocalCycleAt_tetrahedron⟩ (h.trans h'.symm)

/-- A homotopy without zeros has degree zero on every chain. -/
theorem isHomotopyDegree_zero_of_ne_zero (hH : ∀ p, H p ≠ 0) (S) : IsHomotopyDegree H S 0 := by
  rw [IsHomotopyDegree, Finsupp.single_zero]
  refine (HomologousRel.of_mem (prismOperator_mem_singularChainsIn H 2 (S := Set.univ)
    (fun x _ t => hH (t, x)) ?_)).symm
  exact (mem_singularChainsIn_iff S).2 fun _ _ _ => trivial

/-- The degree adds over chains. -/
theorem isHomotopyDegree_add (h : IsHomotopyDegree H S d) (h' : IsHomotopyDegree H S' d') :
    IsHomotopyDegree H (S + S') (d + d') := by
  have := HomologousRel.add h h'
  rwa [← Finsupp.single_add, ← map_add] at this

end

/-- A turn has at most one degree on a chain. -/
theorem eq_of_isTurnDegree {hT : IsTurn E C v w ρ}
    {S : (TopCat.toSSet.obj (TopCat.of E)) _⦋2⦌ →₀ ℤ} {d d' : ℤ}
    (h : IsTurnDegree hT S d) (h' : IsTurnDegree hT S d') : d = d' :=
  eq_of_isHomotopyDegree h h'

/-- The zero chain has degree zero, and zero alone. -/
theorem isTurnDegree_zero_iff (d : ℤ) : IsTurnDegree isTurn_axis 0 d ↔ d = 0 := by
  have h0 : IsTurnDegree isTurn_axis 0 0 := by
    rw [IsTurnDegree, IsHomotopyDegree, Finsupp.single_zero, map_zero]
    exact HomologousRel.refl _ _
  exact ⟨fun h => eq_of_isTurnDegree h h0, fun h => h ▸ h0⟩

/-- A positive triangle across the axis has degree `-1`: its boundary links the axis, oriented by
`v`, once. -/
theorem isTurnDegree_triangle :
    IsTurnDegree isTurn_axis (Finsupp.single AxisTurn.triangle 1) (-1) :=
  AxisTurn.homologousRel_prism fun t x => by simp [IsTurn.homotopy, turnVector]

/-- It has no positive degree. -/
theorem not_isTurnDegree_triangle_one :
    ∀ hT : IsTurn Set.univ (Set.range fun a : ℝ => (!₂[a, 0, 0] : EuclideanSpace ℝ (Fin 3)))
      (fun _ => EuclideanSpace.single 0 1) (fun x => !₂[0, x 1, x 2]) fun _ => 1,
      ¬ IsTurnDegree hT (Finsupp.single AxisTurn.triangle 1) 1 := fun _ h =>
  absurd (eq_of_isTurnDegree h isTurnDegree_triangle) (by decide)

/-- Twice the triangle has twice the degree. -/
theorem isTurnDegree_two_triangles :
    IsTurnDegree isTurn_axis (Finsupp.single AxisTurn.triangle 2) (-2) := by
  have := isHomotopyDegree_add isTurnDegree_triangle isTurnDegree_triangle
  rw [← Finsupp.single_add] at this
  exact this

end

end Export.FieldTurnTests
