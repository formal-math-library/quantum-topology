import Canon.Lemmas.CobordismProgram.BaseChange.CubeExtension

/-!
# Lifts over open sets of a cube

The unit cube and its boundary, in some of the coordinates, are cubical for every dyadic grid.
So a map with cube lifts lifts any map of an open set of a cube, extending a lift given on the
trace of the boundary.

## Main results

* `CobordismProgram.BaseChange.HasCubeLifts.exists_lift_open`
-/

open Set Topology
open scoped unitInterval Topology.Homotopy

noncomputable section

namespace CobordismProgram.BaseChange

variable {M : ℕ} {ι : Type*} (e : ι → Fin M)

/-- The points some of whose coordinates lie in the unit interval. -/
def unitSlab : Set (Fin M → ℝ) :=
  {x | ∀ i, x (e i) ∈ Icc 0 1}

/-- The points of the slab with one of those coordinates an end of the interval. -/
def unitSides : Set (Fin M → ℝ) :=
  unitSlab e ∩ {x | ∃ i, x (e i) = 0 ∨ x (e i) = 1}

/-- The slab is cubical for every grid. -/
theorem isCubical_unitSlab (j : ℕ) : IsCubical j (unitSlab e) := fun x hx y hy i => by
  obtain ⟨hl, hr⟩ := hy (e i)
  have hpos : (0 : ℝ) < 2 ^ j := by positivity
  have h1 : ⌈x (e i) * 2 ^ j⌉ ≤ (2 ^ j : ℤ) := Int.ceil_le.2 (by
    push_cast
    exact mul_le_of_le_one_left hpos.le (hx i).2)
  have h1' : (⌈x (e i) * 2 ^ j⌉ : ℝ) ≤ 2 ^ j := by exact_mod_cast h1
  have h0 : (0 : ℝ) ≤ ⌊x (e i) * 2 ^ j⌋ := by
    exact_mod_cast Int.floor_nonneg.2 (mul_nonneg (hx i).1 hpos.le)
  exact ⟨nonneg_of_mul_nonneg_left (h0.trans hl) hpos,
    le_of_mul_le_mul_right (by rw [one_mul]; exact hr.trans h1') hpos⟩

/-- The sides of the slab are cubical for every grid. -/
theorem isCubical_unitSides (j : ℕ) : IsCubical j (unitSides e) := fun x hx y hy => by
  refine ⟨isCubical_unitSlab e j x hx.1 hy, ?_⟩
  obtain ⟨i, hi⟩ := hx.2
  refine ⟨i, ?_⟩
  obtain ⟨hl, hr⟩ := hy (e i)
  have hpos : (0 : ℝ) < 2 ^ j := by positivity
  rcases hi with hi | hi <;> rw [hi] at hl hr
  · rw [zero_mul, Int.floor_zero, Int.cast_zero] at hl
    rw [zero_mul, Int.ceil_zero, Int.cast_zero] at hr
    exact Or.inl (le_antisymm (nonpos_of_mul_nonpos_left hr hpos)
      (nonneg_of_mul_nonneg_left hl hpos))
  · have hc : ((2 ^ j : ℤ) : ℝ) = 2 ^ j := by push_cast; rfl
    rw [one_mul, ← hc, Int.floor_intCast, hc] at hl
    rw [one_mul, ← hc, Int.ceil_intCast, hc] at hr
    exact Or.inr (le_antisymm (le_of_mul_le_mul_right (by rwa [one_mul]) hpos)
      (le_of_mul_le_mul_right (by rwa [one_mul]) hpos))

variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] {p : C(A, B)} {k : ℕ}

/-- **Lifts over open sets of a cube.** A map with cube lifts lifts a map of an open set of a cube,
extending a lift given on the points of the boundary. -/
theorem HasCubeLifts.exists_lift_open (hp : HasCubeLifts p) {O : Set (Fin k → I)} (hO : IsOpen O)
    (b : C(O, B)) (a : C({z : O // z.1 ∈ Cube.boundary (Fin k)}, A)) (h : ∀ z, p (a z) = b z.1) :
    ∃ c : C(O, A), (∀ z, c z.1 = a z) ∧ ∀ z, p (c z) = b z := by
  classical
  rcases isEmpty_or_nonempty O with he | ⟨⟨z₀⟩⟩
  · exact ⟨⟨isEmptyElim, continuous_of_discreteTopology⟩, fun z => isEmptyElim z.1,
      fun z => isEmptyElim z⟩
  have : Nonempty A := hp.nonempty (b z₀)
  inhabit A
  let r : (Fin k → ℝ) → Fin k → I := fun x i => projIcc 0 1 zero_le_one (x i)
  have hr : Continuous r := continuous_pi fun i => continuous_projIcc.comp (continuous_apply i)
  have hside : ∀ x ∈ unitSides (id : Fin k → Fin k), r x ∈ Cube.boundary (Fin k) := by
    rintro x ⟨-, i, hi⟩
    refine ⟨i, hi.imp (fun h => ?_) fun h => ?_⟩
    · exact (congrArg (projIcc 0 1 zero_le_one) h).trans (projIcc_left zero_le_one)
    · exact (congrArg (projIcc 0 1 zero_le_one) h).trans (projIcc_right zero_le_one)
  let b' : (Fin k → ℝ) → B := fun x => if hx : r x ∈ O then b ⟨r x, hx⟩ else b z₀
  let a' : (Fin k → ℝ) → A := fun x =>
    if hx : r x ∈ O ∧ r x ∈ Cube.boundary (Fin k) then a ⟨⟨r x, hx.1⟩, hx.2⟩ else default
  have hb : ContinuousOn b' (unitSlab id ∩ r ⁻¹' O) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (b.continuous.comp
      ((hr.comp continuous_subtype_val).subtype_mk fun x => x.2.2)).congr fun x => ?_
    simp only [domRestrict_apply, b', dif_pos (show r x.1 ∈ O from x.2.2)]
    rfl
  have ha : IsLift p b' (unitSides id ∩ r ⁻¹' O) a' := by
    refine ⟨?_, fun x hx => ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      refine (a.continuous.comp (((hr.comp continuous_subtype_val).subtype_mk fun x =>
        x.2.2).subtype_mk fun x => hside x.1 x.2.1)).congr fun x => ?_
      simp only [domRestrict_apply, a', dif_pos (show r x.1 ∈ O ∧ r x.1 ∈ Cube.boundary (Fin k) from
        ⟨x.2.2, hside x.1 x.2.1⟩)]
      rfl
    · simp only [Function.comp_apply, a', b', dif_pos (show r x ∈ O from hx.2),
        dif_pos (show r x ∈ O ∧ r x ∈ Cube.boundary (Fin k) from ⟨hx.2, hside x hx.1⟩)]
      exact h _
  obtain ⟨c, hc, hca⟩ := hp.exists_lift_inter (isCubical_unitSlab (id : Fin k → Fin k))
    (isCubical_unitSides id) inter_subset_left (hO.preimage hr) hb ha
  have hrid : ∀ z : Fin k → I, r (fun i => z i) = z := fun z => funext fun i => projIcc_val _ _
  have hQ : ∀ z : O, (fun i => (z.1 i : ℝ)) ∈ unitSlab id ∩ r ⁻¹' O := fun z =>
    ⟨fun i => (z.1 i).2, show r _ ∈ O from (hrid z.1).symm ▸ z.2⟩
  refine ⟨⟨fun z => c fun i => z.1 i, hc.1.comp_continuous (continuous_pi fun i =>
    continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val)) hQ⟩,
    fun z => ?_, fun z => ?_⟩
  · have hz : (fun i => (z.1.1 i : ℝ)) ∈ unitSides (id : Fin k → Fin k) :=
      ⟨(hQ z.1).1, z.2.imp fun i h => h.imp (congrArg Subtype.val) (congrArg Subtype.val)⟩
    refine (hca ⟨hz, (hQ z.1).2⟩).trans ((dif_pos ?_).trans (congrArg a ?_))
    · exact ⟨(hQ z.1).2, hside _ hz⟩
    · exact Subtype.ext (Subtype.ext (hrid z.1.1))
  · refine (hc.2 (hQ z)).trans ((dif_pos (hQ z).2).trans (congrArg b (Subtype.ext (hrid z.1))))

end CobordismProgram.BaseChange
