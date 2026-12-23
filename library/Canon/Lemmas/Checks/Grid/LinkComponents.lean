/-
The decorations of a planar grid diagram on the components of its link.
-/
import Canon.Grid.Link

/-!
# The decorations on a component of the link of a grid diagram

Manolescu, Ozsváth, Szabó and Thurston write `𝕆ᵢ` and `𝕏ᵢ` for the decorations that belong to the
`i`-th component of the link which a planar grid diagram presents. Here the component of a
decoration, `Grid.Diagram.comp`, is compared with the link itself: for a link of `ℝ³` in grid
position, a component runs over the `O` of a column, and likewise over its `X`, exactly if `comp`
says that the decorations of this column lie on it.

## Main results

* `exists_over_O_iff`: the `k`-th component of the link runs over the `O` of column `j` if and only
  if `comp j` is the component of the column from which the `k`-th component starts.
* `exists_over_X_iff`: the same for the `X`.
* `existsUnique_over_O`: each `O` lies on exactly one component of the link.
* `existsUnique_equiv_over_O`: the components of the diagram are in bijection with those of the
  link, the component of a column going to the one that runs over its `O`.
-/

open scoped Manifold ContDiff

namespace Checks.GridLinkComponents

open Grid Grid.Diagram

variable {n l : ℕ} {G : Diagram n} {i j : Fin n} {c : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- Two columns lie on one component if and only if the link leads from one to the other. -/
theorem comp_eq_comp_iff : G.comp j = G.comp i ↔ ∃ q : ℤ, (G.next ^ q) i = j := by
  rw [eq_comm]
  exact Quotient.eq (r := Equiv.Perm.SameCycle.setoid G.next)

/-- The middles of different rows, or of different columns, are different. -/
theorem eq_of_centre_eq {a b : Fin n} (h : ((a : ℕ) : ℝ) + 1 / 2 = (b : ℕ) + 1 / 2) : a = b :=
  Fin.ext (Nat.cast_injective (add_right_cancel h))

/-- The parts into which the parameters of a grid curve are cut have positive length. -/
theorem part_pos (G : Diagram n) (i : Fin n) :
    0 < Real.pi / Function.minimalPeriod G.next i :=
  div_pos Real.pi_pos (Nat.cast_pos.2 (Function.minimalPeriod_pos_of_mem_periodicPts
    (Function.Injective.mem_periodicPts G.next.injective i)))

/-- At each parameter a curve that draws the component of the column `i` is over the column of a
vertical segment of this component, or over the row of the `O` of such a column. -/
theorem exists_over_segment (h : G.IsGridCurve i c) (s : ℝ) :
    ∃ q : ℤ, c s 0 = ((G.next ^ q) i : ℕ) + 1 / 2 ∨ c s 1 = (G.O ((G.next ^ q) i) : ℕ) + 1 / 2 := by
  have hu := part_pos G i
  set u := Real.pi / Function.minimalPeriod G.next i
  have h1 : (⌊s / u⌋ : ℝ) * u ≤ s := (le_div_iff₀ hu).1 (Int.floor_le _)
  have h2 : s ≤ (⌊s / u⌋ + 1 : ℝ) * u := ((div_lt_iff₀ hu).1 (Int.lt_floor_add_one _)).le
  obtain ⟨q, hq | hq⟩ := Int.even_or_odd' ⌊s / u⌋
  · rw [hq] at h1 h2
    push_cast at h1 h2
    exact ⟨q, Or.inl ((h q).1 s ⟨h1, h2⟩)⟩
  · rw [hq] at h1 h2
    push_cast at h1 h2
    exact ⟨q, Or.inr ((h q).2.2.1 s ⟨h1, by linarith⟩)⟩

/-- A curve that draws the component of the column `i` runs over the `O` of the column `j` exactly
if `j` lies on this component. -/
theorem over_O_iff_of_isGridCurve (h : G.IsGridCurve i c) :
    (∃ s, c s 0 = (j : ℕ) + 1 / 2 ∧ c s 1 = (G.O j : ℕ) + 1 / 2) ↔ G.comp j = G.comp i := by
  have hu := part_pos G i
  rw [comp_eq_comp_iff]
  constructor
  · rintro ⟨s, h0, h1⟩
    obtain ⟨q, hq | hq⟩ := exists_over_segment h s
    · exact ⟨q, eq_of_centre_eq (hq.symm.trans h0)⟩
    · exact ⟨q, G.O.injective (eq_of_centre_eq (hq.symm.trans h1))⟩
  · rintro ⟨q, rfl⟩
    exact ⟨(2 * q + 1) * (Real.pi / Function.minimalPeriod G.next i),
      (h q).1 _ ⟨by nlinarith, le_rfl⟩, (h q).2.2.1 _ ⟨le_rfl, by nlinarith⟩⟩

/-- A curve that draws the component of the column `i` runs over the `X` of the column `j` exactly
if `j` lies on this component. -/
theorem over_X_iff_of_isGridCurve (h : G.IsGridCurve i c) :
    (∃ s, c s 0 = (j : ℕ) + 1 / 2 ∧ c s 1 = (G.X j : ℕ) + 1 / 2) ↔ G.comp j = G.comp i := by
  have hu := part_pos G i
  have hX (q : ℤ) : G.X ((G.next ^ (q + 1)) i) = G.O ((G.next ^ q) i) := by
    rw [add_comm, zpow_add, zpow_one]
    simp [next]
  rw [comp_eq_comp_iff]
  constructor
  · rintro ⟨s, h0, h1⟩
    obtain ⟨q, hq | hq⟩ := exists_over_segment h s
    · exact ⟨q, eq_of_centre_eq (hq.symm.trans h0)⟩
    · exact ⟨q + 1, G.X.injective ((hX q).trans (eq_of_centre_eq (hq.symm.trans h1)))⟩
  · rintro ⟨q, rfl⟩
    refine ⟨2 * q * (Real.pi / Function.minimalPeriod G.next i),
      (h q).1 _ ⟨le_rfl, by nlinarith⟩, ?_⟩
    have := (h (q - 1)).2.2.1 (2 * q * (Real.pi / Function.minimalPeriod G.next i))
      ⟨by push_cast; nlinarith, by push_cast; nlinarith⟩
    rw [this, ← hX, sub_add_cancel]

variable {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l} {start : Fin l → Fin n}

/-- The `k`-th component of a link in grid position runs over the `O` of the column `j` if and only
if the decorations of `j` lie on the component of the column from which it starts. -/
theorem exists_over_O_iff (h : G.IsGridLink L start) (k : Fin l) :
    (∃ s, L k s 0 = (j : ℕ) + 1 / 2 ∧ L k s 1 = (G.O j : ℕ) + 1 / 2) ↔
      G.comp j = G.comp (start k) :=
  over_O_iff_of_isGridCurve (h.2 k)

/-- The `k`-th component of a link in grid position runs over the `X` of the column `j` if and only
if the decorations of `j` lie on the component of the column from which it starts. -/
theorem exists_over_X_iff (h : G.IsGridLink L start) (k : Fin l) :
    (∃ s, L k s 0 = (j : ℕ) + 1 / 2 ∧ L k s 1 = (G.X j : ℕ) + 1 / 2) ↔
      G.comp j = G.comp (start k) :=
  over_X_iff_of_isGridCurve (h.2 k)

/-- Each `O` lies on exactly one component of a link in grid position. -/
theorem existsUnique_over_O (h : G.IsGridLink L start) (j : Fin n) :
    ∃! k, ∃ s, L k s 0 = (j : ℕ) + 1 / 2 ∧ L k s 1 = (G.O j : ℕ) + 1 / 2 := by
  simp only [exists_over_O_iff h, eq_comm (a := G.comp j)]
  exact h.1.existsUnique (G.comp j)

/-- **The components of the diagram are those of the link**: for a link in grid position there is
exactly one bijection from the components of the diagram onto those of the link under which the
decorations of each column lie on the component that runs over its `O`. -/
theorem existsUnique_equiv_over_O (h : G.IsGridLink L start) :
    ∃! e : G.Component ≃ Fin l, ∀ j : Fin n,
      ∃ s, L (e (G.comp j)) s 0 = (j : ℕ) + 1 / 2 ∧ L (e (G.comp j)) s 1 = (G.O j : ℕ) + 1 / 2 := by
  refine ⟨(Equiv.ofBijective _ h.1).symm, fun j => (exists_over_O_iff h _).2 ?_, fun e he => ?_⟩
  · exact ((Equiv.ofBijective _ h.1).apply_symm_apply (G.comp j)).symm
  · ext c
    obtain ⟨j, rfl⟩ := Quotient.exists_rep c
    exact congrArg Fin.val (((Equiv.ofBijective _ h.1).eq_symm_apply).2
      ((exists_over_O_iff h _).1 (he j)).symm)

end Checks.GridLinkComponents
