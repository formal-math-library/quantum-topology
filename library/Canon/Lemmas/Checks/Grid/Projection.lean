/-
The link presented by a planar grid diagram, described by its projection to the plane.
-/
import Canon.Lemmas.Grid.Rectilinear

/-!
# The projection of a link with a grid presentation

Manolescu, Ozsváth, Szabó and Thurston place a planar grid diagram `G` in the plane and draw a
segment from the `O` to the `X` of each row and one from the `X` to the `O` of each column. This is
the projection of an oriented link, where the vertical segment is the overpass at every intersection
point. The library presents the same link by curves that lie above the plane along all of the
vertical segments and below it along all of the horizontal ones. Here it is shown that only the
intersection points matter: a link with this projection has the grid presentation `G`, whatever its
heights are elsewhere.

The corners of the projection are rounded, which gives it a nonzero velocity there, then the heights
are moved to a sine with one arch over each vertical segment, and the corners are restored.

## Main results

* `isGridCurve_iff`: the curves in grid position among those that run over the picture.
* `exists_isGridCurve_isotopic`: the isotopy.
* `presents_iff`: the links presented by `G` are those with the projection of the source.
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace Checks.GridProjection

open Grid Grid.Diagram

/-- A nonnegative continuous function on an interval becomes positive if a small positive multiple
of a function is added that is positive at its zeros. -/
theorem eventually_add_mul_pos {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {a b : ℝ}
    (h0 : ∀ s ∈ Icc a b, 0 ≤ f s) (h : ∀ s ∈ Icc a b, f s = 0 → 0 < g s) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc a b, 0 < f s + t * g s := by
  have key : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ s ∈ Icc a b, s ∈ Icc a b → 0 < t → 0 < f s + t * g s := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
    rcases (h0 s hs).eq_or_lt with h1 | h1
    · have h2 : ∀ᶠ z : ℝ × ℝ in 𝓝 (0, s), 0 < g z.2 :=
        (hg.comp continuous_snd).continuousAt.eventually (lt_mem_nhds (h s hs h1.symm))
      filter_upwards [h2] with z hz hz' ht
      have := h0 z.2 hz'
      have := mul_pos ht hz
      linarith
    · have h2 : ∀ᶠ z : ℝ × ℝ in 𝓝 (0, s), 0 < f z.2 + z.1 * g z.2 := by
        have h3 : Continuous fun z : ℝ × ℝ => f z.2 + z.1 * g z.2 := by fun_prop
        exact h3.continuousAt.eventually (lt_mem_nhds (by simpa using h1))
      filter_upwards [h2] with z hz _ _ using hz
  filter_upwards [key.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht' s hs
    using ht s hs hs ht'

/-- A smooth function with value one at zero that vanishes at distance at least one half. -/
noncomputable def bump (t : ℝ) : ℝ := Real.smoothTransition (1 - 4 * t ^ 2)

/-- The bump is smooth. -/
theorem contDiff_bump : ContDiff ℝ ∞ bump :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))

/-- The bump has value one at zero. -/
theorem bump_zero : bump 0 = 1 := by simp [bump]

/-- The bump vanishes at distance at least one half. -/
theorem abs_lt_of_bump_ne_zero {t : ℝ} (h : bump t ≠ 0) : |t| < 1 / 2 := by
  by_contra! h1
  refine h (Real.smoothTransition.zero_of_nonpos ?_)
  have := sq_abs t
  nlinarith

/-- The bump vanishes at the difference of two distinct numbers of columns or rows. -/
theorem bump_sub_eq_zero {a b : ℕ} (h : a ≠ b) : bump ((a : ℝ) - b) = 0 := by
  by_contra h1
  exact h (natCast_eq_of_abs_sub_lt_one ((abs_lt_of_bump_ne_zero h1).trans (by norm_num)))

variable {n l : ℕ} {G : Diagram n}

/-- A function on the plane of the picture, nonzero only near the centres of the decorated squares.
At the centre of an `X` its sign is the direction in which the link leaves along the column, at the
centre of an `O` it is the opposite of the direction in which the link arrives. -/
noncomputable def weight (G : Diagram n) (u v : ℝ) : ℝ :=
  ∑ j, (((G.O j : ℕ) : ℝ) - (G.X j : ℕ)) * (bump (u - ((j : ℕ) + 1 / 2)) *
    (bump (v - ((G.X j : ℕ) + 1 / 2)) - bump (v - ((G.O j : ℕ) + 1 / 2))))

/-- The weight along a smooth curve is smooth. -/
theorem contDiff_weight {x y : ℝ → ℝ} (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) :
    ContDiff ℝ ∞ fun s => weight G (x s) (y s) :=
  ContDiff.sum fun _ _ => contDiff_const.mul ((contDiff_bump.comp (hx.sub contDiff_const)).mul
    ((contDiff_bump.comp (hy.sub contDiff_const)).sub
      (contDiff_bump.comp (hy.sub contDiff_const))))

/-- The weight vanishes away from the centres of the decorated squares. -/
theorem exists_of_weight_ne_zero {u v : ℝ} (h : weight G u v ≠ 0) :
    ∃ j : Fin n, |u - ((j : ℕ) + 1 / 2)| < 1 / 2 ∧
      (|v - ((G.X j : ℕ) + 1 / 2)| < 1 / 2 ∨ |v - ((G.O j : ℕ) + 1 / 2)| < 1 / 2) := by
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨j, abs_lt_of_bump_ne_zero (left_ne_zero_of_mul (right_ne_zero_of_mul hj)), ?_⟩
  by_contra! h1
  refine right_ne_zero_of_mul (right_ne_zero_of_mul hj) ?_
  rw [not_not.1 fun h2 => (abs_lt_of_bump_ne_zero h2).not_ge h1.1,
    not_not.1 fun h2 => (abs_lt_of_bump_ne_zero h2).not_ge h1.2, sub_zero]

/-- The weight on the vertical line through the centres of a column. -/
theorem weight_column (j : Fin n) (v : ℝ) :
    weight G ((j : ℕ) + 1 / 2) v = (((G.O j : ℕ) : ℝ) - (G.X j : ℕ)) *
      (bump (v - ((G.X j : ℕ) + 1 / 2)) - bump (v - ((G.O j : ℕ) + 1 / 2))) := by
  rw [weight, Finset.sum_eq_single j]
  · rw [sub_self, bump_zero, one_mul]
  · intro i _ hij
    rw [add_sub_add_right_eq_sub, bump_sub_eq_zero fun h => hij (Fin.ext h).symm, zero_mul,
      mul_zero]
  · exact fun h => (h (Finset.mem_univ j)).elim

/-- The weight at the centre of an `X`. -/
theorem weight_X (j : Fin n) :
    weight G ((j : ℕ) + 1 / 2) ((G.X j : ℕ) + 1 / 2) = ((G.O j : ℕ) : ℝ) - (G.X j : ℕ) := by
  rw [weight_column, sub_self, bump_zero, add_sub_add_right_eq_sub,
    bump_sub_eq_zero fun h => G.O_ne_X j (Fin.ext h).symm, sub_zero, mul_one]

/-- The weight at the centre of an `O`. -/
theorem weight_O (j : Fin n) :
    weight G ((j : ℕ) + 1 / 2) ((G.O j : ℕ) + 1 / 2) = ((G.X j : ℕ) : ℝ) - (G.O j : ℕ) := by
  rw [weight_column, sub_self, bump_zero, add_sub_add_right_eq_sub,
    bump_sub_eq_zero fun h => G.O_ne_X j (Fin.ext h)]
  ring

/-- The closed curve `c` in `ℝ³` runs over the component of the column `i` in the picture of `G`:
it is over the centres of the decorated squares at increasing times `τ m`, which advance by `2π` in
one turn; between `τ (2q)` and `τ (2q + 1)` its projection draws the vertical segment from the `X`
to the `O` of the `q`-th column after `i` along the link, and between `τ (2q + 1)` and `τ (2q + 2)`
the horizontal segment from this `O` to the `X` of its row. -/
structure Draws (G : Diagram n) (i : Fin n) (τ : ℤ → ℝ) (c : ℝ → EuclideanSpace ℝ (Fin 3)) :
    Prop where
  strictMono : StrictMono τ
  add_period (m : ℤ) : τ (m + 2 * Function.minimalPeriod G.next i) = τ m + 2 * Real.pi
  column (q : ℤ) : ∀ s ∈ Icc (τ (2 * q)) (τ (2 * q + 1)), c s 0 = ((G.next ^ q) i : ℕ) + 1 / 2
  column_deriv (q : ℤ) : ∀ s ∈ Ioo (τ (2 * q)) (τ (2 * q + 1)),
    0 < (((G.O ((G.next ^ q) i) : ℕ) : ℝ) - (G.X ((G.next ^ q) i) : ℕ)) *
      deriv (fun t => c t 1) s
  row (q : ℤ) : ∀ s ∈ Icc (τ (2 * q + 1)) (τ (2 * q + 2)),
    c s 1 = (G.O ((G.next ^ q) i) : ℕ) + 1 / 2
  row_deriv (q : ℤ) : ∀ s ∈ Ioo (τ (2 * q + 1)) (τ (2 * q + 2)),
    0 < ((((G.next ^ (q + 1)) i : ℕ) : ℝ) - ((G.next ^ q) i : ℕ)) * deriv (fun t => c t 0) s

namespace Draws

variable {i : Fin n} {τ : ℤ → ℝ} {c : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The curve is over the centre of an `X` at the times of even number. -/
theorem apply_X (h : Draws G i τ c) (q : ℤ) :
    c (τ (2 * q)) 0 = ((G.next ^ q) i : ℕ) + 1 / 2 ∧
      c (τ (2 * q)) 1 = (G.X ((G.next ^ q) i) : ℕ) + 1 / 2 := by
  refine ⟨h.column q _ ⟨le_rfl, h.strictMono.monotone (by omega)⟩, ?_⟩
  rw [X_zpow, h.row (q - 1) _ ⟨h.strictMono.monotone (by omega),
    h.strictMono.monotone (by omega)⟩]

/-- The curve is over the centre of an `O` at the times of odd number. -/
theorem apply_O (h : Draws G i τ c) (q : ℤ) :
    c (τ (2 * q + 1)) 0 = ((G.next ^ q) i : ℕ) + 1 / 2 ∧
      c (τ (2 * q + 1)) 1 = (G.O ((G.next ^ q) i) : ℕ) + 1 / 2 :=
  ⟨h.column q _ ⟨h.strictMono.monotone (by omega), le_rfl⟩,
    h.row q _ ⟨le_rfl, h.strictMono.monotone (by omega)⟩⟩

end Draws

/-- The times at which a curve in grid position is over the centres of the decorated squares. -/
noncomputable def times (G : Diagram n) (i : Fin n) (m : ℤ) : ℝ :=
  m * (Real.pi / Function.minimalPeriod G.next i)

/-- Every time lies in a part drawing a vertical segment, or inside one drawing a horizontal one. -/
theorem exists_part (G : Diagram n) (i : Fin n) (s : ℝ) :
    ∃ q : ℤ, s ∈ Icc (times G i (2 * q)) (times G i (2 * q + 1)) ∨
      s ∈ Ioo (times G i (2 * q + 1)) (times G i (2 * q + 2)) := by
  have he := partLength_pos G i
  obtain ⟨q, rfl | hq | rfl | hq⟩ := Grid.Diagram.exists_part he s <;> refine ⟨q, ?_⟩ <;>
    simp only [times] <;> push_cast
  · exact Or.inl ⟨le_rfl, by nlinarith⟩
  · exact Or.inl (Ioo_subset_Icc_self hq)
  · exact Or.inl ⟨by nlinarith, le_rfl⟩
  · exact Or.inr hq

variable {start : Fin l → Fin n} {γ : Fin l → ℝ → EuclideanSpace ℝ (Fin 3)} {w : Fin l → ℝ → ℝ}

/-- A vertical segment and the interior of a horizontal one that meet do so away from the
decorated squares. -/
theorem not_decorated {q q' : ℤ} {k k' : Fin l} {s' : ℝ}
    (h' : Draws G (start k') (times G (start k')) (γ k')) (hc : Continuous (γ k'))
    (hs' : s' ∈ Ioo (times G (start k') (2 * q' + 1)) (times G (start k') (2 * q' + 2)))
    (hx : γ k' s' 0 = ((G.next ^ q) (start k) : ℕ) + 1 / 2) :
    G.X ((G.next ^ q) (start k)) ≠ G.O ((G.next ^ q') (start k')) ∧
      G.O ((G.next ^ q) (start k)) ≠ G.O ((G.next ^ q') (start k')) := by
  have hinj : InjOn (fun t => γ k' t 0)
      (Icc (times G (start k') (2 * q' + 1)) (times G (start k') (2 * q' + 2))) :=
    injOn_of_mul_deriv_pos (continuous_coord hc 0).continuousOn (h'.row_deriv q')
  have hlt := hs'.1.trans hs'.2
  constructor
  · intro h0
    rw [← X_next, ← next_zpow_add_one] at h0
    have h1 := hinj (Ioo_subset_Icc_self hs') ⟨hlt.le, le_rfl⟩ (by
      show γ k' s' 0 = γ k' _ 0
      rw [hx, G.X.injective h0, show 2 * q' + 2 = 2 * (q' + 1) by ring, (h'.apply_X (q' + 1)).1])
    exact hs'.2.ne h1
  · intro h0
    have h1 := hinj (Ioo_subset_Icc_self hs') ⟨le_rfl, hlt.le⟩ (by
      show γ k' s' 0 = γ k' _ 0
      rw [hx, G.O.injective h0, (h'.apply_O q').1])
    exact hs'.1.ne' h1

/-- At the time `s` the curve `γ k` is over the interior of a vertical segment, at the time `s'`
the curve `γ k'` is over the interior of a horizontal one, and both are over the same point. -/
def Crosses (τ : Fin l → ℤ → ℝ) (γ : Fin l → ℝ → EuclideanSpace ℝ (Fin 3)) (k : Fin l) (s : ℝ)
    (k' : Fin l) (s' : ℝ) : Prop :=
  (∃ q, s ∈ Ioo (τ k (2 * q)) (τ k (2 * q + 1))) ∧
    (∃ q, s' ∈ Ioo (τ k' (2 * q + 1)) (τ k' (2 * q + 2))) ∧
    γ k s 0 = γ k' s' 0 ∧ γ k s 1 = γ k' s' 1

/-- The intersection of a vertical segment with the interior of a horizontal one. -/
theorem crosses_of_eq (h : ∀ k, Draws G (start k) (times G (start k)) (γ k))
    (hc : ∀ k, Continuous (γ k)) (hw : ∀ k s, |w k s| < 1 / 2)
    (hw' : ∀ k s, w k s ≠ 0 → ∃ j : Fin n, |γ k s 0 - ((j : ℕ) + 1 / 2)| < 1 / 2 ∧
      (|γ k s 1 - ((G.X j : ℕ) + 1 / 2)| < 1 / 2 ∨ |γ k s 1 - ((G.O j : ℕ) + 1 / 2)| < 1 / 2))
    {k k' : Fin l} {q q' : ℤ} {s s' : ℝ}
    (hs : s ∈ Icc (times G (start k) (2 * q)) (times G (start k) (2 * q + 1)))
    (hs' : s' ∈ Ioo (times G (start k') (2 * q' + 1)) (times G (start k') (2 * q' + 2)))
    (hx : γ k s 0 = γ k' s' 0) (hy : γ k s 1 + w k s = γ k' s' 1 + w k' s') :
    Crosses (fun k => times G (start k)) γ k s k' s' := by
  have hxs := (h k).column q s hs
  have hys' := (h k').row q' s' (Ioo_subset_Icc_self hs')
  obtain ⟨hX, hO⟩ := not_decorated (h k') (hc k') hs' (hx.symm.trans hxs)
  -- a decorated square near a point over the column is one of this column
  have key : ∀ j : Fin n, |((((G.next ^ q) (start k) : ℕ) : ℝ) + 1 / 2) - ((j : ℕ) + 1 / 2)| <
      1 / 2 → j = (G.next ^ q) (start k) := fun j hj => Fin.ext
    (natCast_eq_of_abs_sub_lt_one (by
      rw [add_sub_add_right_eq_sub, abs_sub_comm] at hj
      exact hj.trans (by norm_num)))
  have hw0' : w k' s' = 0 := by
    by_contra h0
    obtain ⟨j, hj, hj'⟩ := hw' k' s' h0
    rw [← hx, hxs] at hj
    obtain rfl := key j hj
    rw [hys', add_sub_add_right_eq_sub, add_sub_add_right_eq_sub] at hj'
    rcases hj' with hj' | hj'
    · exact hX (Fin.ext (natCast_eq_of_abs_sub_lt_one (hj'.trans (by norm_num)))).symm
    · exact hO (Fin.ext (natCast_eq_of_abs_sub_lt_one (hj'.trans (by norm_num)))).symm
  rw [hw0', add_zero, hys'] at hy
  have hw0 : w k s = 0 := by
    by_contra h0
    obtain ⟨j, hj, hj'⟩ := hw' k s h0
    rw [hxs] at hj
    obtain rfl := key j hj
    have h1 := hw k s
    rw [abs_lt] at h1
    rcases hj' with hj' | hj' <;> rw [abs_lt] at hj'
    · refine hX (Fin.ext (natCast_eq_of_abs_sub_lt_one ?_))
      rw [abs_lt]
      constructor <;> linarith
    · refine hO (Fin.ext (natCast_eq_of_abs_sub_lt_one ?_))
      rw [abs_lt]
      constructor <;> linarith
  rw [hw0, add_zero] at hy
  have hne : ∀ r : Fin n, r ≠ G.O ((G.next ^ q') (start k')) →
      γ k s 1 ≠ ((r : ℕ) : ℝ) + 1 / 2 := by
    intro r hr h0
    rw [hy] at h0
    exact hr (Fin.ext (Nat.cast_injective (R := ℝ) (add_right_cancel h0))).symm
  refine ⟨⟨q, lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩, ⟨q', hs'⟩, hx, hy.trans hys'.symm⟩
  · rintro rfl
    exact hne _ hX ((h k).apply_X q).2
  · rintro rfl
    exact hne _ hO ((h k).apply_O q).2

/-- Two times at which a column is drawn belong to one turn of one component. -/
theorem exists_shift (hstart : Function.Injective (G.comp ∘ start)) {k k' : Fin l} {q q' : ℤ}
    (hcol : (G.next ^ q) (start k) = (G.next ^ q') (start k')) :
    k = k' ∧ ∃ j : ℤ, ∀ m : ℤ,
      times G (start k) (2 * q' + m) + j * (2 * Real.pi) = times G (start k) (2 * q + m) := by
  obtain ⟨rfl, j, hj⟩ := eq_of_zpow_eq hstart hcol
  refine ⟨rfl, j, fun m => ?_⟩
  have h8 := two_mul_sub_mul_partLength G (start k) hj
  simp only [times]
  push_cast
  linarith

/-- If the second coordinate of curves over the picture is changed a little near the centres of the
decorated squares, and still moves monotonically along the vertical segments, then no new double
points arise in the projection. -/
theorem eq_or_crosses (hstart : Function.Injective (G.comp ∘ start))
    (h : ∀ k, Draws G (start k) (times G (start k)) (γ k)) (hc : ∀ k, Continuous (γ k))
    (hper : ∀ k, Function.Periodic (γ k) (2 * Real.pi)) (hwc : ∀ k, Continuous (w k))
    (hwper : ∀ k, Function.Periodic (w k) (2 * Real.pi)) (hw : ∀ k s, |w k s| < 1 / 2)
    (hw' : ∀ k s, w k s ≠ 0 → ∃ j : Fin n, |γ k s 0 - ((j : ℕ) + 1 / 2)| < 1 / 2 ∧
      (|γ k s 1 - ((G.X j : ℕ) + 1 / 2)| < 1 / 2 ∨ |γ k s 1 - ((G.O j : ℕ) + 1 / 2)| < 1 / 2))
    (hpos : ∀ k (q : ℤ), ∀ s ∈ Ioo (times G (start k) (2 * q)) (times G (start k) (2 * q + 1)),
      0 < (((G.O ((G.next ^ q) (start k)) : ℕ) : ℝ) - (G.X ((G.next ^ q) (start k)) : ℕ)) *
        deriv (fun t => γ k t 1 + w k t) s)
    {k k' : Fin l} {s s' : ℝ} (hx : γ k s 0 = γ k' s' 0)
    (hy : γ k s 1 + w k s = γ k' s' 1 + w k' s') :
    (k = k' ∧ ∃ j : ℤ, s - s' = j * (2 * Real.pi)) ∨
      Crosses (fun k => times G (start k)) γ k s k' s' ∨
      Crosses (fun k => times G (start k)) γ k' s' k s := by
  obtain ⟨q, hq | hq⟩ := exists_part G (start k) s <;>
    obtain ⟨q', hq' | hq'⟩ := exists_part G (start k') s'
  · left
    have h1 := (h k).column q s hq
    have h2 := (h k').column q' s' hq'
    have h3 : (G.next ^ q) (start k) = (G.next ^ q') (start k') :=
      Fin.ext (Nat.cast_injective (R := ℝ) (add_right_cancel (h1.symm.trans (hx.trans h2))))
    obtain ⟨rfl, j, hj⟩ := exists_shift hstart h3
    refine ⟨rfl, j, ?_⟩
    have h4 : InjOn (fun t => γ k t 1 + w k t)
        (Icc (times G (start k) (2 * q)) (times G (start k) (2 * q + 1))) :=
      injOn_of_mul_deriv_pos ((continuous_coord (hc k) 1).add (hwc k)).continuousOn (hpos k q)
    have h5 : s' + j * (2 * Real.pi) ∈
        Icc (times G (start k) (2 * q)) (times G (start k) (2 * q + 1)) := by
      rw [← hj 1, ← add_zero (2 * q), ← hj 0, add_zero]
      exact ⟨add_le_add_left hq'.1 _, add_le_add_left hq'.2 _⟩
    have h6 := h4 hq h5 (by
      show γ k s 1 + w k s = γ k (s' + j * (2 * Real.pi)) 1 + w k (s' + j * (2 * Real.pi))
      rw [(hper k).int_mul j s', (hwper k).int_mul j s', hy])
    linarith
  · exact Or.inr (Or.inl (crosses_of_eq h hc hw hw' hq hq' hx hy))
  · exact Or.inr (Or.inr (crosses_of_eq h hc hw hw' hq' hq hx.symm hy.symm))
  · left
    have h1 := (h k).row q s (Ioo_subset_Icc_self hq)
    have h2 := (h k').row q' s' (Ioo_subset_Icc_self hq')
    have h3 : (G.next ^ q) (start k) = (G.next ^ q') (start k') := by
      apply G.O.injective
      apply Fin.ext
      apply natCast_eq_of_abs_sub_lt_one
      have h4 := hw k s
      have h5 := hw k' s'
      rw [abs_lt] at h4 h5 ⊢
      constructor <;> linarith
    obtain ⟨rfl, j, hj⟩ := exists_shift hstart h3
    refine ⟨rfl, j, ?_⟩
    have h4 : InjOn (fun t => γ k t 0)
        (Icc (times G (start k) (2 * q + 1)) (times G (start k) (2 * q + 2))) :=
      injOn_of_mul_deriv_pos (continuous_coord (hc k) 0).continuousOn ((h k).row_deriv q)
    have h5 : s' + j * (2 * Real.pi) ∈
        Icc (times G (start k) (2 * q + 1)) (times G (start k) (2 * q + 2)) := by
      rw [← hj 1, ← hj 2]
      exact ⟨add_le_add_left hq'.1.le _, add_le_add_left hq'.2.le _⟩
    have h6 := h4 (Ioo_subset_Icc_self hq) h5 (by
      show γ k s 0 = γ k (s' + j * (2 * Real.pi)) 0
      rw [(hper k).int_mul j s', hx])
    linarith

/-- The change of the second coordinate that rounds the corners of a curve over the picture. -/
noncomputable def push (G : Diagram n) (i : Fin n) (c : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) : ℝ :=
  weight G (c s 0) (c s 1) * Real.sin (Function.minimalPeriod G.next i * s)

variable {i : Fin n} {c : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The push along a smooth curve is smooth. -/
theorem contDiff_push (hc : ContDiff ℝ ∞ c) : ContDiff ℝ ∞ (push G i c) :=
  (contDiff_weight (contDiff_euclidean.1 hc 0) (contDiff_euclidean.1 hc 1)).mul
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))

/-- The push along a closed curve is periodic. -/
theorem periodic_push (hper : Function.Periodic c (2 * Real.pi)) :
    Function.Periodic (push G i c) (2 * Real.pi) := by
  intro s
  rw [push, hper s, mul_add, Real.sin_add_nat_mul_two_pi, push]

/-- The argument of the sine at the standard times. -/
theorem minimalPeriod_mul_times (m : ℤ) :
    (Function.minimalPeriod G.next i : ℝ) * times G i m = m * Real.pi := by
  have hp : (Function.minimalPeriod G.next i : ℝ) ≠ 0 :=
    (Nat.cast_pos.2 (minimalPeriod_pos G.next i)).ne'
  rw [times]
  field_simp

/-- The velocity of the sine at the standard times. -/
theorem hasDerivAt_sin (m : ℤ) :
    HasDerivAt (fun s => Real.sin (Function.minimalPeriod G.next i * s))
      (Real.cos (m * Real.pi) * Function.minimalPeriod G.next i) (times G i m) := by
  have h := ((hasDerivAt_id (times G i m)).const_mul (Function.minimalPeriod G.next i : ℝ)).sin
  rwa [id, mul_one, minimalPeriod_mul_times] at h

/-- The velocity of the push at the standard times. -/
theorem deriv_push (hc : ContDiff ℝ ∞ c) (m : ℤ) :
    deriv (push G i c) (times G i m) = weight G (c (times G i m) 0) (c (times G i m) 1) *
      (Real.cos (m * Real.pi) * Function.minimalPeriod G.next i) := by
  have h1 := ((contDiff_weight (G := G) (contDiff_euclidean.1 hc 0)
    (contDiff_euclidean.1 hc 1)).differentiable (by simp) (times G i m)).hasDerivAt
  have h4 := (h1.mul (hasDerivAt_sin m)).deriv
  rw [minimalPeriod_mul_times, Real.sin_int_mul_pi, mul_zero, zero_add] at h4
  exact h4

/-- At both ends of a vertical segment the push is in the direction of the segment. -/
theorem deriv_push_pos (h : Draws G i (times G i) c) (hc : ContDiff ℝ ∞ c) (q : ℤ) :
    0 < (((G.O ((G.next ^ q) i) : ℕ) : ℝ) - (G.X ((G.next ^ q) i) : ℕ)) *
        deriv (push G i c) (times G i (2 * q)) ∧
      0 < (((G.O ((G.next ^ q) i) : ℕ) : ℝ) - (G.X ((G.next ^ q) i) : ℕ)) *
        deriv (push G i c) (times G i (2 * q + 1)) := by
  have hp : (0 : ℝ) < Function.minimalPeriod G.next i :=
    Nat.cast_pos.2 (minimalPeriod_pos G.next i)
  have hne : ((G.O ((G.next ^ q) i) : ℕ) : ℝ) - (G.X ((G.next ^ q) i) : ℕ) ≠ 0 := fun h0 =>
    G.O_ne_X ((G.next ^ q) i) (Fin.ext (Nat.cast_injective (R := ℝ) (sub_eq_zero.1 h0)))
  have h1 := mul_pos (mul_self_pos.2 hne) hp
  constructor
  · rw [deriv_push hc, (h.apply_X q).1, (h.apply_X q).2, weight_X,
      show ((2 * q : ℤ) : ℝ) * Real.pi = q * (2 * Real.pi) by push_cast; ring,
      Real.cos_int_mul_two_pi]
    linarith
  · rw [deriv_push hc, (h.apply_O q).1, (h.apply_O q).2, weight_O,
      show ((2 * q + 1 : ℤ) : ℝ) * Real.pi = q * (2 * Real.pi) + Real.pi by push_cast; ring,
      Real.cos_int_mul_two_pi_add_pi]
    linarith

/-- A small push makes the second coordinate move with nonzero velocity along the whole of each
vertical segment, the ends included. -/
theorem eventually_deriv_pos (h : Draws G i (times G i) c) (hc : ContDiff ℝ ∞ c)
    (hper : Function.Periodic c (2 * Real.pi)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ q : ℤ, ∀ s ∈ Icc (times G i (2 * q)) (times G i (2 * q + 1)),
      0 < (((G.O ((G.next ^ q) i) : ℕ) : ℝ) - (G.X ((G.next ^ q) i) : ℕ)) *
        deriv (fun s => c s 1 + t * push G i c s) s := by
  have hy : ContDiff ℝ ∞ fun s => c s 1 := contDiff_euclidean.1 hc 1
  have hyd : ∀ t s, deriv (fun s => c s 1 + t * push G i c s) s =
      deriv (fun s => c s 1) s + t * deriv (push G i c) s := fun t s =>
    ((hy.differentiable (by simp) s).hasDerivAt.add
      (((contDiff_push hc).differentiable (by simp) s).hasDerivAt.const_mul t)).deriv
  have h1 : ∀ q : ℤ, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∀ s ∈ Icc (times G i (2 * q)) (times G i (2 * q + 1)),
        0 < (((G.O ((G.next ^ q) i) : ℕ) : ℝ) - (G.X ((G.next ^ q) i) : ℕ)) *
          deriv (fun s => c s 1 + t * push G i c s) s := by
    intro q
    have hlt : times G i (2 * q) < times G i (2 * q + 1) := h.strictMono (by omega)
    have hf : Continuous fun s => (((G.O ((G.next ^ q) i) : ℕ) : ℝ) - (G.X ((G.next ^ q) i) : ℕ)) *
        deriv (fun s => c s 1) s := continuous_const.mul (hy.continuous_deriv (by simp))
    have h2 := eventually_add_mul_pos hf (continuous_const.mul
      ((contDiff_push (G := G) (i := i) hc).continuous_deriv (by simp)) :
        Continuous fun s => (((G.O ((G.next ^ q) i) : ℕ) : ℝ) - (G.X ((G.next ^ q) i) : ℕ)) *
          deriv (push G i c) s)
      (nonneg_of_pos_on_Ioo hf hlt (h.column_deriv q)) (fun s hs h0 => by
        rcases hs.1.eq_or_lt with rfl | h3
        · exact (deriv_push_pos h hc q).1
        rcases hs.2.eq_or_lt with rfl | h4
        · exact (deriv_push_pos h hc q).2
        exact absurd h0 (h.column_deriv q s ⟨h3, h4⟩).ne')
    filter_upwards [h2] with t ht s hs
    rw [hyd, mul_add, mul_left_comm]
    exact ht s hs
  have h2 := (Filter.eventually_all_finset (Finset.range (Function.minimalPeriod G.next i))).2
    fun r _ => h1 r
  filter_upwards [h2] with t ht q s hs
  have hp : (0 : ℤ) < Function.minimalPeriod G.next i := by
    exact_mod_cast minimalPeriod_pos G.next i
  set r := q % Function.minimalPeriod G.next i with hr
  set m := q / Function.minimalPeriod G.next i with hm
  have hq : q = r + Function.minimalPeriod G.next i * m := (Int.emod_add_mul_ediv q _).symm
  have hr0 : 0 ≤ r := Int.emod_nonneg q hp.ne'
  have hr1 : r < Function.minimalPeriod G.next i := Int.emod_lt_of_pos q hp
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le hr0
  have hcol : (G.next ^ q) i = (G.next ^ (a : ℤ)) i :=
    (zpow_apply_eq_iff G.next i _ _).2 ⟨m, by rw [← ha]; linarith⟩
  have hshift : ∀ b : ℤ, times G i (2 * q + b) = times G i (2 * a + b) + m * (2 * Real.pi) := by
    intro b
    have h8 := two_mul_sub_mul_partLength G i (q := q) (q' := a) (j := m) (by rw [← ha]; linarith)
    simp only [times]
    push_cast at h8 ⊢
    linarith
  have h3 := ht a (Finset.mem_range.2 (by omega)) (s - m * (2 * Real.pi)) (by
    have h4 := hshift 0
    have h5 := hshift 1
    rw [add_zero, add_zero] at h4
    rw [h4, h5] at hs
    exact ⟨le_sub_iff_add_le.2 hs.1, sub_le_iff_le_add.2 hs.2⟩)
  have h4 : (fun s => c s 1 + t * push G i c s) =
      fun s => c (s - m * (2 * Real.pi)) 1 + t * push G i c (s - m * (2 * Real.pi)) := by
    funext s
    rw [hper.sub_int_mul_eq, (periodic_push hper).sub_int_mul_eq]
  have h5 := deriv_comp_sub_const (fun s => c s 1 + t * push G i c s) (m * (2 * Real.pi)) s
  rw [hcol, h4]
  exact lt_of_lt_of_eq h3 (congrArg _ h5.symm)

/-- The weight is bounded. -/
theorem abs_weight_le (u v : ℝ) :
    |weight G u v| ≤ ∑ j, |((G.O j : ℕ) : ℝ) - (G.X j : ℕ)| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have h : ∀ t, 0 ≤ bump t ∧ bump t ≤ 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  rw [abs_mul, abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) (mul_le_one₀ ?_ (abs_nonneg _) ?_)
  · exact abs_le.2 ⟨by linarith [(h (u - ((j : ℕ) + 1 / 2))).1], (h _).2⟩
  · exact abs_sub_le_of_le_of_le (h _).1 (h _).2 (h _).1 (h _).2 |>.trans (by norm_num)

/-- A small push moves no point as far as half a unit. -/
theorem eventually_abs_push_lt :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ s, |t * push G i c s| < 1 / 2 := by
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), t * ∑ j, |((G.O j : ℕ) : ℝ) - (G.X j : ℕ)| < 1 / 2 :=
    (continuous_id.mul continuous_const).continuousAt.eventually
      (gt_mem_nhds (by simp))
  filter_upwards [h1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0 s
  refine lt_of_le_of_lt ?_ ht
  rw [abs_mul, abs_of_pos ht0, push, abs_mul]
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (abs_nonneg _)
    (Real.abs_sin_le_one _)).trans (abs_weight_le _ _)) ht0.le

/-- A curve over the picture with its corners rounded by the multiple `t` of the push, and its
height moved the part `a` of the way to a sine which is positive over the vertical segments. -/
noncomputable def stage (G : Diagram n) (i : Fin n) (c : ℝ → EuclideanSpace ℝ (Fin 3)) (a t s : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[c s 0, c s 1 + t * push G i c s,
    (1 - a) * c s 2 + a * Real.sin (Function.minimalPeriod G.next i * s)]

/-- The sine is positive along the vertical segments. -/
theorem sin_pos {q : ℤ} {s : ℝ} (hs : s ∈ Ioo (times G i (2 * q)) (times G i (2 * q + 1))) :
    0 < Real.sin (Function.minimalPeriod G.next i * s) := by
  refine gridCurve_apply_two_pos G i q ?_
  simp only [times] at hs
  push_cast at hs
  exact hs

/-- The sine is negative along the horizontal segments. -/
theorem sin_neg {q : ℤ} {s : ℝ} (hs : s ∈ Ioo (times G i (2 * q + 1)) (times G i (2 * q + 2))) :
    Real.sin (Function.minimalPeriod G.next i * s) < 0 := by
  refine gridCurve_apply_two_neg G i q ?_
  simp only [times] at hs
  push_cast at hs
  exact hs

/-- The stages are smooth. -/
theorem contDiff_stage (hc : ContDiff ℝ ∞ c) (a t : ℝ) : ContDiff ℝ ∞ (stage G i c a t) := by
  have h := contDiff_euclidean.1 hc
  rw [contDiff_euclidean]
  intro j
  fin_cases j
  · exact h 0
  · exact (h 1).add (contDiff_const.mul (contDiff_push hc))
  · exact (contDiff_const.mul (h 2)).add
      (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))

/-- The velocity of a stage vanishes nowhere. -/
theorem deriv_stage_ne_zero (h : Draws G i (times G i) c) (hc : ContDiff ℝ ∞ c)
    (hd : ∀ s, deriv c s ≠ 0) {a t : ℝ}
    (ht : (t = 0 ∧ (a = 0 ∨ a = 1)) ∨
      ∀ q : ℤ, ∀ s ∈ Icc (times G i (2 * q)) (times G i (2 * q + 1)),
        0 < (((G.O ((G.next ^ q) i) : ℕ) : ℝ) - (G.X ((G.next ^ q) i) : ℕ)) *
          deriv (fun s => c s 1 + t * push G i c s) s) (s : ℝ) :
    deriv (stage G i c a t) s ≠ 0 := by
  intro h0
  have hj : ∀ j, deriv (fun s => stage G i c a t s j) s = 0 := by
    intro j
    rw [← deriv_euclidean_apply ((contDiff_stage hc a t).differentiable (by simp) s) j, h0]
    rfl
  obtain ⟨q, hq | hq⟩ := exists_part G i s
  · rcases ht with ⟨rfl, rfl | rfl⟩ | ht
    · refine hd s ?_
      rw [← h0]
      congr 1
      funext s
      ext j
      fin_cases j <;> simp [stage]
    · have hcorner : ∀ m : ℤ, s ≠ times G i m := by
        rintro m rfl
        have h1 : deriv (fun s => (1 - 1) * c s 2 + 1 *
          Real.sin (Function.minimalPeriod G.next i * s)) (times G i m) = 0 := hj 2
        simp only [sub_self, zero_mul, zero_add, one_mul] at h1
        rw [(hasDerivAt_sin m).deriv] at h1
        rcases mul_eq_zero.1 h1 with h2 | h2
        · have h3 := Real.sin_sq_add_cos_sq (m * Real.pi)
          rw [h2, Real.sin_int_mul_pi] at h3
          norm_num at h3
        · exact (minimalPeriod_pos G.next i).ne' (by exact_mod_cast h2)
      have h1 := h.column_deriv q s ⟨lt_of_le_of_ne hq.1 (hcorner _).symm,
        lt_of_le_of_ne hq.2 (hcorner _)⟩
      have h2 : deriv (fun s => c s 1 + 0 * push G i c s) s = 0 := hj 1
      simp only [zero_mul, add_zero] at h2
      rw [h2, mul_zero] at h1
      exact lt_irrefl _ h1
    · have h1 := ht q s hq
      have h2 : deriv (fun s => c s 1 + t * push G i c s) s = 0 := hj 1
      rw [h2, mul_zero] at h1
      exact lt_irrefl _ h1
  · have h1 := h.row_deriv q s hq
    have h2 : deriv (fun s => c s 0) s = 0 := hj 0
    rw [h2, mul_zero] at h1
    exact lt_irrefl _ h1

/-- The stages are closed curves. -/
theorem periodic_stage (hper : Function.Periodic c (2 * Real.pi)) (a t : ℝ) :
    Function.Periodic (stage G i c a t) (2 * Real.pi) := by
  intro s
  rw [stage, hper s, periodic_push hper s, mul_add, Real.sin_add_nat_mul_two_pi, stage]

/-- The stages of the components of a link are embedded and disjoint. -/
theorem eq_of_stage_eq (hstart : Function.Injective (G.comp ∘ start))
    (h : ∀ k, Draws G (start k) (times G (start k)) (γ k)) (hc : ∀ k, ContDiff ℝ ∞ (γ k))
    (hper : ∀ k, Function.Periodic (γ k) (2 * Real.pi))
    (hover : ∀ k s k' s', Crosses (fun k => times G (start k)) γ k s k' s' → γ k' s' 2 < γ k s 2)
    {a t : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hsmall : ∀ k s, |t * push G (start k) (γ k) s| < 1 / 2)
    (hpos : ∀ k (q : ℤ), ∀ s ∈ Ioo (times G (start k) (2 * q)) (times G (start k) (2 * q + 1)),
      0 < (((G.O ((G.next ^ q) (start k)) : ℕ) : ℝ) - (G.X ((G.next ^ q) (start k)) : ℕ)) *
        deriv (fun s => γ k s 1 + t * push G (start k) (γ k) s) s)
    {k k' : Fin l} {s s' : ℝ}
    (hss : stage G (start k) (γ k) a t s = stage G (start k') (γ k') a t s') :
    k = k' ∧ ∃ j : ℤ, s - s' = j * (2 * Real.pi) := by
  have hj : ∀ j, stage G (start k) (γ k) a t s j = stage G (start k') (γ k') a t s' j :=
    fun j => by rw [hss]
  -- where the segments cross, the heights differ
  have key : ∀ k s k' s', Crosses (fun k => times G (start k)) γ k s k' s' →
      stage G (start k') (γ k') a t s' 2 < stage G (start k) (γ k) a t s 2 := by
    intro k s k' s' h1
    obtain ⟨⟨q, hq⟩, ⟨q', hq'⟩, -⟩ := id h1
    have h2 := convexCombo_pos ha.1 ha.2 (sub_pos.2 (hover k s k' s' h1))
      (sub_pos.2 ((sin_neg hq').trans (sin_pos hq)))
    show (1 - a) * γ k' s' 2 + a * _ < (1 - a) * γ k s 2 + a * _
    linarith
  rcases eq_or_crosses (w := fun k s => t * push G (start k) (γ k) s) hstart h
    (fun k => (hc k).continuous) hper
    (fun k => continuous_const.mul (contDiff_push (hc k)).continuous)
    (fun k s => congrArg (t * ·) (periodic_push (hper k) s)) hsmall
    (fun k s h0 => exists_of_weight_ne_zero (left_ne_zero_of_mul (right_ne_zero_of_mul h0)))
    hpos (hj 0) (hj 1) with h1 | h1 | h1
  · exact h1
  · exact absurd (hj 2) (key _ _ _ _ h1).ne'
  · exact absurd (hj 2) (key _ _ _ _ h1).ne

/-- A curve in grid position is one that runs over the picture at the standard times, above the
plane along the vertical segments and below it along the horizontal ones. -/
theorem isGridCurve_iff : G.IsGridCurve i c ↔ Draws G i (times G i) c ∧ ∀ q : ℤ,
    (∀ s ∈ Ioo (times G i (2 * q)) (times G i (2 * q + 1)), 0 < c s 2) ∧
      ∀ s ∈ Ioo (times G i (2 * q + 1)) (times G i (2 * q + 2)), c s 2 < 0 := by
  have h0 (q : ℤ) : times G i (2 * q) = 2 * q * (Real.pi / Function.minimalPeriod G.next i) := by
    simp only [times]
    push_cast
    rfl
  have h1 (q : ℤ) : times G i (2 * q + 1) =
      (2 * q + 1) * (Real.pi / Function.minimalPeriod G.next i) := by
    simp only [times]
    push_cast
    rfl
  have h2 (q : ℤ) : times G i (2 * q + 2) =
      (2 * q + 2) * (Real.pi / Function.minimalPeriod G.next i) := by
    simp only [times]
    push_cast
    rfl
  constructor
  · intro h
    refine ⟨⟨fun m m' hm => mul_lt_mul_of_pos_right (Int.cast_lt.2 hm) (partLength_pos G i),
      fun m => ?_, fun q => ?_, fun q => ?_, fun q => ?_, fun q => ?_⟩, fun q => ⟨?_, ?_⟩⟩
    · have hp : (Function.minimalPeriod G.next i : ℝ) ≠ 0 :=
        (Nat.cast_pos.2 (minimalPeriod_pos G.next i)).ne'
      simp only [times]
      push_cast
      field_simp
    · rw [h0, h1]
      exact (h q).1
    · rw [h0, h1]
      exact fun s hs => ((h q).2.1 s hs).1
    · rw [h1, h2]
      exact (h q).2.2.1
    · rw [h1, h2]
      exact fun s hs => ((h q).2.2.2 s hs).1
    · rw [h0, h1]
      exact fun s hs => ((h q).2.1 s hs).2
    · rw [h1, h2]
      exact fun s hs => ((h q).2.2.2 s hs).2
  · rintro ⟨h, h'⟩ q
    have h3 := h.column q
    have h4 := h.column_deriv q
    have h5 := h.row q
    have h6 := h.row_deriv q
    obtain ⟨h7, h8⟩ := h' q
    rw [h0, h1] at h3 h4 h7
    rw [h1, h2] at h5 h6 h8
    exact ⟨h3, fun s hs => ⟨h4 s hs, h7 s hs⟩, h5, fun s hs => ⟨h6 s hs, h8 s hs⟩⟩

/-- A link whose components run over the picture at the standard times, the vertical segments over
the horizontal ones, is isotopic to a link in grid position. -/
theorem exists_isGridCurve_isotopic (hstart : Function.Injective (G.comp ∘ start))
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l)
    (h : ∀ k, Draws G (start k) (times G (start k)) (L k))
    (hover : ∀ k s k' s', Crosses (fun k => times G (start k)) L k s k' s' →
      L k' s' 2 < L k s 2) :
    ∃ L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l,
      (∀ k, G.IsGridCurve (start k) (L' k)) ∧ L.IsotopicB L' := by
  have hsmall := (Filter.eventually_all.2 fun k => (eventually_deriv_pos (h k) (L.contDiff k)
    (L.periodic k)).and (eventually_abs_push_lt (G := G) (i := start k) (c := L k)))
  obtain ⟨ε, hε, hεt⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hsmall
  -- the size of the push at the stage `a`
  have ht : ∀ a ∈ Icc (0 : ℝ) 1, (ε * (4 * a * (1 - a)) = 0 ∧ (a = 0 ∨ a = 1)) ∨
      ε * (4 * a * (1 - a)) ∈ Ioc 0 ε := by
    intro a ha
    rcases ha.1.eq_or_lt with rfl | h0
    · exact Or.inl ⟨by ring, Or.inl rfl⟩
    rcases ha.2.eq_or_lt with rfl | h1
    · exact Or.inl ⟨by ring, Or.inr rfl⟩
    refine Or.inr ⟨mul_pos hε (mul_pos (mul_pos four_pos h0) (sub_pos.2 h1)),
      mul_le_of_le_one_right (le_of_lt hε) ?_⟩
    nlinarith [sq_nonneg (2 * a - 1)]
  have hφ : ∀ u : ℝ, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hderiv : ∀ a ∈ Icc (0 : ℝ) 1, ∀ k s,
      deriv (stage G (start k) (L k) a (ε * (4 * a * (1 - a)))) s ≠ 0 := fun a ha k =>
    deriv_stage_ne_zero (h k) (L.contDiff k) (L.deriv_ne_zero k)
      ((ht a ha).imp_right fun h1 => (hεt h1 k).1)
  have hinj : ∀ a ∈ Icc (0 : ℝ) 1, ∀ k k' s s',
      stage G (start k) (L k) a (ε * (4 * a * (1 - a))) s =
        stage G (start k') (L k') a (ε * (4 * a * (1 - a))) s' →
      k = k' ∧ ∃ j : ℤ, s - s' = j * (2 * Real.pi) := by
    intro a ha k k' s s' hss
    refine eq_of_stage_eq hstart h L.contDiff L.periodic hover ha (fun k s => ?_)
      (fun k q s hs => ?_) hss
    · rcases ht a ha with ⟨h1, -⟩ | h1
      · rw [h1]
        norm_num
      · exact (hεt h1 k).2 s
    · rcases ht a ha with ⟨h1, -⟩ | h1
      · rw [h1]
        simpa using (h k).column_deriv q s hs
      · exact (hεt h1 k).1 q s (Ioo_subset_Icc_self hs)
  let F : ℝ → Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l := fun u => Knot.Link.ofContDiff
    (fun k => stage G (start k) (L k) (Real.smoothTransition u)
      (ε * (4 * Real.smoothTransition u * (1 - Real.smoothTransition u))))
    (fun k => contDiff_stage (L.contDiff k) _ _) (fun k => periodic_stage (L.periodic k) _ _)
    (hderiv _ (hφ u)) (hinj _ (hφ u))
  have hF : ∀ k s, F 1 k s = !₂[L k s 0, L k s 1,
      Real.sin (Function.minimalPeriod G.next (start k) * s)] := by
    intro k s
    show stage G (start k) (L k) (Real.smoothTransition 1) _ s = _
    rw [Real.smoothTransition.one, stage]
    simp
  refine ⟨F 1, fun k => isGridCurve_iff.2 ⟨?_, fun q => ⟨fun s hs => ?_, fun s hs => ?_⟩⟩, F,
    fun k => ?_, ?_, rfl⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h k
    rw [show F 1 k = _ from funext (hF k)]
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · rw [hF]
    exact sin_pos hs
  · rw [hF]
    exact sin_neg hs
  · apply Knot.Link.contMDiff_prod_of_contDiff
    have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    have hL : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => L k p.2 j := fun j =>
      (contDiff_euclidean.1 (L.contDiff k) j).comp contDiff_snd
    rw [contDiff_euclidean]
    intro j
    fin_cases j
    · exact hL 0
    · exact (hL 1).add ((contDiff_const.mul ((contDiff_const.mul hu).mul
        (contDiff_const.sub hu))).mul ((contDiff_push (L.contDiff k)).comp contDiff_snd))
    · exact ((contDiff_const.sub hu).mul (hL 2)).add
        (hu.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd)))
  · ext k s j
    show stage G (start k) (L k) (Real.smoothTransition 0) _ s j = _
    rw [Real.smoothTransition.zero, stage]
    fin_cases j <;> simp

/-- A change of parameter that moves the standard times to the times `τ`. -/
theorem Draws.comp {τ : ℤ → ℝ} (h : Draws G i τ c) (hc : ContDiff ℝ ∞ c) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hpos : ∀ t, 0 < deriv φ t) (hτ : ∀ m, φ (times G i m) = τ m) :
    Draws G i (times G i) fun s => c (φ s) := by
  have hmono : StrictMono φ := strictMono_of_deriv_pos hpos
  have hIcc : ∀ {a b : ℤ} {s : ℝ}, s ∈ Icc (times G i a) (times G i b) → φ s ∈ Icc (τ a) (τ b) :=
    fun hs => ⟨hτ _ ▸ hmono.monotone hs.1, hτ _ ▸ hmono.monotone hs.2⟩
  have hIoo : ∀ {a b : ℤ} {s : ℝ}, s ∈ Ioo (times G i a) (times G i b) → φ s ∈ Ioo (τ a) (τ b) :=
    fun hs => ⟨hτ _ ▸ hmono hs.1, hτ _ ▸ hmono hs.2⟩
  have hd : ∀ (j : Fin 3) (s : ℝ), deriv (fun t => c (φ t) j) s =
      deriv (fun t => c t j) (φ s) * deriv φ s := fun j s =>
    (HasDerivAt.comp s (((contDiff_euclidean.1 hc j).differentiable (by simp) (φ s)).hasDerivAt)
      ((hφ.differentiable (by simp) s).hasDerivAt)).deriv
  refine ⟨fun m m' hm => mul_lt_mul_of_pos_right (Int.cast_lt.2 hm) (partLength_pos G i),
    fun m => ?_, fun q s hs => h.column q _ (hIcc hs), fun q s hs => ?_,
    fun q s hs => h.row q _ (hIcc hs), fun q s hs => ?_⟩
  · have hp : (Function.minimalPeriod G.next i : ℝ) ≠ 0 :=
      (Nat.cast_pos.2 (minimalPeriod_pos G.next i)).ne'
    simp only [times]
    push_cast
    field_simp
  · rw [hd, ← mul_assoc]
    exact mul_pos (h.column_deriv q _ (hIoo hs)) (hpos s)
  · rw [hd, ← mul_assoc]
    exact mul_pos (h.row_deriv q _ (hIoo hs)) (hpos s)

/-- **The link of a planar grid diagram.**  An oriented link `K` of the 3-sphere has the grid
presentation `G` if and only if it is isotopic to a link of `ℝ³` whose projection to the plane is
the picture of `G`, with the vertical segment as the overpass at every intersection point. -/
theorem presents_iff {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l} :
    G.Presents K ↔ ∃ (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l) (start : Fin l → Fin n)
      (τ : Fin l → ℤ → ℝ), Function.Bijective (G.comp ∘ start) ∧
        (∀ k, Draws G (start k) (τ k) (L k)) ∧
        (∀ k s k' s', Crosses τ L k s k' s' → L k' s' 2 < L k s 2) ∧ L.toSphere.IsotopicB K := by
  constructor
  · rintro ⟨start, L, ⟨hstart, hL⟩, hK⟩
    refine ⟨L, start, fun k => times G (start k), hstart, fun k => (isGridCurve_iff.1 (hL k)).1,
      ?_, hK⟩
    rintro k s k' s' ⟨⟨q, hq⟩, ⟨q', hq'⟩, -⟩
    exact (((isGridCurve_iff.1 (hL k')).2 q').2 s' hq').trans
      (((isGridCurve_iff.1 (hL k)).2 q).1 s hq)
  · rintro ⟨L, start, τ, hstart, h, hover, hK⟩
    choose φ hφ hpos hper hτ using fun k =>
      exists_retiming (minimalPeriod_pos G.next (start k)) (h k).strictMono (h k).add_period
    have hmono : ∀ k, StrictMono (φ k) := fun k => strictMono_of_deriv_pos (hpos k)
    obtain ⟨L', hL', hiso⟩ := exists_isGridCurve_isotopic hstart.1 (L.reparam φ hφ hpos hper)
      (fun k => (h k).comp (L.contDiff k) (hφ k) (hpos k) (hτ k)) (by
        rintro k s k' s' ⟨⟨q, hq⟩, ⟨q', hq'⟩, h0, h1⟩
        refine hover k (φ k s) k' (φ k' s') ⟨⟨q, ?_⟩, ⟨q', ?_⟩, h0, h1⟩
        · exact ⟨hτ k _ ▸ hmono k hq.1, hτ k _ ▸ hmono k hq.2⟩
        · exact ⟨hτ k' _ ▸ hmono k' hq'.1, hτ k' _ ▸ hmono k' hq'.2⟩)
    exact ⟨start, L', ⟨hstart, hL'⟩,
      ((L.isotopic_reparam φ hφ hpos hper).trans hiso).symm.toSphere.trans hK⟩

end Checks.GridProjection
