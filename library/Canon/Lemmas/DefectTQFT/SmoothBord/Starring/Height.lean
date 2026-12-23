import Canon.Lemmas.DefectTQFT.SmoothBord.Starring.Coordinates
import Canon.Lemmas.Triangulation.CoordinateCurves

/-!
# The star of a point in barycentric coordinates

In a triangulated space the open star of a point `x` consists of the points `y` whose coordinates
are at least a positive multiple of those of `x`.  The largest such multiple, the height of `y`, is
`1` at `x` only and `0` outside the star: it is the new coordinate when the simplex that carries `x`
is starred at `x`.

## Main results

* `TriangulationB.le_height_iff`: the multiples below the height are the ones with the property.
* `TriangulationB.exists_height_mul_eq`: at the height itself one coordinate is equal.
* `TriangulationB.exists_abs_height_sub_le`: the height is a Lipschitz function of the coordinates.
* `TriangulationB.coordinatesIn_append`: coordinates when numbers are added.
-/

open Set Filter Topology AbstractSimplicialComplex
open DefectTQFT (coordinates)
open FieldTheoryResults.Orbifold (continuous_coordinates)

noncomputable section

namespace TriangulationB

variable {M : Type*} [TopologicalSpace M] {T : TriangulationB M} {x y : M} {N : ℕ}

/-- The coordinates of a point are a point of the standard simplex. -/
theorem coordinates_mem_stdSimplex (x : M) : coordinates T x ∈ stdSimplex ℝ (Fin T.numVertices) :=
  let ⟨_, _, h⟩ := exists_coordinates_mem (T := T) x
  h.1

theorem coordinates_nonneg (x : M) (i : Fin T.numVertices) : 0 ≤ coordinates T x i :=
  (coordinates_mem_stdSimplex x).1 i

/-- A point has a positive coordinate. -/
theorem exists_coordinates_pos (T : TriangulationB M) (x : M) : ∃ i, 0 < coordinates T x i := by
  by_contra! h
  exact (zero_lt_one (α := ℝ)).not_ge
    ((coordinates_mem_stdSimplex (T := T) x).2.symm.trans_le (Finset.sum_nonpos fun i _ => h i))

/-- The multiples of the coordinates of `x` below those of `y` are those up to the height. -/
theorem le_height_iff {t : ℝ} :
    t ≤ height T x y ↔ ∀ i, t * coordinates T x i ≤ coordinates T y i := by
  obtain ⟨j, hj⟩ := exists_coordinates_pos T x
  have hb : BddAbove {t : ℝ | ∀ i, t * coordinates T x i ≤ coordinates T y i} :=
    ⟨coordinates T y j / coordinates T x j, fun t ht => (le_div_iff₀ hj).2 (ht j)⟩
  refine ⟨fun h i => ?_, fun h => le_csSup hb h⟩
  have h0 : (0 : ℝ) ∈ {t : ℝ | ∀ i, t * coordinates T x i ≤ coordinates T y i} := fun i => by
    simpa using coordinates_nonneg y i
  have hc : IsClosed {t : ℝ | ∀ i, t * coordinates T x i ≤ coordinates T y i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
  exact (mul_le_mul_of_nonneg_right h (coordinates_nonneg x i)).trans (hc.csSup_mem ⟨0, h0⟩ hb i)

theorem height_mul_le (i : Fin T.numVertices) :
    height T x y * coordinates T x i ≤ coordinates T y i :=
  le_height_iff.1 le_rfl i

theorem height_nonneg : 0 ≤ height T x y :=
  le_height_iff.2 fun i => by simpa using coordinates_nonneg y i

theorem height_self (T : TriangulationB M) (x : M) : height T x x = 1 := by
  obtain ⟨j, hj⟩ := exists_coordinates_pos T x
  refine eq_of_forall_le_iff fun t => le_height_iff.trans ⟨fun h => ?_, fun h i => ?_⟩
  · exact (mul_le_iff_le_one_left hj).1 (h j)
  · exact mul_le_of_le_one_left (coordinates_nonneg x i) h

/-- At the height one of the coordinates is equal. -/
theorem exists_height_mul_eq (T : TriangulationB M) (x y : M) :
    ∃ i, 0 < coordinates T x i ∧ height T x y * coordinates T x i = coordinates T y i := by
  by_contra! h
  have hev : ∀ᶠ t in 𝓝[>] height T x y, ∀ i, t * coordinates T x i ≤ coordinates T y i :=
    eventually_all.2 fun i => by
      rcases (coordinates_nonneg (T := T) x i).eq_or_lt' with h0 | h0
      · exact Eventually.of_forall fun t => by simpa [h0] using coordinates_nonneg y i
      · exact eventually_nhdsWithin_of_eventually_nhds
          (((continuous_mul_const (coordinates T x i)).tendsto _).eventually_le_const
            ((height_mul_le i).lt_of_ne (h i h0)))
  obtain ⟨t, ht, hlt⟩ := (hev.and self_mem_nhdsWithin).exists
  exact (mem_Ioi.1 hlt).not_ge (le_height_iff.2 ht)

/-- The height is less than one at all other points. -/
theorem height_lt_one (h : y ≠ x) : height T x y < 1 := by
  by_contra! h1
  have h2 := le_height_iff.1 h1
  simp only [one_mul] at h2
  refine h (injective_coordinates (T := T) (funext fun i => ?_))
  refine ((Finset.sum_eq_sum_iff_of_le fun i _ => h2 i).1 ?_ i (Finset.mem_univ i)).symm
  rw [(coordinates_mem_stdSimplex x).2, (coordinates_mem_stdSimplex y).2]

/-- The height grows slowly when the coordinates that are equal at the height do. -/
theorem exists_height_le_add (T : TriangulationB M) (x : M) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y z δ, 0 ≤ δ →
    (∀ i, height T x y * coordinates T x i = coordinates T y i →
      coordinates T z i ≤ coordinates T y i + δ) → height T x z ≤ height T x y + C * δ := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ i, (coordinates T x i)⁻¹ ≤ C :=
    (finite_range fun i => (coordinates T x i)⁻¹).bddAbove.imp fun C hC i => hC ⟨i, rfl⟩
  obtain ⟨j, hj⟩ := exists_coordinates_pos T x
  refine ⟨C, (inv_pos.2 hj).le.trans (hC j), fun y z δ hδ h => ?_⟩
  obtain ⟨i, hi, hyi⟩ := exists_height_mul_eq T x y
  have h1 := mul_le_mul_of_nonneg_right ((inv_le_iff_one_le_mul₀ hi).1 (hC i)) hδ
  have h2 : (height T x z - height T x y - C * δ) * coordinates T x i ≤ 0 := by
    linarith [height_mul_le (T := T) (x := x) (y := z) i, h i hyi]
  linarith [nonpos_of_mul_nonpos_left h2 hi]

/-- The height is a Lipschitz function of the coordinates. -/
theorem exists_abs_height_sub_le (T : TriangulationB M) (x : M) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y z,
    |height T x y - height T x z| ≤ C * ‖coordinates T y - coordinates T z‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_height_le_add T x
  have key (y z : M) (i : Fin T.numVertices) :
      coordinates T z i ≤ coordinates T y i + ‖coordinates T y - coordinates T z‖ := by
    have h := norm_le_pi_norm (coordinates T y - coordinates T z) i
    rw [Pi.sub_apply, Real.norm_eq_abs] at h
    linarith [(abs_le.1 h).1]
  refine ⟨C, hC0, fun y z => abs_sub_le_iff.2 ⟨?_, ?_⟩⟩
  · rw [norm_sub_rev]
    linarith [hC z y _ (norm_nonneg _) fun i _ => key z y i]
  · linarith [hC y z _ (norm_nonneg _) fun i _ => key y z i]

theorem continuous_height (T : TriangulationB M) (x : M) : Continuous (height T x) := by
  obtain ⟨C, -, hC⟩ := exists_abs_height_sub_le T x
  refine continuous_iff_continuousAt.2 fun y => tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun z => (Real.dist_eq _ _).trans_le (hC z y)) ?_)
  have h : Continuous fun z => C * ‖coordinates T z - coordinates T y‖ :=
    continuous_const.mul (continuous_coordinates.sub continuous_const).norm
  simpa using h.tendsto y

/-! ### Numbers of the vertices -/

section Numbers

variable {e : Fin T.numVertices → Fin N}

theorem coordinatesIn_apply (he : Function.Injective e) (x : M) (i : Fin T.numVertices) :
    T.coordinatesIn e x (e i) = coordinates T x i :=
  he.extend_apply _ _ _

theorem coordinatesIn_eq_zero {i : Fin N} (hi : i ∉ range e) (x : M) : T.coordinatesIn e x i = 0 :=
  Function.extend_apply' _ _ _ hi

theorem coordinatesIn_nonneg (he : Function.Injective e) (x : M) (i : Fin N) :
    0 ≤ T.coordinatesIn e x i := by
  by_cases hi : i ∈ range e
  · obtain ⟨j, rfl⟩ := hi
    exact (coordinates_nonneg x j).trans_eq (coordinatesIn_apply he x j).symm
  · exact (coordinatesIn_eq_zero hi x).ge

theorem sum_coordinatesIn (he : Function.Injective e) (x : M) :
    ∑ i, T.coordinatesIn e x i = 1 := by
  rw [← (coordinates_mem_stdSimplex (T := T) x).2]
  refine (Finset.sum_of_injOn e he.injOn (by simp) (fun i _ hi => ?_) fun i _ =>
    (coordinatesIn_apply he x i).symm).symm
  exact coordinatesIn_eq_zero (by simpa using hi) x

theorem continuous_coordinatesIn (he : Function.Injective e) : Continuous (T.coordinatesIn e) := by
  refine continuous_pi fun i => ?_
  by_cases hi : i ∈ range e
  · obtain ⟨j, rfl⟩ := hi
    simpa only [coordinatesIn_apply he] using
      continuous_pi_iff.1 (continuous_coordinates (T := T)) j
  · simpa only [coordinatesIn_eq_zero hi] using continuous_const

theorem norm_coordinatesIn_sub_le (he : Function.Injective e) (x y : M) :
    ‖T.coordinatesIn e x - T.coordinatesIn e y‖ ≤ ‖coordinates T x - coordinates T y‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  by_cases hi : i ∈ range e
  · obtain ⟨j, rfl⟩ := hi
    simpa [coordinatesIn_apply he] using norm_le_pi_norm (coordinates T x - coordinates T y) j
  · simp [coordinatesIn_eq_zero hi]

theorem le_height_iff_coordinatesIn (he : Function.Injective e) {t : ℝ} :
    t ≤ height T x y ↔ ∀ i, t * T.coordinatesIn e x i ≤ T.coordinatesIn e y i := by
  refine le_height_iff.trans ⟨fun h i => ?_, fun h i => ?_⟩
  · by_cases hi : i ∈ range e
    · obtain ⟨j, rfl⟩ := hi
      simpa only [coordinatesIn_apply he] using h j
    · simp [coordinatesIn_eq_zero hi]
  · simpa only [coordinatesIn_apply he] using h (e i)

/-- Numbers that are not used may be added. -/
theorem coordinatesIn_append (he : Function.Injective e) (k : ℕ) (x : M) :
    T.coordinatesIn (Fin.castAdd k ∘ e) x = Fin.append (T.coordinatesIn e x) 0 := by
  have he' := (Fin.castAdd_injective N k).comp he
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left]
    by_cases hi : i ∈ range e
    · obtain ⟨j, rfl⟩ := hi
      exact (coordinatesIn_apply he' x j).trans (coordinatesIn_apply he x j).symm
    · rw [coordinatesIn_eq_zero hi, coordinatesIn_eq_zero]
      rintro ⟨j, hj⟩
      exact hi ⟨j, Fin.castAdd_injective N k hj⟩
  · rw [Fin.append_right, coordinatesIn_eq_zero, Pi.zero_apply]
    rintro ⟨j, hj⟩
    have h := congrArg Fin.val hj
    simp only [Function.comp_apply, Fin.val_castAdd, Fin.val_natAdd] at h
    omega

end Numbers

end TriangulationB

end
