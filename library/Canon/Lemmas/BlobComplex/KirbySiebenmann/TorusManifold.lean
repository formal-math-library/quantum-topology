/-
The compact manifold of a disc times a torus.
-/
import Canon.Lemmas.BlobComplex.KirbySiebenmann.TorusIsotopy
import Canon.Lemmas.BlobComplex.KirbySiebenmann.TorusWrapping

/-!
# A disc times a torus, as a compact piecewise-linear manifold

The coordinates in `S` are those of the torus, the others run through the unit interval.  The
manifold is the quotient of its universal cover `KirbySiebenmann.strip S` by the integer vectors in
the directions of `S`.

## Main definitions

* `KirbySiebenmann.torusManifold S`: the disc times the torus.
* `KirbySiebenmann.toTorus S`: the projection of the universal cover.

## Main results

* `KirbySiebenmann.isTorusCovering_toTorus`: the projection is the universal covering.
-/

open Function Set Topology PLBlob PLTopology

noncomputable section

namespace KirbySiebenmann

variable {k : ℕ} (S : Set (Fin k))

theorem isCocompact_strip : IsCocompact (torusLattice S) (strip S) where
  add_mem := by
    rintro _ ⟨v, hv, rfl⟩ x hx i hi
    simpa [hv i hi] using hx i hi
  exists_isCompact := by
    classical
    refine ⟨Icc 0 1, fun x hx i _ => ⟨hx.1 i, hx.2 i⟩, isCompact_Icc, fun x hx =>
      ⟨_, ⟨fun i => if i ∈ S then -⌊x i⌋ else 0, fun i hi => if_neg hi, rfl⟩, ?_⟩⟩
    have h (i : Fin k) : (((if i ∈ S then -⌊x i⌋ else 0 : ℤ) : ℝ) + x i) ∈ Icc (0 : ℝ) 1 := by
      by_cases hi : i ∈ S
      · rw [if_pos hi, Int.cast_neg, neg_add_eq_sub]
        exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      · simpa [hi] using hx i hi
    exact ⟨fun i => (h i).1, fun i => (h i).2⟩

variable {S}

/-- Near a point the universal cover is a box. -/
theorem exists_sameGerm_Icc {x : Fin k → ℝ} (hx : x ∈ strip S) : ∃ a b : Fin k → ℝ,
    (∀ i, a i < b i) ∧ x ∈ Icc a b ∧ SameGerm (strip S) x (Icc a b) x ∧
      ((∃ i, x i = a i ∨ x i = b i) ↔ ∃ i ∉ S, x i ∉ Ioo (0 : ℝ) 1) := by
  classical
  let a i := if i ∈ S then x i - 1 else 0
  let b i := if i ∈ S then x i + 1 else 1
  have hab (y : Fin k → ℝ) : y ∈ Icc a b ↔ y ∈ strip S ∧ ∀ i ∈ S, |y i - x i| ≤ 1 := by
    simp only [mem_Icc, Pi.le_def, ← forall_and, strip, mem_ofPred_eq, abs_le, a, b]
    refine forall_congr' fun i => ?_
    by_cases hi : i ∈ S
    · simp only [hi, if_true, not_true, false_implies, true_implies, true_and]
      constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
    · simp [hi]
  refine ⟨a, b, fun i => ?_, (hab x).2 ⟨hx, by simp⟩, sameGerm_of_eventually hx ?_,
    exists_congr fun i => ?_⟩
  · by_cases hi : i ∈ S <;> simp only [hi, if_true, if_false, a, b] <;> linarith
  · filter_upwards [Metric.closedBall_mem_nhds x one_pos] with y hy
    exact (hab y).trans (and_iff_left fun i _ =>
      (norm_le_pi_norm (y - x) i).trans (mem_closedBall_iff_norm.1 hy))
  · by_cases hi : i ∈ S
    · simpa [hi, a, b] using (sub_one_lt (x i)).ne'
    · have := hx i hi
      simp only [hi, if_false, not_false_eq_true, true_and, mem_Ioo, a, b]
      grind

theorem isLocallyCube_strip : ∀ x ∈ strip S, IsLocallyCube k (strip S) x := fun _ hx =>
  let ⟨_, _, hab, _, h, _⟩ := exists_sameGerm_Icc hx
  isLocallyCube_of_sameGerm h ⟨_, subset_rfl, self_mem_nhdsWithin, ⟨boxToCube hab⟩⟩

theorem mem_boundarySet_strip_iff [NeZero k] {x : Fin k → ℝ} (hx : x ∈ strip S) :
    x ∈ boundarySet k (strip S) ↔ ∃ i ∉ S, x i ∉ Ioo (0 : ℝ) 1 :=
  let ⟨_, _, hab, hxI, h, h'⟩ := exists_sameGerm_Icc hx
  (mem_boundarySet_iff_of_sameGerm h).trans ((mem_boundarySet_Icc_iff hab hxI).trans h')

variable (S)

/-- A **disc times a torus**: the coordinates in `S` run through the circle, the others through the
unit interval. -/
def torusManifold : Manifold k :=
  .ofSet (wrap S '' strip S) ((isWrapping_wrap S).isCompact_image (isCocompact_strip S))
    ((isWrapping_wrap S).isLocallyCube_image (isCocompact_strip S) isLocallyCube_strip)

/-- The manifold as a subset of the plane to the power `k`. -/
def torusManifoldHomeo : PLHomeo (wrap S '' strip S) (torusManifold S).carrier :=
  Manifold.ofSetHomeo _ _ _

/-- The projection of the universal cover. -/
def toTorus : strip S → torusManifold S :=
  torusManifoldHomeo S ∘ imageFactorization (wrap S) (strip S)

variable {S}

theorem toTorus_mem_rim_iff (x : strip S) :
    toTorus S x ∈ (torusManifold S).rim ↔ ∃ i ∉ S, (x : Fin k → ℝ) i ∉ Ioo (0 : ℝ) 1 := by
  obtain - | k := k
  · exact iff_of_false id fun ⟨i, _⟩ => i.elim0
  refine (Manifold.mem_range_incl_iff.trans (mem_boundarySet_iff _).symm).trans ?_
  refine (mem_boundarySet_iff_of_germ subset_rfl subset_rfl (torusManifoldHomeo S).toHomeomorph
    (imageFactorization (wrap S) _ x) self_mem_nhdsWithin self_mem_nhdsWithin).symm.trans ?_
  exact ((isWrapping_wrap S).mem_boundarySet_iff (isCocompact_strip S) x.2
    (isLocallyCube_strip x.1 x.2)).trans (mem_boundarySet_strip_iff x.2)

variable (S)

/-- The projection is the universal covering. -/
theorem isTorusCovering_toTorus : IsTorusCovering (toTorus S) where
  isCoveringMap := ((isWrapping_wrap S).isCoveringMap (isCocompact_strip S)).homeomorph_comp
    (torusManifoldHomeo S).toHomeomorph
  surjective := (EquivLike.surjective (torusManifoldHomeo S)).comp imageFactorization_surjective
  isPL := (torusManifoldHomeo S).isPL.comp ((isWrapping_wrap S).isPL _)
  apply_eq_iff x y := by
    refine (EquivLike.injective (torusManifoldHomeo S)).eq_iff.trans (Subtype.ext_iff.trans
      (eq_comm.trans ((wrap_eq_iff S y x).trans ?_)))
    refine exists_congr fun v => and_congr_right fun _ => ?_
    rw [eq_comm, sub_eq_iff_eq_add']
  mem_rim_iff := toTorus_mem_rim_iff

end KirbySiebenmann

end
