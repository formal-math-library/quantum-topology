import Canon.Lemmas.Bordism.ExtendedSimplexGeometry
import Canon.Lemmas.HigherFusion.GappedBoundary.EmptyEnds
import Canon.Lemmas.HigherFusion.GappedBoundary.PlanarGraph
import Mathlib.Tactic.LinearCombination

/-!
# The two 3-framed circles

Up to homotopy a circle has two 3-framings, told apart by whether they extend over a disc.  Both
are realised here on one round annulus in the plane of the coordinates `(x, t₀)`, the part of the
paraboloid `t₁ = 64 (x² + (t₀ - 1/2)²) - 1/2` over `0 < t₁ < 1`, times the direction `t₂`: a
1-morphism from the empty manifold to itself in the 3-category of framed bordisms.

The bounding framing is the restriction of the framing of the plane: a tangent vector goes to its
components along `x`, `t₀` and `t₂`.  It extends over the whole paraboloid, which is the disc
filling the circle.  The non-bounding framing is the Lie framing of the circle, stabilised: a
tangent vector goes to its angular component, its component along `t₁` and its component along
`t₂`, and so the frame turns once against the framing of the plane.

## Main definitions

* `HigherFusion.boundingCircle`, `HigherFusion.nonBoundingCircle`: the two circles, as vertices
  of the level `(1, 0, 0)` of the framed bordisms.
* `HigherFusion.boundingDisc`: the disc filling the bounding circle.
* `HigherFusion.boundingCircleLoop`, `HigherFusion.nonBoundingCircleLoop`: the two circles as
  objects of the 2-category of bordisms of dimensions one to three.
-/

open CategoryTheory Simplicial Opposite Bundle
open HigherCat HigherCat.NUpleSimplicialSpace HigherBord
open scoped ContDiff

noncomputable section

namespace HigherFusion

universe u

/-- The height `64 (x² + (t₀ - 1/2)²) - 1/2` of the paraboloid over a point `(x, t₀)`. -/
def circleHeight (q : ℝ × ℝ) : ℝ :=
  64 * (q.1 ^ 2 + (q.2 - 1 / 2) ^ 2) - 1 / 2

/-- The height of the paraboloid is smooth. -/
theorem contDiff_circleHeight : ContDiff ℝ ∞ circleHeight := by
  unfold circleHeight
  fun_prop

/-- The derivative of the height of the paraboloid. -/
theorem fderiv_circleHeight (q v : ℝ × ℝ) :
    fderiv ℝ circleHeight q v = 128 * (q.1 * v.1 + (q.2 - 1 / 2) * v.2) := by
  refine fderiv_apply_eq_of_hasDerivAt_line
    (contDiff_circleHeight.differentiable (by simp) q) ?_
  have h1 : HasDerivAt (fun s : ℝ => q.1 + s * v.1) v.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add q.1
  have h2 : HasDerivAt (fun s : ℝ => q.2 + s * v.2 - 1 / 2) v.2 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add q.2).sub_const (1 / 2)
  exact ((((h1.pow 2).add (h2.pow 2)).const_mul 64).sub_const (1 / 2)).congr_deriv
    (by norm_num; ring)

/-- The intervals of a circle: `[0, 1/4] ≤ [3/4, 1]` in the first direction, the unit interval in
the other two. -/
def circleIntervals : ∀ i : Fin 3, IntSimplex (arrowLevel i).len 0
  | ⟨0, _⟩ => IntSimplex.constPair 0 0 (1 / 4) (3 / 4) 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  | ⟨1, _⟩ => IntSimplex.unitFamily 0 0
  | ⟨2, _⟩ => IntSimplex.unitFamily 0 0

/-- The multi-index `(1, 1, 0)` of the 2-morphisms. -/
abbrev discLevel : Fin 3 → SimplexCategory :=
  ![⦋1⦌, ⦋1⦌, ⦋0⦌]

/-- The intervals of the disc: as for a circle in the first and last direction, and
`[-2, -1] ≤ [0, 1]` in the second. -/
def discIntervals : ∀ i : Fin 3, IntSimplex (discLevel i).len 0
  | ⟨0, _⟩ => IntSimplex.constPair 0 0 (1 / 4) (3 / 4) 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  | ⟨1, _⟩ => IntSimplex.constPair 0 (-2) (-1) 0 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  | ⟨2, _⟩ => IntSimplex.unitFamily 0 0

/-- The box of a circle is the open unit cube. -/
theorem mem_boxFamily_circleIntervals {q : (Fin 3 → ℝ) × ExtSimplex 0}
    (hq : q ∈ boxFamily circleIntervals) :
    (0 < q.1 0 ∧ q.1 0 < 1) ∧ (0 < q.1 1 ∧ q.1 1 < 1) ∧ 0 < q.1 2 ∧ q.1 2 < 1 :=
  ⟨hq 0, hq 1, hq 2⟩

/-- The box of the disc. -/
theorem mem_boxFamily_discIntervals {q : (Fin 3 → ℝ) × ExtSimplex 0}
    (hq : q ∈ boxFamily discIntervals) :
    (0 < q.1 0 ∧ q.1 0 < 1) ∧ (-2 < q.1 1 ∧ q.1 1 < 1) ∧ 0 < q.1 2 ∧ q.1 2 < 1 :=
  ⟨hq 0, hq 1, hq 2⟩

/-- A point of the paraboloid below the height `1` has `x` and `t₀ - 1/2` in `(-1/4, 1/4)`. -/
theorem abs_lt_of_circleHeight_lt_one {q : ℝ × ℝ} (hq : circleHeight q < 1) :
    |q.1| < 1 / 4 ∧ 1 / 4 < q.2 ∧ q.2 < 3 / 4 := by
  unfold circleHeight at hq
  refine ⟨abs_lt.2 ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    nlinarith [sq_nonneg q.1, sq_nonneg (q.2 - 1 / 2), sq_nonneg (q.1 - 1 / 4),
      sq_nonneg (q.1 + 1 / 4), sq_nonneg (q.2 - 1 / 4), sq_nonneg (q.2 - 3 / 4)]

/-- Away from its lowest point the derivative of the height does not vanish. -/
theorem exists_fderiv_circleHeight_ne_zero {q : ℝ × ℝ} (hq : -1 / 2 < circleHeight q) :
    ∃ v, fderiv ℝ circleHeight q v ≠ 0 := by
  refine ⟨(q.1, q.2 - 1 / 2), ?_⟩
  rw [fderiv_circleHeight]
  unfold circleHeight at hq
  intro h
  have h' : 128 * (q.1 * q.1 + (q.2 - 1 / 2) * (q.2 - 1 / 2)) = 0 := h
  nlinarith

/-- The annulus is a bordism. -/
theorem isGraphBordism_circle : IsGraphBordism circleIntervals circleHeight := by
  refine ⟨contDiff_circleHeight, ⟨1 / 4, fun x ⟨hx, hb⟩ =>
    (abs_lt_of_circleHeight_lt_one (q := (x.1 0, x.2.1 0))
      (hx ▸ (mem_boxFamily_circleIntervals hb).2.1.2)).1.le⟩,
    fun j x => ?_, fun j x => ?_⟩
  · rintro ⟨hx, hb⟩ h1 h2
    obtain ⟨-, ha, hb'⟩ := abs_lt_of_circleHeight_lt_one (q := (x.1 0, x.2.1 0))
      (hx ▸ (mem_boxFamily_circleIntervals hb).2.1.2)
    exfalso
    fin_cases j
    · exact absurd (show x.2.1 0 ≤ 1 / 4 from h2) (by linarith)
    · exact absurd (show 3 / 4 ≤ x.2.1 0 from h1) (by linarith)
  · rintro ⟨hx, hb⟩ - -
    refine exists_fderiv_circleHeight_ne_zero ?_
    rw [hx]
    linarith [(mem_boxFamily_circleIntervals hb).2.1.1]

/-- The paraboloid is a bordism. -/
theorem isGraphBordism_disc : IsGraphBordism discIntervals circleHeight := by
  refine ⟨contDiff_circleHeight, ⟨1 / 4, fun x ⟨hx, hb⟩ =>
    (abs_lt_of_circleHeight_lt_one (q := (x.1 0, x.2.1 0))
      (hx ▸ (mem_boxFamily_discIntervals hb).2.1.2)).1.le⟩,
    fun j x => ?_, fun j x => ?_⟩
  · rintro ⟨hx, hb⟩ h1 h2
    obtain ⟨-, ha, hb'⟩ := abs_lt_of_circleHeight_lt_one (q := (x.1 0, x.2.1 0))
      (hx ▸ (mem_boxFamily_discIntervals hb).2.1.2)
    exfalso
    fin_cases j
    · exact absurd (show x.2.1 0 ≤ 1 / 4 from h2) (by linarith)
    · exact absurd (show 3 / 4 ≤ x.2.1 0 from h1) (by linarith)
  · rintro ⟨hx, hb⟩ h1 h2
    refine exists_fderiv_circleHeight_ne_zero ?_
    rw [hx]
    have hlow : -1 / 2 ≤ x.2.1 1 := by
      rw [← hx]
      unfold circleHeight
      nlinarith [sq_nonneg (x.1 0), sq_nonneg (x.2.1 0 - 1 / 2)]
    fin_cases j
    · exact absurd (show x.2.1 1 ≤ -1 from h2) (by linarith)
    · linarith [(show 0 ≤ x.2.1 1 from h1)]

/-- The framing of the plane: the components along `x`, `t₀` and `t₂`. -/
def boundingForm : ((Fin 1 → ℝ) × (Fin 3 → ℝ)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun u := WithLp.toLp 2 ![u.1 0, u.2 0, u.2 2]
  map_add' u w := by ext i; fin_cases i <;> simp
  map_smul' c u := by ext i; fin_cases i <;> simp

/-- The Lie framing at a point `(x, t₀)`: the angular component, measured clockwise about
`(0, 1/2)`, and the components along `t₁` and `t₂`. -/
def lieForm (q : ℝ × ℝ) : ((Fin 1 → ℝ) × (Fin 3 → ℝ)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun u := WithLp.toLp 2
    ![((q.2 - 1 / 2) * u.1 0 - q.1 * u.2 0) / (q.1 ^ 2 + (q.2 - 1 / 2) ^ 2), u.2 1, u.2 2]
  map_add' u w := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c u := by ext i; fin_cases i <;> simp <;> ring

/-- A vector tangent to the paraboloid killed by the framing of the plane is zero. -/
theorem eq_zero_of_boundingForm {q : ℝ × ℝ} {u : (Fin 1 → ℝ) × (Fin 3 → ℝ)}
    (hu : fderiv ℝ circleHeight q (u.1 0, u.2 0) = u.2 1) (h : boundingForm u = 0) : u = 0 := by
  have h0 : u.1 0 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 : u.2 0 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have h2 : u.2 2 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  rw [h0, h1, fderiv_circleHeight] at hu
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · rw [Fin.fin_one_eq_zero i]; exact h0
  · fin_cases i
    · exact h1
    · show u.2 1 = 0
      rw [← hu]
      ring
    · exact h2

/-- A point of the paraboloid over a positive height is not the lowest one. -/
theorem radius_ne_zero {x : HigherBord.Total 1 3 0}
    (hx : x ∈ planarGraph circleIntervals circleHeight) :
    x.1 0 ^ 2 + (x.2.1 0 - 1 / 2) ^ 2 ≠ 0 := by
  intro h
  have h1 : circleHeight (x.1 0, x.2.1 0) = x.2.1 1 := hx.1
  have h0 := (mem_boxFamily_circleIntervals hx.2).2.1.1
  unfold circleHeight at h1
  linarith [show (x.1 0, x.2.1 0).1 ^ 2 + ((x.1 0, x.2.1 0).2 - 1 / 2) ^ 2 = 0 from h]

/-- A vector tangent to the annulus killed by the Lie framing is zero. -/
theorem eq_zero_of_lieForm {x : HigherBord.Total 1 3 0}
    (hx : x ∈ planarGraph circleIntervals circleHeight) {u : (Fin 1 → ℝ) × (Fin 3 → ℝ)}
    (hu : fderiv ℝ circleHeight (x.1 0, x.2.1 0) (u.1 0, u.2 0) = u.2 1)
    (h : lieForm (x.1 0, x.2.1 0) u = 0) : u = 0 := by
  have h0 : ((x.2.1 0 - 1 / 2) * u.1 0 - x.1 0 * u.2 0) /
      (x.1 0 ^ 2 + (x.2.1 0 - 1 / 2) ^ 2) = 0 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 : u.2 1 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have h2 : u.2 2 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  rw [h1, fderiv_circleHeight] at hu
  have hr := radius_ne_zero hx
  have ht : (x.2.1 0 - 1 / 2) * u.1 0 - x.1 0 * u.2 0 = 0 := (div_eq_zero_iff.1 h0).resolve_right hr
  have hux : u.1 0 = 0 :=
    mul_left_cancel₀ hr (by linear_combination (x.1 0 / 128) * hu + (x.2.1 0 - 1 / 2) * ht)
  have huy : u.2 0 = 0 :=
    mul_left_cancel₀ hr (by linear_combination ((x.2.1 0 - 1 / 2) / 128) * hu - x.1 0 * ht)
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · rw [Fin.fin_one_eq_zero i]; exact hux
  · fin_cases i
    · exact huy
    · exact h1
    · exact h2

/-- The framing of the plane is continuous. -/
theorem continuous_boundingForm : Continuous boundingForm :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)

/-- The Lie framing is continuous on the annulus. -/
theorem continuous_lieForm :
    Continuous fun p : planarGraph circleIntervals circleHeight × ((Fin 1 → ℝ) × (Fin 3 → ℝ)) =>
      lieForm (p.1.1.1 0, p.1.1.2.1 0) p.2 := by
  have hv : Continuous fun p :
      planarGraph circleIntervals circleHeight × ((Fin 1 → ℝ) × (Fin 3 → ℝ)) => (p.1.1, p.2) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · refine Continuous.div ?_ ?_ fun p => radius_ne_zero p.1.2
    · exact (show Continuous fun z : HigherBord.Total 1 3 0 × ((Fin 1 → ℝ) × (Fin 3 → ℝ)) =>
        (z.1.2.1 0 - 1 / 2) * z.2.1 0 - z.1.1 0 * z.2.2 0 by
          unfold HigherBord.Total; fun_prop).comp hv
    · exact (show Continuous fun z : HigherBord.Total 1 3 0 × ((Fin 1 → ℝ) × (Fin 3 → ℝ)) =>
        z.1.1 0 ^ 2 + (z.1.2.1 0 - 1 / 2) ^ 2 by unfold HigherBord.Total; fun_prop).comp hv
  · exact (show Continuous fun z : (Fin 1 → ℝ) × (Fin 3 → ℝ) => z.2 1 by fun_prop).comp
      continuous_snd
  · exact (show Continuous fun z : (Fin 1 → ℝ) × (Fin 3 → ℝ) => z.2 2 by fun_prop).comp
      continuous_snd

/-- The annulus with the bounding framing, as a family over the point. -/
def boundingCircleSimplex : StrSimplex (EuclideanSpace ℝ (Fin 3))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3))) 1 3 3 (fun i => (arrowLevel i).len) 0 :=
  planarStrSimplex circleIntervals circleHeight isGraphBordism_circle (fun _ => boundingForm)
    (fun _ _ hu h => eq_zero_of_boundingForm hu h) (continuous_boundingForm.comp continuous_snd)

/-- The annulus with the Lie framing, as a family over the point. -/
def nonBoundingCircleSimplex : StrSimplex (EuclideanSpace ℝ (Fin 3))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3))) 1 3 3 (fun i => (arrowLevel i).len) 0 :=
  planarStrSimplex circleIntervals circleHeight isGraphBordism_circle
    (fun x => lieForm (x.1.1 0, x.1.2.1 0)) (fun x _ hu h => eq_zero_of_lieForm x.2 hu h)
    continuous_lieForm

/-- The paraboloid with the framing of the plane, as a family over the point. -/
def boundingDiscSimplex : StrSimplex (EuclideanSpace ℝ (Fin 3))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3))) 1 3 3 (fun i => (discLevel i).len) 0 :=
  planarStrSimplex discIntervals circleHeight isGraphBordism_disc (fun _ => boundingForm)
    (fun _ _ hu h => eq_zero_of_boundingForm hu h) (continuous_boundingForm.comp continuous_snd)

/-- The circle with its bounding 3-framing, as a 1-morphism from the empty manifold to itself of
the 3-framed bordisms: a vertex of the level `(1, 0, 0)`.  It is the round annulus
`t₁ = 64 (x² + (t₀ - 1/2)²) - 1/2` over the unit interval of `t₁`, times the unit interval of
`t₂`, framed by the components along `x`, `t₀` and `t₂`, the framing that extends over the disc.

See more: freed-teleman-gapped-boundary-3d p.6
See more: dsps-dualizable-tensor-categories p.23
Convention: the circle is thickened to a bordism cut in three directions by an annulus times a line; the framing is the one restricted from the plane, its frame vectors x, t₀, t₂. -/
def boundingCircle : (((PBordFrGamma 3 3).obj (1 : ℕ)).obj (op arrowLevel)) _⦋0⦌ :=
  ⟨(circleIntervals, fun _ => boundingCircleSimplex.graphInf),
    ⟨1, fun _ => ⟨boundingCircleSimplex, rfl, rfl⟩⟩, Subsingleton.pairwise⟩

/-- The circle `S¹_n` with its non-bounding 3-framing, as a 1-morphism from the empty manifold to
itself of the 3-framed bordisms: the annulus of the bounding circle with the Lie framing of the
circle stabilised twice, whose frame vectors are that of the angle and those of `t₁` and `t₂`,
that is the stabilisation by one further line of the 2-framed circle that stabilises the
1-framing.  Against the framing of the plane this frame turns once around the circle.

See more: freed-teleman-gapped-boundary-3d p.6
See more: freed-teleman-gapped-boundary-3d p.3
See more: dsps-dualizable-tensor-categories p.23
Convention: a 3-framing of a circle trivialises TS¹ ⊕ ℝ² and is carried by a thickening to a bordism cut in three directions; the angle is measured clockwise about the centre, so that the orientation agrees with that of the framing of the plane; the stabilising vectors follow the tangent one in the order t₁, t₂. -/
def nonBoundingCircle : (((PBordFrGamma 3 3).obj (1 : ℕ)).obj (op arrowLevel)) _⦋0⦌ :=
  ⟨(circleIntervals, fun _ => nonBoundingCircleSimplex.graphInf),
    ⟨1, fun _ => ⟨nonBoundingCircleSimplex, rfl, rfl⟩⟩, Subsingleton.pairwise⟩

/-- The disc that fills the bounding circle, as a 2-morphism from the empty 1-manifold to it: a
vertex of the level `(1, 1, 0)`, the paraboloid `t₁ = 64 (x² + (t₀ - 1/2)²) - 1/2` with the
framing of the plane.  Its end over `[-2, -1]` is empty and its end over `[0, 1]` is the bounding
circle.

See more: freed-teleman-gapped-boundary-3d p.6
See more: dsps-dualizable-tensor-categories p.73
Convention: the disc runs from the empty manifold to the circle, so that its value is an object of the value of the circle. -/
def boundingDisc : (((PBordFrGamma 3 3).obj (1 : ℕ)).obj (op discLevel)) _⦋0⦌ :=
  ⟨(discIntervals, fun _ => boundingDiscSimplex.graphInf),
    ⟨1, fun _ => ⟨boundingDiscSimplex, rfl, rfl⟩⟩, Subsingleton.pairwise⟩

/-- A point of the annulus lies strictly between the two intervals of the first direction, so
that cut down to either of them nothing is left. -/
theorem hasEmptyEnds_of_subset
    (p : (((PBordFrGamma 3 3).obj (1 : ℕ)).obj (op arrowLevel)) _⦋0⦌) (hI : p.1.1 = circleIntervals)
    (hp : ∀ z ∈ p.1.2 0, 1 / 4 < z.1.1.2.1 0 ∧ z.1.1.2.1 0 < 3 / 4) : HasEmptyEnds p := by
  intro j
  funext β
  obtain rfl : β = 0 := @Subsingleton.elim (Fin 1) inferInstance _ _
  refine Set.eq_empty_iff_forall_notMem.2 ?_
  rintro z ⟨hz, hbox⟩
  obtain ⟨h1, h2⟩ := hp z hz
  have h := hbox 0
  rw [hI] at h
  fin_cases j
  · exact absurd (show z.1.1.2.1 0 < 1 / 4 from h.2) (by linarith)
  · exact absurd (show 3 / 4 < z.1.1.2.1 0 from h.1) (by linarith)

/-- The bounding circle starts and ends at the empty manifold. -/
theorem hasEmptyEnds_boundingCircle : HasEmptyEnds boundingCircle := by
  refine hasEmptyEnds_of_subset _ rfl fun z hz => ?_
  obtain ⟨x, u, hx, -, rfl⟩ := (mem_graphInf_planarStrSimplex _ _ _ _ z).1 hz
  exact (abs_lt_of_circleHeight_lt_one (hx.1 ▸ (mem_boxFamily_circleIntervals hx.2).2.1.2)).2

/-- The non-bounding circle starts and ends at the empty manifold. -/
theorem hasEmptyEnds_nonBoundingCircle : HasEmptyEnds nonBoundingCircle := by
  refine hasEmptyEnds_of_subset _ rfl fun z hz => ?_
  obtain ⟨x, u, hx, -, rfl⟩ := (mem_graphInf_planarStrSimplex _ _ _ _ z).1 hz
  exact (abs_lt_of_circleHeight_lt_one (hx.1 ▸ (mem_boxFamily_circleIntervals hx.2).2.1.2)).2

/-- The circle `S¹_b` with its bounding 3-framing, as an object of the symmetric monoidal
2-category of 3-framed bordisms of dimensions one to three.

See more: freed-teleman-gapped-boundary-3d p.3
See more: freed-teleman-gapped-boundary-3d p.6
Convention: it is the bordism boundingCircle, with the paths that slide the intervals of its empty ends to the unit intervals. -/
def boundingCircleLoop : ((framedBordLoop.{u}).obj (1 : ℕ)).Obj :=
  loopOfEmptyEnds boundingCircle hasEmptyEnds_boundingCircle

/-- The circle `S¹_n` with its non-bounding 3-framing, as an object of the symmetric monoidal
2-category of 3-framed bordisms of dimensions one to three.

See more: freed-teleman-gapped-boundary-3d p.6
See more: dsps-dualizable-tensor-categories p.23
Convention: the non-bounding framing is the Lie framing of the circle stabilised, which does not extend over the disc; it is the bordism nonBoundingCircle, with the paths that slide the intervals of its empty ends to the unit intervals. -/
def nonBoundingCircleLoop : ((framedBordLoop.{u}).obj (1 : ℕ)).Obj :=
  loopOfEmptyEnds nonBoundingCircle hasEmptyEnds_nonBoundingCircle

end HigherFusion

end
