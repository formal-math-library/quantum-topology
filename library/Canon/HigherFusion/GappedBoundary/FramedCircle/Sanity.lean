import Canon.HigherFusion.GappedBoundary.FramedCircle
import Canon.Lemmas.Quaternion.KleinTwist

/-!
# Tests for the two 3-framed circles

* Both circles are the same nonempty annulus with empty ends, and the objects on them lie over
  them.
* The disc ends, on the nose, at the bounding circle, starts at the empty 1-manifold and fills
  the circle: it contains its centre, framed by the plane, and its manifold is an open round disc
  times an interval.
* At two opposite points the vertical vector has the same frame coordinates on the bounding circle
  and opposite ones on the non-bounding circle: the second frame turns against the plane.  On all
  of the annulus the non-bounding frame is the planar one turned by the rotation of the point
  about the centre, and that loop of rotations of three-space does not extend over the disc, so
  the non-bounding circle, and the object on it, makes a full turn against the bounding one.
-/

namespace HigherFusion.FramedCircleSanity

open CategoryTheory Simplicial Opposite Bundle
open HigherCat HigherCat.NUpleSimplicialSpace HigherBord

noncomputable section

universe u

/-- The triples of the bounding circle: tangent vectors of the annulus with their components
along `x`, `t₀`, `t₂`. -/
theorem mem_boundingCircle_iff (z) :
    z ∈ boundingCircle.1.2 0 ↔
      ∃ (x : HigherBord.Total 1 3 0) (u : (Fin 1 → ℝ) × (Fin 3 → ℝ)),
        (64 * (x.1 0 ^ 2 + (x.2.1 0 - 1 / 2) ^ 2) - 1 / 2 = x.2.1 1 ∧
            x.2 ∈ boxFamily circleIntervals) ∧
          128 * (x.1 0 * u.1 0 + (x.2.1 0 - 1 / 2) * u.2 0) = u.2 1 ∧
            z = ((x.toInf, (extendZero 1 u.1, u.2)),
              ⟨PUnit.unit, WithLp.toLp 2 ![u.1 0, u.2 0, u.2 2]⟩) := by
  refine (mem_graphInf_planarStrSimplex isGraphBordism_circle (fun _ => boundingForm)
    (fun _ _ hu h => eq_zero_of_boundingForm hu h) (continuous_boundingForm.comp continuous_snd)
    z).trans ⟨?_, ?_⟩
  · rintro ⟨x, u, hx, hu, rfl⟩
    rw [fderiv_circleHeight] at hu
    exact ⟨x, u, hx, hu, rfl⟩
  · rintro ⟨x, u, hx, hu, rfl⟩
    exact ⟨x, u, hx, (fderiv_circleHeight _ _).trans hu, rfl⟩

/-- The triples of the non-bounding circle: tangent vectors of the annulus with their angular
component and their components along `t₁`, `t₂`. -/
theorem mem_nonBoundingCircle_iff (z) :
    z ∈ nonBoundingCircle.1.2 0 ↔
      ∃ (x : HigherBord.Total 1 3 0) (u : (Fin 1 → ℝ) × (Fin 3 → ℝ)),
        (64 * (x.1 0 ^ 2 + (x.2.1 0 - 1 / 2) ^ 2) - 1 / 2 = x.2.1 1 ∧
            x.2 ∈ boxFamily circleIntervals) ∧
          128 * (x.1 0 * u.1 0 + (x.2.1 0 - 1 / 2) * u.2 0) = u.2 1 ∧
            z = ((x.toInf, (extendZero 1 u.1, u.2)), ⟨PUnit.unit, WithLp.toLp 2
              ![((x.2.1 0 - 1 / 2) * u.1 0 - x.1 0 * u.2 0) /
                  (x.1 0 ^ 2 + (x.2.1 0 - 1 / 2) ^ 2), u.2 1, u.2 2]⟩) := by
  refine (mem_graphInf_planarStrSimplex isGraphBordism_circle
    (fun x => lieForm (x.1.1 0, x.1.2.1 0)) (fun x _ hu h => eq_zero_of_lieForm x.2 hu h)
    continuous_lieForm z).trans ⟨?_, ?_⟩
  · rintro ⟨x, u, hx, hu, rfl⟩
    rw [fderiv_circleHeight] at hu
    exact ⟨x, u, hx, hu, rfl⟩
  · rintro ⟨x, u, hx, hu, rfl⟩
    exact ⟨x, u, hx, (fderiv_circleHeight _ _).trans hu, rfl⟩

/-- The point of the annulus at height `1/2` right of the centre, for `s = 1/8`, and left of it,
for `s = -1/8`. -/
def sidePoint (s : ℝ) : HigherBord.Total 1 3 0 :=
  (fun _ => s, fun _ => 1 / 2, ExtSimplex.vertex 0)

/-- The two side points lie on the annulus. -/
theorem sidePoint_mem {s : ℝ} (hs : s = 1 / 8 ∨ s = -1 / 8) :
    sidePoint s ∈ planarGraph circleIntervals circleHeight := by
  refine ⟨?_, fun i => ?_⟩
  · rcases hs with rfl | rfl <;> norm_num [circleHeight, sidePoint]
  · fin_cases i <;>
      exact ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩

/-- The vector along `t₀` is tangent at the side points. -/
def upVector : (Fin 1 → ℝ) × (Fin 3 → ℝ) :=
  (0, ![1, 0, 0])

/-- At both side points the frame of the bounding circle sends the vertical vector to the second
coordinate vector. -/
theorem boundingCircle_frame {s : ℝ} (hs : s = 1 / 8 ∨ s = -1 / 8) :
    (((sidePoint s).toInf, (extendZero 1 upVector.1, upVector.2)),
      (⟨PUnit.unit, WithLp.toLp 2 ![0, 1, 0]⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3))))) ∈ boundingCircle.1.2 0 :=
  (mem_boundingCircle_iff _).2 ⟨sidePoint s, upVector, sidePoint_mem hs,
    by simp [upVector, sidePoint],
    by simp [upVector]⟩

/-- The frame of the non-bounding circle sends the vertical vector to minus, at the right side
point, and plus, at the left one, a multiple of the first coordinate vector. -/
theorem nonBoundingCircle_frame {s : ℝ} (hs : s = 1 / 8 ∨ s = -1 / 8) :
    (((sidePoint s).toInf, (extendZero 1 upVector.1, upVector.2)),
      (⟨PUnit.unit, WithLp.toLp 2 ![-(64 * s), 0, 0]⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3))))) ∈ nonBoundingCircle.1.2 0 :=
  (mem_nonBoundingCircle_iff _).2 ⟨sidePoint s, upVector, sidePoint_mem hs,
    by simp [upVector, sidePoint],
    by rcases hs with rfl | rfl <;> simp [upVector, sidePoint] <;> norm_num⟩

/-- The frame coordinate of a triple of either circle, over a given point and vector, is
determined. -/
theorem boundingCircle_frame_unique {s : ℝ} {w : EuclideanSpace ℝ (Fin 3)}
    (h : (((sidePoint s).toInf, (extendZero 1 upVector.1, upVector.2)),
      (⟨PUnit.unit, w⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3))))) ∈ boundingCircle.1.2 0) :
    w 1 = 1 := by
  obtain ⟨x, u, -, -, he⟩ := (mem_boundingCircle_iff _).1 h
  have hu : upVector.2 = u.2 := congrArg (fun z => z.1.2.2) he
  have hw : w = WithLp.toLp 2 ![u.1 0, u.2 0, u.2 2] :=
    congrArg (fun z : GraphInf (EuclideanSpace ℝ (Fin 3))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3))) 3 0 =>
        (show EuclideanSpace ℝ (Fin 3) from z.2.2)) he
  rw [hw, ← hu]
  rfl

/-- The two circles are different framed manifolds. -/
theorem boundingCircle_ne_nonBoundingCircle : boundingCircle ≠ nonBoundingCircle := by
  intro h
  have h1 := nonBoundingCircle_frame (s := 1 / 8) (Or.inl rfl)
  rw [← h] at h1
  have h2 := boundingCircle_frame_unique h1
  simp at h2

/-- Both circles are not empty. -/
theorem nonempty_circles :
    (boundingCircle.1.2 0).Nonempty ∧ (nonBoundingCircle.1.2 0).Nonempty :=
  ⟨⟨_, boundingCircle_frame (s := 1 / 8) (Or.inl rfl)⟩,
    ⟨_, nonBoundingCircle_frame (s := 1 / 8) (Or.inl rfl)⟩⟩

/-- The two circles have the same underlying manifold. -/
theorem support_eq :
    GraphInf.support (EuclideanSpace ℝ (Fin 3)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3)))
        (boundingCircle.1.2 0) =
      GraphInf.support (EuclideanSpace ℝ (Fin 3)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3)))
        (nonBoundingCircle.1.2 0) :=
  boundingCircleSimplex.image_graphInf.trans nonBoundingCircleSimplex.image_graphInf.symm

/-- Every point of either circle lies strictly between the two intervals of the first
direction. -/
theorem between_of_mem {z}
    (hz : z ∈ boundingCircle.1.2 0 ∨ z ∈ nonBoundingCircle.1.2 0) :
    1 / 4 < z.1.1.2.1 0 ∧ z.1.1.2.1 0 < 3 / 4 := by
  have h : ∀ x : HigherBord.Total 1 3 0,
      (64 * (x.1 0 ^ 2 + (x.2.1 0 - 1 / 2) ^ 2) - 1 / 2 = x.2.1 1 ∧
        x.2 ∈ boxFamily circleIntervals) → 1 / 4 < x.2.1 0 ∧ x.2.1 0 < 3 / 4 := fun x hx =>
    (abs_lt_of_circleHeight_lt_one (q := (x.1 0, x.2.1 0))
      (show circleHeight (x.1 0, x.2.1 0) < 1 by
        rw [show circleHeight (x.1 0, x.2.1 0) = x.2.1 1 from hx.1]
        exact (mem_boxFamily_circleIntervals hx.2).2.1.2)).2
  rcases hz with hz | hz
  · obtain ⟨x, u, hx, -, rfl⟩ := (mem_boundingCircle_iff z).1 hz
    exact h x hx
  · obtain ⟨x, u, hx, -, rfl⟩ := (mem_nonBoundingCircle_iff z).1 hz
    exact h x hx

/-- Over the middle of the last two intervals both circles are the round circle of radius `1/8`
about `(0, 1/2)` in the plane of `(x, t₀)`. -/
theorem mem_slice_iff (X Y : ℝ) :
    ((fun _ => X, ![Y, 1 / 2, 1 / 2], ExtSimplex.vertex 0) : HigherBord.Total 1 3 0) ∈
        planarGraph circleIntervals circleHeight ↔
      X ^ 2 + (Y - 1 / 2) ^ 2 = 1 / 64 := by
  constructor
  · rintro ⟨h, -⟩
    have h' : 64 * (X ^ 2 + (Y - 1 / 2) ^ 2) - 1 / 2 = 1 / 2 := h
    linarith
  · intro h
    refine ⟨show 64 * (X ^ 2 + (Y - 1 / 2) ^ 2) - 1 / 2 = 1 / 2 by linarith, fun i => ?_⟩
    fin_cases i
    · exact ⟨show (0 : ℝ) < Y by nlinarith [sq_nonneg X],
        show Y < (1 : ℝ) by nlinarith [sq_nonneg X]⟩
    · exact ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
    · exact ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩

/-- The cell under the object on the bounding circle is the circle. -/
theorem toCell_boundingCircleLoop :
    (iteratedLooping.toCell 1 ((framedBordThree.{u}).obj (1 : ℕ))
        (gammaBase framedBordThree.{u} emptyBordBase (1 : ℕ)) (zeroIndex 2)).app (op ⦋0⦌)
        boundingCircleLoop = ULift.up boundingCircle :=
  toCell_loopOfEmptyEnds _ _

/-- The cell under the object on the non-bounding circle is the circle. -/
theorem toCell_nonBoundingCircleLoop :
    (iteratedLooping.toCell 1 ((framedBordThree.{u}).obj (1 : ℕ))
        (gammaBase framedBordThree.{u} emptyBordBase (1 : ℕ)) (zeroIndex 2)).app (op ⦋0⦌)
        nonBoundingCircleLoop = ULift.up nonBoundingCircle :=
  toCell_loopOfEmptyEnds _ _

/-- So the two objects differ. -/
theorem boundingCircleLoop_ne_nonBoundingCircleLoop :
    (boundingCircleLoop.{u}) ≠ nonBoundingCircleLoop := fun h =>
  boundingCircle_ne_nonBoundingCircle (ULift.up_injective
    (toCell_boundingCircleLoop.symm.trans ((congrArg _ h).trans toCell_nonBoundingCircleLoop)))

/-! ### The disc -/

/-- The operators that select the end `j` of the disc in the second direction. -/
def discEnd (j : Fin 2) : arrowLevel ⟶ discLevel :=
  Fin.cases (motive := fun i => arrowLevel i ⟶ discLevel i) (𝟙 ⦋1⦌)
    (Fin.cases (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) (Fin.cases (𝟙 ⦋0⦌) fun i => i.elim0))

/-- The disc ends at the bounding circle, on the nose. -/
theorem boundingDisc_target :
    (((PBordFrGamma 3 3).obj (1 : ℕ)).map (discEnd 1).op).app (op ⦋0⦌) boundingDisc =
      boundingCircle := by
  have hI : (fun i => (discIntervals i).reindex (discEnd 1 i).toOrderHom) = circleIntervals := by
    funext i
    fin_cases i
    · rfl
    · refine IntSimplex.ext (funext fun j => funext fun s => ?_)
        (funext fun j => funext fun s => ?_)
      · rfl
      · rfl
    · rfl
  refine Subtype.ext (Prod.ext hI (funext fun β => ?_))
  obtain rfl : β = 0 := @Subsingleton.elim (Fin 1) inferInstance _ _
  ext z
  constructor
  · rintro ⟨hz, hbox⟩
    obtain ⟨x, u, hx, hu, rfl⟩ := (mem_graphInf_planarStrSimplex _ _ _ _ z).1 hz
    refine (mem_boundingCircle_iff _).2 ⟨x, u, ⟨hx.1, ?_⟩, ?_, rfl⟩
    · rw [← hI]
      exact hbox
    · exact (fderiv_circleHeight _ _).symm.trans hu
  · intro hz
    obtain ⟨x, u, hx, hu, rfl⟩ := (mem_boundingCircle_iff _).1 hz
    refine ⟨(mem_graphInf_planarStrSimplex _ _ _ _ _).2
      ⟨x, u, ⟨hx.1, fun i => ?_⟩, (fderiv_circleHeight _ _).trans hu, rfl⟩, ?_⟩
    · obtain ⟨h0, ⟨h1, h1'⟩, h2⟩ := mem_boxFamily_circleIntervals hx.2
      fin_cases i
      · exact h0
      · exact ⟨show (-2 : ℝ) < x.2.1 1 by linarith, h1'⟩
      · exact h2
    · show _ ∈ boxFamily fun i => (discIntervals i).reindex (discEnd 1 i).toOrderHom
      rw [hI]
      exact hx.2

/-- The disc starts at the empty 1-manifold. -/
theorem boundingDisc_source :
    ((((PBordFrGamma 3 3).obj (1 : ℕ)).map (discEnd 0).op).app (op ⦋0⦌) boundingDisc).1.2 0 =
      ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 ?_
  rintro z ⟨hz, hbox⟩
  obtain ⟨x, u, hx, -, rfl⟩ := (mem_graphInf_planarStrSimplex _ _ _ _ z).1 hz
  have h : x.2.1 1 < -1 := (hbox 1).2
  have h' : -1 / 2 ≤ x.2.1 1 := by
    rw [← show circleHeight (x.1 0, x.2.1 0) = x.2.1 1 from hx.1]
    unfold circleHeight
    nlinarith [sq_nonneg (x.1 0), sq_nonneg (x.2.1 0 - 1 / 2)]
  linarith

/-- The disc has its lowest point, over which the non-bounding frame has no meaning. -/
theorem boundingDisc_centre :
    ((fun _ => 0, ![1 / 2, -1 / 2, 1 / 2], ExtSimplex.vertex 0) : HigherBord.Total 1 3 0) ∈
      planarGraph discIntervals circleHeight := by
  refine ⟨?_, fun i => ?_⟩
  · simp [circleHeight]
    norm_num
  · fin_cases i
    · exact ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
    · exact ⟨show (-2 : ℝ) < -1 / 2 by norm_num, show (-1 / 2 : ℝ) < 1 by norm_num⟩
    · exact ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩

/-- The disc fills the circle: it contains the point over the centre at the lowest height, and
there too the frame is the planar one, so that a vector along `x`, horizontal there, has the
first coordinate vector as its components. -/
theorem boundingDisc_fills :
    ∃ z ∈ boundingDisc.1.2 0, z.1.1.2.1 = ![1 / 2, -1 / 2, 1 / 2] ∧
      z.1.2 = (extendZero 1 (fun _ => (1 : ℝ)), ![0, 0, 0]) ∧
      z.2 = ⟨PUnit.unit, WithLp.toLp 2 ![1, 0, 0]⟩ :=
  ⟨_, (mem_graphInf_planarStrSimplex _ _ _ _ _).2
    ⟨_, (fun _ => 1, ![0, 0, 0]), boundingDisc_centre, by rw [fderiv_circleHeight]; simp, rfl⟩,
    rfl, rfl, by simp [boundingForm]⟩

/-- The disc is a disc: the coordinates `x`, `t₀` and `t₂` identify its manifold with an open round
disc times the unit interval. -/
theorem exists_homeomorph_boundingDisc :
    ∃ M : Set (HigherBord.Total 1 3 0),
      GraphInf.support (EuclideanSpace ℝ (Fin 3)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3)))
          (boundingDisc.1.2 0) = Total.toInf '' M ∧
        Nonempty (M ≃ₜ Metric.ball (0 : ℂ) (Real.sqrt (3 / 128)) × Set.Ioo (0 : ℝ) 1) := by
  have hball : ∀ q : ℝ × ℝ, circleHeight q < 1 ↔
      (q.1 + (q.2 - 1 / 2) * Complex.I : ℂ) ∈ Metric.ball (0 : ℂ) (Real.sqrt (3 / 128)) := by
    intro q
    rw [mem_ball_zero_iff, Real.lt_sqrt (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
    simp [circleHeight]
    constructor <;> intro h <;> nlinarith
  have hmem : ∀ (z : Metric.ball (0 : ℂ) (Real.sqrt (3 / 128))) (t : Set.Ioo (0 : ℝ) 1),
      ((fun _ => z.1.re, ![z.1.im + 1 / 2, circleHeight (z.1.re, z.1.im + 1 / 2), t.1],
        ExtSimplex.vertex 0) : HigherBord.Total 1 3 0) ∈
          planarGraph discIntervals circleHeight := by
    intro z t
    have h1 : circleHeight (z.1.re, z.1.im + 1 / 2) < 1 := by
      refine (hball _).2 ?_
      convert z.2 using 1
      apply Complex.ext <;> simp
    obtain ⟨-, h2, h3⟩ := abs_lt_of_circleHeight_lt_one h1
    refine ⟨rfl, fun i => ?_⟩
    fin_cases i
    · exact ⟨show (0 : ℝ) < z.1.im + 1 / 2 by linarith, show z.1.im + 1 / 2 < (1 : ℝ) by linarith⟩
    · refine ⟨show (-2 : ℝ) < circleHeight (z.1.re, z.1.im + 1 / 2) from ?_, h1⟩
      unfold circleHeight
      nlinarith [sq_nonneg z.1.re, sq_nonneg (z.1.im + 1 / 2 - 1 / 2)]
    · exact t.2
  have hcont : Continuous fun x : HigherBord.Total 1 3 0 =>
      ((x.1 0 + (x.2.1 0 - 1 / 2) * Complex.I : ℂ), x.2.1 2) := by
    unfold HigherBord.Total; fun_prop
  have hcont' : Continuous fun p : ℂ × ℝ => ((fun _ => p.1.re,
      ![p.1.im + 1 / 2, circleHeight (p.1.re, p.1.im + 1 / 2), p.2], ExtSimplex.vertex 0) :
        HigherBord.Total 1 3 0) := by
    refine (by fun_prop : Continuous fun p : ℂ × ℝ => fun _ : Fin 1 => p.1.re).prodMk
      (Continuous.prodMk (continuous_pi fun i => ?_) continuous_const)
    fin_cases i
    · exact (by fun_prop : Continuous fun p : ℂ × ℝ => p.1.im + 1 / 2)
    · exact contDiff_circleHeight.continuous.comp
        (by fun_prop : Continuous fun p : ℂ × ℝ => (p.1.re, p.1.im + 1 / 2))
    · exact continuous_snd
  refine ⟨planarGraph discIntervals circleHeight, boundingDiscSimplex.image_graphInf, ⟨{
    toFun x := (⟨x.1.1 0 + (x.1.2.1 0 - 1 / 2) * Complex.I, (hball (x.1.1 0, x.1.2.1 0)).1
        (x.2.1 ▸ (mem_boxFamily_discIntervals x.2.2).2.1.2)⟩,
      ⟨x.1.2.1 2, (mem_boxFamily_discIntervals x.2.2).2.2⟩)
    invFun p := ⟨_, hmem p.1 p.2⟩
    left_inv x := by
      refine Subtype.ext (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_)
        (Subsingleton.elim (α := ExtSimplex 0) _ _)))
      · rw [Fin.fin_one_eq_zero i]; simp
      · fin_cases i
        · simp
        · simpa using x.2.1
        · rfl
    right_inv p := by
      refine Prod.ext (Subtype.ext (Complex.ext ?_ ?_)) rfl <;> simp
    continuous_toFun :=
      ((continuous_fst.comp (hcont.comp continuous_subtype_val)).subtype_mk _).prodMk
        ((continuous_snd.comp (hcont.comp continuous_subtype_val)).subtype_mk _)
    continuous_invFun := Continuous.subtype_mk (hcont'.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))) _ }⟩⟩

/-- The non-bounding frame against the planar one: on tangent vectors of the annulus, with
`(X, Y)` the point measured from the centre, the angular component times `X² + Y²` and `1/128` of
the component along `t₁` are the components along `x`, `t₀` transformed by the matrix
`(Y, -X; X, Y)`, a similarity that turns once as the point goes around the circle. -/
theorem lieForm_eq_rotation {x : HigherBord.Total 1 3 0}
    (hx : x ∈ planarGraph circleIntervals circleHeight) {u : (Fin 1 → ℝ) × (Fin 3 → ℝ)}
    (hu : fderiv ℝ circleHeight (x.1 0, x.2.1 0) (u.1 0, u.2 0) = u.2 1) :
    (x.1 0 ^ 2 + (x.2.1 0 - 1 / 2) ^ 2) * lieForm (x.1 0, x.2.1 0) u 0 =
        (x.2.1 0 - 1 / 2) * boundingForm u 0 - x.1 0 * boundingForm u 1 ∧
      lieForm (x.1 0, x.2.1 0) u 1 / 128 =
        x.1 0 * boundingForm u 0 + (x.2.1 0 - 1 / 2) * boundingForm u 1 ∧
      lieForm (x.1 0, x.2.1 0) u 2 = boundingForm u 2 := by
  refine ⟨mul_div_cancel₀ _ (radius_ne_zero hx), ?_, rfl⟩
  rw [fderiv_circleHeight] at hu
  show u.2 1 / 128 = x.1 0 * u.1 0 + (x.2.1 0 - 1 / 2) * u.2 0
  rw [← hu]
  ring

section Rotation

open scoped Quaternion

/-- The turn of `lieForm_eq_rotation`, stabilised: at a point `(X, Y)` of the unit circle the
rotation of three-space that takes the first two coordinate vectors to `(Y, -X, 0)` and
`(X, Y, 0)`, written as a pair of imaginary quaternions.  It does not extend continuously over
the plane: its lift to the unit quaternions turns half as fast and changes sign. -/
theorem rotation_not_extends :
    ¬ ∃ G : ℂ → ℍ[ℝ] × ℍ[ℝ], Continuous G ∧ (∀ z, G z ∈ Quaternion.ImPairs) ∧
      ∀ X Y : ℝ, X ^ 2 + Y ^ 2 = 1 → G ⟨X, Y⟩ = (⟨0, Y, -X, 0⟩, ⟨0, X, Y, 0⟩) := by
  rintro ⟨G, hG, hmem, hcirc⟩
  let q : ℝ → ℍ[ℝ] := fun s => Real.cos (s / 2) • 1 + Real.sin (s / 2) • ⟨0, 0, 0, 1⟩
  have hk : ∀ c : ℝ, (c • (⟨0, 0, 0, 1⟩ : ℍ[ℝ])).re = 0 ∧ (c • (⟨0, 0, 0, 1⟩ : ℍ[ℝ])).imI = 0 ∧
      (c • (⟨0, 0, 0, 1⟩ : ℍ[ℝ])).imJ = 0 ∧ (c • (⟨0, 0, 0, 1⟩ : ℍ[ℝ])).imK = c := fun c =>
    ⟨mul_zero c, mul_zero c, mul_zero c, mul_one c⟩
  have hq : ∀ s, (q s).re = Real.cos (s / 2) ∧ (q s).imI = 0 ∧ (q s).imJ = 0 ∧
      (q s).imK = Real.sin (s / 2) := fun s => by
    obtain ⟨h0, h1, h2, h3⟩ := hk (Real.sin (s / 2))
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [q]
    exacts [h0, h1, h2, h3]
  have hunit : ∀ s : ℝ, q s ∈ Metric.sphere (0 : ℍ[ℝ]) 1 := fun s => by
    refine mem_sphere_zero_iff_norm.2 ?_
    have h : ‖q s‖ * ‖q s‖ = 1 := by
      obtain ⟨h0, h1, h2, h3⟩ := hq s
      rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', h0, h1, h2, h3]
      simp
    nlinarith [norm_nonneg (q s)]
  let half : ℝ → Metric.sphere (0 : ℍ[ℝ]) 1 := fun s => ⟨q s, hunit s⟩
  let pt : ℝ → ℂ := fun s => ⟨-Real.sin s, Real.cos s⟩
  have hhalf : Continuous half := Continuous.subtype_mk (by fun_prop) _
  have hpt : Continuous pt :=
    Complex.equivRealProdCLM.symm.continuous.comp
      ((Real.continuous_sin.neg).prodMk Real.continuous_cos)
  have hconj : ∀ A B : ℍ[ℝ], A.imI = 0 → A.imJ = 0 → B.re = 0 → B.imK = 0 →
      (A * B * star A).re = 0 ∧
        (A * B * star A).imI = (A.re ^ 2 - A.imK ^ 2) * B.imI - 2 * A.imK * A.re * B.imJ ∧
        (A * B * star A).imJ = 2 * A.imK * A.re * B.imI + (A.re ^ 2 - A.imK ^ 2) * B.imJ ∧
        (A * B * star A).imK = 0 := by
    intro A B h1 h2 h3 h4
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [h1, h2, h3, h4] <;> ring
  have hover : ∀ s, Quaternion.adPair (half s) = G (pt s) := fun s => by
    rw [hcirc _ _ (by rw [neg_sq]; exact Real.sin_sq_add_cos_sq s)]
    have hs : Real.sin s = 2 * Real.sin (s / 2) * Real.cos (s / 2) := by
      rw [← Real.sin_two_mul]; ring_nf
    have hc : Real.cos s = Real.cos (s / 2) ^ 2 - Real.sin (s / 2) ^ 2 := by
      rw [← Real.cos_two_mul']; ring_nf
    obtain ⟨h0, h1, h2, h3⟩ := hq s
    obtain ⟨a0, a1, a2, a3⟩ := hconj (q s) ⟨0, 1, 0, 0⟩ h1 h2 rfl rfl
    obtain ⟨b0, b1, b2, b3⟩ := hconj (q s) ⟨0, 0, 1, 0⟩ h1 h2 rfl rfl
    refine Prod.ext (QuaternionAlgebra.ext a0 ?_ ?_ a3) (QuaternionAlgebra.ext b0 ?_ ?_ b3)
    · refine a1.trans ?_
      show _ * (1 : ℝ) - _ * (0 : ℝ) = Real.cos s
      rw [h0, h3, hc]; ring
    · refine a2.trans ?_
      show _ * (1 : ℝ) + _ * (0 : ℝ) = -(-Real.sin s)
      rw [h0, h3, hs]; ring
    · refine b1.trans ?_
      show _ * (0 : ℝ) - _ * (1 : ℝ) = -Real.sin s
      rw [h0, h3, hs]; ring
    · refine b2.trans ?_
      show _ * (0 : ℝ) + _ * (1 : ℝ) = Real.cos s
      rw [h0, h3, hc]; ring
  let F : C(ℂ, Quaternion.ImPairs) := ⟨fun z => ⟨G z, hmem z⟩, hG.subtype_mk _⟩
  obtain ⟨t, ⟨ht0, ht⟩, -⟩ := Quaternion.isCoveringMap_adPairCover.existsUnique_continuousMap_lifts
    F (pt 0) (half 0) (Subtype.ext (hover 0))
  have heq := Quaternion.isCoveringMap_adPairCover.eq_of_comp_eq
    (g₁ := fun s => t (pt s)) (g₂ := half) (t.continuous.comp hpt) hhalf
    (funext fun s => (congrFun ht (pt s)).trans (Subtype.ext (hover s).symm)) 0 ht0
  have h := congrArg (fun q : Metric.sphere (0 : ℍ[ℝ]) 1 => (q : ℍ[ℝ]).re)
    (congrFun heq (2 * Real.pi))
  have hper : pt (2 * Real.pi) = pt 0 := by simp [pt]
  simp only [hper, ht0] at h
  simp only [half, (hq (2 * Real.pi)).1, (hq 0).1] at h
  rw [show 2 * Real.pi / 2 = Real.pi by ring, Real.cos_pi, zero_div, Real.cos_zero] at h
  norm_num at h

/-- The point `(X / 8, 1/2 + Y / 8)` of either circle over the middle of the last two
directions. -/
def circlePoint (X Y : ℝ) : HigherBord.Total 1 3 0 :=
  (fun _ => X / 8, ![1 / 2 + Y / 8, 1 / 2, 1 / 2], ExtSimplex.vertex 0)

/-- The non-bounding circle makes a full turn against the bounding one: no continuous field of
rotations of three-space on the disc has, on the unit circle, first two rows that turn the frame
coordinates on the bounding circle into those on the non-bounding circle, the components along the
circle and along `t₁` being scaled by the positive numbers `1/8` and `1/16`.  So the non-bounding
framing is not homotopic to the bounding one and does not extend over the disc. -/
theorem nonBoundingCircle_not_extends :
    ¬ ∃ G : ℂ → ℍ[ℝ] × ℍ[ℝ], Continuous G ∧ (∀ z, (G z).1 * (G z).1 = -1 ∧
        (G z).2 * (G z).2 = -1 ∧ (G z).1 * (G z).2 = -((G z).2 * (G z).1)) ∧
      ∀ X Y : ℝ, X ^ 2 + Y ^ 2 = 1 → ∀ (u : (Fin 1 → ℝ) × (Fin 3 → ℝ))
        (v w : EuclideanSpace ℝ (Fin 3)),
        (((circlePoint X Y).toInf, (extendZero 1 u.1, u.2)),
          (⟨PUnit.unit, v⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3))))) ∈ boundingCircle.1.2 0 →
        (((circlePoint X Y).toInf, (extendZero 1 u.1, u.2)),
          (⟨PUnit.unit, w⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3))))) ∈ nonBoundingCircle.1.2 0 →
          w 0 / 8 = (G ⟨X, Y⟩).1.imI * v 0 + (G ⟨X, Y⟩).1.imJ * v 1 + (G ⟨X, Y⟩).1.imK * v 2 ∧
            w 1 / 16 =
              (G ⟨X, Y⟩).2.imI * v 0 + (G ⟨X, Y⟩).2.imJ * v 1 + (G ⟨X, Y⟩).2.imK * v 2 := by
  rintro ⟨G, hG, hmem, hrel⟩
  refine rotation_not_extends ⟨G, hG, hmem, fun X Y h => ?_⟩
  have key : ∀ a b c : ℝ,
      Y * a - X * b = (G ⟨X, Y⟩).1.imI * a + (G ⟨X, Y⟩).1.imJ * b + (G ⟨X, Y⟩).1.imK * c ∧
      X * a + Y * b = (G ⟨X, Y⟩).2.imI * a + (G ⟨X, Y⟩).2.imJ * b + (G ⟨X, Y⟩).2.imK * c := by
    intro a b c
    obtain ⟨hc, hbox⟩ : circlePoint X Y ∈ planarGraph circleIntervals circleHeight :=
      (mem_slice_iff (X / 8) (1 / 2 + Y / 8)).2 (by linear_combination h / 64)
    let u : (Fin 1 → ℝ) × (Fin 3 → ℝ) :=
      (fun _ => a, ![b, 128 * (X / 8 * a + (1 / 2 + Y / 8 - 1 / 2) * b), c])
    obtain ⟨h0, h1⟩ := hrel X Y h u (WithLp.toLp 2 ![a, b, c]) _
      ((mem_boundingCircle_iff _).2 ⟨circlePoint X Y, u, ⟨hc, hbox⟩, rfl, rfl⟩)
      ((mem_nonBoundingCircle_iff _).2 ⟨circlePoint X Y, u, ⟨hc, hbox⟩, rfl, rfl⟩)
    refine ⟨Eq.trans ?_ h0, Eq.trans ?_ h1⟩
    · show _ = ((1 / 2 + Y / 8 - 1 / 2) * a - X / 8 * b) /
          ((X / 8) ^ 2 + (1 / 2 + Y / 8 - 1 / 2) ^ 2) / 8
      rw [show (X / 8) ^ 2 + (1 / 2 + Y / 8 - 1 / 2) ^ 2 = 1 / 64 by linear_combination h / 64]
      ring
    · show _ = 128 * (X / 8 * a + (1 / 2 + Y / 8 - 1 / 2) * b) / 16
      ring
  have hre : ∀ q : ℍ[ℝ], q * q = -1 → q.re = 0 := fun q hq => by
    have e0 := congrArg QuaternionAlgebra.re hq
    have e1 := congrArg QuaternionAlgebra.imI hq
    have e2 := congrArg QuaternionAlgebra.imJ hq
    have e3 := congrArg QuaternionAlgebra.imK hq
    simp at e0 e1 e2 e3
    by_contra hn
    have f1 : q.imI = 0 := mul_left_cancel₀ hn (by linarith)
    have f2 : q.imJ = 0 := mul_left_cancel₀ hn (by linarith)
    have f3 : q.imK = 0 := mul_left_cancel₀ hn (by linarith)
    rw [f1, f2, f3] at e0
    nlinarith [mul_self_pos.2 hn]
  obtain ⟨hsq, hsq', -⟩ := hmem ⟨X, Y⟩
  obtain ⟨a1, b1⟩ := key 1 0 0
  obtain ⟨a2, b2⟩ := key 0 1 0
  obtain ⟨a3, b3⟩ := key 0 0 1
  exact Prod.ext
    (QuaternionAlgebra.ext (hre _ hsq) (show _ = Y by linarith) (show _ = -X by linarith)
      (show _ = 0 by linarith))
    (QuaternionAlgebra.ext (hre _ hsq') (show _ = X by linarith) (show _ = Y by linarith)
      (show _ = 0 by linarith))

/-- Over the unit circle the frame of the non-bounding circle is that of the bounding one turned
by the rotation `(Y, -X, 0; X, Y, 0; 0, 0, 1)`, of determinant `1`, after scaling the first two
coordinates by `1/8` and `1/16`; both circles have a triple over every vector of `ℝ³`. -/
theorem circles_relative_frame (X Y : ℝ) (h : X ^ 2 + Y ^ 2 = 1) :
    (∀ a b c : ℝ, ∃ (u : (Fin 1 → ℝ) × (Fin 3 → ℝ)) (v w : EuclideanSpace ℝ (Fin 3)),
      (v 0 = a ∧ v 1 = b ∧ v 2 = c) ∧
        (((circlePoint X Y).toInf, (extendZero 1 u.1, u.2)),
          (⟨PUnit.unit, v⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3))))) ∈ boundingCircle.1.2 0 ∧
        (((circlePoint X Y).toInf, (extendZero 1 u.1, u.2)),
          (⟨PUnit.unit, w⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3))))) ∈ nonBoundingCircle.1.2 0) ∧
    ∀ (u : (Fin 1 → ℝ) × (Fin 3 → ℝ)) (v w : EuclideanSpace ℝ (Fin 3)),
      (((circlePoint X Y).toInf, (extendZero 1 u.1, u.2)),
        (⟨PUnit.unit, v⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3))))) ∈ boundingCircle.1.2 0 →
      (((circlePoint X Y).toInf, (extendZero 1 u.1, u.2)),
        (⟨PUnit.unit, w⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3))))) ∈ nonBoundingCircle.1.2 0 →
        w 0 / 8 = Y * v 0 - X * v 1 ∧ w 1 / 16 = X * v 0 + Y * v 1 ∧ w 2 = v 2 := by
  refine ⟨fun a b c => ?_, fun u v w hv hw => ?_⟩
  · let u : (Fin 1 → ℝ) × (Fin 3 → ℝ) :=
      (fun _ => a, ![b, 128 * (X / 8 * a + (1 / 2 + Y / 8 - 1 / 2) * b), c])
    obtain ⟨hc, hbox⟩ : circlePoint X Y ∈ planarGraph circleIntervals circleHeight :=
      (mem_slice_iff (X / 8) (1 / 2 + Y / 8)).2 (by linear_combination h / 64)
    exact ⟨u, _, _, ⟨rfl, rfl, rfl⟩,
      (mem_boundingCircle_iff _).2 ⟨circlePoint X Y, u, ⟨hc, hbox⟩, rfl, rfl⟩,
      (mem_nonBoundingCircle_iff _).2 ⟨circlePoint X Y, u, ⟨hc, hbox⟩, rfl, rfl⟩⟩
  · obtain ⟨x, t, -, -, he⟩ := (mem_boundingCircle_iff _).1 hv
    obtain ⟨x', t', -, ht', he'⟩ := (mem_nonBoundingCircle_iff _).1 hw
    have hext : ∀ f g : Fin 1 → ℝ, extendZero 1 f = extendZero 1 g → f 0 = g 0 := fun f g e => by
      simpa [extendZero] using congrFun e 0
    have t1 : u.1 0 = t.1 0 := hext _ _ (congrArg (fun z => z.1.2.1) he)
    have t2 : u.2 = t.2 := congrArg (fun z => z.1.2.2) he
    have t1' : u.1 0 = t'.1 0 := hext _ _ (congrArg (fun z => z.1.2.1) he')
    have t2' : u.2 = t'.2 := congrArg (fun z => z.1.2.2) he'
    have x1 : X / 8 = x'.1 0 := hext _ _ (congrArg (fun z => z.1.1.1) he')
    have x2 : 1 / 2 + Y / 8 = x'.2.1 0 := congrArg (fun z => z.1.1.2.1 0) he'
    have hv' : v = WithLp.toLp 2 ![t.1 0, t.2 0, t.2 2] :=
      congrArg (fun z : GraphInf (EuclideanSpace ℝ (Fin 3))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3))) 3 0 =>
          (show EuclideanSpace ℝ (Fin 3) from z.2.2)) he
    have hw' := congrArg (fun z : GraphInf (EuclideanSpace ℝ (Fin 3))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3))) 3 0 =>
        (show EuclideanSpace ℝ (Fin 3) from z.2.2)) he'
    change w = _ at hw'
    rw [hv', hw']
    rw [← t1', ← t2', ← x1, ← x2] at ht' ⊢
    rw [← t1, ← t2]
    refine ⟨?_, ?_, rfl⟩
    · show ((1 / 2 + Y / 8 - 1 / 2) * u.1 0 - X / 8 * u.2 0) /
          ((X / 8) ^ 2 + (1 / 2 + Y / 8 - 1 / 2) ^ 2) / 8 = Y * u.1 0 - X * u.2 0
      rw [show (X / 8) ^ 2 + (1 / 2 + Y / 8 - 1 / 2) ^ 2 = 1 / 64 by linear_combination h / 64]
      ring
    · show u.2 1 / 16 = X * u.1 0 + Y * u.2 0
      rw [← ht']
      ring

/-- The same for the two objects of the loop space: the cell under the non-bounding one makes a
full turn against the cell under the bounding one. -/
theorem nonBoundingCircleLoop_not_extends
    (q q' : (((PBordFrGamma 3 3).obj (1 : ℕ)).obj (op arrowLevel)) _⦋0⦌)
    (hq : (iteratedLooping.toCell 1 ((framedBordThree.{u}).obj (1 : ℕ))
        (gammaBase framedBordThree.{u} emptyBordBase (1 : ℕ)) (zeroIndex 2)).app (op ⦋0⦌)
        boundingCircleLoop = ULift.up q)
    (hq' : (iteratedLooping.toCell 1 ((framedBordThree.{u}).obj (1 : ℕ))
        (gammaBase framedBordThree.{u} emptyBordBase (1 : ℕ)) (zeroIndex 2)).app (op ⦋0⦌)
        nonBoundingCircleLoop = ULift.up q') :
    ¬ ∃ G : ℂ → ℍ[ℝ] × ℍ[ℝ], Continuous G ∧ (∀ z, (G z).1 * (G z).1 = -1 ∧
        (G z).2 * (G z).2 = -1 ∧ (G z).1 * (G z).2 = -((G z).2 * (G z).1)) ∧
      ∀ X Y : ℝ, X ^ 2 + Y ^ 2 = 1 → ∀ (u : (Fin 1 → ℝ) × (Fin 3 → ℝ))
        (v w : EuclideanSpace ℝ (Fin 3)),
        (((circlePoint X Y).toInf, (extendZero 1 u.1, u.2)),
          (⟨PUnit.unit, v⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3))))) ∈ q.1.2 0 →
        (((circlePoint X Y).toInf, (extendZero 1 u.1, u.2)),
          (⟨PUnit.unit, w⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3))))) ∈ q'.1.2 0 →
          w 0 / 8 = (G ⟨X, Y⟩).1.imI * v 0 + (G ⟨X, Y⟩).1.imJ * v 1 + (G ⟨X, Y⟩).1.imK * v 2 ∧
            w 1 / 16 =
              (G ⟨X, Y⟩).2.imI * v 0 + (G ⟨X, Y⟩).2.imJ * v 1 + (G ⟨X, Y⟩).2.imK * v 2 := by
  obtain rfl : q = boundingCircle :=
    ULift.up_injective (hq.symm.trans toCell_boundingCircleLoop)
  obtain rfl : q' = nonBoundingCircle :=
    ULift.up_injective (hq'.symm.trans toCell_nonBoundingCircleLoop)
  exact nonBoundingCircle_not_extends

end Rotation

end

end HigherFusion.FramedCircleSanity
