/-
Tests for the unreduced singular instanton homology of a classical link, with the marking point
at infinity.
-/
import Canon.InstantonFloer.Classical
import Canon.InstantonFloer.Meridian.Sanity
import Canon.InstantonFloer.Natural.Sanity
import Canon.Lemmas.InstantonFloer.InfinityBall
import Canon.Lemmas.Knot.SeifertDisc

/-!
# Tests for `SingularInstanton.classicalUnreducedHomology`

* The 3-sphere is `ℝ³ ∪ {∞}`: the marking point is the pole `(0, 0, 0, 1)`, it is the one point
  of the sphere that is not a point of `ℝ³`, the one point outside Mathlib's stereographic chart
  from that pole, and the limit of the points of `ℝ³` whose norm tends to infinity.  A classical
  link does not pass through it.
* Every classical link has a ball at infinity: the point `∞` together with the points of `ℝ³`
  outside a large ball; two radii give balls that differ by a dilation of the parameter.  For the
  unknot and the radius `2`, the circle `U` in that ball is the circle of radius `8` around the
  origin in the plane of the unknot, the second circle of the Hopf link passes through
  `(4, 0, 0)`, and the arc is the segment from `(8, 0, 0)` to `(4, 0, 0)`.
* The group of a classical link is the unreduced group of the link in the 3-sphere for the same
  ball, and the reduced group of `K ⊔ U` with the basepoint on `U`; it is zero without critical
  points and the chain group when the differential is zero.
* The marking point of a ball at infinity is no point of `ℝ³`, while the circle `U` lies in
  `ℝ³`.  A ball of `ℝ³` that misses the link, seen in the 3-sphere, misses the link and is not at
  infinity: so the ball of radius `1/2` inside the unknot.  Nor is a ball around `∞` whose circle
  `U` passes through `∞`.
-/

namespace SingularInstanton

namespace ClassicalSanity

open scoped Manifold
open Metric classicalUnreducedHomology

/-! ### The 3-sphere is `ℝ³ ∪ {∞}` -/

/-- The marking point is the pole `(0, 0, 0, 1)`. -/
theorem markingPoint_coe :
    (markingPoint : EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, 0, 1] := by
  ext i
  fin_cases i <;> simp [markingPoint]

/-- No point of `ℝ³` is the marking point. -/
theorem stereoInv_ne_markingPoint (x : EuclideanSpace ℝ (Fin 3)) :
    Knot.stereoInv x ≠ markingPoint := fun h =>
  Knot.stereoInv_ne_pole x (congrArg Subtype.val h)

/-- `S³ = ℝ³ ∪ {∞}`: the points of `ℝ³` are all the points of the 3-sphere but the marking
point. -/
theorem range_stereoInv :
    Set.range Knot.stereoInv = {markingPoint}ᶜ := by
  rw [Knot.range_stereoInv]
  ext y
  have hy : ‖(y : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 1 := by simp
  rw [Knot.norm_sq_eq_sum_four] at hy
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff, not_iff_not]
  constructor
  · intro h
    apply Subtype.ext
    rw [markingPoint_coe]
    have h0 : (y : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by nlinarith
    have h1 : (y : EuclideanSpace ℝ (Fin 4)) 1 = 0 := by nlinarith
    have h2 : (y : EuclideanSpace ℝ (Fin 4)) 2 = 0 := by nlinarith
    ext i
    fin_cases i <;> simp [h0, h1, h2, h]
  · rintro rfl
    rw [markingPoint_coe]
    simp

/-- A point of the 3-sphere other than the marking point is a point of `ℝ³`, and of one
only. -/
theorem existsUnique_stereoInv_eq {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : y ≠ markingPoint) : ∃! x, Knot.stereoInv x = y := by
  have h : y ∈ Set.range Knot.stereoInv := by
    rw [range_stereoInv]
    exact hy
  obtain ⟨x, rfl⟩ := h
  exact ⟨x, rfl, fun x' h' => Knot.stereoInv_injective h'⟩

/-- The square of the distance in `ℝ⁴` from a point `x` of `ℝ³` to the marking point is
`4 / (‖x‖² + 1)`: the points far from the origin are close to it. -/
theorem norm_stereoInv_sub_markingPoint_sq (x : EuclideanSpace ℝ (Fin 3)) :
    ‖(Knot.stereoInv x : EuclideanSpace ℝ (Fin 4)) - markingPoint‖ ^ 2 =
      4 / (‖x‖ ^ 2 + 1) :=
  norm_stereoInv_sub_pole_sq x

/-- The marking point is the point at infinity of `ℝ³`: the points of `ℝ³` tend to it as their
norm tends to infinity. -/
theorem tendsto_stereoInv_cobounded :
    Filter.Tendsto Knot.stereoInv (Bornology.cobounded (EuclideanSpace ℝ (Fin 3)))
      (nhds markingPoint) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h : ∀ x, dist (Knot.stereoInv x) markingPoint =
      Real.sqrt (4 / (‖x‖ ^ 2 + 1)) := by
    intro x
    rw [Subtype.dist_eq, dist_eq_norm, ← norm_stereoInv_sub_markingPoint_sq x,
      Real.sqrt_sq (norm_nonneg _)]
  simp only [h]
  have h1 : Filter.Tendsto (fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖)
      (Bornology.cobounded (EuclideanSpace ℝ (Fin 3))) Filter.atTop :=
    tendsto_norm_cobounded_atTop
  have h2 : Filter.Tendsto (fun r : ℝ => Real.sqrt (4 / (r ^ 2 + 1))) Filter.atTop (nhds 0) := by
    have h3 : Filter.Tendsto (fun r : ℝ => 4 / (r ^ 2 + 1)) Filter.atTop (nhds 0) :=
      Filter.Tendsto.div_atTop tendsto_const_nhds
        (Filter.tendsto_atTop_add_const_right _ _ (Filter.tendsto_pow_atTop two_ne_zero))
    have h4 := (Real.continuous_sqrt.tendsto 0).comp h3
    rwa [Real.sqrt_zero] at h4
  exact h2.comp h1

/-- The marking point is the one point of the 3-sphere outside the domain of Mathlib's
stereographic chart from the pole `(0, 0, 0, 1)`. -/
theorem stereographic_source
    (hv : ‖(EuclideanSpace.single 3 1 : EuclideanSpace ℝ (Fin 4))‖ = 1) :
    (stereographic hv).source = {markingPoint}ᶜ :=
  rfl

/-- The origin of `ℝ³` is the point of the 3-sphere opposite to the marking point. -/
theorem stereoInv_zero_eq_neg :
    (Knot.stereoInv 0 : EuclideanSpace ℝ (Fin 4)) = -markingPoint := by
  rw [Knot.stereoInv_zero, markingPoint_coe]
  ext i
  fin_cases i <;> simp

variable {n : ℕ} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- A classical link does not pass through the marking point. -/
theorem toSphere_ne_markingPoint (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (i : Fin n) (t : ℝ) : K.toSphere i t ≠ markingPoint :=
  stereoInv_ne_markingPoint (K i t)

/-! ### Balls at infinity -/

/-- The ball at infinity of a classical link `K` that lies inside the ball of radius `R` of
`ℝ³`: the point `∞` together with the points of `ℝ³` of norm at least `R`. -/
noncomputable def outerBall (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (R : ℝ)
    (hR : 0 < R) (hK : ∀ i t, ‖K i t‖ < R) : {B : HopfBall K.toSphere // IsAtInfinity B} :=
  ⟨farBall K R hR hK, Subtype.ext (farBall_zero K R hR hK)⟩

/-- Every classical link has a ball at infinity. -/
theorem nonempty_isAtInfinity (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    Nonempty {B : HopfBall K.toSphere // IsAtInfinity B} := by
  obtain ⟨R, hR, hK⟩ := exists_norm_lt K
  exact ⟨outerBall K R hR hK⟩

/-- The centre of the ball `outerBall K R` is the marking point. -/
theorem outerBall_zero (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (R : ℝ)
    (hR : 0 < R) (hK : ∀ i t, ‖K i t‖ < R) :
    (outerBall K R hR hK).1 0 = markingPoint :=
  (outerBall K R hR hK).2

/-- Away from its centre the ball `outerBall K R` is the inversion of `ℝ³` in the sphere of
radius `√R` around the origin: its points are `∞` and the points of `ℝ³` of norm at least `R`. -/
theorem outerBall_apply (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (R : ℝ)
    (hR : 0 < R) (hK : ∀ i t, ‖K i t‖ < R) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ≠ 0) :
    (outerBall K R hR hK).1 p = Knot.stereoInv ((R / ‖p‖ ^ 2) • p) :=
  farBall_apply K R hR hK hp

/-- The balls at infinity outside two radii are reparametrizations of each other by a dilation:
the ball of radius `R'` at `p` is the ball of radius `R` at `(R / R') • p`.  So the radius
changes neither the centre nor the directions of the plane and of the vector at the centre. -/
theorem outerBall_smul (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (R R' : ℝ)
    (hR : 0 < R) (hR' : 0 < R') (hK : ∀ i t, ‖K i t‖ < R) (hK' : ∀ i t, ‖K i t‖ < R')
    (p : EuclideanSpace ℝ (Fin 3)) :
    (outerBall K R' hR' hK').1 p = (outerBall K R hR hK).1 ((R / R') • p) := by
  show farMap R' 0 p = farMap R 0 ((R / R') • p)
  simp only [farMap, sub_zero, smul_smul]
  congr 2
  field_simp

/-- In the ball `outerBall K R` the circle `U` is the circle of radius `4R` around the origin
in the plane `z = 0` of `ℝ³`. -/
theorem outerBall_link_circle (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (R : ℝ)
    (hR : 0 < R) (hK : ∀ i t, ‖K i t‖ < R) (θ : ℝ) :
    (outerBall K R hR hK).1.arcLink.link (Fin.last n).castSucc θ =
      Knot.stereoInv !₂[4 * R * Real.cos θ, 4 * R * Real.sin θ, 0] := by
  rw [HopfBall.arcLink_link_castSucc_last]
  exact farBall_ballCircle K R hR hK θ

/-- In the ball `outerBall K R` the arc runs along the first axis of `ℝ³`, from `(4R, 0, 0)` on
`U` to `(2R, 0, 0)`. -/
theorem outerBall_arc (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (R : ℝ)
    (hR : 0 < R) (hK : ∀ i t, ‖K i t‖ < R) {s : ℝ} (hs : 0 ≤ s) :
    (outerBall K R hR hK).1.arcLink.arc s = Knot.stereoInv !₂[4 * R / (1 + s), 0, 0] := by
  rw [HopfBall.arcLink_arc]
  exact farBall_ballDisk K R hR hK hs

/-- The link `K` itself is kept in the link `K ⊔ H` of a ball at infinity. -/
theorem arcLink_link_classical (B : {B : HopfBall K.toSphere // IsAtInfinity B}) (j : Fin n)
    (s : ℝ) : B.1.arcLink.link j.castSucc.castSucc s = Knot.stereoInv (K j s) :=
  HopfBall.arcLink_link_castSucc_castSucc B.1 j s

/-- The unknot, the unit circle of the plane `z = 0`, lies inside the ball of radius `2`. -/
theorem norm_unknot_lt_two (i : Fin 1) (t : ℝ) : ‖Knot.unknot i t‖ < 2 := by
  have h : Knot.unknot i t = Knot.unknotCurve t := rfl
  rw [h, Knot.norm_unknotCurve]
  norm_num

/-- The ball at infinity of the unknot outside the ball of radius `2` of `ℝ³`. -/
noncomputable def unknotBall : {B : HopfBall Knot.unknot.toSphere // IsAtInfinity B} :=
  outerBall Knot.unknot 2 two_pos norm_unknot_lt_two

/-- The first component of the link of the ball `unknotBall` is the unknot. -/
theorem unknotBall_link_unknot (θ : ℝ) :
    unknotBall.1.arcLink.link (0 : Fin 1).castSucc.castSucc θ =
      Knot.stereoInv !₂[Real.cos θ, Real.sin θ, 0] :=
  arcLink_link_classical unknotBall 0 θ

/-- The circle `U` of the ball `unknotBall` is the circle of radius `8` in the plane of the
unknot, around it. -/
theorem unknotBall_link_circle (θ : ℝ) :
    unknotBall.1.arcLink.link (Fin.last 1).castSucc θ =
      Knot.stereoInv !₂[8 * Real.cos θ, 8 * Real.sin θ, 0] := by
  have h := outerBall_link_circle Knot.unknot 2 two_pos norm_unknot_lt_two θ
  norm_num at h
  exact h

/-- The second circle of the Hopf link of the ball `unknotBall` passes through `(4, 0, 0)`. -/
theorem unknotBall_link_last_zero :
    unknotBall.1.arcLink.link (Fin.last 2) 0 = Knot.stereoInv !₂[4, 0, 0] := by
  have h := outerBall_arc Knot.unknot 2 two_pos norm_unknot_lt_two (s := 1) zero_le_one
  rw [HopfBall.arcLink_arc] at h
  norm_num at h
  rw [HopfBall.arcLink_link_last]
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  exact h

/-- The arc of the ball `unknotBall` is the segment from `(8, 0, 0)` to `(4, 0, 0)`. -/
theorem unknotBall_arc {s : ℝ} (hs : 0 ≤ s) :
    unknotBall.1.arcLink.arc s = Knot.stereoInv !₂[8 / (1 + s), 0, 0] := by
  have h := outerBall_arc Knot.unknot 2 two_pos norm_unknot_lt_two hs
  norm_num at h
  exact h

/-! ### The group -/

section Group

variable {A₀ : Form} (B : {B : HopfBall K.toSphere // IsAtInfinity B})
  (a : AuxData B.1.arcLink A₀) (J : TangentField B.1.arcLink.link)

/-- The group of a classical link is the unreduced group of the link in the 3-sphere, formed
with the same ball, the same auxiliary data and the same vector field. -/
theorem classicalUnreducedHomology_eq_unreducedHomology :
    classicalUnreducedHomology B a J = unreducedHomology B.1 a J :=
  rfl

/-- The group of a classical link `K` is the reduced group of `K ⊔ U`, for the meridian disk of
`U` in the ball at infinity, with the basepoint on `U`. -/
theorem classicalUnreducedHomology_eq_reducedHomology :
    classicalUnreducedHomology B a J = reducedHomology B.1.meridianDisk a J :=
  rfl

/-- Without critical points the group of a classical link is the zero group. -/
theorem subsingleton_classicalUnreducedHomology
    (h : criticalSet B.1.arcLink.complement a.tame.metric A₀ a.tame.perturbation = ∅) :
    Subsingleton (classicalUnreducedHomology B a J) :=
  NaturalSanity.subsingleton_unreducedHomology B.1 a J h

/-- When the differential is zero, the group of a classical link is the chain group of the
complex of `K ⊔ H`. -/
theorem nonempty_classicalUnreducedHomology_equiv_chain
    (h : floerDifferential a J = 0) :
    Nonempty (classicalUnreducedHomology B a J ≃+ FloerChain a J) :=
  NaturalSanity.nonempty_unreducedHomology_equiv_chain B.1 a J h

/-- The group of a classical link does not change when the vector field is multiplied by a
positive constant. -/
theorem classicalUnreducedHomology_scale (r : ℝ) (hr : 0 < r) :
    classicalUnreducedHomology B a (TangentFieldSanity.scale J r hr.ne') =
      classicalUnreducedHomology B a J :=
  NaturalSanity.unreducedHomology_scale B.1 a J r hr

end Group

/-! ### The position of the Hopf link -/

/-- The marking point of a ball at infinity is not a point of `ℝ³`. -/
theorem apply_zero_ne_stereoInv (B : HopfBall K.toSphere) (hB : IsAtInfinity B)
    (x : EuclideanSpace ℝ (Fin 3)) : B 0 ≠ Knot.stereoInv x := by
  rw [show B 0 = markingPoint from hB]
  exact (stereoInv_ne_markingPoint x).symm

/-- The circle `U` of a ball at infinity does not pass through the marking point. -/
theorem apply_ballCircle_ne_markingPoint (B : HopfBall K.toSphere) (hB : IsAtInfinity B)
    (θ : ℝ) : B (ballCircle θ) ≠ markingPoint := by
  intro h
  have h0 : ballCircle θ = 0 :=
    B.injOn (mem_closedBall_zero_iff.2 (norm_ballCircle θ))
      (mem_closedBall_zero_iff.2 (by simp))
      (h.trans (show B 0 = markingPoint from hB).symm)
  have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0 ^ 2 + p 1 ^ 2) h0
  simp [ballCircle] at h1
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- The circle `U` of a ball at infinity lies in `ℝ³`. -/
theorem exists_apply_ballCircle_eq_stereoInv (B : HopfBall K.toSphere) (hB : IsAtInfinity B)
    (θ : ℝ) : ∃ x, B (ballCircle θ) = Knot.stereoInv x := by
  have h : B (ballCircle θ) ∈ Set.range Knot.stereoInv := by
    rw [range_stereoInv]
    exact apply_ballCircle_ne_markingPoint B hB θ
  obtain ⟨x, hx⟩ := h
  exact ⟨x, hx.symm⟩

/-- A ball of `ℝ³` that misses the classical link `K`, seen in the 3-sphere, is a ball that
misses `K` and is not at infinity: its marking point is a point of `ℝ³`. -/
theorem not_isAtInfinity_toSphere (B : HopfBall K) : ¬ IsAtInfinity B.toSphere := fun h =>
  apply_zero_ne_stereoInv B.toSphere h (B 0) (B.toSphere_apply 0)

/-- The unit ball of `ℝ³`, a ball of the 3-sphere away from the empty link, is not at
infinity: its marking point is the origin of `ℝ³`. -/
theorem not_isAtInfinity_stereoBall : ¬ IsAtInfinity stereoBall := fun h =>
  apply_zero_ne_stereoInv stereoBall h 0 (stereoBall_apply 0)

/-- The half of the 3-sphere around the marking point, parametrized so that the basepoint
`(1/4, 0, 0)` of the standard circle goes to the marking point: a ball away from the empty link
whose circle `U` passes through `∞`. -/
theorem emptyFarBall_ballCircle_zero :
    emptyFarBall 1 one_ne_zero (ballCircle 0) (ballCircle 0) =
      markingPoint :=
  Subtype.ext (emptyFarBall_self 1 one_ne_zero (ballCircle 0))

/-- That ball contains the point at infinity and is not at infinity: its marking point, the
centre, is a point of `ℝ³`. -/
theorem not_isAtInfinity_emptyFarBall :
    ¬ IsAtInfinity (emptyFarBall 1 one_ne_zero (ballCircle 0)) := by
  intro h
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ≠ ballCircle 0 := by
    intro e
    have e0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) e
    simp [ballCircle] at e0
  exact apply_zero_ne_stereoInv _ h _ (emptyFarBall_apply 1 one_ne_zero h0)

/-- The ball of radius `1/2` around the origin of `ℝ³`, which lies inside the unknot, is a ball
of the 3-sphere that misses the unknot and is not at infinity. -/
theorem not_isAtInfinity_halfBall : ¬ IsAtInfinity MeridianSanity.halfBall.toSphere :=
  not_isAtInfinity_toSphere MeridianSanity.halfBall

end ClassicalSanity

end SingularInstanton
