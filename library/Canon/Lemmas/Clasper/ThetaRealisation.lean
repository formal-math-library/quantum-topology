/-
Two Y-claspers in Euclidean space whose leaves are linked in three pairs.
-/
import Canon.Clasper.GraphRealisation
import Canon.Lemmas.Clasper.FlatY
import Canon.Lemmas.Clasper.GraphTransport
import Canon.Lemmas.Clasper.PlaneShear
import Canon.Lemmas.Clasper.LinkingBox
import Canon.Lemmas.Clasper.RadialTurn
import Canon.Lemmas.Clasper.StdTube
import Canon.Lemmas.Manifold.InverseDiffeomorph

/-!
# The theta graph, realised by two Y-claspers

Two copies of the flat Y-clasper are carried into `ℝ³` by global maps: the leaves are squeezed
about their centres and turned, the copies are rotated in opposite senses so that the centres of
the leaves at a slot are a unit apart, and the second copy is lifted to the height `x - C'` in the
coordinate `x` along each slot near its leaves, and to `-4` elsewhere.  The leaves at a slot are
then a Hopf link in a box around them, out of which each band runs flat in the half plane
`Clasper.hopfStub` of its circle.

* `Clasper.twistedTheta`: the theta graph whose edges join equal slots.
* `Clasper.thetaY v`: the two Y-claspers.
* `Clasper.isGraphRealisation_thetaY`: they realise the graph.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Clasper

/-- The theta graph whose edges join equal slots of its two vertices. -/
def twistedTheta : Jacobi.Diagram (Fin 2) Empty where
  pair := (show Function.Involutive (Sum.map (fun x : Fin 2 × Fin 3 => (x.1 + 1, x.2)) id :
      Jacobi.HalfEdge (Fin 2) Empty → Jacobi.HalfEdge (Fin 2) Empty) by
    intro x; revert x; decide).toPerm
  pair_pair := by decide
  pair_ne := by decide

/-- The tail of each edge is at the first vertex. -/
theorem mem_tailSlots_twistedTheta {h : Fin 2 × Fin 3} :
    h ∈ twistedTheta.tailSlots ↔ h.1 = 0 := by
  revert h; decide

namespace ThetaRealisation

open LeafSqueeze

/-- `conj ω_k`, applied to a point, gives its coordinates along slot `k`. -/
def slotCoord (k : Fin 3) (ζ : ℂ) : ℂ :=
  (starRingEnd ℂ) (slotDir k) * ζ

/-- The distance from the origin of the middle of the two centres of leaves at a slot. -/
def mid : ℝ := Real.sqrt (2679 / 100)

theorem mid_bounds : 5175 / 1000 < mid ∧ mid < 518 / 100 ∧ mid ^ 2 = 2679 / 100 := by
  refine ⟨?_, ?_, Real.sq_sqrt (by norm_num)⟩
  · rw [mid, Real.lt_sqrt (by norm_num)]; norm_num
  · rw [mid, Real.sqrt_lt' (by norm_num)]; norm_num

/-- The centre of the leaf at slot `k` of the flat Y-clasper. -/
def centre (k : Fin 3) : ℂ :=
  slotDir k * (26 / 5 : ℝ)

theorem slotDir_mul_slotCoord (k : Fin 3) (ζ : ℂ) : slotDir k * slotCoord k ζ = ζ := by
  rw [slotCoord, ← mul_assoc, Complex.mul_conj', norm_slotDir]; simp

theorem slotCoord_slotDir_mul (k : Fin 3) (ζ : ℂ) : slotCoord k (slotDir k * ζ) = ζ := by
  rw [slotCoord, ← mul_assoc, Complex.conj_mul', norm_slotDir]; simp

/-- The coordinate along another slot is small for a point in the sector of a slot. -/
theorem slotCoord_re_le {j k : Fin 3} (h : j ≠ k) (z : ℂ) :
    (slotCoord k (slotDir j * z)).re ≤ -z.re / 2 + 7 / 8 * |z.im| := by
  have hs : Real.sqrt 3 / 2 ≤ 7 / 8 := by
    have : Real.sqrt 3 ≤ 7 / 4 := by rw [Real.sqrt_le_left] <;> norm_num
    linarith
  have key : (slotCoord k (slotDir j * z)).re = -z.re / 2 + Real.sqrt 3 / 2 * z.im ∨
      (slotCoord k (slotDir j * z)).re = -z.re / 2 - Real.sqrt 3 / 2 * z.im := by
    have hj : (starRingEnd ℂ) (slotDir j) * slotDir j = 1 := by
      rw [Complex.conj_mul', norm_slotDir]; simp
    rcases slotDir_eq_mul_of_ne h with e | e
    · left
      rw [slotCoord, e, map_mul, mul_mul_mul_comm, hj, one_mul]
      simp; ring
    · right
      rw [slotCoord, e, map_mul, mul_mul_mul_comm, hj, one_mul]
      simp; ring
  have h1' : Real.sqrt 3 / 2 * z.im ≤ 7 / 8 * |z.im| ∧
      -(Real.sqrt 3 / 2 * z.im) ≤ 7 / 8 * |z.im| := by
    have hb : |Real.sqrt 3 / 2 * z.im| ≤ 7 / 8 * |z.im| := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.sqrt 3 / 2)]
      exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)
    exact ⟨(le_abs_self _).trans hb, (neg_le_abs _).trans hb⟩
  rcases key with e | e <;> rw [e] <;> linarith [h1'.1, h1'.2]

theorem re_centre {j k : Fin 3} (h : j ≠ k) : (slotCoord k (centre j)).re ≤ -13 / 5 := by
  refine (slotCoord_re_le h _).trans ?_
  simp; norm_num

theorem norm_sub_centre {j : Fin 3} {k : Fin 3} (h : j ≠ k) (ζ : ℂ) :
    (slotCoord k ζ).re + 13 / 5 ≤ ‖ζ - centre j‖ := by
  have h1 := re_centre h
  have h2 : (slotCoord k ζ).re - (slotCoord k (centre j)).re ≤ ‖ζ - centre j‖ := by
    rw [← Complex.sub_re]
    refine (Complex.re_le_norm _).trans (le_of_eq ?_)
    rw [slotCoord, slotCoord, ← mul_sub, norm_mul, RCLike.norm_conj, norm_slotDir, one_mul]
  linarith

theorem norm_sub_centre_self (k : Fin 3) (z : ℂ) :
    ‖slotDir k * z - centre k‖ = ‖z - (26 / 5 : ℝ)‖ := by
  rw [centre, ← mul_sub, norm_mul, norm_slotDir, one_mul]

theorem seven_le_dist_centre {j k : Fin 3} (h : j ≠ k) : 7 ≤ ‖centre k - centre j‖ := by
  have h' := norm_sub_centre h (centre k)
  have e : (slotCoord k (centre k)).re = 26 / 5 := by
    rw [centre, slotCoord_slotDir_mul, Complex.ofReal_re]
  linarith

/-- The squeeze about the three centres, with a turn by `α`. -/
def planar (α : ℝ) (ζ : ℂ) : ℂ :=
  ζ + ∑ k : Fin 3, (radialTurn α (ζ - centre k) - (ζ - centre k))

theorem planar_eq {α : ℝ} {ζ : ℂ} (k : Fin 3)
    (h : ∀ j ≠ k, 16 / 5 ≤ ‖ζ - centre j‖) :
    planar α ζ = centre k + radialTurn α (ζ - centre k) := by
  rw [planar, Finset.sum_eq_single k]
  · ring
  · exact fun j _ hj => by rw [radialTurn_eq_self α (h j hj), sub_self]
  · simp

theorem far_of_near {ζ : ℂ} {k : Fin 3} (h : ‖ζ - centre k‖ < 7 / 2) :
    ∀ j ≠ k, 16 / 5 ≤ ‖ζ - centre j‖ := fun j hj => by
  have := seven_le_dist_centre hj
  have := norm_sub_le_norm_sub_add_norm_sub (centre k) ζ (centre j)
  rw [norm_sub_rev (centre k) ζ] at this
  linarith

theorem planar_eq_self {α : ℝ} {ζ : ℂ} (h : ∀ j, 16 / 5 ≤ ‖ζ - centre j‖) : planar α ζ = ζ := by
  rw [planar, Finset.sum_eq_zero, add_zero]
  exact fun j _ => by rw [radialTurn_eq_self α (h j), sub_self]

theorem contDiff_planar (α : ℝ) : ContDiff ℝ ∞ (planar α) :=
  contDiff_id.add (ContDiff.sum fun _ _ =>
    ((contDiff_radialTurn α).comp (contDiff_id.sub contDiff_const)).sub
      (contDiff_id.sub contDiff_const))

theorem injective_planar (α : ℝ) : Function.Injective (planar α) := by
  have img : ∀ ζ k, ‖ζ - centre k‖ < 16 / 5 → ‖planar α ζ - centre k‖ < 16 / 5 := fun ζ k hk => by
    rw [planar_eq k (far_of_near (by linarith)), add_sub_cancel_left]
    exact radialTurn_norm_lt α hk
  intro ζ ζ' h
  by_cases hζ : ∃ k, ‖ζ - centre k‖ < 16 / 5
  · obtain ⟨k, hk⟩ := hζ
    by_cases hζ' : ‖ζ' - centre k‖ < 16 / 5
    · rw [planar_eq k (far_of_near (by linarith)), planar_eq k (far_of_near (by linarith))] at h
      exact sub_left_injective (injective_radialTurn α (add_left_cancel h))
    · exfalso
      have h1 := img ζ k hk
      rw [h] at h1
      by_cases hj : ∃ j, ‖ζ' - centre j‖ < 16 / 5
      · obtain ⟨j, hj⟩ := hj
        have h2 := far_of_near (ζ := planar α ζ') (k := j) (by linarith [img ζ' j hj]) k
          (fun e => hζ' (e ▸ hj))
        linarith
      · push Not at hj
        rw [planar_eq_self hj] at h1
        exact hζ' h1
  · push Not at hζ
    rw [planar_eq_self hζ] at h
    by_cases hζ' : ∃ k, ‖ζ' - centre k‖ < 16 / 5
    · obtain ⟨k, hk⟩ := hζ'
      have h1 := img ζ' k hk
      rw [← h] at h1
      exact absurd h1 (not_lt.2 (hζ k))
    · push Not at hζ'
      rw [planar_eq_self hζ'] at h
      exact h

theorem det_fderiv_planar_pos (α : ℝ) (ζ : ℂ) : 0 < (fderiv ℝ (planar α) ζ).det := by
  by_cases hζ : ∃ k, ‖ζ - centre k‖ < 7 / 2
  · obtain ⟨k, hk⟩ := hζ
    have hev : planar α =ᶠ[𝓝 ζ] fun z => centre k + radialTurn α (z - centre k) := by
      have : ∀ᶠ z in 𝓝 ζ, ‖z - centre k‖ < 7 / 2 :=
        (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds hk
      filter_upwards [this] with z hz using planar_eq k (far_of_near hz)
    have hd : HasFDerivAt (fun z => centre k + radialTurn α (z - centre k))
        (fderiv ℝ (radialTurn α) (ζ - centre k)) ζ := by
      have h1 := ((contDiff_radialTurn α).differentiable (by simp) (ζ - centre k)).hasFDerivAt.comp
        ζ ((hasFDerivAt_id ζ).sub_const (centre k))
      simpa [Function.comp_def] using h1.const_add (centre k)
    rw [hev.fderiv_eq, hd.fderiv]
    exact det_fderiv_radialTurn_pos α _
  · push Not at hζ
    have hev : planar α =ᶠ[𝓝 ζ] id := by
      have : ∀ᶠ z in 𝓝 ζ, ∀ j, 16 / 5 < ‖z - centre j‖ := eventually_all.2 fun j =>
        (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds
          (lt_of_lt_of_le (by norm_num) (hζ j) : (16 / 5 : ℝ) < ‖ζ - centre j‖)
      filter_upwards [this] with z hz using planar_eq_self fun j => (hz j).le
    rw [hev.fderiv_eq, fderiv_id, ContinuousLinearMap.det]
    simp

/-- The sign of a copy: `-1` for the first, `1` for the second. -/
def sign (b : Bool) : ℝ := if b then 1 else -1

theorem sign_cases (b : Bool) : sign b = 1 ∨ sign b = -1 := by cases b <;> simp [sign]

/-- The rotation of a copy. -/
def turn (b : Bool) : ℂ := ((mid : ℂ) + (sign b / 2 : ℝ) * Complex.I) * ((5 / 26 : ℝ) : ℂ)

theorem turn_re_im (b : Bool) :
    (turn b).re = mid * (5 / 26) ∧ (turn b).im = sign b / 2 * (5 / 26) := by
  simp [turn]

theorem norm_turn (b : Bool) : ‖turn b‖ = 1 := by
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, Complex.sq_norm,
    Complex.normSq_apply, (turn_re_im b).1, (turn_re_im b).2]
  rcases sign_cases b with h | h <;> rw [h] <;> nlinarith [mid_bounds.2.2]

/-- The angle of the turn near the centres of the leaves. -/
def angle (b : Bool) : ℝ := Complex.arg (-Complex.I * (starRingEnd ℂ) (turn b))

theorem turn_mul_exp_angle (b : Bool) :
    turn b * Complex.exp (angle b * Complex.I) = -Complex.I := by
  have h := Complex.norm_mul_exp_arg_mul_I (-Complex.I * (starRingEnd ℂ) (turn b))
  rw [norm_mul, norm_neg, Complex.norm_I, RCLike.norm_conj, norm_turn] at h
  simp at h
  rw [angle]
  simp
  rw [h]
  have hc : turn b * (starRingEnd ℂ) (turn b) = 1 := by rw [Complex.mul_conj', norm_turn]; simp
  linear_combination (-Complex.I) * hc

/-- The planar part of the map of a copy. -/
def flat (b : Bool) (ζ : ℂ) : ℂ := turn b * planar (angle b) ζ

/-- The height of a copy over a point of the plane. -/
def height (b : Bool) (ζ : ℂ) : ℝ :=
  if b then
    -4 + ∑ k : Fin 3,
      Real.smoothTransition (((slotCoord k ζ).re - 3) * 6) * ((slotCoord k ζ).re - mid + 4)
  else 0

/-- The map of a copy. -/
def move (b : Bool) (p : ℝ × ℂ) : ℝ × ℂ := (p.1 + height b (flat b p.2), flat b p.2)

theorem contDiff_flat (b : Bool) : ContDiff ℝ ∞ (flat b) :=
  contDiff_const.mul (contDiff_planar _)

theorem contDiff_height (b : Bool) : ContDiff ℝ ∞ (height b) := by
  cases b
  · exact contDiff_const
  · have hx : ∀ k, ContDiff ℝ ∞ fun ζ : ℂ => (slotCoord k ζ).re := fun k =>
      Complex.reCLM.contDiff.comp (contDiff_const.mul contDiff_id)
    exact contDiff_const.add (ContDiff.sum fun k _ =>
      (Real.smoothTransition.contDiff.comp (((hx k).sub contDiff_const).mul contDiff_const)).mul
        (((hx k).sub contDiff_const).add contDiff_const))

theorem contDiff_move (b : Bool) : ContDiff ℝ ∞ (move b) :=
  (contDiff_fst.add (((contDiff_height b).comp (contDiff_flat b)).comp contDiff_snd)).prodMk
    ((contDiff_flat b).comp contDiff_snd)

theorem injective_move (b : Bool) : Function.Injective (move b) := fun p q h => by
  have h2 : flat b p.2 = flat b q.2 := congrArg Prod.snd h
  have h1 : p.1 + height b (flat b p.2) = q.1 + height b (flat b q.2) := congrArg Prod.fst h
  rw [h2, add_left_inj] at h1
  refine Prod.ext h1 (injective_planar _ (mul_left_cancel₀ ?_ h2))
  exact fun e => by simpa [e] using norm_turn b

theorem det_fderiv_flat_pos (b : Bool) (ζ : ℂ) : 0 < (fderiv ℝ (flat b) ζ).det := by
  have h : fderiv ℝ (flat b) ζ =
      (ContinuousLinearMap.mul ℝ ℂ (turn b)).comp (fderiv ℝ (planar (angle b)) ζ) := by
    refine HasFDerivAt.fderiv ?_
    exact (ContinuousLinearMap.mul ℝ ℂ (turn b)).hasFDerivAt.comp ζ
      ((contDiff_planar _).differentiable (by simp) ζ).hasFDerivAt
  rw [h, ContinuousLinearMap.det]
  change 0 < LinearMap.det ((ContinuousLinearMap.mul ℝ ℂ (turn b) : ℂ →ₗ[ℝ] ℂ).comp
    (fderiv ℝ (planar (angle b)) ζ : ℂ →ₗ[ℝ] ℂ))
  rw [LinearMap.det_comp]
  have hd : LinearMap.det (ContinuousLinearMap.mul ℝ ℂ (turn b) : ℂ →ₗ[ℝ] ℂ) = 1 := by
    have e := det_mul_add_smulRight (turn b) 0 0
    rw [ContinuousLinearMap.det] at e
    simpa [Complex.normSq_eq_norm_sq, norm_turn] using e
  rw [hd, one_mul]
  exact det_fderiv_planar_pos _ ζ

theorem det_fderiv_move_pos (b : Bool) (p : ℝ × ℂ) : 0 < (fderiv ℝ (move b) p).det := by
  set A := fderiv ℝ (flat b) p.2
  set ℓ := fderiv ℝ (height b) (flat b p.2)
  have hA : HasFDerivAt (fun q : ℝ × ℂ => flat b q.2)
      (A.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
    (((contDiff_flat b).differentiable (by simp) p.2).hasFDerivAt).comp p hasFDerivAt_snd
  have hh : HasFDerivAt (fun q : ℝ × ℂ => height b (flat b q.2))
      (ℓ.comp (A.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) p :=
    (((contDiff_height b).differentiable (by simp) _).hasFDerivAt).comp p hA
  have hm : HasFDerivAt (move b) ((ContinuousLinearMap.fst ℝ ℝ ℂ +
      ℓ.comp (A.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))).prod
        (A.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) p :=
    (hasFDerivAt_fst.add hh).prodMk hA
  have e : ((ContinuousLinearMap.fst ℝ ℝ ℂ +
      ℓ.comp (A.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))).prod
        (A.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) =
      (ContinuousLinearMap.id ℝ (ℝ × ℂ) + (ℓ.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight
        ((1 : ℝ), (0 : ℂ)) : ℝ × ℂ →L[ℝ] ℝ × ℂ).toLinearMap ∘ₗ
        LinearMap.prodMap LinearMap.id (A : ℂ →ₗ[ℝ] ℂ) := by
    refine LinearMap.ext fun q => ?_
    simp
  rw [hm.fderiv, ContinuousLinearMap.det, e, LinearMap.det_comp, LinearMap.det_prodMap,
    LinearMap.det_id, one_mul, ← ContinuousLinearMap.det, det_id_add_smulRight]
  simp [A, det_fderiv_flat_pos]

/-- The embedding of a copy into Euclidean space. -/
def embed (b : Bool) : ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := modelToEuclidean ∘ move b

theorem contMDiff_embed (b : Bool) : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (embed b) :=
  (modelToEuclidean.contDiff.comp (contDiff_move b)).contMDiff

theorem preserves_embed (b : Bool) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
      (Manifold.Orientation.euclidean 3) (embed b) := fun p =>
  Manifold.Orientation.PreservesAt.comp (preserves_modelToEuclidean _)
    (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (det_fderiv_move_pos b p))
    (modelToEuclidean.contDiff.contMDiff.mdifferentiableAt (n := ∞) (by simp))
    ((contDiff_move b).contMDiff.mdifferentiableAt (n := ∞) (by simp))

end ThetaRealisation

open ThetaRealisation in
/-- The two Y-claspers. -/
def thetaY (v : Fin 2) :
    GraphClasper (Manifold.Orientation.euclidean 3) (∅ : Set (EuclideanSpace ℝ (Fin 3))) :=
  (flatY ∅ (fun _ _ _ => id) (fun _ _ => id)).map (Manifold.Orientation.euclidean 3) ∅
    (embed (decide (v = 1))) (contMDiff_embed _)
    (modelToEuclidean.injective.comp (injective_move _)) (preserves_embed _)
    (fun _ => by rw [ModelWithCorners.interior_eq_univ]; trivial) (fun _ => Iff.rfl)

namespace ThetaRealisation

open LeafSqueeze

/-- The map commutes with rotations about the origin. -/
theorem radialTurn_mul (α : ℝ) {u : ℂ} (hu : ‖u‖ = 1) (z : ℂ) :
    radialTurn α (u * z) = u * radialTurn α z := by
  rw [radialTurn, radialTurn, norm_mul, hu, one_mul]
  ring

theorem planar_slot {α : ℝ} (k : Fin 3) {z : ℂ} (hz : 1 ≤ z.re) :
    planar α (slotDir k * z) = slotDir k * ((26 / 5 : ℝ) + radialTurn α (z - (26 / 5 : ℝ))) := by
  rw [planar_eq k fun j hj => ?_]
  · rw [centre, ← mul_sub, radialTurn_mul α (norm_slotDir k), mul_add]
  · have := norm_sub_centre hj (slotDir k * z)
    rw [slotCoord_slotDir_mul] at this
    linarith

theorem turn_mul_centre (b : Bool) :
    turn b * ((26 / 5 : ℝ) : ℂ) = (mid : ℂ) + (sign b / 2 : ℝ) * Complex.I := by
  rw [turn, mul_assoc, ← Complex.ofReal_mul]
  norm_num

/-- The map of a copy at a point of the chart of a leaf. -/
theorem flat_leaf (b : Bool) (k : Fin 3) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 29 / 10) :
    flat b (slotDir k * (((26 / 5 : ℝ) : ℂ) - ζ)) =
      slotDir k * ((mid : ℂ) + (sign b / 2 : ℝ) * Complex.I -
        turn b * radialTurn (angle b) ζ) := by
  have hre : 1 ≤ (((26 / 5 : ℝ) : ℂ) - ζ).re := by
    rw [Complex.sub_re, Complex.ofReal_re]
    linarith [Complex.re_le_norm ζ]
  rw [flat, planar_slot k hre, show ((26 / 5 : ℝ) : ℂ) - ζ - ((26 / 5 : ℝ) : ℂ) = -1 * ζ by ring,
    radialTurn_mul _ (by simp), ← turn_mul_centre]
  ring

/-- On the circles of radius `1` and `3/2` the map of a copy scales by `1` and `11/15` and turns
by a right angle about the centre of the leaf. -/
theorem flat_circle (b : Bool) (k : Fin 3) {r c : ℝ} (hr : 1 ≤ r) (hr' : r ≤ 3 / 2)
    (hc : c = 4 / 5 + r / 5) (t : ℝ) :
    flat b (slotDir k * (((26 / 5 : ℝ) : ℂ) - (r : ℂ) * Complex.exp (t * Complex.I))) =
      slotDir k * (((mid - c * Real.sin t : ℝ) : ℂ) +
        ((sign b / 2 + c * Real.cos t : ℝ) : ℂ) * Complex.I) := by
  have hn : ‖(r : ℂ) * Complex.exp (t * Complex.I)‖ = r := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
      Real.norm_of_nonneg (by linarith), mul_one]
  rw [flat_leaf b k (by rw [hn]; linarith),
    radialTurn_inner _ (by rw [hn]; linarith) (by rw [hn]; linarith), hn,
    show turn b * (((4 / 5 + r / 5) / r : ℝ) * Complex.exp (angle b * Complex.I) *
      ((r : ℂ) * Complex.exp (t * Complex.I))) =
      ((((4 / 5 + r / 5) / r : ℝ) : ℂ) * (r : ℂ)) *
        (turn b * Complex.exp (angle b * Complex.I)) * Complex.exp (t * Complex.I) by ring,
    turn_mul_exp_angle, ← Complex.ofReal_mul, div_mul_cancel₀ _ (by linarith : r ≠ 0), ← hc]
  congr 1
  apply Complex.ext <;>
    simp [-Complex.ofReal_sin, -Complex.ofReal_cos, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im] <;>
    ring

/-- The coordinate along each slot of the node of a copy is at most `23/10`. -/
theorem flat_node (b : Bool) {ζ : ℂ} (hζ : ((0 : ℝ), ζ) ∈ stdDisc) (k : Fin 3) :
    (slotCoord k (flat b ζ)).re ≤ 23 / 10 := by
  obtain ⟨-, hn, hx⟩ := hζ
  have hfar : ∀ j, 16 / 5 ≤ ‖ζ - centre j‖ := fun j => by
    have h1 : ‖ζ - centre j‖ = ‖slotCoord j ζ - (26 / 5 : ℝ)‖ := by
      conv_lhs => rw [← slotDir_mul_slotCoord j ζ]
      exact norm_sub_centre_self j _
    have h2 : |(slotCoord j ζ - (26 / 5 : ℝ)).re| ≤ ‖slotCoord j ζ - (26 / 5 : ℝ)‖ :=
      Complex.abs_re_le_norm _
    rw [Complex.sub_re, Complex.ofReal_re] at h2
    have h3 : (slotCoord j ζ).re ≤ 2 := hx j
    rw [h1]
    linarith [neg_le_abs ((slotCoord j ζ).re - 26 / 5)]
  rw [flat, planar_eq_self hfar, slotCoord, mul_left_comm]
  have hz1 : (slotCoord k ζ).re ≤ 2 := hx k
  have hz2 : |(slotCoord k ζ).im| ≤ 29 / 10 := by
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [slotCoord, norm_mul, RCLike.norm_conj, norm_slotDir, one_mul]
    exact hn
  rw [slotCoord] at hz1 hz2
  rw [Complex.mul_re, (turn_re_im b).1, (turn_re_im b).2]
  rw [abs_le] at hz2
  rcases sign_cases b with e | e <;> rw [e] <;> nlinarith [mid_bounds.1, mid_bounds.2.1]

/-- Where the band at slot `j` of a copy goes. -/
theorem flat_band (b : Bool) (j : Fin 3) {q : ℂ} (h1 : 2 ≤ q.re) (h2 : q.re ≤ 16 / 5)
    (h3 : |q.im| ≤ 21 / 10) :
    ∃ z, flat b (slotDir j * q) = slotDir j * z ∧ 17 / 10 ≤ z.re ∧ z.re < mid ∧
      |z.im| ≤ 13 / 5 := by
  have hd : 39 / 20 ≤ ‖q - (26 / 5 : ℝ)‖ := by
    have := Complex.abs_re_le_norm (q - (26 / 5 : ℝ))
    rw [Complex.sub_re, Complex.ofReal_re] at this
    linarith [neg_le_abs (q.re - 26 / 5)]
  obtain ⟨e, -, ha1⟩ := radialTurn_outer (angle b) hd
  have ha0 := turnScale_pos (norm_nonneg (q - (26 / 5 : ℝ)))
  set a := turnScale ‖q - (26 / 5 : ℝ)‖
  refine ⟨turn b * ((26 / 5 : ℝ) + (a : ℂ) * (q - (26 / 5 : ℝ))), ?_, ?_⟩
  · rw [flat, planar_slot j (by linarith), e]; ring
  rw [abs_le] at h3
  obtain ⟨hm1, hm2, -⟩ := mid_bounds
  have hx : 2 ≤ 26 / 5 + a * (q.re - 26 / 5) ∧ 26 / 5 + a * (q.re - 26 / 5) ≤ 26 / 5 := by
    constructor <;> nlinarith
  have hy : |a * q.im| ≤ 21 / 10 := by
    rw [abs_le]; constructor <;> nlinarith
  have hy' : |a * q.im| ≤ 21 / 10 * a := by
    rw [abs_le]; constructor <;> nlinarith
  rw [abs_le] at hy hy'
  simp [Complex.mul_re, Complex.mul_im, turn_re_im]
  rw [abs_le]
  rcases sign_cases b with e | e <;> rw [e] <;>
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- The height near a slot. -/
theorem height_slot {j : Fin 3} {z : ℂ} (h1 : 17 / 10 ≤ z.re) (h2 : |z.im| ≤ 13 / 5) :
    height true (slotDir j * z) =
      -4 + Real.smoothTransition ((z.re - 3) * 6) * (z.re - mid + 4) := by
  simp only [height, if_true]
  rw [Finset.sum_eq_single j, slotCoord_slotDir_mul]
  · intro k _ hk
    have := slotCoord_re_le (Ne.symm hk) z
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · simp

theorem height_slot_of_le {j : Fin 3} {z : ℂ} (h1 : 17 / 10 ≤ z.re) (h2 : |z.im| ≤ 13 / 5)
    (h3 : z.re ≤ 3) : height true (slotDir j * z) = -4 := by
  rw [height_slot h1 h2, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem height_slot_of_ge {j : Fin 3} {z : ℂ} (h1 : 19 / 6 ≤ z.re) (h2 : |z.im| ≤ 13 / 5) :
    height true (slotDir j * z) = z.re - mid := by
  rw [height_slot (by linarith) h2, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem re_eq_of_height_eq_zero {j : Fin 3} {z : ℂ} (h1 : 17 / 10 ≤ z.re) (h2 : |z.im| ≤ 13 / 5)
    (h : height true (slotDir j * z) = 0) : z.re = mid := by
  obtain ⟨hm1, hm2, -⟩ := mid_bounds
  have h' := h
  rw [height_slot h1 h2] at h
  have : mid ≤ z.re := by
    nlinarith [Real.smoothTransition.le_one ((z.re - 3) * 6),
      Real.smoothTransition.nonneg ((z.re - 3) * 6)]
  rw [height_slot_of_ge (by linarith) h2] at h'
  linarith

theorem height_node {ζ : ℂ} (h : ∀ k, (slotCoord k ζ).re ≤ 23 / 10) : height true ζ = -4 := by
  simp only [height, if_true]
  rw [Finset.sum_eq_zero fun k _ => ?_, add_zero]
  rw [Real.smoothTransition.zero_of_nonpos (by linarith [h k]), zero_mul]

theorem height_false (ζ : ℂ) : height false ζ = 0 := rfl

/-- A point of the plane is in the band or in the leaf at slot `j` of a copy. -/
def InPiece (b : Bool) (z : ℂ) : Prop :=
  17 / 10 ≤ z.re ∧ |z.im| ≤ 13 / 5 ∧ (z.re < mid ∨
    ∃ w, 9 / 10 ≤ ‖w‖ ∧ ‖w‖ ≤ 69 / 50 ∧ z = (mid : ℂ) + (sign b / 2 : ℝ) * Complex.I - w)

theorem embed_leaf (b : Bool) (k : Fin 3) {p : ℝ × ℂ} (hp : p ∈ stdAnnulus) :
    ∃ w, 9 / 10 ≤ ‖w‖ ∧ ‖w‖ ≤ 69 / 50 ∧
      embed b (slotRot k (stdFlip false p)) = modelToEuclidean
        (height b (slotDir k * ((mid : ℂ) + (sign b / 2 : ℝ) * Complex.I - w)),
          slotDir k * ((mid : ℂ) + (sign b / 2 : ℝ) * Complex.I - w)) := by
  obtain ⟨⟨h0, hn, -⟩, hi⟩ := hp
  refine ⟨turn b * radialTurn (angle b) p.2, ?_, ?_, ?_⟩
  · rw [norm_mul, norm_turn, one_mul, norm_radialTurn]
    refine le_trans ?_ (strictMono_turnRadius.monotone hi)
    rw [turnRadius_eq (by norm_num) (by norm_num)]
    norm_num
  · rw [norm_mul, norm_turn, one_mul, norm_radialTurn]
    refine (strictMono_turnRadius.monotone hn).trans ?_
    rw [turnRadius_eq (by norm_num) (by norm_num)]
    norm_num
  · rw [← flat_leaf b k hn]
    simp [embed, move, slotRot, stdFlip, h0]

theorem inPiece_leaf {b : Bool} {w : ℂ} (hw : 9 / 10 ≤ ‖w‖) (hw' : ‖w‖ ≤ 69 / 50) :
    InPiece b ((mid : ℂ) + (sign b / 2 : ℝ) * Complex.I - w) := by
  have h1 := (Complex.abs_re_le_norm w).trans hw'
  have h2 := (Complex.abs_im_le_norm w).trans hw'
  rw [abs_le] at h1 h2
  obtain ⟨hm1, hm2, -⟩ := mid_bounds
  refine ⟨?_, ?_, Or.inr ⟨w, hw, hw', rfl⟩⟩
  · simp; linarith
  · rw [abs_le]
    rcases sign_cases b with e | e <;> simp [e] <;> constructor <;> linarith

theorem carrier_thetaY (v : Fin 2) : (thetaY v).carrier = embed (decide (v = 1)) ''
    (flatY ∅ (fun _ _ _ => id) (fun _ _ => id)).carrier :=
  GraphClasper.carrier_map _ _ _ _ _ _

/-- A point of a copy is on its node or on one of its bands and leaves. -/
theorem mem_carrier_thetaY {v : Fin 2} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ (thetaY v).carrier) :
    (∃ ζ, (∀ k, (slotCoord k ζ).re ≤ 23 / 10) ∧
      x = modelToEuclidean (height (decide (v = 1)) ζ, ζ)) ∨
    ∃ j z, InPiece (decide (v = 1)) z ∧
      x = modelToEuclidean (height (decide (v = 1)) (slotDir j * z), slotDir j * z) ∧
      (x ∈ (thetaY v).leaf j ∨ x ∈ (thetaY v).edge j) := by
  rw [carrier_thetaY, flatY_carrier] at hx
  obtain ⟨p, ((hp | hp) | hp), rfl⟩ := hx
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hp
    obtain ⟨q, hq, rfl⟩ := hj
    obtain ⟨w, h1, h2, e⟩ := embed_leaf (decide (v = 1)) j hq
    exact Or.inr ⟨j, _, inPiece_leaf h1 h2, e, Or.inl ⟨_, ⟨q, hq, rfl⟩, rfl⟩⟩
  · refine Or.inl ⟨flat (decide (v = 1)) p.2, flat_node _ ?_, ?_⟩
    · convert hp
      exact hp.1.symm
    · simp [embed, move, hp.1]
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hp
    obtain ⟨q, hq, rfl⟩ := hj
    obtain ⟨z, e, h1, h2, h3⟩ := flat_band (decide (v = 1)) j hq.2.1 hq.2.2.1 hq.2.2.2
    refine Or.inr ⟨j, z, ⟨h1, h3, Or.inl h2⟩, ?_, Or.inr ⟨_, ⟨q, hq, rfl⟩, rfl⟩⟩
    rw [← e]
    simp [embed, move, slotRot, hq.1]

theorem mem_box_iff {k : Fin 3} {p : ℝ × ℂ} :
    modelToEuclidean p ∈ range (linkingBox mid k) ↔
      |p.1| < 2 ∧ |(slotCoord k p.2).re - mid - p.1| < 2 ∧ |(slotCoord k p.2).im| < 2 :=
  mem_range_linkingBox

/-- A box meets a copy only in its leaf and band at the slot of the box. -/
theorem mem_piece_of_mem_box {v : Fin 2} {k : Fin 3} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ (thetaY v).carrier) (hk : x ∈ range (linkingBox mid k)) :
    x ∈ (thetaY v).leaf k ∨ x ∈ (thetaY v).edge k := by
  obtain ⟨hm1, hm2, -⟩ := mid_bounds
  rcases mem_carrier_thetaY hx with ⟨ζ, hζ, rfl⟩ | ⟨j, z, ⟨h1, h2, -⟩, rfl, h⟩
  · obtain ⟨b1, b2, -⟩ := mem_box_iff.1 hk
    exfalso
    rw [abs_lt] at b1 b2
    cases hb : decide (v = 1) <;> simp only [hb] at b1 b2
    · rw [height_false] at b2; linarith [hζ k]
    · rw [height_node hζ] at b1; linarith
  · by_cases hjk : j = k
    · subst hjk; exact h
    obtain ⟨b1, b2, -⟩ := mem_box_iff.1 hk
    exfalso
    rw [abs_lt] at b1 b2
    have hle := slotCoord_re_le hjk z
    cases hb : decide (v = 1) <;> simp only [hb] at b1 b2
    · rw [height_false] at b2; linarith
    · rcases le_or_gt z.re 3 with h3 | h3
      · rw [height_slot_of_le h1 h2 h3] at b1; linarith
      · linarith

/-- The two copies are disjoint. -/
theorem disjoint_thetaY : Disjoint (thetaY 0).carrier (thetaY 1).carrier := by
  rw [Set.disjoint_left]
  intro x hA hB
  obtain ⟨hm1, hm2, -⟩ := mid_bounds
  have d0 : decide ((0 : Fin 2) = 1) = false := rfl
  have d1 : decide ((1 : Fin 2) = 1) = true := rfl
  rcases mem_carrier_thetaY hB with ⟨η, hη, eB⟩ | ⟨j, z, ⟨h1, h2, h3⟩, eB, -⟩
  · rw [d1, height_node hη] at eB
    rcases mem_carrier_thetaY hA with ⟨ζ, -, eA⟩ | ⟨i, y, -, eA, -⟩ <;>
      rw [d0, height_false, eB] at eA <;>
      simpa using congrArg Prod.fst (modelToEuclidean.injective eA)
  rw [d1] at eB h3
  rcases mem_carrier_thetaY hA with ⟨ζ, hζ, eA⟩ | ⟨i, y, ⟨g1, g2, g3⟩, eA, -⟩ <;>
    rw [d0, height_false, eB] at eA <;>
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (modelToEuclidean.injective eA)
  · have hz := re_eq_of_height_eq_zero h1 h2 e1
    have := hζ j
    rw [show ζ = slotDir j * z from e2.symm, slotCoord_slotDir_mul] at this
    linarith
  · have hz := re_eq_of_height_eq_zero h1 h2 e1
    have e2' : slotDir j * z = slotDir i * y := e2
    have hij : i = j := by
      by_contra hij
      have := slotCoord_re_le hij y
      rw [← e2', slotCoord_slotDir_mul] at this
      linarith
    subst hij
    obtain rfl : z = y := mul_left_cancel₀ (Complex.exp_ne_zero _) e2'
    rw [d0] at g3
    rcases h3 with h3 | ⟨w, w1, w2, ew⟩
    · linarith
    rcases g3 with g3 | ⟨u, u1, u2, eu⟩
    · linarith
    have wre := congrArg Complex.re ew
    have wim := congrArg Complex.im ew
    have ure := congrArg Complex.re eu
    have uim := congrArg Complex.im eu
    simp [sign] at wre wim ure uim
    have hw0 : w.re = 0 := by linarith
    have hu0 : u.re = 0 := by linarith
    have nw : ‖w‖ = |w.im| := by
      rw [← abs_norm w, ← sq_eq_sq_iff_abs_eq_abs, Complex.sq_norm, Complex.normSq_apply, hw0]
      ring
    have nu : ‖u‖ = |u.im| := by
      rw [← abs_norm u, ← sq_eq_sq_iff_abs_eq_abs, Complex.sq_norm, Complex.normSq_apply, hu0]
      ring
    rw [nw] at w1 w2
    rw [nu] at u1 u2
    rcases le_or_gt 0 w.im with hwi | hwi <;> rcases le_or_gt 0 u.im with hui | hui <;>
      simp only [abs_of_nonneg, abs_of_neg, hwi, hui] at w1 w2 u1 u2 <;> linarith

theorem leaf_subset_box (v : Fin 2) (k : Fin 3) :
    (thetaY v).leaf k ⊆ range (linkingBox mid k) := by
  rintro x ⟨p, ⟨q, hq, rfl⟩, rfl⟩
  obtain ⟨w, h1, h2, e⟩ := embed_leaf (decide (v = 1)) k hq
  obtain ⟨p1, p2, -⟩ := inPiece_leaf (b := decide (v = 1)) h1 h2
  show embed _ _ ∈ _
  rw [e, mem_box_iff]
  simp only [slotCoord_slotDir_mul]
  have w1 := (Complex.abs_re_le_norm w).trans h2
  have w2 := (Complex.abs_im_le_norm w).trans h2
  rw [abs_le] at w1 w2
  obtain ⟨hm1, hm2, -⟩ := mid_bounds
  cases hb : decide (v = 1)
  · simp [height_false, sign]
    constructor <;> rw [abs_lt] <;> constructor <;> linarith
  · rw [height_slot_of_ge (by simp; linarith) (by simpa [hb] using p2)]
    simp [sign]
    constructor <;> rw [abs_lt] <;> constructor <;> linarith

theorem symm_toLp (a b c : ℝ) :
    modelToEuclidean.symm (WithLp.toLp 2 ![a, b, c]) = (a, ⟨b, c⟩) := by
  rw [ContinuousLinearEquiv.symm_apply_eq]
  have e : ((a, ⟨b, c⟩) : ℝ × ℂ) = a • Manifold3.realComplexBasis 0 +
      b • Manifold3.realComplexBasis 1 + c • Manifold3.realComplexBasis 2 := by
    simp [Manifold3.realComplexBasis_zero, Manifold3.realComplexBasis_one,
      Manifold3.realComplexBasis_two]
    apply Complex.ext <;> simp
  rw [e, map_add, map_add, map_smul, map_smul, map_smul, modelToEuclidean_basis,
    modelToEuclidean_basis, modelToEuclidean_basis]
  ext i
  fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

/-- In a box the band of a copy is flat, in the half plane of its circle. -/
theorem edge_inter_box_subset (v : Fin 2) (k : Fin 3) :
    (thetaY v).edge k ∩ range (linkingBox mid k) ⊆
      linkingBox mid k '' hopfStub (decide (v = 1)) := by
  rintro x ⟨⟨p, ⟨q, hq, rfl⟩, rfl⟩, u, hu⟩
  obtain ⟨z, e, h1, h2, h3⟩ := flat_band (decide (v = 1)) k hq.2.1 hq.2.2.1 hq.2.2.2
  refine ⟨u, ?_, hu⟩
  obtain ⟨⟨a, b, c⟩, rfl⟩ := modelToEuclidean.surjective u
  have hu' : boxModel mid k (a, ⟨b, c⟩) = (height (decide (v = 1)) (slotDir k * z),
      slotDir k * z) := by
    refine modelToEuclidean.injective ?_
    rw [linkingBox, ContinuousLinearEquiv.symm_apply_apply] at hu
    rw [hu, ← e]
    simp [embed, move, slotRot, hq.1]
  obtain ⟨hh, hz⟩ := Prod.ext_iff.1 hu'
  have hz' := congrArg Complex.re (mul_left_cancel₀ (Complex.exp_ne_zero _ :
    slotDir k ≠ 0) hz)
  simp [boxModel, boxCoord, slotRot] at hh hz'
  have hb : boundCoord 0 = 0 := boundCoord_eq_self (by norm_num)
  have hcoord : modelToEuclidean (a, (⟨b, c⟩ : ℂ)) = WithLp.toLp 2 ![a, b, c] := by
    rw [← symm_toLp a b c, ContinuousLinearEquiv.apply_symm_apply]
  have ⟨hm1, hm2, _⟩ := mid_bounds
  show modelToEuclidean (a, (⟨b, c⟩ : ℂ)) ∈ hopfStub (decide (v = 1))
  rw [hcoord]
  have hc' := abs_lt.1 (abs_boundCoord_lt c)
  cases hv : decide (v = 1) <;> simp only [hv] at hh h2 ⊢
  · rw [height_false, ← hb] at hh
    obtain rfl := strictMono_boundCoord.injective hh
    refine ⟨?_, rfl⟩
    have hpos : boundCoord 0 < boundCoord b := by linarith
    simpa using strictMono_boundCoord.lt_iff_lt.1 hpos
  · have hz0 : 19 / 6 ≤ z.re := by
      by_contra hlt
      rw [not_le] at hlt
      rw [height_slot h1 h3] at hh
      nlinarith [Real.smoothTransition.le_one ((z.re - 3) * 6),
        Real.smoothTransition.nonneg ((z.re - 3) * 6)]
    rw [height_slot_of_ge hz0 h3] at hh
    have hb0 : boundCoord b = boundCoord 0 := by linarith
    have hc0 : boundCoord c < boundCoord 0 := by linarith
    refine ⟨?_, ?_⟩
    · simpa using strictMono_boundCoord.injective hb0
    · simpa using strictMono_boundCoord.lt_iff_lt.1 hc0

/-- The cores and parallels of the two leaves at a slot are the standard Hopf link in the box. -/
theorem embed_circle (b : Bool) (k : Fin 3) {r c : ℝ} (hr : 1 ≤ r) (hr' : r ≤ 3 / 2)
    (hc : c = 4 / 5 + r / 5) (t : ℝ) :
    embed b (slotRot k (stdFlip false (0, (r : ℂ) * Complex.exp (t * Complex.I)))) =
      linkingBox mid k (hopfCircle b c t) := by
  have hc1 : 0 ≤ c ∧ c ≤ 11 / 10 := by constructor <;> linarith
  have hs : |c * Real.sin t| ≤ 11 / 10 := by
    rw [abs_mul, abs_of_nonneg hc1.1]
    nlinarith [Real.abs_sin_le_one t, abs_nonneg (Real.sin t)]
  have hco : |c * Real.cos t| ≤ 11 / 10 := by
    rw [abs_mul, abs_of_nonneg hc1.1]
    nlinarith [Real.abs_cos_le_one t, abs_nonneg (Real.cos t)]
  rw [abs_le] at hs hco
  obtain ⟨hm1, hm2, -⟩ := mid_bounds
  have e := flat_circle b k hr hr' hc t
  simp only [embed, Function.comp, move, slotRot, stdFlip, Bool.false_eq_true, if_false,
    zero_add, linkingBox, boxModel, hopfCircle]
  rw [show (26 / 5 : ℂ) = ((26 / 5 : ℝ) : ℂ) by push_cast; rfl, e]
  congr 1
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> rw [symm_toLp]
  · simp [-Complex.ofReal_sin, -Complex.ofReal_cos, height_false, boxCoord, sign]
    rw [boundCoord_eq_self (t := 0) (by norm_num),
      boundCoord_eq_self (t := c * Real.sin t) (abs_le.2 ⟨by linarith, by linarith⟩),
      boundCoord_eq_self (t := c * Real.cos t - 2⁻¹) (abs_le.2 ⟨by linarith, by linarith⟩)]
    simp
    left
    ring
  · rw [height_slot_of_ge (by simp [-Complex.ofReal_sin, -Complex.ofReal_cos]; linarith)
      (by simp [-Complex.ofReal_sin, -Complex.ofReal_cos, sign]; rw [abs_le]
          constructor <;> linarith)]
    simp [-Complex.ofReal_sin, -Complex.ofReal_cos, boxCoord, sign]
    rw [boundCoord_eq_self (t := 0) (by norm_num),
      boundCoord_eq_self (t := -(c * Real.sin t)) (abs_le.2 ⟨by linarith, by linarith⟩),
      boundCoord_eq_self (t := 1 + c * Real.cos t - 2⁻¹) (abs_le.2 ⟨by linarith, by linarith⟩)]
    simp
    left
    ring

theorem isAtlas_thetaY (v : Fin 2) :
    IsAtlas (Manifold.Orientation.euclidean 3) ∅ (thetaY v).leaf (thetaY v).diskLeaf
      (thetaY v).node (thetaY v).edge flatYEnds (fun _ => false)
      (fun c => embed (decide (v = 1)) ∘ flatYChart c) :=
  IsAtlas.map (isAtlas_flatY ∅ (fun _ _ _ => id) (fun _ _ => id)) (contMDiff_embed _)
    (modelToEuclidean.injective.comp (injective_move _)) (preserves_embed _)
    (fun _ => by rw [ModelWithCorners.interior_eq_univ]; trivial) (fun _ => Iff.rfl)

theorem disjoint_box {j k : Fin 3} (hjk : j ≠ k) :
    Disjoint (range (linkingBox mid j)) (range (linkingBox mid k)) := by
  rw [Set.disjoint_left]
  intro x hj hk
  obtain ⟨p, rfl⟩ := modelToEuclidean.surjective x
  obtain ⟨a1, a2, a3⟩ := mem_box_iff.1 hj
  obtain ⟨-, b2, -⟩ := mem_box_iff.1 hk
  obtain ⟨hm1, hm2, -⟩ := mid_bounds
  have := slotCoord_re_le hjk (slotCoord j p.2)
  rw [slotDir_mul_slotCoord] at this
  rw [abs_lt] at a1 a2 b2
  linarith

end ThetaRealisation

open ThetaRealisation in
/-- The two Y-claspers realise the theta graph whose edges join equal slots. -/
theorem isGraphRealisation_thetaY : IsGraphRealisation twistedTheta thetaY := by
  refine ⟨fun v => ⟨rfl, rfl, rfl, ?_⟩, ?_, fun _ => flatYEnds,
    fun v c => embed (decide (v = 1)) ∘ flatYChart c, fun _ => id,
    fun h => linkingBox mid h.2, fun v => ?_, fun _ => Function.bijective_id, ?_, ?_, ?_⟩
  · rw [carrier_thetaY]
    exact isConnected_flatY_carrier.image _ (contMDiff_embed _).continuous.continuousOn
  · intro v w hvw
    match v, w, hvw with
    | 0, 0, h => exact absurd rfl h
    | 1, 1, h => exact absurd rfl h
    | 0, 1, _ => exact disjoint_thetaY
    | 1, 0, _ => exact disjoint_thetaY.symm
  · exact isAtlas_thetaY v
  · intro v i n
    rfl
  · rintro ⟨a, j⟩ ha ⟨b, k⟩ hb hne
    rw [Finset.mem_coe, mem_tailSlots_twistedTheta] at ha hb
    exact disjoint_box fun e => hne (Prod.ext (ha.trans hb.symm) e)
  · rintro ⟨a, k⟩ hk
    obtain rfl : a = 0 := mem_tailSlots_twistedTheta.1 hk
    have hp : twistedTheta.slotPair (0, k) = (1, k) := rfl
    rw [hp]
    refine ⟨isLocalDiffeomorph_linkingBox _ _, injective_linkingBox _ _, preserves_linkingBox _ _,
      ?_, fun w x hx => ?_, edge_inter_box_subset 0 k, edge_inter_box_subset 1 k,
      fun t => ⟨?_, ?_, ?_, ?_⟩⟩
    · rintro x (rfl | rfl)
      · exact leaf_subset_box 0 k
      · exact leaf_subset_box 1 k
    · simp only [mem_iUnion]
      refine ⟨(w, k), ?_, rfl, mem_piece_of_mem_box hx.1 hx.2⟩
      fin_cases w
      · exact Or.inl rfl
      · exact Or.inr rfl
    · have h := embed_circle false k (r := 1) (c := 1) le_rfl (by norm_num) (by norm_num) t
      rw [Complex.ofReal_one, one_mul] at h
      exact h
    · exact embed_circle false k (r := 3 / 2) (c := 11 / 10) (by norm_num) le_rfl (by norm_num) t
    · have h := embed_circle true k (r := 1) (c := 1) le_rfl (by norm_num) (by norm_num) t
      rw [Complex.ofReal_one, one_mul] at h
      exact h
    · exact embed_circle true k (r := 3 / 2) (c := 11 / 10) (by norm_num) le_rfl (by norm_num) t

end Clasper
