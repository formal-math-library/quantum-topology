/-
The sphere times the pair of pants in the ring about a band of spheres.
-/
import Canon.Bordism.SemisimpleLocalOperators.Proofs.SphereRing

/-!
# The pair of pants in the ring

A move of the plane carries the pair of pants to a ring with one hole, the image of a disc under
the complex exponential.  So the sphere times the pair of pants is drawn in the product of a closed
3-manifold with the circle, between the two sides of a band and a shell of the tube.

## Main definitions

* `RefinedNotions.ringExp`: the exponential, moved into the unit disc.
* `RefinedNotions.ringPart β Q`: the part of the ring over a region of the plane.

## Main results

* `RefinedNotions.exists_ringMove`: the move of the plane.
* `RefinedNotions.isDrawn_pants`: the sphere times the pair of pants in the ring.
* `RefinedNotions.isDrawn_shell`: a shell of the tube is a cylinder.
-/

open Set Function Filter Topology BordismB BordismB.HandleCalculus.RoundAlgebra
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions

/-- A dilation of the plane by a non-zero number, which may be negative, preserves orientation. -/
theorem isEmb_smul {c : ℝ} (hc : c ≠ 0) :
    IsEmb (Manifold.Orientation.euclidean 2) fun v : EuclideanSpace ℝ (Fin 2) => c • v := by
  let L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)
  refine ⟨L.toDiffeomorph.isLocalDiffeomorph, L.injective, fun v =>
    Manifold.Orientation.euclidean_preservesAt_iff_fderiv_det_pos.2 ?_⟩
  rw [show fderiv ℝ (fun v : EuclideanSpace ℝ (Fin 2) => c • v) v =
    c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) from
    (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).fderiv]
  show 0 < LinearMap.det (c • (LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _))
  rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
  positivity

/-- The exponential of the plane, moved into the unit ball. -/
def ringExp (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  hom 0 (Real.exp (-4)) (planeExp v)

/-- The norm of the moved exponential. -/
theorem norm_ringExp (v : EuclideanSpace ℝ (Fin 2)) : ‖ringExp v‖ = Real.exp (v 0 - 4) := by
  rw [ringExp, hom, zero_add, norm_smul, norm_planeExp, Real.norm_eq_abs, Real.abs_exp,
    ← Real.exp_add, neg_add_eq_sub]

/-- The moved exponential is an orientation-preserving local diffeomorphism. -/
theorem ringExp_spec (v : EuclideanSpace ℝ (Fin 2)) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ ringExp v ∧
      (Manifold.Orientation.euclidean 2).PreservesAt (Manifold.Orientation.euclidean 2)
        ringExp v := by
  have h := isEmb_hom (0 : EuclideanSpace ℝ (Fin 2)) (Real.exp_pos (-4))
  have h1 := planeExp_spec v
  exact ⟨h1.1.comp _ _ (h.1 _), Manifold.Orientation.PreservesAt.comp (h.2.2 _) h1.2
    ((h.1 _).mdifferentiableAt (by simp)) (h1.1.mdifferentiableAt (by simp))⟩

/-- The coordinates in a ball. -/
theorem abs_apply_lt {v : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hv : v ∈ Metric.ball 0 r)
    (i : Fin 2) : |v i| < r :=
  (PiLp.norm_apply_le v i).trans_lt (mem_ball_zero_iff.1 hv)

/-- The moved exponential is one-to-one on the ball of radius three. -/
theorem ringExp_injOn : InjOn ringExp (Metric.ball 0 3) := fun _ hv _ hw h =>
  planeExp_injOn ((abs_apply_lt hv 1).trans Real.pi_gt_three)
    ((abs_apply_lt hw 1).trans Real.pi_gt_three)
    ((isEmb_hom (0 : EuclideanSpace ℝ (Fin 2)) (Real.exp_pos (-4))).2.1 h)

/-- **The pair of pants moves to the ring with a hole.** -/
theorem exists_ringMove {δ : ℝ} (hδ : |δ| = 1) :
    ∃ f, IsMove f ∧
      (∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ≤ 1 →
        f (hom (pt (-(1 / 2))) (1 / 4) v) = hom 0 (Real.exp (-8)) v) ∧
      ∀ v, ‖v‖ ≤ 1 → f (hom (pt (1 / 2)) (1 / 4) v) = ringExp ((3 / 2 * δ) • v) := by
  obtain ⟨b₁, hb₁, hr₁, he₁⟩ := exists_ball_round le_rfl
    (pt (-(1 / 2)) : EuclideanSpace ℝ (Fin 2)) (s := 1 / 4) (by norm_num)
  obtain ⟨b₂, hb₂, hr₂, he₂⟩ := exists_ball_round le_rfl
    (pt (1 / 2) : EuclideanSpace ℝ (Fin 2)) (s := 1 / 4) (by norm_num)
  obtain ⟨a₁, ha₁, hq₁, hf₁⟩ := exists_ball_round le_rfl
    (0 : EuclideanSpace ℝ (Fin 2)) (Real.exp_pos (-8))
  obtain ⟨a₂, ha₂, hq₂, hf₂⟩ := exists_ball_round le_rfl
    (0 : EuclideanSpace ℝ (Fin 2)) (s := 3 / 2) (by norm_num)
  have hδ0 : δ ≠ 0 := fun h => by rw [h, abs_zero] at hδ; exact zero_ne_one hδ
  have hc := isEmb_smul hδ0
  have h3 : ∀ v, δ • a₂ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 3 := fun v => by
    have := mem_ball_zero_iff.1 (hq₂ ⟨v, rfl⟩)
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, hδ, one_mul]
    linarith
  have h₂' : IsEmb (Manifold.Orientation.euclidean 2) fun v => ringExp (δ • a₂ v) := by
    have hca := hc.comp_pos ha₂
    exact ⟨fun v => (hca.1 v).comp _ _ (ringExp_spec _).1, fun v w h =>
      hca.2.1 (ringExp_injOn (h3 v) (h3 w) h), fun v => Manifold.Orientation.PreservesAt.comp
        (g := ringExp) (f := fun v => δ • a₂ v) (ringExp_spec _).2 (hca.2.2 v)
        ((ringExp_spec _).1.mdifferentiableAt (by simp)) ((hca.1 v).mdifferentiableAt (by simp))⟩
  have hlow : ∀ v, 2 * Real.exp (-8) < ‖ringExp (δ • a₂ v)‖ := fun v => by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [norm_ringExp]
    refine (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans_lt ?_
    rw [← Real.exp_add, Real.exp_lt_exp]
    linarith [(abs_lt.1 (abs_apply_lt (h3 v) 0)).1]
  obtain ⟨h, hh, e₁, e₂⟩ := exists_isMove_pair le_rfl (Real.exp_pos (-8)) hb₁ hb₂
    ((Metric.ball_disjoint_ball (by rw [dist_pt]; norm_num)).mono hr₁ hr₂)
    (hr₁.trans (ball_subset_unit (by rw [norm_pt]; norm_num)))
    (hr₂.trans (ball_subset_unit (by rw [norm_pt]; norm_num))) ha₁ h₂'
    (by
      rw [Set.disjoint_left]
      rintro _ ⟨v, rfl⟩ ⟨w, hw⟩
      have h1 := mem_ball_zero_iff.1 (hq₁ ⟨v, rfl⟩)
      have h2 := hlow w
      dsimp only at hw
      rw [hw] at h2
      linarith)
    (hq₁.trans (ball_subset_unit (by
      rw [norm_zero, zero_add]
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      refine (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, ← Real.exp_zero, Real.exp_le_exp]
      norm_num)))
    (range_subset_iff.2 fun v => by
      rw [mem_ball_zero_iff, norm_ringExp, ← Real.exp_zero, Real.exp_lt_exp]
      linarith [(abs_lt.1 (abs_apply_lt (h3 v) 0)).2])
    (by
      rw [image_congr fun v hv => hf₁ v (mem_closedBall_zero_iff.1 hv),
        (isRound_hom (0 : EuclideanSpace ℝ (Fin 2)) (Real.exp_pos (-8))).image_closedBall])
  refine ⟨h, hh, fun v hv => by rw [← he₁ v hv, e₁ v hv, hf₁ v hv],
    fun v hv => by
      rw [← he₂ v hv, e₂ v hv, hf₂ v hv, hom, zero_add, smul_smul, mul_comm]⟩

variable {Y K : ClosedOrientedManifold 3} {e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
  Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}
  {β : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → K.carrier}

/-- The part of the ring over a region of the plane. -/
def ringPart (β : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → K.carrier)
    (Q : Set (EuclideanSpace ℝ (Fin 2))) : Set (K.carrier × Circle) :=
  ringMap β '' (Prod.snd ⁻¹' Q)

/-- Membership in a part of the ring. -/
theorem mem_ringPart (hβ : IsSphereBand K β) (e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) {Q : Set (EuclideanSpace ℝ (Fin 2))}
    (hQ : (0 : EuclideanSpace ℝ (Fin 2)) ∉ Q)
    {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)}
    (hq : q.2 ≠ 0) : ringMap β q ∈ ringPart β Q ↔ q.2 ∈ Q :=
  ⟨fun ⟨q', hq', h⟩ => by
    rwa [← ringMap_injOn hβ e (show q'.2 ≠ 0 from fun h0 => hQ (h0 ▸ hq')) hq h],
    fun h => ⟨q, h, rfl⟩⟩

/-- A bordism over a region of the plane is drawn in the ring. -/
theorem isDrawn_ringPart (hβ : IsSphereBand K β) (he : Y.orientation.Preserves
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e)
    {A B : ClosedOrientedManifold 3} {W : BordismB A B} {Q : Set (EuclideanSpace ℝ (Fin 2))}
    {a : A.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)}
    {b : B.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)}
    (h : (tubeModel he).Realises W Q a b) (hQ : (0 : EuclideanSpace ℝ (Fin 2)) ∉ Q) :
    IsDrawn (I := (𝓡 3).prod (𝓡 1)) (K.orientation.prod Surface.circleOrientation) W
      (ringPart β Q) (ringMap β ∘ a) (ringMap β ∘ b) :=
  IsDrawn.map (o := (Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2))
    (S := Prod.snd ⁻¹' Q) h (F := ringMap β) (U := {q | q.2 ≠ 0})
    (isOpen_ne.preimage continuous_snd) (fun _ hq h0 => hQ (h0 ▸ hq)) (ringMap_injOn hβ e)
    fun _ hq => ringMap_spec hβ he hq

/-- A band of the model off the axis is a band of the ring. -/
theorem isBand_ringMap (hβ : IsSphereBand K β) (he : Y.orientation.Preserves
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e)
    {γ : ℝ × Y.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)}
    (hγ : IsBand ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)) γ)
    (h0 : ∀ p, (γ p).2 ≠ 0) :
    IsBand (I := (𝓡 3).prod (𝓡 1)) (K.orientation.prod Surface.circleOrientation)
      (ringMap β ∘ γ) :=
  ⟨fun p => (hγ.1 p).comp _ _ (ringMap_spec hβ he (h0 p)).1,
    fun p q h => hγ.2.1 (ringMap_injOn hβ e (h0 p) (h0 q) h),
    fun p => Manifold.Orientation.PreservesAt.comp (ringMap_spec hβ he (h0 p)).2 (hγ.2.2 p)
      ((ringMap_spec hβ he (h0 p)).1.mdifferentiableAt (by simp))
      ((hγ.1 p).mdifferentiableAt (by simp))⟩

/-- A multiple of a map into the plane is round. -/
theorem isRound_smul {c : ℝ} (hc : c ≠ 0) :
    IsRound (fun v : EuclideanSpace ℝ (Fin 2) => c • v) 0 |c| :=
  ⟨abs_pos.2 hc, fun v => by rw [dist_zero_right, norm_smul, Real.norm_eq_abs],
    fun x => ⟨c⁻¹ • x, smul_inv_smul₀ hc x⟩⟩

/-- The parametrisation of a round sphere about the axis, in the ring. -/
theorem ringMap_boundary_hom (he : Y.orientation.Preserves
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e) (t : ℝ) (y : Y.carrier) :
    ringMap β ((tubeModel he).boundary (hom 0 (Real.exp t)) y) = ringBand β e (t + 4, y) := by
  rw [tubeModel_boundary, ← ringMap_polar]
  exact congrArg (ringMap β) (Prod.ext rfl (zero_add _))

/-- The parametrisation of a sphere of the tube, in the ring. -/
theorem ringMap_boundary_exp (he : Y.orientation.Preserves
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e) (c : ℝ) (y : Y.carrier) :
    ringMap β ((tubeModel he).boundary (ringExp ∘ fun v => c • v) y) =
      sphereTube β ((e y).1, c • Complex.orthonormalBasisOneI.repr ((e y).2 : ℂ)) := by
  rw [tubeModel_boundary]
  exact ringMap_planeExp _ _

/-- **The pair of pants in the ring.** -/
theorem isDrawn_pants (hβ : IsSphereBand K β) (he : Y.orientation.Preserves
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e)
    {P : BordismB (Y.sum Y) Y}
    {ι : P.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)}
    (hP : IsSphereTimesPants P e ι) {δ : ℝ} (hδ : |δ| = 1) :
    IsDrawn (I := (𝓡 3).prod (𝓡 1)) (K.orientation.prod Surface.circleOrientation) P
      (ringPart β (Metric.closedBall 0 1 \
        (Metric.ball 0 (Real.exp (-8)) ∪ ringExp '' Metric.ball 0 (3 / 2))))
      (Sum.elim (fun y => ringBand β e (-4, y)) (fun y => sphereTube β ((e y).1,
        (3 / 2 * δ) • Complex.orthonormalBasisOneI.repr ((e y).2 : ℂ))) : (Y.sum Y).carrier → _)
      (fun y => ringBand β e (4, y)) := by
  obtain ⟨f, hf, h₁, h₂⟩ := exists_ringMove hδ
  have hc : (3 / 2 * δ : ℝ) ≠ 0 := fun h => by
    have := congrArg abs h
    rw [abs_mul, hδ] at this
    norm_num at this
  have hr := isRound_smul hc
  rw [abs_mul, hδ, mul_one, abs_of_pos (by norm_num)] at hr
  have h := (realises_sphereTimesPants he hP).map_emb hf.isEmb
  rw [HandleCalculus.RoundAlgebra.pants, hf.image_diff, image_union,
    image_ball_of_eqOn (by norm_num) h₁,
    image_ball_of_eqOn (γ := ringExp ∘ fun v => (3 / 2 * δ) • v) (by norm_num) h₂,
    (isRound_hom _ (Real.exp_pos (-8))).image_ball, image_comp, hr.image_ball,
    RoundModel.boundary_comp_isMove _ hf] at h
  replace h := h.congr rfl (((tubeModel he).lift_comp_elim (A := Y) (B := Y) f _ _).trans
    (congrArg₂ Sum.elim ((tubeModel he).lift_comp_boundary (γ' := hom 0 (Real.exp (-8)))
      fun v hv => h₁ v hv.le) ((tubeModel he).lift_comp_boundary
      (γ' := ringExp ∘ fun v => (3 / 2 * δ) • v) fun v hv => h₂ v hv.le)))
    ((tubeModel he).boundary_congr (γ' := hom 0 (Real.exp 0)) fun v _ => by simp [hom])
  refine (isDrawn_ringPart hβ he h fun h0 => h0.2 (Or.inl (Metric.mem_ball_self
    (Real.exp_pos _)))).congr rfl (funext fun x => ?_) (funext fun y => ?_)
  · rcases x with y | y
    · refine (ringMap_boundary_hom he (-8) y).trans ?_
      norm_num
    · exact ringMap_boundary_exp he _ y
  · refine (ringMap_boundary_hom he 0 y).trans ?_
    norm_num

/-- The origin is not a value of the exponential. -/
theorem zero_notMem_image_ringExp (Q : Set (EuclideanSpace ℝ (Fin 2))) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∉ ringExp '' Q := fun ⟨v, _, h⟩ =>
  (Real.exp_pos (v 0 - 4)).ne' (by rw [← norm_ringExp, h, norm_zero])

/-- **A shell of the tube is a cylinder.** -/
theorem isDrawn_shell (hβ : IsSphereBand K β) (he : Y.orientation.Preserves
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e) {δ : ℝ} (hδ : |δ| = 1) :
    IsDrawn (I := (𝓡 3).prod (𝓡 1)) (K.orientation.prod Surface.circleOrientation) (cylinder Y)
      (ringPart β (ringExp '' annulus 0 1 (3 / 2)))
      (fun y => sphereTube β ((e y).1, δ • Complex.orthonormalBasisOneI.repr ((e y).2 : ℂ)))
      (fun y => sphereTube β ((e y).1,
        (3 / 2 * δ) • Complex.orthonormalBasisOneI.repr ((e y).2 : ℂ))) := by
  have hc : (3 / 2 * δ : ℝ) ≠ 0 := fun h => by
    have := congrArg abs h
    rw [abs_mul, hδ] at this
    norm_num at this
  have hr := isRound_smul hc
  rw [abs_mul, hδ, mul_one, abs_of_pos (by norm_num)] at hr
  have h := ((tubeModel he).realises_cylinder_pos (isEmb_smul hc) hr).map (f := ringExp)
    (U := Metric.ball 0 3) Metric.isOpen_ball
    (fun v hv => Metric.mem_ball.2 (hv.2.trans_lt (by norm_num))) ringExp_injOn
    fun v _ => ringExp_spec v
  refine (isDrawn_ringPart hβ he h (zero_notMem_image_ringExp _)).congr (by norm_num)
    (funext fun y => ?_) (funext fun y => ?_)
  · refine (congrArg (ringMap β) ((tubeModel he).lift_boundary ringExp _ y)).trans
      ((congrArg (fun γ => ringMap β ((tubeModel he).boundary γ y)) ?_).trans
        (ringMap_boundary_exp he δ y))
    funext v
    show ringExp ((3 / 2 * δ) • (2 / 3 : ℝ) • v) = ringExp (δ • v)
    rw [smul_smul]
    congr 2
    ring
  · exact (congrArg (ringMap β) ((tubeModel he).lift_boundary ringExp _ y)).trans
      (ringMap_boundary_exp he _ y)

/-- A band slowed down about one of its heights. -/
theorem isBand_squash {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I 1 X] {o : Manifold.Orientation I X}
    {γ : ℝ × Y.carrier → X} (h : IsBand o γ) (c : ℝ) :
    IsBand o fun p : ℝ × Y.carrier => γ (c + squash p.1, p.2) := by
  have hd : ∀ t, HasDerivAt (fun t => c + squash t) (1 / (1 + t ^ 2) / 8) t := fun t =>
    (hasDerivAt_squash t).const_add c
  have hp : ∀ t : ℝ, 0 < 1 / (1 + t ^ 2) / 8 := fun t => by positivity
  have hl : ∀ p : ℝ × Y.carrier, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (Prod.map (fun t => c + squash t) (id : Y.carrier → Y.carrier)) p := fun p =>
    IsLocalDiffeomorphAt.prodMap (RoundModel.lineMap_spec (contDiff_const.add contDiff_squash)
      (hd p.1) (hp p.1).ne') ((Diffeomorph.refl (𝓡 3) _ ∞).isLocalDiffeomorph p.2)
  refine ⟨fun p => (hl p).comp _ _ (h.1 _), fun p q e => ?_, fun p =>
    Manifold.Orientation.PreservesAt.comp (f := Prod.map (fun t => c + squash t) id) (h.2.2 _)
      (Manifold.Orientation.PreservesAt.prodMap
        (Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos (hd p.1) (hp p.1) _)
        (Y.orientation.preservesAt_id p.2) (hd p.1).differentiableAt.mdifferentiableAt
        mdifferentiableAt_id) ((h.1 _).mdifferentiableAt (by simp))
      ((hl p).mdifferentiableAt (by simp))⟩
  have h1 := h.2.1 e
  exact Prod.ext (injective_squash (add_left_cancel (congrArg Prod.fst h1 :)))
    (congrArg Prod.snd h1 :)

end RefinedNotions
