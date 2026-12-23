import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.SpherePair.Faces.Types
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.SpherePair.Graphs.Drawing
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Graphs.LevelArcs
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Graphs.MeridianDiscs
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Graphs.PulledLevel

/-!
# Drawing the intersection of two sphere levels

The trace on the sphere in the source runs in rays inside the meridian discs at its points, so it
pairs the ends of the rays by arcs. The map of the gluing carries these arcs to the sphere in the
target, a ray towards `u` at a point `z` to the ray towards `u` at the point `z * u ^ (-n)`.

## Main results

* `Canon.SpherePair.Gluing.GoodLevels.nonempty_drawing`
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff Real

attribute [local instance] finrank_real_complex_fact'

attribute [local instance] pulledLevel_fact pulledLevel_nonempty

namespace Canon.SpherePair

open PropertyR
open GordonLuecke (CircleLift exists_circleLift windingPoint exp_mul_windingPoint_zpow windingLabel
  pairing pairing_spec pairing_fst)

/-- Meridian discs at the numbered points of a level, as disjoint positive charts, reflected by
the signs of the crossings up to one sign. -/
private theorem exists_discs {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : ManifoldOrientation (𝓡 3) M) {f : Circle × ℂ → M} (L : SphereLevel f)
    (hf : IsOpenEmbedding f) (hfd : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f) :
    ∃ a, CircleLift L.points a ∧ ∃ (side : ZMod L.points.card → Bool)
      (χ : ZMod L.points.card → ℂ → Sphere2),
      (∀ i, ContDiffOn ℝ ∞ (fun w => (χ i w).1) (ball 0 2)) ∧ (∀ i, InjOn (χ i) (ball 0 2)) ∧
      (∀ i, ∀ w ∈ ball 0 2, 0 < chartDet (χ i) w) ∧
      (Pairwise fun i k => Disjoint (χ i '' ball 0 2) (χ k '' ball 0 2)) ∧
      (∀ i, ∀ w ∈ ball 0 2,
        L.collar (χ i (mirror (side i) w), 0) = f (Circle.exp (a i.val), w / 2)) ∧
      ∃ e : ℤˣ, ∀ i, side i = decide (L.crossingSign (Circle.exp (a i.val)) = e) := by
  obtain ⟨a, ha⟩ := exists_circleLift L.points
  have hon : ∀ i : ZMod L.points.card, ∀ w : ℂ, ‖w‖ ≤ 1 →
      f (Circle.exp (a i.val), w) ∈ range fun y => L.collar (y, 0) := fun i w hw =>
    (L.side_eq_zero_iff _).1 ((L.tube_mem_iff _ w hw).2 (ha.mem _))
  refine ⟨a, ha, exists_vertexCharts o L.collar_isOpenEmbedding
    L.collar_isLocalDiffeomorph hf.injective hfd (fun i => a i.val) _
    (fun i k h => by simpa [ha.exp_eq_iff] using h) (fun i w hw => hon i w hw.le) fun i => ?_⟩
  have hopen : ∀ᶠ θ in 𝓝 (a i.val), f (Circle.exp θ, 0) ∈ range L.collar := by
    refine (hf.continuous.comp
      (Circle.exp.continuous.prodMk continuous_const)).continuousAt.preimage_mem_nhds
      (L.collar_isOpenEmbedding.isOpen_range.mem_nhds ?_)
    obtain ⟨y, hy⟩ := hon i 0 (by simp)
    exact ⟨(y, 0), hy⟩
  filter_upwards [L.eventually_pos_iff hfd (ha.mem i.val) rfl, hopen] with θ hθ hr
  obtain ⟨⟨y, t⟩, hy⟩ := hr
  exact ⟨⟨(y, t), hy⟩, by
    rw [← hθ 0 (by simp), ← hy, L.collar_isOpenEmbedding.injective.extend_apply, L.side_collar]⟩

private theorem mirror_exp_mul (s : Bool) (x : ℝ) (u : Circle) :
    mirror s ((Circle.exp x * u : Circle) : ℂ) =
      (Circle.exp (if s then x else -x) : ℂ) * mirror s (u : ℂ) := by
  cases s
  · rw [mirror_false, mirror_false, Circle.coe_mul, map_mul, if_neg Bool.false_ne_true,
      Circle.exp_neg, Circle.coe_inv_eq_conj]
  · simp

/-- Round a point the next position anticlockwise in the chart is the next or the preceding
one. -/
private theorem exists_next_position {Z : Finset Circle} [NeZero Z.card] {a : ℤ → ℝ}
    (h : CircleLift Z a) {n : ℤ} (hn : n ≠ 0) {N : ℕ} (hN : n.natAbs = N) (c : ℝ) (s : Bool)
    (k : ZMod (N * Z.card)) :
    ∃ θ ∈ Ioc 0 (2 * π),
      mirror s (windingPoint a n c (if s == decide (0 < n) then k + 1 else k - 1).val : ℂ) =
        Complex.exp (θ * Complex.I) * mirror s (windingPoint a n c k.val : ℂ) ∧
      ∀ l : ZMod (N * Z.card), ∀ φ ∈ Ioo 0 θ, mirror s (windingPoint a n c l.val : ℂ) ≠
        Complex.exp ((φ : ℝ) * Complex.I) * mirror s (windingPoint a n c k.val : ℂ) := by
  subst hN
  have : NeZero n.natAbs := ⟨Int.natAbs_ne_zero.2 hn⟩
  set up : Bool := s == decide (0 < n) with hup
  set j : ℤ := (k.val : ℤ) with hj
  have hnext : windingPoint a n c (if up then k + 1 else k - 1).val =
      windingPoint a n c (if up then j + 1 else j - 1) :=
    (h.windingPoint_eq_iff hn c).2 (by cases up <;> simp [hj])
  -- the turn to the next position, signed as the reflection asks
  obtain ⟨θ, hθ, h1, h2⟩ : ∃ θ ∈ Ioc 0 (2 * π),
      windingPoint a n c (if up then j + 1 else j - 1) =
        Circle.exp (if s then θ else -θ) * windingPoint a n c j ∧
      ∀ i, ∀ φ ∈ Ioo 0 θ,
        windingPoint a n c i ≠ Circle.exp (if s then φ else -φ) * windingPoint a n c j := by
    obtain hn' | hn' := hn.lt_or_gt
    all_goals
      cases s
      all_goals
        simp only [hup, hn', hn'.not_gt, decide_true, decide_false, beq_self_eq_true,
          Bool.false_eq_true, if_true, if_false, beq_false, Bool.not_true, Bool.false_beq]
        first
        | obtain ⟨hθ, h1, h2⟩ := h.windingPoint_next hn c j
          simp only [Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, hn', Int.cast_neg,
            Int.cast_one, one_mul, neg_mul] at h1 h2
          exact ⟨_, hθ, h1, fun i φ hφ => h2 i φ hφ⟩
        | obtain ⟨hθ, h1, h2⟩ := h.windingPoint_next hn c (j - 1)
          simp only [Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, hn', Int.cast_neg,
            Int.cast_one, one_mul, neg_mul, sub_add_cancel] at hθ h1 h2
          refine ⟨_, hθ, ?_, fun i φ hφ he => h2 i _ ⟨sub_pos.2 hφ.2, sub_lt_self _ hφ.1⟩ ?_⟩
          · rw [h1, ← mul_assoc, ← Circle.exp_add]; simp
          · rw [he, h1, ← mul_assoc, ← Circle.exp_add]; congr 2; ring
  have hm : ∀ x : ℝ, mirror s
      ((Circle.exp (if s then x else -x) * windingPoint a n c j : Circle) : ℂ) =
      Complex.exp (x * Complex.I) * mirror s (windingPoint a n c j : ℂ) := fun x => by
    rw [mirror_exp_mul, Circle.coe_exp]; cases s <;> simp
  refine ⟨θ, hθ, by rw [hnext, h1, hm], fun l φ hφ he => h2 l.val φ hφ ?_⟩
  rw [← hm] at he
  exact Circle.coe_inj.1 ((mirror s).injective he)

private theorem beq_sides_ne {e u v c : ℤˣ} {s t : Bool}
    (h : (u * c = 1 ↔ s = true) ↔ ¬(v * c = 1 ↔ t = true)) :
    (decide (u = e) == s) ≠ (decide (v = e) == t) := by
  revert h
  cases s <;> cases t <;> rcases Int.units_eq_one_or e with rfl | rfl <;>
    rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases Int.units_eq_one_or v with rfl | rfl <;>
    rcases Int.units_eq_one_or c with rfl | rfl <;> simp

namespace Gluing.GoodLevels

variable {S : Gluing} (L : S.GoodLevels)

/-- The meridian discs on the two levels, as numbered charts. -/
private structure Discs where
  knotAngle : ℤ → ℝ
  knot_lift : CircleLift L.level.points knotAngle
  dualAngle : ℤ → ℝ
  dual_lift : CircleLift L.dualLevel.points dualAngle
  knotSide : ZMod L.level.points.card → Bool
  knotChart : ZMod L.level.points.card → ℂ → Sphere2
  contDiffOn_knotChart : ∀ l, ContDiffOn ℝ ∞ (fun w => (knotChart l w).1) (ball 0 2)
  injOn_knotChart : ∀ l, InjOn (knotChart l) (ball 0 2)
  knotDet_pos : ∀ l, ∀ w ∈ ball 0 2, 0 < chartDet (knotChart l) w
  disjoint_knotChart : Pairwise fun l k =>
    Disjoint (knotChart l '' ball 0 2) (knotChart k '' ball 0 2)
  collar_knotChart : ∀ l, ∀ w ∈ ball (0 : ℂ) 2,
    L.level.collar (knotChart l (mirror (knotSide l) w), 0) =
      S.tube (Circle.exp (knotAngle l.val), w / 2)
  knotSide_eq : ∃ e : ℤˣ, ∀ l,
    knotSide l = decide (L.level.crossingSign (Circle.exp (knotAngle l.val)) = e)
  dualSide : ZMod L.dualLevel.points.card → Bool
  dualChart : ZMod L.dualLevel.points.card → ℂ → Sphere2
  contDiffOn_dualChart : ∀ i, ContDiffOn ℝ ∞ (fun w => (dualChart i w).1) (ball 0 2)
  injOn_dualChart : ∀ i, InjOn (dualChart i) (ball 0 2)
  dualDet_pos : ∀ i, ∀ w ∈ ball 0 2, 0 < chartDet (dualChart i) w
  disjoint_dualChart : Pairwise fun i k =>
    Disjoint (dualChart i '' ball 0 2) (dualChart k '' ball 0 2)
  collar_dualChart : ∀ i, ∀ w ∈ ball (0 : ℂ) 2,
    L.dualLevel.collar (dualChart i (mirror (dualSide i) w), 0) =
      S.dualTube (Circle.exp (dualAngle i.val), w / 2)
  dualSide_eq : ∃ e : ℤˣ, ∀ i,
    dualSide i = decide (L.dualLevel.crossingSign (Circle.exp (dualAngle i.val)) = e)

private theorem nonempty_discs : Nonempty L.Discs := by
  obtain ⟨a, ha, sK, χK, a1, a2, a3, a4, a5, a6⟩ :=
    exists_discs S.source.orientation L.level S.tube_isOpenEmbedding S.tube_isLocalDiffeomorph
  obtain ⟨b, hb, sD, χD, b1, b2, b3, b4, b5, b6⟩ :=
    exists_discs S.target.orientation L.dualLevel S.dualTube_isOpenEmbedding
        S.dualTube_isLocalDiffeomorph
  exact ⟨⟨a, ha, b, hb, sK, χK, a1, a2, a3, a4, a5, a6, sD, χD, b1, b2, b3, b4, b5, b6⟩⟩

private theorem side_collar_zero {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] {y : Sphere2} {f : Circle × ℂ → X}
    (L : SphereLevel f) : L.side (L.collar (y, 0)) = 0 :=
  L.side_collar (y, 0)

/-- A zero off the knot is in the part that the map sends into the collar. -/
private theorem mem_collarPart_and_iff {x : S.source.carrier} :
    x ∈ (coreCircle S.tube)ᶜ ∩ S.map ⁻¹' range L.dualLevel.collar ∧
        L.dualLevel.side (S.map x) = 0 ↔
      x ∉ coreCircle S.tube ∧ L.dualLevel.side (S.map x) = 0 :=
  ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, L.dualLevel.mem_range_of_side_eq_zero h.2⟩, h.2⟩⟩

/-- The map of the levels given by the map of the surgery. -/
private def transfer : Sphere2 → Sphere2 :=
  sphereTransfer L.level.collar L.dualLevel.collar S.map

private theorem collar_transfer {y : Sphere2} (hy : y ∈ L.knotZeros) :
    L.dualLevel.collar (L.transfer y, 0) = S.map (L.level.collar (y, 0)) := by
  obtain ⟨y', hy'⟩ := (L.dualLevel.side_eq_zero_iff _).1 hy.2
  rw [transfer, sphereTransfer_of_eq L.dualLevel.collar_isOpenEmbedding hy'.symm]
  exact hy'

private theorem injOn_transfer : InjOn L.transfer L.knotZeros := fun y hy y' hy' h =>
  congrArg Prod.fst (L.level.collar_isOpenEmbedding.injective
    (a₁ := (y, (0 : ℝ))) (a₂ := (y', (0 : ℝ)))
    (S.injOn_map hy.1 hy'.1 (by rw [← L.collar_transfer hy, h, L.collar_transfer hy'])))

private theorem contMDiffAt_map {x : S.source.carrier} (hx : x ∈ (coreCircle S.tube)ᶜ) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ S.map x :=
  (S.isLocalDiffeomorphAt_map x hx).contMDiffAt

private theorem continuousOn_transfer : ContinuousOn L.transfer L.knotZeros := fun _ hy =>
  (contMDiffAt_sphereTransfer L.level.collar_isLocalDiffeomorph L.dualLevel.collar_isOpenEmbedding
    L.dualLevel.collar_isLocalDiffeomorph (contMDiffAt_map hy.1)
    ⟨_, L.collar_transfer hy⟩).continuousAt.continuousWithinAt

private theorem dualZeros_eq : L.dualZeros = L.transfer '' L.knotZeros := by
  ext y'
  constructor
  · rintro ⟨x, hx, hside, hmap⟩
    obtain ⟨y, rfl⟩ := (L.level.side_eq_zero_iff x).1 hside
    exact ⟨y, ⟨hx, by rw [hmap]; exact side_collar_zero _⟩,
      sphereTransfer_of_eq L.dualLevel.collar_isOpenEmbedding hmap⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, hy.1, side_collar_zero _, (L.collar_transfer hy).symm⟩

namespace Discs

variable {L} (C : L.Discs)

/-- The point of the circle a position on the level of the knot winds to. -/
private def turn (d : GraphDart (ZMod L.level.points.card)
    (S.framing.natAbs * L.dualLevel.points.card)) : Circle :=
  windingPoint C.dualAngle (-S.framing) (C.knotAngle d.1.val) d.2.val

/-- Where a ray leaves on the level of the knot. -/
private def knotPoint (d : GraphDart (ZMod L.level.points.card)
    (S.framing.natAbs * L.dualLevel.points.card)) : ℂ :=
  mirror (C.knotSide d.1) (C.turn d : ℂ)

/-- The two numberings of the ends. -/
private def pair : GraphDart (ZMod L.dualLevel.points.card)
    (S.framing.natAbs * L.level.points.card) ≃
      GraphDart (ZMod L.level.points.card) (S.framing.natAbs * L.dualLevel.points.card) :=
  pairing C.knot_lift C.dual_lift S.framing_ne_zero

/-- Where a ray leaves on the dual level. -/
private def dualPoint (d : GraphDart (ZMod L.dualLevel.points.card)
    (S.framing.natAbs * L.level.points.card)) : ℂ :=
  mirror (C.dualSide d.1) (windingPoint C.knotAngle S.framing (C.dualAngle d.1.val) d.2.val : ℂ)

private theorem norm_knotPoint (d) : ‖C.knotPoint d‖ = 1 := by
  rw [knotPoint, norm_mirror, Circle.norm_coe]

private theorem norm_dualPoint (d) : ‖C.dualPoint d‖ = 1 := by
  rw [dualPoint, norm_mirror, Circle.norm_coe]

private theorem exp_mul_turn (d) :
    Circle.exp (C.knotAngle d.1.val) * C.turn d ^ (-S.framing) =
      Circle.exp (C.dualAngle d.2.val) :=
  exp_mul_windingPoint_zpow _ (neg_ne_zero.2 S.framing_ne_zero) _ _

private theorem turn_pair (d) :
    C.turn (C.pair d) = windingPoint C.knotAngle S.framing (C.dualAngle d.1.val) d.2.val :=
  (pairing_spec C.knot_lift C.dual_lift S.framing_ne_zero d).2

private theorem exp_mul_turn_pair (d) :
    Circle.exp (C.knotAngle (C.pair d).1.val) * C.turn (C.pair d) ^ (-S.framing) =
      Circle.exp (C.dualAngle d.1.val) := by
  rw [pair, (pairing_spec C.knot_lift C.dual_lift S.framing_ne_zero d).1.trans
    (exp_mul_windingPoint_zpow C.knotAngle S.framing_ne_zero _ _).symm, ← pair, turn_pair,
    mul_assoc,
    ← zpow_add, add_neg_cancel, zpow_zero, mul_one]

private theorem mem_ball {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 2) {p : ℂ} (hp : ‖p‖ = 1) :
    (r : ℂ) * p ∈ ball (0 : ℂ) 2 := by simp [hp, abs_of_pos hr.1, hr.2]

/-- A point of a ray on the level of the knot, in the tube. -/
private theorem collar_knotRay (l) (u : Circle) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 2) :
    L.level.collar (C.knotChart l ((r : ℂ) * mirror (C.knotSide l) (u : ℂ)), 0) =
      S.tube (Circle.exp (C.knotAngle l.val), ((r / 2 : ℝ) : ℂ) * u) := by
  rw [← mirror_real_mul, C.collar_knotChart l _ (mem_ball hr (Circle.norm_coe u))]
  congr 2
  push_cast
  ring

/-- A point of a ray on the dual level, in the dual tube. -/
private theorem collar_dualRay (i) (u : Circle) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 2) :
    L.dualLevel.collar (C.dualChart i ((r : ℂ) * mirror (C.dualSide i) (u : ℂ)), 0) =
      S.dualTube (Circle.exp (C.dualAngle i.val), ((r / 2 : ℝ) : ℂ) * u) := by
  rw [← mirror_real_mul, C.collar_dualChart i _ (mem_ball hr (Circle.norm_coe u))]
  congr 2
  push_cast
  ring

private theorem map_tube_polar (z u : Circle) {r : ℝ} (hr : 0 < r) :
    S.map (S.tube (z, (r : ℂ) * u)) = S.dualTube (z * u ^ (-S.framing), (r : ℂ) * u) := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  exact S.map_tube_exp z θ hr

/-- A point of a ray is in the trace when the ray winds to a point of the dual level. -/
private theorem knotRay_mem_iff (l) (u : Circle) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 2) :
    C.knotChart l ((r : ℂ) * mirror (C.knotSide l) (u : ℂ)) ∈ L.knotZeros ↔
      Circle.exp (C.knotAngle l.val) * u ^ (-S.framing) ∈ L.dualLevel.points := by
  have hr2 : 0 < r / 2 := half_pos hr.1
  show L.level.collar _ ∉ _ ∧ L.dualLevel.side (S.map _) = 0 ↔ _
  rw [C.collar_knotRay l u hr, map_tube_polar _ _ hr2, L.dualLevel.tube_mem_iff _ _ (by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr2.le]
    linarith [hr.2])]
  exact and_iff_right (S.tube_notMem_coreCircle _ _ hr2)

/-- The rays correspond under the map. -/
private theorem transfer_ray (d) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 2) :
    C.knotChart (C.pair d).1 ((r : ℂ) * C.knotPoint (C.pair d)) ∈ L.knotZeros ∧
      L.transfer (C.knotChart (C.pair d).1 ((r : ℂ) * C.knotPoint (C.pair d))) =
        C.dualChart d.1 ((r : ℂ) * C.dualPoint d) := by
  refine ⟨(C.knotRay_mem_iff _ _ hr).2 (by rw [C.exp_mul_turn_pair]; exact C.dual_lift.mem _),
    sphereTransfer_of_eq L.dualLevel.collar_isOpenEmbedding ?_⟩
  rw [knotPoint, C.collar_knotRay _ _ hr, map_tube_polar _ _ (half_pos hr.1),
    C.exp_mul_turn_pair, dualPoint, ← C.turn_pair, C.collar_dualRay _ _ hr]

/-- Inside the discs on the level of the knot the trace is the rays. -/
private theorem mem_knotZeros_iff (l) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 2) :
    C.knotChart l w ∈ L.knotZeros ↔
      ∃ d r, d.1 = l ∧ r ∈ Ioo (0 : ℝ) 2 ∧ w = (r : ℂ) * C.knotPoint d := by
  refine ⟨fun h => ?_, ?_⟩
  · have hw0 : w ≠ 0 := fun h0 => h.1 ⟨Circle.exp (C.knotAngle l.val), by
      have := C.collar_knotChart l 0 (mem_ball_self two_pos)
      rw [map_zero] at this
      simpa [h0] using this.symm⟩
    have hr : ‖w‖ ∈ Ioo (0 : ℝ) 2 := ⟨norm_pos_iff.2 hw0, mem_ball_zero_iff.1 hw⟩
    set u := Circle.exp (Complex.arg (mirror (C.knotSide l) w)) with hu
    have hpol : w = (‖w‖ : ℂ) * mirror (C.knotSide l) (u : ℂ) := by
      rw [← mirror_real_mul, ← norm_mirror (C.knotSide l), hu, Circle.coe_exp,
        Complex.norm_mul_exp_arg_mul_I, mirror_mirror]
    rw [hpol, C.knotRay_mem_iff l u hr] at h
    obtain ⟨j, hj⟩ := C.dual_lift.exists_windingPoint_eq (neg_ne_zero.2 S.framing_ne_zero)
      (C.knotAngle l.val) h
    refine ⟨(l, j), ‖w‖, rfl, hr, ?_⟩
    rwa [knotPoint, turn, (C.dual_lift.windingPoint_eq_iff
      (neg_ne_zero.2 S.framing_ne_zero) _ (k := j)).2 (by simp), hj]
  · rintro ⟨d, r, rfl, hr, rfl⟩
    exact (C.knotRay_mem_iff _ _ hr).2 (by rw [C.exp_mul_turn]; exact C.dual_lift.mem _)

/-- Only the rays on the level of the knot are carried into the discs on the dual level. -/
private theorem exists_ray_of_transfer_eq {y : Sphere2} (hy : y ∈ L.knotZeros) (i) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 2) (h : L.transfer y = C.dualChart i w) :
    ∃ d r, d.1 = i ∧ r ∈ Ioo (0 : ℝ) 2 ∧
      y = C.knotChart (C.pair d).1 ((r : ℂ) * C.knotPoint (C.pair d)) ∧
      w = (r : ℂ) * C.dualPoint d := by
  have hx : S.map (L.level.collar (y, 0)) ∉ coreCircle S.dualTube :=
    S.image_map.subset (mem_image_of_mem _ hy.1)
  have hc := C.collar_dualChart i _ (mapsTo_mirror (C.dualSide i) hw)
  rw [mirror_mirror, ← h, L.collar_transfer hy] at hc
  have hw0 : w ≠ 0 := fun h0 => hx ⟨Circle.exp (C.dualAngle i.val), by rw [hc, h0]; simp⟩
  have hr : ‖w‖ ∈ Ioo (0 : ℝ) 2 := ⟨norm_pos_iff.2 hw0, mem_ball_zero_iff.1 hw⟩
  set u := Circle.exp (Complex.arg (mirror (C.dualSide i) w)) with hu
  have hpol : mirror (C.dualSide i) w = (‖w‖ : ℂ) * u := by
    rw [← norm_mirror (C.dualSide i), hu, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
  set z := Circle.exp (C.dualAngle i.val) * u ^ S.framing
  have hr2 : 0 < ‖w‖ / 2 := half_pos hr.1
  have hxz : L.level.collar (y, 0) = S.tube (z, ((‖w‖ / 2 : ℝ) : ℂ) * u) := by
    refine S.injOn_map hy.1 (S.tube_notMem_coreCircle _ _ hr2) ?_
    rw [hc, map_tube_polar _ _ hr2, mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one,
      hpol]
    congr 2
    push_cast
    ring
  have hz : z ∈ L.level.points := (L.level.tube_mem_iff z _ (by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr2.le]
    linarith [hr.2])).1
      (hxz ▸ side_collar_zero _)
  obtain ⟨j, hj⟩ := C.knot_lift.exists_windingPoint_eq S.framing_ne_zero (C.dualAngle i.val) hz
  have hd : windingPoint C.knotAngle S.framing (C.dualAngle i.val)
      ((j : ZMod (S.framing.natAbs * L.level.points.card)).val) = u :=
    ((C.knot_lift.windingPoint_eq_iff S.framing_ne_zero _).2 (by simp)).trans hj
  refine ⟨(i, j), ‖w‖, rfl, hr, congrArg Prod.fst
    (L.level.collar_isOpenEmbedding.injective (a₁ := (y, (0 : ℝ))) (a₂ := (_, (0 : ℝ))) ?_), ?_⟩
  · rw [knotPoint, C.collar_knotRay _ _ hr, hxz, C.turn_pair, hd]
    congr 2
    rw [pair, (pairing_spec C.knot_lift C.dual_lift S.framing_ne_zero _).1.trans
      (exp_mul_windingPoint_zpow C.knotAngle S.framing_ne_zero (C.dualAngle i.val) _).symm, hd]
  · rw [dualPoint, hd, ← mirror_real_mul, ← hpol, mirror_mirror]

/-- The trace on the level of the knot, with the meridian discs at the points of the knot. -/
private def rays : RayLevel (ZMod L.level.points.card)
    (GraphDart (ZMod L.level.points.card) (S.framing.natAbs * L.dualLevel.points.card)) where
  centre l := C.knotChart l 0
  dom := pulledDom L.level.collar ((coreCircle S.tube)ᶜ ∩ S.map ⁻¹' range L.dualLevel.collar)
  level := pulledFun L.level.collar fun x => L.dualLevel.side (S.map x)
  isOpen_dom := isOpen_pulledDom L.level.collar_isOpenEmbedding.continuous
    (isOpen_collarPart L.dualLevel)
  smul_mem _ hv _ hs := smul_mem_pulledDom hv hs
  level_smul _ hv _ hs := pulledFun_smul hv hs
  contDiffOn := contDiffOn_pulledFun L.level.collar_isLocalDiffeomorph fun x hx =>
    contMDiffAt_side_map L.dualLevel hx
  regular y hy h0 := by
    rw [coe_mem_pulledDom_iff] at hy
    rw [pulledFun_coe] at h0
    exact fderiv_pulledFun_ne L.level.collar_isLocalDiffeomorph
      L.level.collar_isOpenEmbedding.continuous (isOpen_collarPart L.dualLevel)
      (fun x hx => contMDiffAt_side_map L.dualLevel hx) hy
      ((L.level.contMDiffAt_side (mem_range_self _)).mdifferentiableAt (by simp))
      (fun _ => side_collar_zero _) (L.transverse _ hy.1 (side_collar_zero _) h0)
  centre_notMem l h := by
    refine ((coe_mem_pulledDom_iff _).1 h.1).1 ⟨Circle.exp (C.knotAngle l.val), ?_⟩
    simpa using (C.collar_knotChart l 0 (mem_ball_self two_pos)).symm
  isClosed_union := by
    convert (isClosed_trace_union L.dualLevel).preimage
      (L.level.collar_isOpenEmbedding.continuous.comp (Continuous.prodMk_left (0 : ℝ)) :
        Continuous fun y : Sphere2 => L.level.collar (y, 0)) using 1
    ext y
    simp only [mem_union, mem_ofPred_eq, coe_mem_pulledDom_iff, pulledFun_coe,
      mem_collarPart_and_iff L]
    simp only [mem_preimage, mem_union, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, comp_apply,
      mem_range]
    refine or_congr Iff.rfl ⟨?_, fun ⟨p, hp⟩ => ?_⟩
    · rintro ⟨l, rfl⟩
      exact ⟨Circle.exp (C.knotAngle l.val),
        by simpa using (C.collar_knotChart l 0 (mem_ball_self two_pos)).symm⟩
    · obtain ⟨k, hk⟩ := C.knot_lift.range_exp.symm.subset
        ((L.level.tube_mem_iff p 0 (by simp)).1 ((L.level.side_eq_zero_iff _).2 ⟨y, hp.symm⟩))
      refine ⟨k, congrArg Prod.fst (L.level.collar_isOpenEmbedding.injective
        (a₁ := (C.knotChart k 0, (0 : ℝ))) (a₂ := (y, (0 : ℝ))) ?_)⟩
      have := C.collar_knotChart k 0 (mem_ball_self two_pos)
      rw [map_zero, zero_div, (C.knot_lift.exp_eq_iff (k := k)).2 (by simp)] at this
      simp only at hk hp
      rw [hk] at this
      exact this.trans hp
  chart := C.knotChart
  centre_eq _ := rfl
  contDiffOn_chart := C.contDiffOn_knotChart
  injOn_chart := C.injOn_knotChart
  chartDet_pos := C.knotDet_pos
  disjoint_chart := C.disjoint_knotChart
  base := Prod.fst
  point := C.knotPoint
  norm_point := C.norm_knotPoint
  eq_of_point_eq := fun {d e} hb hp => by
    obtain ⟨l, k⟩ := d
    obtain ⟨l', k'⟩ := e
    obtain rfl : l = l' := hb
    have h := (C.dual_lift.windingPoint_eq_iff (neg_ne_zero.2 S.framing_ne_zero) _).1
      (Circle.coe_inj.1 ((mirror (C.knotSide l)).injective hp))
    rw [Int.natAbs_neg] at h
    simpa using h
  mem_zeros_iff l w hw := by
    refine Iff.trans ?_ (C.mem_knotZeros_iff l hw)
    simp only [PuncturedLevel.zeros, knotZeros, mem_ofPred_eq, coe_mem_pulledDom_iff, pulledFun_coe,
      mem_collarPart_and_iff L]

private theorem zeros_rays : C.rays.zeros = L.knotZeros := by
  ext y
  simp only [rays, PuncturedLevel.zeros, knotZeros, mem_ofPred_eq, coe_mem_pulledDom_iff,
    pulledFun_coe, mem_collarPart_and_iff L]

/-- Across a ray the side of the dual level rises with the sign of the crossing it winds to,
turned by that of the framing. -/
private theorem raySlope_pos_iff (d) (hne : C.rays.raySlope d ≠ 0) : 0 < C.rays.raySlope d ↔
    ((L.dualLevel.crossingSign (Circle.exp (C.dualAngle d.2.val)) *
      (if S.framing < 0 then 1 else -1) = 1) ↔ C.knotSide d.1 = true) := by
  obtain ⟨a, ha⟩ := Circle.exp_surjective (C.turn d)
  set s := C.knotSide d.1 with hs
  set p := C.knotPoint d with hp
  set F : ℂ → EuclideanSpace ℝ (Fin 3) := fun w => (C.knotChart d.1 w).1
  set G := C.rays.level
  have hp2 : p ∈ ball (0 : ℂ) 2 := by simp [p, C.norm_knotPoint]
  have hF : HasFDerivAt F (fderiv ℝ F p) p :=
    (((C.contDiffOn_knotChart d.1).differentiableOn (by simp)).differentiableAt
      (isOpen_ball.mem_nhds hp2)).hasFDerivAt
  have hexp : HasDerivAt (fun θ : ℝ => (Circle.exp θ : ℂ))
      ((Circle.exp a : ℂ) * Complex.I) a := by
    simpa [Circle.coe_exp] using ((hasDerivAt_id a).ofReal_comp.mul_const Complex.I).cexp
  have hh : HasDerivAt (fun θ : ℝ => mirror s (Circle.exp θ : ℂ))
      (mirror s ((Circle.exp a : ℂ) * Complex.I)) a :=
    ((mirror s : ℂ →L[ℝ] ℂ).hasFDerivAt).comp_hasDerivAt a hexp
  have hpa : p = mirror s (Circle.exp a : ℂ) := by rw [ha]; rfl
  have hzero : C.knotChart d.1 p ∈ L.knotZeros :=
    (C.mem_knotZeros_iff d.1 hp2).2 ⟨d, 1, rfl, ⟨one_pos, one_lt_two⟩, by simp [p]⟩
  rw [← C.zeros_rays] at hzero
  obtain ⟨hdom, hval⟩ := hzero
  have hG : HasFDerivAt G (fderiv ℝ G (F p)) (F p) :=
    ((C.rays.contDiffOn.differentiableOn (by simp)).differentiableAt
      (C.rays.isOpen_dom.mem_nhds hdom)).hasFDerivAt
  set D := fderiv ℝ G (F p) (fderiv ℝ F p (mirror s ((Circle.exp a : ℂ) * Complex.I)))
  have hg : HasDerivAt (fun θ => G (F (mirror s (Circle.exp θ : ℂ)))) D a :=
    HasFDerivAt.comp_hasDerivAt_of_eq a hG (HasFDerivAt.comp_hasDerivAt_of_eq a hF hh hpa)
      (by rw [hpa])
  have hev : ∀ᶠ θ in 𝓝 a, (0 < G (F (mirror s (Circle.exp θ : ℂ))) ↔
      0 < (((L.dualLevel.crossingSign (Circle.exp (C.dualAngle d.2.val)) *
        if S.framing < 0 then 1 else -1 : ℤˣ) : ℤ) : ℝ) * (θ - a)) := by
    filter_upwards [eventually_meridian_sign L.dualLevel (C.dual_lift.mem d.2.val)
      (x := C.knotAngle d.1.val) (θ₀ := a) (by
        rw [← C.exp_mul_turn d, ha, mul_left_comm, ← zpow_add, add_neg_cancel, zpow_zero,
          mul_one])] with θ hθ
    have hc : L.level.collar (C.knotChart d.1 (mirror s (Circle.exp θ : ℂ)), 0) =
        S.tube (Circle.exp (C.knotAngle d.1.val), ((1 / 2 : ℝ) : ℂ) * Circle.exp θ) := by
      simpa [s] using C.collar_knotRay d.1 (Circle.exp θ) ⟨one_pos, one_lt_two⟩
    simp only [G, F, rays, pulledFun_coe, hc]
    exact hθ
  have hD : D = if s then C.rays.raySlope d else -C.rays.raySlope d := by
    show D = if s then fderiv ℝ G (F p) (fderiv ℝ F p (Complex.I * p))
      else -fderiv ℝ G (F p) (fderiv ℝ F p (Complex.I * p))
    simp only [D]
    rw [hpa]
    cases s <;> simp [mul_comm Complex.I]
  have hD0 : D ≠ 0 := by rw [hD]; split <;> simpa using hne
  have key := deriv_pos_iff_eq_one hg (by rw [← hpa]; exact hval) hD0 hev
  rw [hD] at key
  cases hsd : C.knotSide d.1 with
  | true =>
    rw [hs, hsd, if_pos rfl] at key
    exact key.trans (iff_true_right (hs.trans hsd)).symm
  | false =>
    rw [hs, hsd, if_neg Bool.false_ne_true, neg_pos] at key
    simp only [hs, hsd, Bool.false_eq_true, iff_false]
    rw [← key, not_lt]
    exact ⟨le_of_lt, fun h => h.lt_of_ne hne.symm⟩

end Discs

/-- The step to the next position anticlockwise. -/
private def step {V : Type*} {N : ℕ} (up : V → Bool) : Equiv.Perm (GraphDart V N) :=
  Equiv.prodShear (Equiv.refl V) fun v => if up v then Equiv.addRight 1 else Equiv.subRight 1

private theorem step_apply {V : Type*} {N : ℕ} (up : V → Bool) (d : GraphDart V N) :
    step up d = (d.1, if up d.1 then d.2 + 1 else d.2 - 1) := by
  cases h : up d.1 <;> simp [step, h]

/-- **The two drawings exist.** -/
theorem nonempty_drawing : Nonempty L.Drawing := by
  classical
  obtain ⟨C⟩ := L.nonempty_discs
  obtain ⟨flip, arc, hff, hfne, hac, has, had, hai, ha0, haf, heq, haz, -, hchart, hclosed,
    hslope, hsigns⟩ := C.rays.exists_arcs
  have hz : ∀ d t, arc d t ∈ L.knotZeros := fun d t => C.zeros_rays ▸ haz d t
  have hmap : ∀ d t, S.map (L.level.collar (arc d t, 0)) ∉ coreCircle S.dualTube := fun d t =>
    S.image_map.subset (mem_image_of_mem _ (hz d t).1)
  have hsmT := fun d => contDiff_sphereTransfer_comp L.level.collar_isOpenEmbedding
    L.level.collar_isLocalDiffeomorph L.dualLevel.collar_isOpenEmbedding
    L.dualLevel.collar_isLocalDiffeomorph (has d) (had d) (fun t => contMDiffAt_map (hz d t).1)
    (fun t => S.contMDiffAt_invMap (hmap d t)) (fun t => S.invMap_map (hz d t).1)
    (fun t => ⟨_, L.collar_transfer (hz d t)⟩)
  -- the drawing on the level of the knot
  let GK : SphereGraph (ZMod L.level.points.card)
      (GraphDart (ZMod L.level.points.card) (S.framing.natAbs * L.dualLevel.points.card)) :=
    { chart := C.knotChart
      contDiffOn_chart := C.contDiffOn_knotChart
      injOn_chart := C.injOn_knotChart
      chartDet_pos := C.knotDet_pos
      disjoint_chart := C.disjoint_knotChart
      base := Prod.fst
      point := C.knotPoint
      norm_point := C.norm_knotPoint
      eq_of_point_eq := C.rays.eq_of_point_eq
      flip := flip
      flip_flip := hff
      flip_ne := hfne
      rotation := step fun l => C.knotSide l == decide (S.framing < 0)
      base_rotation := fun d => by simp [step_apply]
      rotation_next := fun ⟨l, k⟩ => by
        obtain ⟨θ, hθ, h1, h2⟩ := exists_next_position C.dual_lift
          (neg_ne_zero.2 S.framing_ne_zero) (Int.natAbs_neg _) (C.knotAngle l.val) (C.knotSide l) k
        simp only [Int.neg_pos] at h1
        refine ⟨θ, hθ, by rw [step_apply]; exact h1, ?_⟩
        rintro ⟨l', k'⟩ hb
        obtain rfl : l' = l := hb
        exact h2 k'
      arc := arc
      continuousOn_arc := hac
      contDiffOn_arc := fun d => ((has d).of_le (by simp)).contDiffOn
      deriv_arc_ne := fun d t _ => had d t
      injOn_arc := hai
      arc_zero := ha0
      arc_flip := haf
      eq_of_arc_eq := fun hs ht h => heq _ _ _ _ hs ht h
      chart_mem_arcs := hchart }
  -- the drawing on the dual level
  let GD : SphereGraph (ZMod L.dualLevel.points.card)
      (GraphDart (ZMod L.dualLevel.points.card) (S.framing.natAbs * L.level.points.card)) :=
    { chart := C.dualChart
      contDiffOn_chart := C.contDiffOn_dualChart
      injOn_chart := C.injOn_dualChart
      chartDet_pos := C.dualDet_pos
      disjoint_chart := C.disjoint_dualChart
      base := Prod.fst
      point := C.dualPoint
      norm_point := C.norm_dualPoint
      eq_of_point_eq := fun {d e} hb hp => by
        obtain ⟨i, j⟩ := d
        obtain ⟨i', j'⟩ := e
        obtain rfl : i = i' := hb
        simpa using (C.knot_lift.windingPoint_eq_iff S.framing_ne_zero _).1
          (Circle.coe_inj.1 ((mirror (C.dualSide i)).injective hp))
      flip := (C.pair.trans flip).trans C.pair.symm
      flip_flip := fun d => by simp [hff]
      flip_ne := fun d h => hfne (C.pair d) (C.pair.symm_apply_eq.1 h)
      rotation := step fun i => C.dualSide i == decide (0 < S.framing)
      base_rotation := fun d => by simp [step_apply]
      rotation_next := fun ⟨i, j⟩ => by
        obtain ⟨θ, hθ, h1, h2⟩ := exists_next_position C.knot_lift S.framing_ne_zero rfl
          (C.dualAngle i.val) (C.dualSide i) j
        refine ⟨θ, hθ, by rw [step_apply]; exact h1, ?_⟩
        rintro ⟨i', j'⟩ hb
        obtain rfl : i' = i := hb
        exact h2 j'
      arc := fun d t => L.transfer (arc (C.pair d) t)
      continuousOn_arc := fun d => L.continuousOn_transfer.comp (hac _) fun t _ => hz _ t
      contDiffOn_arc := fun d => ((hsmT _).1.of_le (by simp)).contDiffOn
      deriv_arc_ne := fun d t _ => (hsmT _).2 t
      injOn_arc := fun d s hs t ht h => hai _ hs ht (L.injOn_transfer (hz _ s) (hz _ t) h)
      arc_zero := fun d => by
        rw [ha0]
        simpa [Discs.rays] using (C.transfer_ray d (r := 1) ⟨one_pos, one_lt_two⟩).2
      arc_flip := fun d t => by simp [haf]
      eq_of_arc_eq := fun {d e s t} hs ht h => by
        rcases heq _ _ _ _ hs ht (L.injOn_transfer (hz _ s) (hz _ t) h) with h | h
        · exact Or.inl (C.pair.injective h)
        · exact Or.inr (C.pair.eq_symm_apply.2 h)
      chart_mem_arcs := fun i w hw => by
        simp only [mem_iUnion, mem_image]
        constructor
        · rintro ⟨d, t, ht, he⟩
          obtain ⟨e, r, rfl, hr, hy, hwr⟩ := C.exists_ray_of_transfer_eq (hz _ t) i hw he
          have hball := Discs.mem_ball (p := C.knotPoint (C.pair e)) hr (C.norm_knotPoint _)
          obtain ⟨d', r', -, hr', hw'⟩ :=
            (hchart _ _ hball).1 (mem_iUnion.2 ⟨C.pair d, t, ht, hy⟩)
          obtain rfl : r = r' := by
            have := congrArg (fun z : ℂ => ‖z‖) hw'
            simpa [C.norm_knotPoint, C.rays.norm_point, abs_of_pos hr.1,
              abs_of_pos (zero_lt_one.trans_le hr'.1)] using this
          exact ⟨e, r, rfl, hr', hwr⟩
        · rintro ⟨e, r, rfl, hr, rfl⟩
          have hr0 : r ∈ Ioo (0 : ℝ) 2 := ⟨zero_lt_one.trans_le hr.1, hr.2⟩
          obtain ⟨d, t, ht, he⟩ := mem_iUnion.1 ((hchart _ _
            (Discs.mem_ball hr0 (C.norm_knotPoint (C.pair e)))).2 ⟨C.pair e, r, rfl, hr, rfl⟩)
          exact ⟨C.pair.symm d, t, ht, by
            rw [Equiv.apply_symm_apply, he]; exact (C.transfer_ray e hr0).2⟩ }
  -- the carriers correspond
  have hcarrier : ∀ y ∈ L.knotZeros, L.transfer y ∈ GD.carrier ↔ y ∈ GK.carrier := by
    intro y hy
    simp only [SphereGraph.carrier, mem_union, mem_iUnion, mem_image]
    refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · rintro ⟨i, w, hw, he⟩
      obtain ⟨e, r, -, hr, hye, rfl⟩ := C.exists_ray_of_transfer_eq hy i
        (SphereGraph.closedBall_subset_ball hw) he.symm
      refine ⟨(C.pair e).1, _, ?_, hye.symm⟩
      simpa [C.norm_dualPoint, C.norm_knotPoint] using hw
    · rintro ⟨l, w, hw, rfl⟩
      obtain ⟨d, r, rfl, hr, rfl⟩ :=
        (C.mem_knotZeros_iff l (SphereGraph.closedBall_subset_ball hw)).1 hy
      obtain ⟨e, rfl⟩ := C.pair.surjective d
      refine ⟨e.1, _, ?_, (C.transfer_ray e hr).2.symm⟩
      simpa [C.norm_dualPoint, C.norm_knotPoint] using hw
    · rintro ⟨d, t, ht, he⟩
      exact ⟨C.pair d, t, ht, L.injOn_transfer (hz _ t) hy he⟩
    · rintro ⟨d, t, ht, rfl⟩
      exact ⟨C.pair.symm d, t, ht, by simp [GD, GK]⟩
  have hclK : IsClosed (L.knotZeros \ GK.carrier) := by rw [← C.zeros_rays]; exact hclosed
  have hclD : IsClosed (L.dualZeros \ GD.carrier) := by
    have h : L.dualZeros \ GD.carrier = L.transfer '' (L.knotZeros \ GK.carrier) := by
      rw [L.dualZeros_eq]
      ext y'
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hn⟩
        exact ⟨y, ⟨hy, fun h => hn ((hcarrier y hy).2 h)⟩, rfl⟩
      · rintro ⟨y, ⟨hy, hn⟩, rfl⟩
        exact ⟨⟨y, hy, rfl⟩, fun h => hn ((hcarrier y hy).1 h)⟩
    rw [h]
    exact (hclK.isCompact.image_of_continuousOn
      (L.continuousOn_transfer.mono sdiff_subset)).isClosed
  obtain ⟨eK, heK⟩ := C.knotSide_eq
  obtain ⟨eD, heD⟩ := C.dualSide_eq
  have hdecide : ∀ (e u v : ℤˣ), decide (u = e) = decide (v = e) ↔ u = v := fun e u v => by
    rcases Int.units_eq_one_or e with rfl | rfl <;>
      rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or v with rfl | rfl <;> simp
  refine ⟨{
    knotAngle := C.knotAngle
    knot_lift := C.knot_lift
    dualAngle := C.dualAngle
    dual_lift := C.dual_lift
    knotSide := C.knotSide
    dualSide := C.dualSide
    knotSide_eq_iff := fun l l' => by rw [heK, heK, hdecide]
    dualSide_eq_iff := fun i i' => by rw [heD, heD, hdecide]
    knotDraw := GK
    dualDraw := GD
    collar_knotDraw := C.collar_knotChart
    collar_dualDraw := C.collar_dualChart
    base_knotDraw := fun _ => rfl
    base_dualDraw := fun _ => rfl
    point_knotDraw := fun _ => rfl
    point_dualDraw := fun _ => rfl
    rotation_knotDraw := step_apply fun l => C.knotSide l == decide (S.framing < 0)
    rotation_dualDraw := step_apply fun i => C.dualSide i == decide (0 < S.framing)
    flip_pairing := fun d => C.pair.apply_symm_apply _
    parity := fun d => ?_
    arc_notMem := fun d t _ => (hz d t).1
    map_arc := fun d t _ => (L.collar_transfer (hz (C.pair d) t)).symm
    isClosed_knotCircles := hclK
    isClosed_dualCircles := hclD }⟩
  have hfl : C.pair (GD.flip d) = flip (C.pair d) := C.pair.apply_symm_apply _
  have hl : ∀ x, windingLabel S.framing.natAbs L.level.points.card x.2 = (C.pair x).1 := fun x =>
    (pairing_fst C.knot_lift C.dual_lift S.framing_ne_zero x).symm
  have hi : ∀ x, C.dualSide x.1 = decide
      (L.dualLevel.crossingSign (Circle.exp (C.dualAngle (C.pair x).2.val)) = eD) := fun x => by
    rw [heD, ← C.exp_mul_turn_pair x, C.exp_mul_turn]
  rw [hl, hl, hi, hi, hfl]
  have h1 := C.raySlope_pos_iff (C.pair d) (hslope _)
  have h2 := C.raySlope_pos_iff (flip (C.pair d)) (hslope _)
  rw [hsigns, ← not_le] at h2
  have h3 : ∀ (A B : Prop), (0 < C.rays.raySlope (C.pair d) ↔ A) →
      (¬ 0 ≤ C.rays.raySlope (C.pair d) ↔ B) → (A ↔ ¬B) := fun A B hA hB => by
    rw [← hA, ← hB, not_not]
    exact ⟨le_of_lt, fun h => h.lt_of_ne (hslope _).symm⟩
  have h := h3 _ _ h1 h2
  exact beq_sides_ne h

end Gluing.GoodLevels

end Canon.SpherePair

end
