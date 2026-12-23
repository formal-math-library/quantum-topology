/-
Tests for trivial tangles in a ball.
-/
import Canon.Knot.BallTangle.Trivial
import Canon.Knot.BallTangle.Sanity

/-!
# Tests for trivial tangles

A diameter of a ball is a trivial tangle, in the equatorial disc or, after a reflection of the
ball, across it; so are two parallel chords, two strands twisted around each other by a full
turn, the empty tangle and the swirl, which is isotopic to a diameter.  Triviality is a property
of the pair of the ball and the tangle up to diffeomorphism, and so an invariant of isotopy.  A
diffeomorphism that flattens a tangle embeds it properly in the equatorial disc.  A tangle with a
closed component is not trivial.
-/

namespace Knot.BallTangleTrivialSanity

open Set Metric Knot.BallCurve Knot.BallTangleSanity
open scoped ContDiff

variable {c : EuclideanSpace ℝ (Fin 3)} {r : ℝ} {T T' : BallTangle c r}

/-! ### Diffeomorphisms of the ball -/

/-- The identity is a diffeomorphism of the ball. -/
theorem isBallDiffeomorphism_id (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    IsBallDiffeomorphism c r fun x => x :=
  ⟨contDiff_id.contDiffOn, fun _ hx => hx, fun x => x, contDiff_id.contDiffOn, fun _ hx => hx,
    fun _ _ => rfl, fun _ _ => rfl⟩

/-- The reflection that exchanges the first and the third coordinate direction is a
diffeomorphism of the ball. -/
theorem isBallDiffeomorphism_mirror (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    IsBallDiffeomorphism c r (mirror c) := by
  have hm : MapsTo (mirror c) (closedBall c r) (closedBall c r) := fun x hx => by
    rw [mem_closedBall, dist_mirror]
    exact hx
  exact ⟨(contDiff_mirror c).contDiffOn, hm, mirror c, (contDiff_mirror c).contDiffOn, hm,
    fun x _ => mirror_mirror c x, fun x _ => mirror_mirror c x⟩

/-- A screw motion about the first coordinate axis is a diffeomorphism of every ball about the
origin. -/
theorem isBallDiffeomorphism_screw (k r : ℝ) :
    IsBallDiffeomorphism (0 : EuclideanSpace ℝ (Fin 3)) r (screw k) := by
  have hm : ∀ k : ℝ, MapsTo (screw k) (closedBall (0 : EuclideanSpace ℝ (Fin 3)) r)
      (closedBall 0 r) := fun k x hx => by
    rw [mem_closedBall, dist_zero_right] at hx ⊢
    rwa [norm_screw]
  refine ⟨(contDiff_screw k).contDiffOn, hm k, screw (-k), (contDiff_screw (-k)).contDiffOn,
    hm (-k), fun x _ => screw_neg_screw k x, fun x _ => ?_⟩
  have := screw_neg_screw (-k) x
  rwa [neg_neg] at this

/-! ### Trivial tangles -/

/-- The empty tangle is trivial. -/
theorem isTrivial_emptyTangle (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    (emptyTangle c r).IsTrivial :=
  ⟨rfl, fun x => x, isBallDiffeomorphism_id c r, fun p hp => by
    rw [emptyTangle_carrier] at hp
    exact absurd hp (notMem_empty p)⟩

/-- A diameter in the equatorial disc of a ball is a trivial tangle. -/
theorem isTrivial_chordTangle (c : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1) (hv2 : v 2 = 0) :
    (chordTangle c hr hv).IsTrivial := by
  refine ⟨rfl, fun x => x, isBallDiffeomorphism_id c r, ?_⟩
  rintro p (hp | hp)
  · obtain ⟨i, t, -, rfl⟩ := mem_iUnion.1 hp
    show chord c r v t 2 = c 2
    simp [chord, hv2]
  · obtain ⟨j, -⟩ := mem_iUnion.1 hp
    exact j.elim0

/-- A diameter across the equatorial disc, in a direction orthogonal to the first coordinate
axis, is a trivial tangle: a reflection of the ball moves it into the equatorial disc. -/
theorem isTrivial_chordTangle_of_apply_zero (c : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1) (hv0 : v 0 = 0) :
    (chordTangle c hr hv).IsTrivial := by
  refine ⟨rfl, mirror c, isBallDiffeomorphism_mirror c r, ?_⟩
  rintro p (hp | hp)
  · obtain ⟨i, t, -, rfl⟩ := mem_iUnion.1 hp
    show mirror c (chord c r v t) 2 = c 2
    rw [mirror_eq_vec]
    simp [chord, hv0]
  · obtain ⟨j, -⟩ := mem_iUnion.1 hp
    exact j.elim0

/-- The vertical diameter of a ball is a trivial tangle. -/
theorem isTrivial_chordTangle_vertical (c : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r) :
    (chordTangle c hr norm_vec_zero_zero_one).IsTrivial :=
  isTrivial_chordTangle_of_apply_zero c hr norm_vec_zero_zero_one (vec_apply_zero 0 0 1)

/-- The ends of a trivial tangle need not lie on the equator of the ball: the upper end of the
vertical diameter does not.  So the diffeomorphism that moves a trivial tangle into the
equatorial disc cannot be asked to fix the sphere. -/
theorem exists_isTrivial_off_equator (c : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r) :
    ∃ T : BallTangle c r, T.IsTrivial ∧ ∃ p ∈ T.carrier ∩ sphere c r, p 2 ≠ c 2 := by
  refine ⟨chordTangle c hr norm_vec_zero_zero_one, isTrivial_chordTangle_vertical c hr,
    chord c r (vec 0 0 1) 1,
    ⟨Or.inl (mem_iUnion.2 ⟨⟨0, one_pos⟩, 1, right_mem_Icc.2 zero_le_one, rfl⟩),
      chord_one_mem_sphere hr norm_vec_zero_zero_one⟩, ?_⟩
  simp only [chord, mul_one, PiLp.add_apply, PiLp.smul_apply, vec_apply_two, smul_eq_mul]
  norm_num
  exact hr.ne'

/-- In every ball of positive radius there is a trivial tangle with one arc. -/
theorem exists_isTrivial (c : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r) :
    ∃ T : BallTangle c r, T.arcs = 1 ∧ T.IsTrivial :=
  ⟨chordTangle c hr norm_vec_one_zero_zero, rfl,
    isTrivial_chordTangle c hr norm_vec_one_zero_zero (vec_apply_two 1 0 0)⟩

/-- Two parallel chords in the equatorial disc form a trivial tangle. -/
theorem isTrivial_parallelTangle : parallelTangle.IsTrivial := by
  refine ⟨rfl, fun x => x, isBallDiffeomorphism_id 0 5, ?_⟩
  rintro p (hp | hp)
  · obtain ⟨i, t, -, rfl⟩ := mem_iUnion.1 hp
    simp [parallelTangle, chord]
  · obtain ⟨j, -⟩ := mem_iUnion.1 hp
    exact j.elim0

/-- Two strands that wind around each other by one full turn, a pure braid on two strands, in the
ball of radius `5` about the origin: the image of the two parallel chords under a screw motion. -/
noncomputable def twistedTangle : BallTangle (0 : EuclideanSpace ℝ (Fin 3)) 5 where
  arcs := 2
  circles := 0
  arc := fun i => helix (if i = 0 then 3 else -3)
  circle := fun j => j.elim0
  arc_contDiff := fun _ => contDiff_helix _
  circle_contDiff := fun j => j.elim0
  circle_periodic := fun j => j.elim0
  arc_deriv_ne_zero := fun _ t _ => by
    rw [deriv_helix, ← vec_zero, Ne, vec_eq_iff]
    norm_num
  circle_deriv_ne_zero := fun j => j.elim0
  arc_injective := fun i i' t _ t' _ h => by
    have ht : t = t' := by
      obtain ⟨h1, -, -⟩ := vec_eq_iff.1 h
      linarith
    subst ht
    refine ⟨?_, rfl⟩
    obtain ⟨-, h2, h3⟩ := vec_eq_iff.1 h
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * (2 * t - 1))
    fin_cases i <;> fin_cases i' <;> first | rfl | (exfalso; simp at h2 h3; nlinarith)
  circle_injective := fun j => j.elim0
  arc_ne_circle := fun _ j => j.elim0
  arc_mem_ball := fun i t ht => by
    have hi : ((if i = 0 then 3 else -3 : ℝ)) ^ 2 = 9 := by split_ifs <;> norm_num
    rw [mem_ball]
    refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [dist_helix_sq, hi]
    nlinarith [ht.1, ht.2]
  circle_mem_ball := fun j => j.elim0
  arc_zero_mem_sphere := fun i => by
    have hi : ((if i = 0 then 3 else -3 : ℝ)) ^ 2 = 9 := by split_ifs <;> norm_num
    rw [mem_sphere]
    refine (sq_eq_sq₀ dist_nonneg (by norm_num)).1 ?_
    rw [dist_helix_sq, hi]
    norm_num
  arc_one_mem_sphere := fun i => by
    have hi : ((if i = 0 then 3 else -3 : ℝ)) ^ 2 = 9 := by split_ifs <;> norm_num
    rw [mem_sphere]
    refine (sq_eq_sq₀ dist_nonneg (by norm_num)).1 ?_
    rw [dist_helix_sq, hi]
    norm_num
  arc_zero_transverse := fun i => by
    rw [deriv_helix_zero, helix_zero, sub_zero, inner_vec]
    norm_num
  arc_one_transverse := fun i => by
    rw [deriv_helix_one, helix_one, sub_zero, inner_vec]
    norm_num

/-- The two twisted strands do not lie in the equatorial disc. -/
theorem twistedTangle_not_flat :
    ¬ ∀ p ∈ twistedTangle.carrier, p 2 = (0 : EuclideanSpace ℝ (Fin 3)) 2 := by
  intro h
  have hmem : helix 3 (3 / 4) ∈ twistedTangle.carrier :=
    Or.inl (mem_iUnion.2 ⟨(0 : Fin 2), 3 / 4, ⟨by norm_num, by norm_num⟩, rfl⟩)
  have h2 := h _ hmem
  rw [helix_three_quarters] at h2
  norm_num at h2

/-- The two twisted strands form a trivial tangle: the opposite screw motion, a diffeomorphism of
the ball that moves the points of the sphere, untwists them to the two parallel chords in the
equatorial disc. -/
theorem isTrivial_twistedTangle : twistedTangle.IsTrivial := by
  refine ⟨rfl, screw (-(Real.pi / 4)), isBallDiffeomorphism_screw _ 5, ?_⟩
  rintro p (hp | hp)
  · obtain ⟨i, t, -, rfl⟩ := mem_iUnion.1 hp
    show screw (-(Real.pi / 4)) (helix _ t) 2 = _
    rw [screw_helix, chord_vec]
    simp
  · obtain ⟨j, -⟩ := mem_iUnion.1 hp
    exact j.elim0

/-! ### Triviality is a property of the pair of the ball and the tangle -/

/-- For a tangle all of whose components are arcs, the tangles of the source, triviality is what
the source says: the tangle is trivial exactly when some diffeomorphism of the ball onto itself
takes it into the equatorial disc. -/
theorem isTrivial_iff_of_circles_eq_zero (T : BallTangle c r) (h0 : T.circles = 0) :
    T.IsTrivial ↔ ∃ h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      IsBallDiffeomorphism c r h ∧ h '' T.carrier ⊆ {x ∈ closedBall c r | x 2 = c 2} := by
  constructor
  · rintro ⟨-, h, hh, hp⟩
    refine ⟨h, hh, ?_⟩
    rintro _ ⟨p, hpT, rfl⟩
    exact ⟨hh.2.1 (carrier_subset_closedBall T hpT), hp p hpT⟩
  · rintro ⟨h, hh, hsub⟩
    exact ⟨h0, h, hh, fun p hp => (hsub (mem_image_of_mem h hp)).2⟩

/-- A tangle that a diffeomorphism of the ball carries onto a trivial tangle is trivial, if it has
no closed components. -/
theorem isTrivial_of_image_eq {k : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hk : IsBallDiffeomorphism c r k) (hc : k '' T.carrier = T'.carrier) (h0 : T.circles = 0)
    (hT : T'.IsTrivial) : T.IsTrivial := by
  obtain ⟨-, h, hh, hp⟩ := hT
  refine ⟨h0, h ∘ k, isBallDiffeomorphism_comp hk hh, fun p hpT => ?_⟩
  exact hp (k p) (hc ▸ mem_image_of_mem k hpT)

/-- Triviality is an invariant of isotopy. -/
theorem isTrivial_of_isotopic (h : T.Isotopic T') (hT : T.IsTrivial) : T'.IsTrivial := by
  have h0 : T'.circles = 0 := circles_eq_zero_of_isotopic h hT.1
  obtain ⟨H, -, hd, -, -, hc, -⟩ := isotopic_symm h
  exact isTrivial_of_image_eq (hd 1 (right_mem_Icc.2 zero_le_one)) hc h0 hT

/-- The swirl is a trivial tangle: it is isotopic to a diameter in the equatorial disc. -/
theorem isTrivial_swirlTangle : swirlTangle.IsTrivial :=
  isTrivial_of_isotopic chordTangle_isotopic_swirlTangle
    (isTrivial_chordTangle 0 one_pos norm_vec_one_zero_zero (vec_apply_two 1 0 0))

/-! ### Diffeomorphisms that flatten a tangle -/

/-- A diffeomorphism that flattens a tangle is injective on the tangle: the flattened tangle is a
copy of the tangle. -/
theorem injOn_of_isFlattenedBy {h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hT : T.IsFlattenedBy h) : InjOn h T.carrier :=
  (injOn_of_isBallDiffeomorphism hT.1).mono (carrier_subset_closedBall T)

/-- A diffeomorphism that flattens a tangle takes the boundary points of the tangle, and no other
point of it, to the sphere, that is to the equator: the flattened tangle is properly embedded in
the equatorial disc. -/
theorem apply_mem_sphere_iff_of_isFlattenedBy
    {h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hT : T.IsFlattenedBy h)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ T.carrier) : h p ∈ sphere c r ↔ p ∈ sphere c r := by
  constructor
  · intro hs
    rw [← image_sphere_of_isBallDiffeomorphism hT.1] at hs
    obtain ⟨x, hx, e⟩ := hs
    rwa [← injOn_of_isBallDiffeomorphism hT.1 (sphere_subset_closedBall hx)
      (carrier_subset_closedBall T hp) e]
  · intro hs
    rw [← image_sphere_of_isBallDiffeomorphism hT.1]
    exact mem_image_of_mem h hs

/-- A diffeomorphism of the ball that flattens a tangle without closed components shows that the
tangle is trivial, and it takes the boundary points of the tangle, and no other point of it, to
the sphere: the flattened tangle is properly embedded in the equatorial disc. -/
theorem isTrivial_and_apply_mem_sphere_iff
    {h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (h0 : T.circles = 0)
    (hT : T.IsFlattenedBy h) :
    T.IsTrivial ∧ ∀ p ∈ T.carrier, (h p ∈ sphere c r ↔ p ∈ sphere c r) :=
  ⟨⟨h0, h, hT⟩, fun _ hp => apply_mem_sphere_iff_of_isFlattenedBy hT hp⟩

/-! ### Tangles that are not trivial -/

/-- A trivial tangle that is not empty has boundary points: all its components are arcs. -/
theorem carrier_inter_sphere_nonempty_of_isTrivial (hT : T.IsTrivial)
    (hne : T.carrier.Nonempty) : (T.carrier ∩ sphere c r).Nonempty := by
  obtain ⟨p, hp | hp⟩ := hne
  · obtain ⟨i, -⟩ := mem_iUnion.1 hp
    exact ⟨T.arc i 0, Or.inl (mem_iUnion.2 ⟨i, 0, left_mem_Icc.2 zero_le_one, rfl⟩),
      T.arc_zero_mem_sphere i⟩
  · obtain ⟨j, -⟩ := mem_iUnion.1 hp
    exact (hT.1 ▸ j).elim0

/-- The diameter with a circle around it is not a trivial tangle: it has a closed component. -/
theorem not_isTrivial_axisRingTangle : ¬ axisRingTangle.IsTrivial := fun h =>
  one_ne_zero h.1

end Knot.BallTangleTrivialSanity
