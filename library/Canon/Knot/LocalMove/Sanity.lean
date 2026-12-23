/-
Tests for local moves of knots.
-/
import Canon.Knot.LocalMove
import Canon.Knot.BallTangle.Sanity
import Canon.Lemmas.Knot.BallTangleExamples
import Canon.Knot.Standard
import Canon.Lemmas.Knot.OrientedImage
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Tests for local moves

The ends of the two tangles of a move agree with their directions; a chord and the reversed
chord are no move. The crossing change is a move, and it changes every knot to which it is
applied. Any two knots are related by some move, the move of the empty tangles changes no knot,
and the opposite move gives the opposite relation.
-/

namespace Knot.LocalMove.Sanity

open Set Metric
open scoped ContDiff Manifold

open BallCurve

/-! ### The two tangles of a move -/

/-- The two tangles of a move have the same oriented points on the boundary sphere: the same
ends, directed in the same way. -/
theorem tangents_on_sphere_eq (m : LocalMove) :
    {q ∈ m.source.tangents | q.1 ∈ sphere m.center m.radius} =
      {q ∈ m.target.tangents | q.1 ∈ sphere m.center m.radius} := by
  obtain ⟨ε, hε, h⟩ := m.coincide_near_sphere
  have hc : ∀ q : (EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)), q.1 ∈ sphere m.center
      m.radius →
      m.radius - ε < dist q.1 m.center := fun q hq => by
    rw [mem_sphere.1 hq]
    linarith
  ext q
  constructor
  · rintro ⟨hq, hs⟩
    exact ⟨((Set.ext_iff.1 h q).1 ⟨hq, hc q hs⟩).1, hs⟩
  · rintro ⟨hq, hs⟩
    exact ⟨((Set.ext_iff.1 h q).2 ⟨hq, hc q hs⟩).1, hs⟩

/-- A chord and the same chord run backwards are the two sides of no move, although they have
the same points. -/
theorem not_move_reversed_chord {c v : (EuclideanSpace ℝ (Fin 3))} {r : ℝ} (hr : 0 < r)
    (hv : ‖v‖ = 1) (m : LocalMove)
    (hc : m.center = c) (hm : m.radius = r)
    (hs : m.source.tangents = (BallTangle.diameter c hr hv).tangents)
    (ht : m.target.tangents =
      (BallTangle.diameter c hr (v := -v) (by rw [norm_neg, hv])).tangents) : False := by
  obtain ⟨ε, hε, hcoll⟩ := m.coincide_near_sphere
  rw [hs, ht, hc, hm] at hcoll
  have h1 : (chord c r v 1, deriv (chord c r v) 1) ∈
      (BallTangle.diameter c hr hv).tangents :=
    Or.inl ⟨⟨0, one_pos⟩, 1, right_mem_Icc.2 zero_le_one, 1, one_pos, by rw [one_smul]; rfl⟩
  have hd : r - ε < dist (chord c r v 1) c := by
    rw [mem_sphere.1 (chord_one_mem_sphere hr hv)]
    linarith
  have h2 := ((Set.ext_iff.1 hcoll _).1 ⟨h1, hd⟩).1
  have he : chord c r (-v) 0 = chord c r v 1 := by simp only [chord]; module
  have h3 := BallTangleSanity.inner_neg_of_mem_tangents_arc_zero
    (BallTangle.diameter c hr (v := -v) (by rw [norm_neg, hv])) ⟨0, one_pos⟩
    (w := deriv (chord c r v) 1) (by
      show (chord c r (-v) 0, _) ∈ _
      rw [he]; exact h2)
  change inner ℝ (deriv (chord c r v) 1) (chord c r (-v) 0 - c) < 0 at h3
  rw [he] at h3
  exact absurd (BallTangleSanity.inner_deriv_arc_one_pos
    (BallTangle.diameter c hr hv) ⟨0, one_pos⟩) (not_lt.2 h3.le)

/-- There is a move in the unit ball. -/
theorem exists_radius_one : ∃ m : LocalMove, m.radius = 1 :=
  ⟨{ center := 0, radius := 1, radius_pos := one_pos, source := BallTangle.empty 0 1,
     target := BallTangle.empty 0 1, coincide_near_sphere := ⟨1, one_pos, rfl⟩ }, rfl⟩

/-! ### The orientation -/

/-- The velocity points in the direction of the orientation of the unknot. -/
theorem unknot_velocity_mem_tangents :
    (unknot 0 0, deriv (unknot 0) 0) ∈ unknot.tangents :=
  ⟨0, 0, 1, one_pos, by rw [one_smul]⟩

/-- The identity places the ball of every move: it preserves the orientation. -/
theorem isPlacement_id (m : LocalMove) : m.IsPlacement id :=
  ⟨contDiffOn_id, injOn_id _, fun x hx => by
    have hu : UniqueDiffWithinAt ℝ m.ball x :=
      BallCurve.uniqueDiffWithinAt_closedBall m.radius_pos hx
    rw [fderivWithin_id hu]
    simp [ContinuousLinearMap.det]⟩

/-- The reflection in the plane of the first two axes places the ball of no move: it reverses the
orientation. -/
theorem not_isPlacement_mirrorMap (m : LocalMove) : ¬ m.IsPlacement mirrorMap := by
  rintro ⟨-, -, h⟩
  have hc : m.center ∈ m.ball := mem_closedBall_self m.radius_pos.le
  have hu : UniqueDiffWithinAt ℝ m.ball m.center :=
    BallCurve.uniqueDiffWithinAt_closedBall m.radius_pos hc
  have hd := h m.center hc
  rw [mirrorMap.hasFDerivAt.hasFDerivWithinAt.fderivWithin hu] at hd
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hdet :
      LinearMap.det (mirrorMap : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = -1 := by
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three]
    simp [b, LinearMap.toMatrix_apply, mirrorMap_apply]
  change 0 < LinearMap.det
    (mirrorMap : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) at hd
  rw [hdet] at hd
  linarith

/-- A knot has a copy of the source where the other has a copy of the target, and the two have
the same points elsewhere. -/
theorem carrier_of_isObtainedFrom {m : LocalMove}
    {K K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : m.IsObtainedFrom K' K) : ∃ f, m.IsPlacement f ∧
      f '' m.source.carrier = K.carrier ∩ f '' m.ball ∧
      f '' m.target.carrier = K'.carrier ∩ f '' m.ball ∧
      K.carrier \ f '' m.ball = K'.carrier \ f '' m.ball := by
  obtain ⟨f, hf, h1, h2, h3⟩ := h
  have hL : ∀ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      Prod.fst '' L.tangents = L.carrier := fun L => by
    ext p
    simp only [mem_image, Link.carrier, mem_iUnion, mem_range]
    exact ⟨fun ⟨_, ⟨i, t, _, _, e⟩, hp⟩ => ⟨i, t, hp ▸ (congrArg Prod.fst e).symm⟩,
      fun ⟨i, t, hp⟩ => ⟨(L i t, deriv (L i) t), ⟨i, t, 1, one_pos, by rw [one_smul]⟩, hp⟩⟩
  have hT : ∀ T : BallTangle m.center m.radius, Prod.fst '' T.tangents = T.carrier := fun T =>
    Subset.antisymm (image_subset_iff.2 fun _ => BallTangleSanity.fst_mem_carrier_of_mem_tangents)
      fun p hp => ⟨_, (BallTangleSanity.exists_mem_tangents hp).choose_spec, rfl⟩
  have key : ∀ (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
      (A : Set (EuclideanSpace ℝ (Fin 3))),
      Prod.fst '' {q ∈ L.tangents | q.1 ∈ A} = L.carrier ∩ A := fun L A => by
    rw [← hL, ← image_inter_preimage]
    rfl
  have hpush : ∀ T : BallTangle m.center m.radius,
      Prod.fst '' m.push f T.tangents = f '' T.carrier := fun T => by
    rw [← hT, LocalMove.push, image_image, image_image]
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← hpush, ← h1, key]
  · rw [← hpush, ← h2, key]
  · rw [Set.sdiff_eq, Set.sdiff_eq, ← key K, ← key K']
    exact congrArg (Prod.fst '' ·) h3

/-! ### The crossing change -/

/-- The height of the strands of a crossing: zero outside the middle half of the parameters. -/
noncomputable def bump (t : ℝ) : ℝ := expNegInvGlue (t - 1 / 4) * expNegInvGlue (3 / 4 - t) / 2

theorem contDiff_bump : ContDiff ℝ ∞ bump := by
  have := expNegInvGlue.contDiff (n := ⊤)
  unfold bump
  fun_prop

theorem bump_eq_zero {t : ℝ} (h : t ≤ 1 / 4 ∨ 3 / 4 ≤ t) : bump t = 0 := by
  rcases h with h | h
  · rw [bump, expNegInvGlue.zero_of_nonpos (by linarith), zero_mul, zero_div]
  · rw [bump, expNegInvGlue.zero_of_nonpos (by linarith : 3 / 4 - t ≤ 0), mul_zero, zero_div]

theorem bump_pos {t : ℝ} (h : 1 / 4 < t) (h' : t < 3 / 4) : 0 < bump t :=
  div_pos (mul_pos (expNegInvGlue.pos_of_pos (by linarith))
    (expNegInvGlue.pos_of_pos (by linarith))) two_pos

theorem bump_sq_le (t : ℝ) : bump t ^ 2 ≤ 1 / 4 := by
  have hlt : ∀ x, expNegInvGlue x ≤ 1 := fun x => by
    unfold expNegInvGlue
    split_ifs with hx
    · exact zero_le_one
    · exact Real.exp_le_one_iff.2 (neg_nonpos.2 (inv_nonneg.2 (not_le.1 hx).le))
  have h0 := mul_nonneg (expNegInvGlue.nonneg (t - 1 / 4)) (expNegInvGlue.nonneg (3 / 4 - t))
  have h1 := mul_le_one₀ (hlt (t - 1 / 4)) (expNegInvGlue.nonneg _) (hlt (3 / 4 - t))
  unfold bump
  nlinarith

/-- The strands of a crossing in the unit ball, along the first and the second axis; `e` is `1`
when the first strand is the upper one and `-1` when it is the lower one. -/
noncomputable def strand (e : ℝ) (i : Fin 2) (t : ℝ) : (EuclideanSpace ℝ (Fin 3)) :=
  if i = 0 then vec (2 * t - 1) 0 (e * bump t) else vec 0 (2 * t - 1) (-(e * bump t))

theorem contDiff_strand (e : ℝ) (i : Fin 2) : ContDiff ℝ ∞ (strand e i) := by
  have hb := contDiff_bump
  unfold strand
  split_ifs <;> exact contDiff_vec (by fun_prop) (by fun_prop) (by fun_prop)

theorem deriv_strand_ne_zero (e : ℝ) (i : Fin 2) (t : ℝ) : deriv (strand e i) t ≠ 0 := by
  have hb := ((contDiff_bump.differentiable (by simp)) t).hasDerivAt
  have hl : HasDerivAt (fun t : ℝ => 2 * t - 1) 2 t := by
    simpa using ((hasDerivAt_id' t).const_mul 2).sub_const 1
  have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t := hasDerivAt_const t 0
  fin_cases i
  · have h : HasDerivAt (strand e 0) (vec 2 0 (e * deriv bump t)) t :=
      hasDerivAt_vec hl h0 (hb.const_mul e)
    intro hz
    rw [Fin.zero_eta, h.deriv, ← vec_zero, vec_eq_iff] at hz
    linarith [hz.1]
  · have h : HasDerivAt (strand e 1) (vec 0 2 (-(e * deriv bump t))) t :=
      hasDerivAt_vec h0 hl (hb.const_mul e).neg
    intro hz
    rw [Fin.mk_one, h.deriv, ← vec_zero, vec_eq_iff] at hz
    linarith [hz.2.1]

theorem dist_strand_sq (e : ℝ) (i : Fin 2) (t : ℝ) :
    dist (strand e i t) 0 ^ 2 = (2 * t - 1) ^ 2 + e ^ 2 * bump t ^ 2 := by
  fin_cases i <;> simp [strand, norm_sq_vec] <;> ring

theorem strand_lt_one {e : ℝ} (he : e ^ 2 = 1) (i : Fin 2) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    strand e i t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_ball]
  refine lt_of_pow_lt_pow_left₀ 2 zero_le_one ?_
  rw [dist_strand_sq, he, one_mul, one_pow]
  rcases le_or_gt t (1 / 4) with h | h
  · rw [bump_eq_zero (Or.inl h)]; nlinarith [ht.1]
  rcases le_or_gt (3 / 4) t with h' | h'
  · rw [bump_eq_zero (Or.inr h')]; nlinarith [ht.2]
  nlinarith [bump_sq_le t]

theorem strand_mem_sphere {e : ℝ} (i : Fin 2) {t : ℝ} (ht : t = 0 ∨ t = 1) :
    strand e i t ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_sphere]
  refine (sq_eq_sq₀ dist_nonneg zero_le_one).1 ?_
  rw [dist_strand_sq]
  rcases ht with rfl | rfl <;> rw [bump_eq_zero (by norm_num)] <;> norm_num

theorem strand_injective {e : ℝ} (he : e ≠ 0) {i j : Fin 2} {s t : ℝ}
    (h : strand e i s = strand e j t) : i = j ∧ s = t := by
  fin_cases i <;> fin_cases j <;> simp [strand, vec_eq_iff] at h ⊢
  · linarith [h.1]
  · have hs : s = 1 / 2 := by linarith [h.1]
    have ht : t = 1 / 2 := by linarith [h.2.1]
    subst hs ht
    have hb := bump_pos (t := 1 / 2) (by norm_num) (by norm_num)
    norm_num at h hb
    rcases lt_or_gt_of_ne he with h' | h' <;> nlinarith [h]
  · have hs : s = 1 / 2 := by linarith [h.2.1]
    have ht : t = 1 / 2 := by linarith [h.1]
    subst hs ht
    have hb := bump_pos (t := 1 / 2) (by norm_num) (by norm_num)
    norm_num at h hb
    rcases lt_or_gt_of_ne he with h' | h' <;> nlinarith [h]
  · linarith [h.1]

theorem strand_transverse {e : ℝ} (i : Fin 2) {t : ℝ} (ht : t = 0 ∨ t = 1) :
    inner ℝ (deriv (strand e i) t) (strand e i t - 0) ≠ 0 := by
  have hb : bump t = 0 := bump_eq_zero (by rcases ht with rfl | rfl <;> norm_num)
  have hl : HasDerivAt (fun t : ℝ => 2 * t - 1) 2 t := by
    simpa using ((hasDerivAt_id' t).const_mul 2).sub_const 1
  have hd := ((contDiff_bump.differentiable (by simp)) t).hasDerivAt
  have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t := hasDerivAt_const t 0
  fin_cases i
  · have h : HasDerivAt (strand e 0) (vec 2 0 (e * deriv bump t)) t :=
      hasDerivAt_vec hl h0 (hd.const_mul e)
    rw [Fin.zero_eta, h.deriv, strand, if_pos rfl, sub_zero, inner_vec, hb]
    rcases ht with rfl | rfl <;> norm_num
  · have h : HasDerivAt (strand e 1) (vec 0 2 (-(e * deriv bump t))) t :=
      hasDerivAt_vec h0 hl (hd.const_mul e).neg
    rw [Fin.mk_one, h.deriv, strand, if_neg (by decide), sub_zero, inner_vec, hb]
    rcases ht with rfl | rfl <;> norm_num

/-- The crossing with the first strand at height `e`. -/
noncomputable def crossing {e : ℝ} (he : e ^ 2 = 1) : BallTangle (0 : EuclideanSpace ℝ (Fin 3)) 1
    where
  arcs := 2
  circles := 0
  arc := strand e
  circle := fun j => j.elim0
  arc_contDiff := contDiff_strand e
  circle_contDiff := fun j => j.elim0
  circle_periodic := fun j => j.elim0
  arc_deriv_ne_zero := fun i t _ => deriv_strand_ne_zero e i t
  circle_deriv_ne_zero := fun j => j.elim0
  arc_injective := fun _ _ _ _ _ _ h => strand_injective (by rintro rfl; norm_num at he) h
  circle_injective := fun j => j.elim0
  arc_ne_circle := fun _ j => j.elim0
  arc_mem_ball := fun i _ ht => strand_lt_one he i ht
  circle_mem_ball := fun j => j.elim0
  arc_zero_mem_sphere := fun i => strand_mem_sphere i (Or.inl rfl)
  arc_one_mem_sphere := fun i => strand_mem_sphere i (Or.inr rfl)
  arc_zero_transverse := fun i => strand_transverse i (Or.inl rfl)
  arc_one_transverse := fun i => strand_transverse i (Or.inr rfl)

/-- Near the sphere the crossing and the opposite crossing have the same oriented points. -/
theorem crossing_collar_subset {e e' : ℝ} (he : e ^ 2 = 1) (he' : e' ^ 2 = 1) :
    {q ∈ (crossing he).tangents | 1 - 1 / 5 < dist q.1 (0 : EuclideanSpace ℝ (Fin 3))} ⊆
      {q ∈ (crossing he').tangents | 1 - 1 / 5 < dist q.1 (0 : EuclideanSpace ℝ (Fin 3))} := by
  rintro q ⟨hq, hd⟩
  refine ⟨?_, hd⟩
  rcases hq with ⟨i, t, ht, a, ha, rfl⟩ | ⟨j, -⟩
  · have hout : t < 1 / 4 ∨ 3 / 4 < t := by
      by_contra h
      push Not at h
      have h1 : dist (strand e i t) 0 ^ 2 ≤ 1 / 2 := by
        have := dist_strand_sq e i t
        rw [he] at this
        nlinarith [bump_sq_le t]
      have h2 : (4 / 5 : ℝ) < dist (strand e i t) 0 := by
        have : (1 : ℝ) - 1 / 5 = 4 / 5 := by norm_num
        rw [← this]; exact hd
      nlinarith
    have hev : strand e i =ᶠ[nhds t] strand e' i := by
      have hz : ∀ᶠ s in nhds t, bump s = 0 := hout.elim
        (fun h => (eventually_lt_nhds h).mono fun s hs => bump_eq_zero (Or.inl hs.le))
        (fun h => (eventually_gt_nhds h).mono fun s hs => bump_eq_zero (Or.inr hs.le))
      filter_upwards [hz] with s hs
      simp [strand, hs]
    exact Or.inl ⟨i, t, ht, a, ha, by
      show (strand e i t, a • deriv (strand e i) t) = (strand e' i t, a • deriv (strand e' i) t)
      rw [hev.eq_of_nhds, hev.deriv_eq]⟩
  · exact j.elim0

/-- The crossing change: the upper and the lower strand of a crossing are exchanged. -/
noncomputable def crossingChange : LocalMove where
  center := 0
  radius := 1
  radius_pos := one_pos
  source := crossing (e := 1) (one_pow 2)
  target := crossing (e := -1) (by norm_num)
  coincide_near_sphere := ⟨1 / 5, by norm_num,
    Subset.antisymm (crossing_collar_subset _ _) (crossing_collar_subset _ _)⟩

/-- The two sides of the crossing change are different oriented sets of points. -/
theorem crossingChange_source_ne_target :
    crossingChange.source.tangents ≠ crossingChange.target.tangents := by
  intro h
  have hmem : (strand 1 0 (1 / 2), deriv (strand 1 0) (1 / 2)) ∈
      crossingChange.source.tangents :=
    Or.inl ⟨⟨0, two_pos⟩, 1 / 2, ⟨by norm_num, by norm_num⟩, 1, one_pos, by rw [one_smul]; rfl⟩
  rw [h] at hmem
  rcases hmem with ⟨i, t, -, a, -, e⟩ | ⟨j, -⟩
  · have e1 : strand 1 0 (1 / 2) = strand (-1) i t := congrArg Prod.fst e
    have hb := bump_pos (t := 1 / 2) (by norm_num) (by norm_num)
    change Fin 2 at i
    fin_cases i <;> simp [strand, vec_eq_iff] at e1
    · have ht : t = 2⁻¹ := by linarith [e1.1]
      subst ht
      norm_num at e1 hb
      linarith
    · obtain ⟨ha, hb'⟩ := e1
      norm_num at ha hb'
      have ht : t = 2⁻¹ := by linarith
      subst ht
      have e2 : deriv (strand 1 0) (1 / 2) = a • deriv (strand (-1) 1) 2⁻¹ :=
        congrArg Prod.snd e
      have hl : HasDerivAt (fun t : ℝ => 2 * t - 1) 2 (1 / 2) := by
        simpa using ((hasDerivAt_id' (1 / 2 : ℝ)).const_mul 2).sub_const 1
      have hd := ((contDiff_bump.differentiable (by simp)) (1 / 2)).hasDerivAt
      have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 (1 / 2) := hasDerivAt_const _ 0
      have d0 : HasDerivAt (strand 1 0) (vec 2 0 (1 * deriv bump (1 / 2))) (1 / 2) :=
        hasDerivAt_vec hl h0 (hd.const_mul 1)
      have d1 : HasDerivAt (strand (-1) 1) (vec 0 2 (-(-1 * deriv bump (1 / 2)))) (1 / 2) :=
        hasDerivAt_vec h0 hl (hd.const_mul (-1)).neg
      rw [show (2⁻¹ : ℝ) = 1 / 2 by norm_num, d0.deriv, d1.deriv, smul_vec, vec_eq_iff,
        mul_zero] at e2
      linarith [e2.1]
  · exact j.elim0

/-! ### Two knots that differ by a crossing change -/

/-- The switch between the two loops of a figure eight: `1` where `cos t ≥ 1 / 2` and `0` where
`cos t ≤ -1 / 2`. -/
noncomputable def loopSwitch (t : ℝ) : ℝ := Real.smoothTransition (Real.cos t + 1 / 2)

/-- The lift of the loops of the figure eight: `0` where `|sin t| ≤ 1 / 2`. -/
noncomputable def loopLift (t : ℝ) : ℝ := Real.smoothTransition (4 * Real.sin t ^ 2 - 1)

/-- A closed curve that passes through the unit ball along the two strands of a crossing. -/
noncomputable def eight (e t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  vec (8 * Real.sin t * loopSwitch t) (-(8 * Real.sin t * (1 - loopSwitch t)))
    (e * bump ((8 * Real.sin t + 1) / 2) * (2 * loopSwitch t - 1) + Real.cos t * loopLift t)

theorem bump_one_sub (s : ℝ) : bump (1 - s) = bump s := by
  simp only [bump]
  rw [show 1 - s - 1 / 4 = 3 / 4 - s by ring, show 3 / 4 - (1 - s) = s - 1 / 4 by ring, mul_comm]

theorem loopSwitch_eq_one {t : ℝ} (h : 1 / 2 ≤ Real.cos t) : loopSwitch t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem loopSwitch_eq_zero {t : ℝ} (h : Real.cos t ≤ -(1 / 2)) : loopSwitch t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem loopLift_eq_zero {t : ℝ} (h : Real.sin t ^ 2 ≤ 1 / 4) : loopLift t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem bump_eight_eq_zero {t : ℝ} (h : 1 / 4 ≤ (8 * Real.sin t) ^ 2) :
    bump ((8 * Real.sin t + 1) / 2) = 0 := by
  refine bump_eq_zero ?_
  by_contra h'
  push Not at h'
  nlinarith [h'.1, h'.2]

theorem contDiff_eight (e : ℝ) : ContDiff ℝ ∞ (eight e) := by
  have hs := Real.smoothTransition.contDiff (n := ⊤)
  have hb := contDiff_bump
  have h1 : ContDiff ℝ ∞ loopSwitch := by unfold loopSwitch; fun_prop
  have h2 : ContDiff ℝ ∞ loopLift := by unfold loopLift; fun_prop
  exact contDiff_vec (by fun_prop) (by fun_prop) (by fun_prop)

theorem eight_periodic (e : ℝ) : Function.Periodic (eight e) (2 * Real.pi) := fun t => by
  simp only [eight, loopSwitch, loopLift, Real.sin_add_two_pi, Real.cos_add_two_pi]

theorem deriv_eight_ne_zero (e t : ℝ) : deriv (eight e) t ≠ 0 := by
  intro hz
  have hd := ((contDiff_eight e).differentiable (by simp) t).hasDerivAt
  rw [hz] at hd
  let π' := fun i : Fin 3 => (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
  have hx : HasDerivAt (fun s => eight e s 0) 0 t := by
    have h := (π' 0).hasFDerivAt.comp_hasDerivAt t hd
    simp only [map_zero] at h
    exact h
  have hy : HasDerivAt (fun s => eight e s 1) 0 t := by
    have h := (π' 1).hasFDerivAt.comp_hasDerivAt t hd
    simp only [map_zero] at h
    exact h
  have hz' : HasDerivAt (fun s => eight e s 2) 0 t := by
    have h := (π' 2).hasFDerivAt.comp_hasDerivAt t hd
    simp only [map_zero] at h
    exact h
  have hxy : HasDerivAt (fun s => 8 * Real.sin s) 0 t := by
    have h := hx.sub hy
    rw [sub_zero] at h
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    simp [eight]
    ring
  have hc : Real.cos t = 0 := by
    have := hxy.unique ((Real.hasDerivAt_sin t).const_mul 8)
    linarith
  have hsin : Real.sin t ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq t]
  have hev : (fun s => eight e s 2) =ᶠ[nhds t] Real.cos := by
    have : ∀ᶠ s in nhds t, 1 / 2 < Real.sin s ^ 2 :=
      ((Real.continuous_sin.pow 2).isOpen_preimage _ isOpen_Ioi).mem_nhds
        (show (1 : ℝ) / 2 < Real.sin t ^ 2 by rw [hsin]; norm_num)
    filter_upwards [this] with s hs
    have hb := bump_eight_eq_zero (t := s) (by nlinarith)
    have hl : loopLift s = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp [eight, hb, hl]
  have := (hz'.congr_of_eventuallyEq hev.symm).unique (Real.hasDerivAt_cos t)
  rw [eq_comm, neg_eq_zero] at this
  rw [this] at hsin
  norm_num at hsin

theorem exists_int_of_sin_cos_eq {s t : ℝ} (hs : Real.sin s = Real.sin t)
    (hc : Real.cos s = Real.cos t) : ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h : Real.cos (s - t) = 1 := by
    rw [Real.cos_sub, hs, hc]
    nlinarith [Real.sin_sq_add_cos_sq t]
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 h
  exact ⟨k, hk.symm⟩

theorem eight_injective {e : ℝ} (he : e ≠ 0) {s t : ℝ} (h : eight e s = eight e t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  obtain ⟨hx, hy, hz⟩ := vec_eq_iff.1 h
  have hs : Real.sin s = Real.sin t := by linarith
  rcases mul_self_eq_mul_self_iff.1 (show Real.cos s * Real.cos s = Real.cos t * Real.cos t by
    have h1 := Real.sin_sq_add_cos_sq s
    rw [hs] at h1
    linarith [Real.sin_sq_add_cos_sq t]) with hc | hc
  · exact exists_int_of_sin_cos_eq hs hc
  · refine exists_int_of_sin_cos_eq hs ?_
    by_contra hne
    have ht0 : Real.cos t ≠ 0 := fun h0 => hne (by rw [hc, h0, neg_zero])
    have hll : loopLift s = loopLift t := by rw [loopLift, loopLift, hs]
    by_cases hbig : 1 / 4 < Real.sin t ^ 2
    · have hb := bump_eight_eq_zero (t := t) (by nlinarith)
      have hb' := bump_eight_eq_zero (t := s) (by rw [hs]; nlinarith)
      rw [hb, hb', hll, hc] at hz
      have hl : 0 < loopLift t := Real.smoothTransition.pos_of_pos (by linarith)
      exact mul_ne_zero ht0 hl.ne' (by linarith)
    · have hl := loopLift_eq_zero (not_lt.1 hbig)
      have hc2 : 3 / 4 ≤ Real.cos t ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq t]
      rw [hll, hl, hs] at hz
      rcases lt_or_gt_of_ne ht0 with hneg | hpos
      · have h1 := loopSwitch_eq_zero (t := t) (by nlinarith)
        have h2 := loopSwitch_eq_one (t := s) (by nlinarith)
        rw [h1, h2, hs] at hx
        rw [h1, h2, show Real.sin t = 0 by linarith] at hz
        have hb := bump_pos (t := 1 / 2) (by norm_num) (by norm_num)
        norm_num at hz hb
        rcases lt_or_gt_of_ne he with h' | h' <;> nlinarith
      · have h1 := loopSwitch_eq_one (t := t) (by nlinarith)
        have h2 := loopSwitch_eq_zero (t := s) (by nlinarith)
        rw [h1, h2, hs] at hx
        rw [h1, h2, show Real.sin t = 0 by linarith] at hz
        have hb := bump_pos (t := 1 / 2) (by norm_num) (by norm_num)
        norm_num at hz hb
        rcases lt_or_gt_of_ne he with h' | h' <;> nlinarith

/-- The figure eight with the crossing of height `e`, a knot. -/
noncomputable def eightKnot {e : ℝ} (he : e ^ 2 = 1) :
    Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Link.ofContDiff (fun _ => eight e) (fun _ => contDiff_eight e) (fun _ => eight_periodic e)
    (fun _ => deriv_eight_ne_zero e) fun i j _ _ h =>
      ⟨Subsingleton.elim i j, eight_injective (by rintro rfl; norm_num at he) h⟩

/-- Where the curve is in the closed unit ball it runs along a strand, in its direction. -/
theorem eight_eventuallyEq_strand (e : ℝ) {t : ℝ} (h : (8 * Real.sin t) ^ 2 < 4) :
    ∃ (i : Fin 2) (φ : ℝ → ℝ) (c : ℝ), 0 < c ∧ HasDerivAt φ c t ∧
      eight e =ᶠ[nhds t] fun s => strand e i (φ s) := by
  have hc2 : 3 / 4 < Real.cos t ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq t]
  have hsm : ∀ᶠ s in nhds t, Real.sin s ^ 2 ≤ 1 / 4 := by
    have : ∀ᶠ s in nhds t, Real.sin s ^ 2 < 1 / 4 :=
      ((Real.continuous_sin.pow 2).isOpen_preimage _ isOpen_Iio).mem_nhds
        (show Real.sin t ^ 2 < 1 / 4 by nlinarith)
    exact this.mono fun s hs => hs.le
  rcases lt_trichotomy (Real.cos t) 0 with hn | h0 | hp
  · have : ∀ᶠ s in nhds t, Real.cos s < -(1 / 2) :=
      (Real.continuous_cos.isOpen_preimage _ isOpen_Iio).mem_nhds
        (show Real.cos t < -(1 / 2) by nlinarith)
    refine ⟨1, fun s => (1 - 8 * Real.sin s) / 2, -(8 * Real.cos t) / 2, by linarith,
      (((Real.hasDerivAt_sin t).const_mul 8).const_sub 1).div_const 2, ?_⟩
    filter_upwards [this, hsm] with s hs hs'
    have hb : bump ((1 - 8 * Real.sin s) / 2) = bump ((8 * Real.sin s + 1) / 2) := by
      rw [← bump_one_sub]
      congr 1
      ring
    simp only [eight, strand, loopSwitch_eq_zero hs.le, loopLift_eq_zero hs', vec_eq_iff,
      if_neg (show (1 : Fin 2) ≠ 0 by decide), hb]
    exact ⟨by ring, by ring, by ring⟩
  · rw [h0] at hc2
    norm_num at hc2
  · have : ∀ᶠ s in nhds t, 1 / 2 < Real.cos s :=
      (Real.continuous_cos.isOpen_preimage _ isOpen_Ioi).mem_nhds
        (show 1 / 2 < Real.cos t by nlinarith)
    refine ⟨0, fun s => (8 * Real.sin s + 1) / 2, 8 * Real.cos t / 2, by linarith,
      (((Real.hasDerivAt_sin t).const_mul 8).add_const 1).div_const 2, ?_⟩
    filter_upwards [this, hsm] with s hs hs'
    rw [eight, strand, if_pos rfl, vec_eq_iff, loopSwitch_eq_one hs.le, loopLift_eq_zero hs']
    exact ⟨by ring, by ring, by ring⟩

theorem dist_eight_sq_ge (e t : ℝ) : (8 * Real.sin t) ^ 2 / 2 ≤ dist (eight e t) 0 ^ 2 := by
  rw [eight, dist_vec_zero_sq]
  nlinarith [sq_nonneg (8 * Real.sin t * (2 * loopSwitch t - 1)),
    sq_nonneg (e * bump ((8 * Real.sin t + 1) / 2) * (2 * loopSwitch t - 1) +
      Real.cos t * loopLift t)]

/-- The part of the figure eight in the unit ball is the crossing, orientations included. -/
theorem eightKnot_inter_ball {e : ℝ} (he : e ^ 2 = 1) :
    {q ∈ (eightKnot he).tangents | q.1 ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1} =
      (crossing he).tangents := by
  have hd : ∀ (i : Fin 2) (s : ℝ), HasDerivAt (strand e i) (deriv (strand e i) s) s := fun i s =>
    (((contDiff_strand e i).differentiable (by simp)) s).hasDerivAt
  ext q
  constructor
  · rintro ⟨⟨j, t, a, ha, rfl⟩, hb⟩
    rw [mem_closedBall] at hb
    change dist (eight e t) 0 ≤ 1 at hb
    have hsm : (8 * Real.sin t) ^ 2 < 4 := by
      nlinarith [dist_eight_sq_ge e t, dist_nonneg (x := eight e t) (y := 0)]
    obtain ⟨i, φ, c, hc, hφ, hev⟩ := eight_eventuallyEq_strand e hsm
    have hE : eight e t = strand e i (φ t) := hev.eq_of_nhds
    have hD : deriv (eight e) t = c • deriv (strand e i) (φ t) := by
      rw [hev.deriv_eq]
      exact ((hd i (φ t)).scomp t hφ).deriv
    have hφt : φ t ∈ Icc (0 : ℝ) 1 := by
      rw [hE] at hb
      have h1 : dist (strand e i (φ t)) 0 ^ 2 ≤ 1 := pow_le_one₀ dist_nonneg hb
      rw [dist_strand_sq] at h1
      have h2 : 0 ≤ e ^ 2 * bump (φ t) ^ 2 := by positivity
      exact ⟨by nlinarith, by nlinarith⟩
    exact Or.inl ⟨i, φ t, hφt, a * c, mul_pos ha hc, by
      show (eight e t, a • deriv (eight e) t) =
        (strand e i (φ t), (a * c) • deriv (strand e i) (φ t))
      rw [hE, hD, smul_smul]⟩
  · intro hq
    refine ⟨?_, BallTangleSanity.carrier_subset_closedBall (crossing he)
      (BallTangleSanity.fst_mem_carrier_of_mem_tangents hq)⟩
    rcases hq with ⟨i, s, hs, a, ha, rfl⟩ | ⟨j, -⟩
    · change Fin 2 at i
      have hs2 : -1 ≤ (2 * s - 1) / 8 ∧ (2 * s - 1) / 8 ≤ 1 :=
        ⟨by linarith [hs.1], by linarith [hs.2]⟩
      obtain ⟨t, hsin, hcase⟩ : ∃ t, Real.sin t ^ 2 = ((2 * s - 1) / 8) ^ 2 ∧
          eight e t = strand e i s := by
        have hc : 1 / 2 ≤ Real.cos (Real.arcsin ((2 * s - 1) / 8)) := by
          rw [Real.cos_arcsin]
          exact Real.le_sqrt_of_sq_le (by nlinarith [hs.1, hs.2])
        have hl : ∀ t, Real.sin t ^ 2 = ((2 * s - 1) / 8) ^ 2 → loopLift t = 0 := fun t ht =>
          loopLift_eq_zero (by rw [ht]; nlinarith [hs.1, hs.2])
        fin_cases i
        · refine ⟨Real.arcsin ((2 * s - 1) / 8), by rw [Real.sin_arcsin hs2.1 hs2.2], ?_⟩
          rw [Fin.zero_eta, eight, strand, if_pos rfl, vec_eq_iff, loopSwitch_eq_one hc,
            hl _ (by rw [Real.sin_arcsin hs2.1 hs2.2]), Real.sin_arcsin hs2.1 hs2.2]
          refine ⟨by ring, by ring, ?_⟩
          rw [show (8 * ((2 * s - 1) / 8) + 1) / 2 = s by ring]
          ring
        · refine ⟨Real.arcsin ((2 * s - 1) / 8) + Real.pi, by
            rw [Real.sin_add_pi, neg_sq, Real.sin_arcsin hs2.1 hs2.2], ?_⟩
          have hc' : Real.cos (Real.arcsin ((2 * s - 1) / 8) + Real.pi) ≤ -(1 / 2) := by
            rw [Real.cos_add_pi]; linarith
          simp only [eight, strand, loopSwitch_eq_zero hc', Real.sin_add_pi,
            Real.sin_arcsin hs2.1 hs2.2, hl _ (show Real.sin (Real.arcsin ((2 * s - 1) / 8) +
              Real.pi) ^ 2 = _ by rw [Real.sin_add_pi, neg_sq, Real.sin_arcsin hs2.1 hs2.2]),
            vec_eq_iff, if_neg (show (1 : Fin 2) ≠ 0 by decide), Fin.mk_one]
          refine ⟨by ring, by ring, ?_⟩
          rw [← bump_one_sub s, show (8 * -((2 * s - 1) / 8) + 1) / 2 = 1 - s by ring]
          ring
      obtain ⟨i', φ, c, hc, hφ, hev⟩ := eight_eventuallyEq_strand e
        (show (8 * Real.sin t) ^ 2 < 4 by nlinarith [hs.1, hs.2])
      have hE : strand e i' (φ t) = strand e i s := hev.eq_of_nhds.symm.trans hcase
      obtain ⟨rfl, hst⟩ := strand_injective (by rintro rfl; norm_num at he) hE
      have hD : deriv (eight e) t = c • deriv (strand e i') s := by
        rw [hev.deriv_eq, ← hst]
        exact ((hd i' (φ t)).scomp t hφ).deriv
      exact ⟨0, t, a / c, div_pos ha hc, by
        show (strand e i' s, a • deriv (strand e i') s) = (eight e t, (a / c) • deriv (eight e) t)
        rw [hcase, hD, smul_smul, div_mul_cancel₀ _ hc.ne']⟩
    · exact j.elim0

/-- Outside the unit ball the two figure eights are the same. -/
theorem eightKnot_outside_subset {e e' : ℝ} (he : e ^ 2 = 1) (he' : e' ^ 2 = 1) :
    {q ∈ (eightKnot he).tangents | q.1 ∉ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1} ⊆
      {q ∈ (eightKnot he').tangents | q.1 ∉ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1} := by
  rintro _ ⟨⟨j, t, a, ha, rfl⟩, hb⟩
  refine ⟨⟨j, t, a, ha, ?_⟩, hb⟩
  rw [mem_closedBall, not_le] at hb
  change 1 < dist (eight e t) 0 at hb
  have hbig : 1 / 4 < (8 * Real.sin t) ^ 2 := by
    by_contra h
    push Not at h
    obtain ⟨i, φ, c, -, -, hev⟩ := eight_eventuallyEq_strand e (t := t) (by linarith)
    have hd := dist_strand_sq e i (φ t)
    have hv := hev.eq_of_nhds
    rw [← hv, he] at hd
    have h1 : (1 : ℝ) < dist (eight e t) 0 ^ 2 := one_lt_pow₀ hb two_ne_zero
    -- the strand is `1 / 2` close to the centre in both directions
    have hX : (2 * φ t - 1) ^ 2 = (8 * Real.sin t) ^ 2 := by
      obtain ⟨hx, hy, -⟩ : eight e t 0 = strand e i (φ t) 0 ∧ eight e t 1 = strand e i (φ t) 1 ∧
          True := ⟨by rw [hv], by rw [hv], trivial⟩
      fin_cases i <;> simp [eight, strand] at hx hy
      · rw [← hx]
        rcases hy with hy | hy
        · simp [hy]
        · rw [show loopSwitch t = 1 by linarith, mul_one]
      · rw [← hy]
        rcases hx with hx | hx
        · simp [hx]
        · simp [hx]
    nlinarith [bump_sq_le (φ t)]
  have hev : eight e =ᶠ[nhds t] eight e' := by
    have : ∀ᶠ s in nhds t, 1 / 4 < (8 * Real.sin s) ^ 2 :=
      (((continuous_const.mul Real.continuous_sin).pow 2).isOpen_preimage _ isOpen_Ioi).mem_nhds
        hbig
    filter_upwards [this] with s hs
    simp [eight, bump_eight_eq_zero hs.le]
  show (eight e t, a • deriv (eight e) t) = (eight e' t, a • deriv (eight e') t)
  rw [hev.eq_of_nhds, hev.deriv_eq]

/-- A crossing change turns the one figure eight into the other: they are two knots related by
the crossing change, in the identical copy of the ball, the first strand of the first knot
being over and that of the second under. -/
theorem crossingChange_isObtainedFrom :
    crossingChange.IsObtainedFrom (eightKnot (e := -1) (by norm_num))
      (eightKnot (e := 1) (one_pow 2)) := by
  have hb : crossingChange.ball = closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := rfl
  have hpush : ∀ T : BallTangle crossingChange.center crossingChange.radius,
      crossingChange.push id T.tangents = T.tangents := fun T => by
    refine (image_congr fun q hq => ?_).trans (image_id' _)
    have hu : UniqueDiffWithinAt ℝ crossingChange.ball q.1 :=
      BallCurve.uniqueDiffWithinAt_closedBall crossingChange.radius_pos
        (BallTangleSanity.carrier_subset_closedBall T
          (BallTangleSanity.fst_mem_carrier_of_mem_tangents hq))
    rw [fderivWithin_id hu]
    rfl
  refine ⟨id, isPlacement_id _, ?_, ?_, ?_⟩ <;> simp only [hpush, image_id, hb]
  · exact eightKnot_inter_ball _
  · exact eightKnot_inter_ball _
  · exact Subset.antisymm (eightKnot_outside_subset _ _) (eightKnot_outside_subset _ _)

/-! ### The relation between knots -/

variable {m : LocalMove} {f : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))}

/-- A placed ball determines the tangle in it: the image of oriented points is injective. -/
theorem push_injective (hf : m.IsPlacement f) {S T : Set ((EuclideanSpace ℝ (Fin 3)) ×
    (EuclideanSpace ℝ (Fin 3)))}
    (hS : ∀ q ∈ S, q.1 ∈ m.ball) (hT : ∀ q ∈ T, q.1 ∈ m.ball)
    (h : m.push f S = m.push f T) : S = T := by
  have hinj : InjOn (fun q : (EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3)) =>
      (f q.1, fderivWithin ℝ f m.ball q.1 q.2))
      {q | q.1 ∈ m.ball} := by
    rintro ⟨p, v⟩ hp ⟨p', v'⟩ hp' he
    obtain ⟨e1, e2⟩ := Prod.mk.inj he
    obtain rfl : p = p' := hf.2.1 hp hp' e1
    have hdet : LinearMap.det (fderivWithin ℝ f m.ball p : (EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin 3))) ≠ 0 := (hf.2.2 p hp).ne'
    have he2 := (LinearMap.equivOfDetNeZero _ hdet).injective (a₁ := v) (a₂ := v') e2
    rw [he2]
  exact (hinj.image_eq_image_iff hS hT).1 h

theorem fst_mem_ball {T : BallTangle m.center m.radius} {q : (EuclideanSpace ℝ (Fin 3)) ×
    (EuclideanSpace ℝ (Fin 3))} (hq : q ∈ T.tangents) :
    q.1 ∈ m.ball :=
  BallTangleSanity.carrier_subset_closedBall T
    (BallTangleSanity.fst_mem_carrier_of_mem_tangents hq)

/-- A move with two different sides changes every knot to which it is applied: no knot is
obtained from itself. -/
theorem not_isObtainedFrom_self (hm : m.source.tangents ≠ m.target.tangents)
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) : ¬ m.IsObtainedFrom K K
        := by
  rintro ⟨f, hf, h1, h2, -⟩
  exact hm (push_injective hf (fun _ => fst_mem_ball) (fun _ => fst_mem_ball) (h1.symm.trans h2))

/-- No knot is obtained from itself by a crossing change in one ball. -/
theorem not_crossingChange_self (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ
    (Fin 3)) 1) :
    ¬ crossingChange.IsObtainedFrom K K :=
  not_isObtainedFrom_self crossingChange_source_ne_target K

/-- The opposite move gives the opposite relation. -/
theorem isObtainedFrom_symm_iff (K K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ
    (Fin 3)) 1) :
    m.symm.IsObtainedFrom K K' ↔ m.IsObtainedFrom K' K :=
  ⟨fun ⟨f, hf, h1, h2, h3⟩ => ⟨f, hf, h2, h1, h3.symm⟩,
    fun ⟨f, hf, h1, h2, h3⟩ => ⟨f, hf, h2, h1, h3.symm⟩⟩

/-- Two knots with the same oriented points are isotopic. -/
theorem isotopicB_of_tangents_eq {K K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ
    (Fin 3)) 1} (h : K.tangents = K'.tangents) :
    K.IsotopicB K' := by
  refine Link.isotopic_of_range_subset K K' (fun i => ?_) fun i => ?_
  · rintro _ ⟨t, rfl⟩
    have : (K' i t, deriv (K' i) t) ∈ K'.tangents := ⟨i, t, 1, one_pos, by rw [one_smul]⟩
    rw [← h] at this
    obtain ⟨j, s, a, -, e⟩ := this
    obtain rfl : i = j := Subsingleton.elim i j
    exact ⟨s, (congrArg Prod.fst e).symm⟩
  · have : (K' i 0, deriv (K' i) 0) ∈ K'.tangents := ⟨i, 0, 1, one_pos, by rw [one_smul]⟩
    rw [← h] at this
    obtain ⟨j, s, a, ha, e⟩ := this
    obtain rfl : i = j := Subsingleton.elim i j
    exact ⟨0, s, congrArg Prod.fst e, a, ha, congrArg Prod.snd e⟩

/-- The move with two empty tangles. -/
def emptyMove : LocalMove where
  center := 0
  radius := 1
  radius_pos := one_pos
  source := BallTangle.empty 0 1
  target := BallTangle.empty 0 1
  coincide_near_sphere := ⟨1, one_pos, rfl⟩

/-- The move with two empty tangles leaves every knot as it is, with its orientation. -/
theorem tangents_eq_of_emptyMove {K K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ
    (Fin 3)) 1}
    (h : emptyMove.IsObtainedFrom K' K) : K'.tangents = K.tangents := by
  obtain ⟨f, -, h1, h2, h3⟩ := h
  have he : emptyMove.push f emptyMove.source.tangents = ∅ := by
    rw [push, image_eq_empty]
    ext q
    simp only [mem_empty_iff_false, iff_false]
    rintro (⟨i, -⟩ | ⟨j, -⟩)
    · exact Fin.elim0 i
    · exact Fin.elim0 j
  have hout : ∀ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      {q ∈ L.tangents | q.1 ∈ f '' emptyMove.ball} = ∅ →
      {q ∈ L.tangents | q.1 ∉ f '' emptyMove.ball} = L.tangents := fun L hL =>
    Subset.antisymm (fun _ hq => hq.1) fun q hq =>
      ⟨hq, fun hb => Set.eq_empty_iff_forall_notMem.1 hL q ⟨hq, hb⟩⟩
  rw [← hout K (h1.trans he), ← hout K' (h2.trans he), h3]

/-- The reversed knot is not obtained from a knot by the move with two empty tangles, although
it has the same points. -/
theorem not_emptyMove_reverse (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ
    (Fin 3)) 1) :
    ¬ emptyMove.IsObtainedFrom K.reverse K := by
  intro h
  have h0 : (K 0 0, deriv (K 0) 0) ∈ K.tangents := ⟨0, 0, 1, one_pos, by rw [one_smul]⟩
  rw [← tangents_eq_of_emptyMove h] at h0
  obtain ⟨i, t, a, ha, e⟩ := h0
  obtain rfl : i = 0 := Subsingleton.elim i 0
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  have hr : (K.reverse 0 : ℝ → (EuclideanSpace ℝ (Fin 3))) = fun t => K 0 (-t) := rfl
  rw [hr, deriv_comp_neg] at e2
  have e1' : K 0 0 = K 0 (-t) := e1
  obtain ⟨-, k, hk⟩ := K.injective e1'
  have hp : deriv (K 0) (-t) = deriv (K 0) 0 := by
    have hkt : -t = 0 + ((-k : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; linarith
    rw [hkt]
    exact ((Link.deriv_periodic_of_periodic (K.periodic 0)).int_mul (-k)) 0
  have e3 : (1 + a) • deriv (K 0) 0 = 0 := by
    rw [hp] at e2
    rw [add_smul, one_smul]
    nth_rewrite 1 [e2]
    module
  exact K.deriv_ne_zero 0 0 ((smul_eq_zero.1 e3).resolve_left (by linarith))

/-- A knot inside an open ball, as a tangle with one closed component. -/
noncomputable def knotTangle (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (r : ℝ)
    (h : ∀ t, K 0 t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r) : BallTangle
        (0 : EuclideanSpace ℝ (Fin 3)) r where
  arcs := 0
  circles := 1
  arc := fun i => i.elim0
  circle := fun _ t => K 0 (2 * Real.pi * t)
  arc_contDiff := fun i => i.elim0
  circle_contDiff := fun _ => (K.contDiff 0).comp (contDiff_const.mul contDiff_id)
  circle_periodic := fun _ t => by
    show K 0 (2 * Real.pi * (t + 1)) = K 0 (2 * Real.pi * t)
    rw [mul_add, mul_one]
    exact K.periodic 0 _
  arc_deriv_ne_zero := fun i => i.elim0
  circle_deriv_ne_zero := fun _ t => by
    rw [deriv_comp_mul_left (f := K 0)]
    exact smul_ne_zero (by positivity) (K.deriv_ne_zero 0 _)
  arc_injective := fun i => i.elim0
  circle_injective := fun i j t ht t' ht' he => by
    obtain ⟨-, k, hk⟩ := K.injective he
    have hk' : t - t' = k := by
      have : 2 * Real.pi * (t - t') = 2 * Real.pi * k := by linarith
      exact mul_left_cancel₀ (by positivity) this
    have h1 : (-1 : ℝ) < k ∧ (k : ℝ) < 1 := by
      constructor <;> linarith [ht.1, ht.2, ht'.1, ht'.2]
    have : k = 0 := by
      have a : (-1 : ℤ) < k := by exact_mod_cast h1.1
      have b : k < (1 : ℤ) := by exact_mod_cast h1.2
      omega
    exact ⟨Subsingleton.elim i j, by simp [this] at hk'; linarith⟩
  arc_ne_circle := fun i => i.elim0
  arc_mem_ball := fun i => i.elim0
  circle_mem_ball := fun _ t => h _
  arc_zero_mem_sphere := fun i => i.elim0
  arc_one_mem_sphere := fun i => i.elim0
  arc_zero_transverse := fun i => i.elim0
  arc_one_transverse := fun i => i.elim0

theorem knotTangle_tangents (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (r : ℝ)
    (h : ∀ t, K 0 t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r) : (knotTangle K r h).tangents =
        K.tangents := by
  have hd : ∀ t, deriv (fun s => K 0 (2 * Real.pi * s)) t =
      (2 * Real.pi) • deriv (K 0) (2 * Real.pi * t) := fun t => deriv_comp_mul_left _ _ _
  ext q
  constructor
  · rintro (⟨i, -⟩ | ⟨j, t, a, ha, rfl⟩)
    · exact i.elim0
    · exact ⟨0, 2 * Real.pi * t, a * (2 * Real.pi), by positivity, by
        simp only [knotTangle]; rw [hd, smul_smul]⟩
  · rintro ⟨i, t, a, ha, rfl⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0
    refine Or.inr ⟨⟨0, one_pos⟩, t / (2 * Real.pi), a / (2 * Real.pi), by positivity, ?_⟩
    have ht : 2 * Real.pi * (t / (2 * Real.pi)) = t := by field_simp
    simp only [knotTangle]
    rw [hd, ht, smul_smul, div_mul_cancel₀ _ (by positivity)]

/-- Any two knots are related by some local move: each is a tangle in a large ball. -/
theorem exists_isObtainedFrom (K K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ
    (Fin 3)) 1) :
    ∃ m : LocalMove, m.IsObtainedFrom K' K := by
  have hb : ∀ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1, ∃ r : ℝ, ∀ t,
      ‖L 0 t‖ ≤ r := fun L => by
    obtain ⟨r, hr⟩ := (Function.Periodic.isBounded_of_continuous (L.periodic 0) (by positivity)
      (L.contDiff 0).continuous).exists_norm_le
    exact ⟨r, fun t => hr _ ⟨t, rfl⟩⟩
  obtain ⟨r, hr⟩ := hb K
  obtain ⟨r', hr'⟩ := hb K'
  have hR : 0 < max r r' + 2 := by
    linarith [norm_nonneg (K 0 0), hr 0, le_max_left r r']
  have hin : ∀ t, K 0 t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (max r r' + 2) := fun t =>
    mem_ball_zero_iff.2 (by linarith [hr t, le_max_left r r'])
  have hin' : ∀ t, K' 0 t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (max r r' + 2) := fun t =>
    mem_ball_zero_iff.2 (by linarith [hr' t, le_max_right r r'])
  let m : LocalMove :=
    { center := 0
      radius := max r r' + 2
      radius_pos := hR
      source := knotTangle K _ hin
      target := knotTangle K' _ hin'
      coincide_near_sphere := ⟨1, one_pos, by
        rw [knotTangle_tangents, knotTangle_tangents]
        ext q
        refine ⟨fun ⟨hq, hd⟩ => ?_, fun ⟨hq, hd⟩ => ?_⟩ <;>
        · exfalso
          obtain ⟨i, t, a, -, rfl⟩ := hq
          rw [Subsingleton.elim i 0, dist_zero_right] at hd
          linarith [hr t, hr' t, le_max_left r r', le_max_right r r']⟩ }
  have hu : ∀ x ∈ m.ball, UniqueDiffWithinAt ℝ m.ball x := fun x hx =>
    uniqueDiffWithinAt_closedBall hR hx
  have hid : m.IsPlacement id := ⟨contDiffOn_id, injOn_id _, fun x hx => by
    rw [fderivWithin_id (hu x hx)]
    simp [ContinuousLinearMap.det]⟩
  have hpush : ∀ T : BallTangle m.center m.radius, m.push id T.tangents = T.tangents := by
    intro T
    refine (image_congr fun q hq => ?_).trans (image_id' _)
    rw [fderivWithin_id (hu _ (fst_mem_ball hq))]
    rfl
  have hall : ∀ (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
      (hL : ∀ t, L 0 t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (max r r' + 2))
      (q : (EuclideanSpace ℝ (Fin 3)) × (EuclideanSpace ℝ (Fin 3))), q ∈ L.tangents → q.1 ∈ id ''
          m.ball := by
    rintro L hL _ ⟨i, t, a, -, rfl⟩
    rw [image_id, Subsingleton.elim i 0]
    exact ball_subset_closedBall (hL t)
  refine ⟨m, id, hid, ?_, ?_, ?_⟩
  · rw [hpush]
    exact (sep_eq_self_iff_mem_true.2 (hall K hin)).trans (knotTangle_tangents K _ hin).symm
  · rw [hpush]
    exact (sep_eq_self_iff_mem_true.2 (hall K' hin')).trans (knotTangle_tangents K' _ hin').symm
  · ext q
    exact ⟨fun h => absurd (hall K hin q h.1) h.2, fun h => absurd (hall K' hin' q h.1) h.2⟩

end Knot.LocalMove.Sanity
