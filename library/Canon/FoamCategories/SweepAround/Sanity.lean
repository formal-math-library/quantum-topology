/-
Tests for sweep-around loops.
-/
import Canon.FoamCategories.SweepAround
import Canon.Lemmas.FoamCategories.SweepCircle
import Canon.Lemmas.FoamCategories.SweepRays
import Canon.Lemmas.FoamCategories.UnknottedArc
import Canon.Lemmas.Knot.Translate

/-!
# Tests for sweep-around loops

* A round circle that meets the sphere at an angle has a sweep-around loop.
* The knot made of a diameter and an outer meridian arc, turned once about the diameter, is a
  sweep-around loop; turned twice or left at rest it is not, nor is any loop that shows every moved
  position twice.
* Sweep-around loops move with the ball, so every point is the centre of a ball with such a loop.
* An arc that is unknotted outside the ball closes up along a diameter to a trivial knot.  So a
  trefoil that runs through the ball along a diameter has a knotted outer arc, and no sweep-around
  loop.
* The two end points of the moving arc lie on the sphere, no moving point ever enters the ball, and
  a link inside a ball has no sweep around it.
* Half way through, the arc of the example is on the opposite side of the axis.
-/

namespace FoamCat.SweepAround.Sanity

open scoped Manifold ContDiff RealInnerProductSpace
open Real Set Metric FoamCat.SweepAround.Witnesses

noncomputable section

/-- A point of a ray has the point of the sphere on the ray as its projection. -/
theorem radialPoint_smul {u : EuclideanSpace ℝ (Fin 3)} {R l : ℝ} (hR : 0 < R)
    (hu : u ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) R) (hl : 0 < l) :
    radialPoint 0 R (l • u) = u := by
  rw [mem_sphere_zero_iff_norm] at hu
  rw [radialPoint, dist_zero_right, norm_smul, hu, Real.norm_eq_abs, abs_of_pos hl, zero_add,
    sub_zero, smul_smul]
  convert one_smul ℝ u using 2
  field_simp

/-- A point off the centre lies on the ray through its projection. -/
theorem eq_smul_of_radialPoint {u x : EuclideanSpace ℝ (Fin 3)} {R : ℝ} (hR : 0 < R)
    (hx : R < ‖x‖) (h : radialPoint 0 R x = u) : x = (‖x‖ / R) • u := by
  rw [← h, radialPoint, dist_zero_right, zero_add, sub_zero, smul_smul]
  have : 0 < ‖x‖ := hR.trans hx
  convert (one_smul ℝ x).symm using 2
  field_simp

/-- **The round circle of radius `5` about `(3, 0, 0)` has a sweep around the sphere of radius
`4`**, which it meets at an angle. -/
theorem isSweepAround_circleLoop : IsSweepAround 0 4 circleLoop := by
  have hpi := pi_pos
  have hA := half_pi_lt_circleEnd
  have hA' := circleEnd_lt_pi
  have hout : ∀ t, ∀ θ ∈ Ioo (-circleEnd) circleEnd, 4 < ‖circlePoint (angle t) θ‖ := fun t θ hθ =>
    four_lt_norm_circlePoint _ (lt_cos_of_mem hθ)
  refine ⟨by norm_num, Knot.Link.ext fun _ θ => circlePoint_angle_of_ge (by norm_num) θ, 0,
    -circleEnd, circleEnd, by linarith, injOn_of_lt _ _ (by linarith),
    ⟨Diffeomorph.refl _ _ _, EuclideanSpace.single 1 1, image_id _, by simp,
      forall_mem_image.2 fun θ _ => ?_⟩,
    fun t θ hθ => ?_, fun j θ hj => ?_, fun u hu h1 h2 => ?_, {u | |u 2| < u 1}, ?_,
    ⟨EuclideanSpace.single 1 4, by simp, by simp⟩, fun u hu => ?_⟩
  · show ⟪circlePoint 0 θ - 0, _⟫ = 0
    rw [circlePoint_zero, sub_zero, EuclideanSpace.inner_single_right]
    simp
  · show 4 < dist (circlePoint (angle t) θ) 0
    rw [dist_zero_right]
    exact hout t θ hθ
  · obtain ⟨k, hk⟩ := exists_rest hj
    have hc := cos_le_of_mem hk
    rw [cos_sub_int_mul_two_pi] at hc
    have h := fun t => circlePoint_of_le (angle t) hc
    exact ⟨(dist_zero_right _).trans_le (h 0).1, fun t => (h t).2⟩
  · have hu4 := mem_sphere_zero_iff_norm.1 hu
    have hpos : 0 < u 0 ^ 2 + u 1 ^ 2 := by
      by_contra hn
      have hn' : u 0 = 0 ∧ u 1 = 0 := ⟨by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)],
        by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]⟩
      have hsq := EuclideanSpace.real_norm_sq_eq u
      rw [hu4, Fin.sum_univ_three, hn'.1, hn'.2] at hsq
      have hz : (u 2 - 4) * (u 2 + 4) = 0 := by linarith
      have hend : ∀ s : ℝ, u 2 = 5 * s → ∀ θ, cos θ = -(3 / 5) → sin θ = s →
          u = circleKnot 0 0 θ := fun s hs θ hc hsin => by
        show u = circlePoint 0 θ
        rw [circlePoint_zero, hc, hsin]
        ext i
        fin_cases i
        · simp [hn'.1]; norm_num
        · simp [hn'.2]
        · simp [hs]
      rcases mul_eq_zero.1 hz with hz | hz
      · exact h2 (hend (4 / 5) (by linarith) _ cos_circleEnd sin_circleEnd)
      · exact h1 (hend (-(4 / 5)) (by linarith) _ (by rw [cos_neg, cos_circleEnd])
          (by rw [sin_neg, sin_circleEnd]))
    obtain ⟨t, ht, θ, hθ, l, hl, e⟩ := exists_circle_ray hpos
    refine ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, θ, hθ, ?_⟩
    show radialPoint 0 4 (circlePoint (angle t) θ) = u
    rw [e]
    exact radialPoint_smul (by norm_num) hu hl
  · have h1 : Continuous fun u : EuclideanSpace ℝ (Fin 3) => u 1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
    have h2 : Continuous fun u : EuclideanSpace ℝ (Fin 3) => u 2 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
    exact isOpen_lt h2.abs h1
  · have hu1 : |u 2| < u 1 := hu.1
    have hpos : 0 < u 1 := (abs_nonneg _).trans_lt hu1
    obtain ⟨t, ht, θ, hθ, l, hl, e⟩ := exists_circle_ray (u := u) (by positivity)
    refine ⟨(t, θ), ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hθ, ?_⟩, fun p hp => ?_⟩
    · show radialPoint 0 4 (circlePoint (angle t) θ) = u
      rw [e]
      exact radialPoint_smul (by norm_num) hu.2 hl
    · have hn := hout p.1 p.2 hp.2.1
      have e' := eq_smul_of_radialPoint (by norm_num) hn hp.2.2
      obtain ⟨h1, h2⟩ := circle_ray_unique hu1 hp.2.1 hθ (div_pos (by linarith) (by norm_num)) hl
        e' e
      exact Prod.ext h1 h2

/-- The turning meridian is a sweep-around loop. -/
theorem isSweepAround_loop : IsSweepAround 0 2 loop := by
  have hpi := pi_pos
  have hray : ∀ x : EuclideanSpace ℝ (Fin 3), radialPoint 0 2 x = (2 / dist x 0) • x := fun x => by
    simp [radialPoint]
  refine ⟨two_pos, Knot.Link.ext fun _ θ => point_angle_of_ge (by norm_num) θ, 0, 0, π, hpi,
    injOn_of_lt _ _ (by linarith),
    ⟨Diffeomorph.refl _ _ _, EuclideanSpace.single 1 1, image_id _, by simp,
      forall_mem_image.2 fun θ _ => ?_⟩,
    fun t θ hθ => ?_, fun j θ hj => ?_, fun u hu h1 h2 => ?_, {u | u 1 ≠ 0}, ?_,
    ⟨EuclideanSpace.single 1 2, by simp, by simp⟩, fun u hu => ?_⟩
  · show ⟪point 0 θ - 0, _⟫ = 0
    rw [sub_zero, EuclideanSpace.inner_single_right]
    simp [point]
  · show 2 < dist (point (angle t) θ) 0
    rw [dist_point, Real.lt_sqrt (by norm_num)]
    linarith [four_lt (sin_pos_of_mem_Ioo hθ)]
  · obtain ⟨k, h1, h2⟩ := exists_rest hj
    have hs : sin θ ≤ 0 := by
      rw [← sin_sub_int_mul_two_pi θ k, ← sin_sub_two_pi]
      exact sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
    have hw := (width_eq_zero_iff θ).2 hs
    refine ⟨?_, fun t => ?_⟩
    · show dist (point 0 θ) 0 ≤ 2
      rw [dist_point, Real.sqrt_le_iff]
      exact ⟨by norm_num, by nlinarith [height_sq_le hs]⟩
    · show point (angle t) θ = point 0 θ
      simp [point, hw]
  · obtain ⟨p, ⟨hp, hp', he⟩, -⟩ := existsUnique_ray hu h1 h2
    exact ⟨p.1, ⟨by linarith [hp.1], by linarith [hp.2]⟩, p.2, hp', (hray _).trans he⟩
  · exact isOpen_ne_fun (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous continuous_const
  · have hne : ∀ θ : ℝ, u ≠ EuclideanSpace.single 2 θ := fun θ h => hu.1 (by simp [h])
    have hend : ∀ θ, sin θ = 0 → point 0 θ = EuclideanSpace.single 2 (height θ) := fun θ h => by
      ext i
      fin_cases i <;> simp [point, (width_eq_zero_iff θ).2 h.le]
    obtain ⟨p, ⟨hp, hp', he⟩, huniq⟩ := existsUnique_ray hu.2
      (by rw [hend 0 sin_zero]; exact hne _) (by rw [hend π sin_pi]; exact hne _)
    refine ⟨p, ⟨⟨by linarith [hp.1], by linarith [hp.2]⟩, hp', (hray _).trans he⟩,
      fun q ⟨hq, hq', hq''⟩ => huniq q ⟨?_, hq', (hray _).symm.trans hq''⟩⟩
    have hplane : sin (angle q.1) ≠ 0 := fun h => hu.1 (by
      rw [← hq'']
      show radialPoint 0 2 (point (angle q.1) q.2) 1 = 0
      simp [hray, point, h])
    constructor <;> by_contra h
    · exact hplane (by rw [angle_of_le (not_le.1 h).le, sin_zero])
    · exact hplane (by rw [angle_of_ge (not_lt.1 h), sin_two_pi])

/-- The radial projection to a sphere moves with the sphere. -/
theorem radialPoint_add (c x v : EuclideanSpace ℝ (Fin 3)) (R : ℝ) :
    radialPoint (c + v) R (x + v) = radialPoint c R x + v := by
  simp only [radialPoint, dist_add_right, add_sub_add_right_eq_sub]
  abel

/-- A loop of links moved by a vector. -/
def moved {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (f : Knot.Link.Isotopy L L) (v : EuclideanSpace ℝ (Fin 3)) :
    Knot.Link.Isotopy (L.translate v) (L.translate v) where
  toFun t := (f.toFun t).translate v
  contMDiff' i := (contDiff_id.add contDiff_const).contMDiff.comp (f.contMDiff' i)
  start' := let ⟨ε, h0, h⟩ := f.start'; ⟨ε, h0, fun t ht => by rw [h t ht]⟩
  finish' := let ⟨ε, h0, h⟩ := f.finish'; ⟨ε, h0, fun t ht => by rw [h t ht]⟩
  isReparametrization' := let ⟨σ, θ, h⟩ := f.isReparametrization'
    ⟨σ, θ, fun i => ⟨(h i).1, (h i).2.1, (h i).2.2.1, fun t => congrArg (· + v) ((h i).2.2.2 t)⟩⟩

/-- The translation by a vector. -/
def shift (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3) where
  toEquiv := Equiv.addRight v
  contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
  contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff

/-- An arc moved by a vector stays unknotted outside the moved ball. -/
theorem isUnknottedOutside_moved {c : EuclideanSpace ℝ (Fin 3)} {R : ℝ}
    {A : Set (EuclideanSpace ℝ (Fin 3))} (h : IsUnknottedOutside c R A)
    (v : EuclideanSpace ℝ (Fin 3)) : IsUnknottedOutside (c + v) R ((· + v) '' A) := by
  obtain ⟨φ, w, hφ, hw, h⟩ := h
  have hball : ∀ u x : EuclideanSpace ℝ (Fin 3), shift u '' closedBall x R = closedBall (x + u) R :=
    fun u x => (IsometryEquiv.addRight u).image_closedBall x R
  refine ⟨((shift (-v)).trans φ).trans (shift v), w, ?_, hw, forall_mem_image.2 fun x hx => ?_⟩
  · rw [Diffeomorph.coe_trans, Diffeomorph.coe_trans, image_comp, image_comp, hball,
      add_neg_cancel_right, hφ, hball]
  · show ⟪φ (x + v + -v) + v - (c + v), w⟫ = 0
    rw [add_neg_cancel_right, add_sub_add_right_eq_sub]
    exact h x hx

/-- A sweep-around loop moved by a vector is one for the moved ball. -/
theorem isSweepAround_moved {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {f : Knot.Link.Isotopy L L} {c : EuclideanSpace ℝ (Fin 3)} {R : ℝ} (h : IsSweepAround c R f)
    (v : EuclideanSpace ℝ (Fin 3)) : IsSweepAround (c + v) R (moved f v) := by
  obtain ⟨hR, hL, i, a, b, h1, h2, hun, hout, hin, hcov, U, hU, ⟨u₀, hu₀, hu₀'⟩, honce⟩ := h
  have hsph : ∀ u, u ∈ sphere (c + v) R ↔ u - v ∈ sphere c R := fun u => by
    simp [sub_sub, add_comm v c]
  have hrad : ∀ x u, radialPoint (c + v) R (x + v) = u ↔ radialPoint c R x = u - v := fun x u => by
    rw [radialPoint_add, eq_sub_iff_add_eq]
  have hin' := fun j θ (hj : L j θ + v ∉ (fun θ => L i θ + v) '' Ioo a b) =>
    hin j θ fun ⟨s, hs, e⟩ => hj ⟨s, hs, congrArg (· + v) e⟩
  refine ⟨hR, congrArg (Knot.Link.translate · v) hL, i, a, b, h1,
    fun s hs t ht e => h2 hs ht (add_right_cancel e),
    (image_image (· + v) (L i) _).subst (motive := IsUnknottedOutside (c + v) R)
      (isUnknottedOutside_moved hun v),
    fun t θ hθ => (hout t θ hθ).trans_eq (dist_add_right _ _ _).symm, fun j θ hj =>
      ⟨(dist_add_right _ _ _).trans_le (hin' j θ hj).1,
        fun t => congrArg (· + v) ((hin' j θ hj).2 t)⟩,
    fun u hu ha hb => ?_, (· - v) ⁻¹' U, hU.preimage (continuous_id.sub continuous_const),
    ⟨u₀ + v, by simpa using hu₀, by rw [hsph]; simpa using hu₀'⟩, fun u hu => ?_⟩
  · obtain ⟨t, ht, θ, hθ, e⟩ := hcov (u - v) ((hsph u).1 hu)
      (fun h => ha (sub_eq_iff_eq_add.1 h)) fun h => hb (sub_eq_iff_eq_add.1 h)
    exact ⟨t, ht, θ, hθ, (hrad _ _).2 e⟩
  · refine (existsUnique_congr fun p => ?_).1 (honce (u - v) ⟨hu.1, (hsph u).1 hu.2⟩)
    exact and_congr_right fun _ => and_congr_right fun _ => (hrad _ _).symm

/-- Every point is the centre of a ball with a sweep-around loop. -/
theorem exists_isSweepAround (c : EuclideanSpace ℝ (Fin 3)) :
    ∃ (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (f : Knot.Link.Isotopy L L),
      IsSweepAround c 2 f :=
  ⟨_, moved loop c, by simpa only [zero_add] using isSweepAround_moved isSweepAround_loop c⟩

/-- An arc outside a ball, whose link is in the ball otherwise, ends at two points of the sphere. -/
theorem dist_eq_of_arc {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {c : EuclideanSpace ℝ (Fin 3)} {R : ℝ} {i : Fin n} {a b : ℝ} (hab : a < b)
    (hinj : InjOn (L i) (Icc a b)) (hout : ∀ θ ∈ Ioo a b, R < dist (L i θ) c)
    (hin : ∀ θ, L i θ ∉ L i '' Ioo a b → dist (L i θ) c ≤ R) :
    L i a ≠ L i b ∧ dist (L i a) c = R ∧ dist (L i b) c = R := by
  have hge : ∀ θ ∈ Icc a b, R ≤ dist (L i θ) c := by
    rw [← closure_Ioo hab.ne]
    exact closure_minimal (fun θ hθ => (hout θ hθ).le)
      (isClosed_le continuous_const ((L.contMDiff i).continuous.dist continuous_const))
  have hend : ∀ θ ∈ Icc a b, θ ∉ Ioo a b → dist (L i θ) c = R := fun θ hθ hθ' =>
    (hin θ fun ⟨s, hs, e⟩ => hθ' (hinj (Ioo_subset_Icc_self hs) hθ e ▸ hs)).antisymm (hge θ hθ)
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  exact ⟨fun e => hab.ne (hinj ha hb e), hend a ha fun h => h.1.ne rfl,
    hend b hb fun h => h.2.ne rfl⟩

/-- The end points of the moving arc are two points of the sphere. -/
theorem dist_ends {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {c : EuclideanSpace ℝ (Fin 3)} {R : ℝ} {f : Knot.Link.Isotopy L L}
    (h : IsSweepAround c R f) :
    ∃ i a b, L i a ≠ L i b ∧ dist (L i a) c = R ∧ dist (L i b) c = R := by
  obtain ⟨-, hL, i, a, b, hab, hinj, -, hout, hin, -⟩ := h
  have h1 := hout 1
  rw [hL] at h1
  exact ⟨i, a, b, dist_eq_of_arc hab hinj h1 fun θ hθ => (hin i θ hθ).1⟩

/-- Only points outside the ball ever move, and they stay outside it. -/
theorem outside_of_moves {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {c : EuclideanSpace ℝ (Fin 3)} {R : ℝ} {f : Knot.Link.Isotopy L L}
    (h : IsSweepAround c R f) {t : ℝ} {j : Fin n} {θ : ℝ} (hne : f.toFun t j θ ≠ L j θ) :
    R < dist (f.toFun t j θ) c ∧ R < dist (L j θ) c := by
  obtain ⟨-, hL, i, a, b, -, -, -, hout, hin, -⟩ := h
  obtain ⟨s, hs, e⟩ : L j θ ∈ L i '' Ioo a b := by
    by_contra hh
    exact hne ((hin j θ hh).2 t)
  obtain ⟨rfl, k, hk⟩ := L.injective e
  have hs' : ∀ t, f.toFun t i θ = f.toFun t i s := fun t => by
    rw [← sub_sub_cancel s θ, hk]
    exact (f.toFun t).periodic i |>.sub_int_mul_eq k
  have h1 := hout 1 s hs
  rw [← hs', hL] at h1
  exact ⟨(hout t s hs).trans_eq (by rw [hs']), h1⟩

/-- **An unknotted arc closed up by a diameter is an unknot.** If a knot runs through the unit ball
along a diameter and the rest of it is unknotted outside the ball, the knot is trivial. -/
theorem coarseEquivalent_unknot_of_isUnknottedOutside
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) {A : Set (EuclideanSpace ℝ (Fin 3))}
    {e : EuclideanSpace ℝ (Fin 3)} (he : ‖e‖ = 1) (h1 : e ∈ A) (h2 : -e ∈ A)
    (hA : ∀ x ∈ A, 1 ≤ ‖x‖) (hK : ∀ t, K 0 t ∈ A ∨ ∃ s ∈ Icc (-1 : ℝ) 1, K 0 t = s • e)
    (h : IsUnknottedOutside 0 1 A) : Knot.CoarseEquivalent K.carrier Knot.unknot.carrier := by
  obtain ⟨φ, v, hφ, hv, h⟩ := h
  simp only [sub_zero] at h
  exact coarseEquivalent_unknot_of_diameter K (φ := φ.toHomeomorph) hφ hv he (h e h1) (h (-e) h2)
    fun t => (hK t).imp_left fun ht => ⟨hA _ ht, h _ ht⟩

/-- If a knot that runs through the unit ball along a diameter has a sweep-around loop, it is
trivial. -/
theorem coarseEquivalent_unknot_of_isSweepAround
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {e : EuclideanSpace ℝ (Fin 3)} (he : ‖e‖ = 1)
    (hK : ∀ t, ‖K 0 t‖ ≤ 1 → ∃ s : ℝ, K 0 t = s • e) {f : Knot.Link.Isotopy K K}
    (h : IsSweepAround 0 1 f) : Knot.CoarseEquivalent K.carrier Knot.unknot.carrier := by
  obtain ⟨-, hL, i, a, b, hab, hinj, hun, hout, hin, -⟩ := h
  obtain rfl := Subsingleton.elim i 0
  have h1 := hout 1
  rw [hL] at h1
  obtain ⟨hne, ha, hb⟩ := dist_eq_of_arc hab hinj h1 fun θ hθ => (hin 0 θ hθ).1
  simp only [dist_zero_right] at h1 ha hb hin
  have hs : ∀ t, ‖K 0 t‖ ≤ 1 → ∃ s ∈ Icc (-1 : ℝ) 1, K 0 t = s • e := fun t ht => by
    obtain ⟨s, hs⟩ := hK t ht
    rw [hs, norm_smul, he, mul_one] at ht
    exact ⟨s, abs_le.1 ht, hs⟩
  have hends : ∀ t, ‖K 0 t‖ = 1 → K 0 t = e ∨ K 0 t = -e := fun t ht => by
    obtain ⟨s, hs⟩ := hK t ht.le
    rw [hs, norm_smul, he, mul_one] at ht
    rcases eq_or_eq_neg_of_abs_eq ht with rfl | rfl
    · exact .inl (hs.trans (one_smul ℝ e))
    · exact .inr (hs.trans (neg_one_smul ℝ e))
  have hmem : e ∈ K 0 '' Icc a b ∧ -e ∈ K 0 '' Icc a b := by
    have ha' := mem_image_of_mem (K 0) (left_mem_Icc.2 hab.le)
    have hb' := mem_image_of_mem (K 0) (right_mem_Icc.2 hab.le)
    rcases hends a ha with h2 | h2 <;> rcases hends b hb with h3 | h3 <;> rw [h2] at ha' <;>
      rw [h3] at hb'
    exacts [absurd (h2.trans h3.symm) hne, ⟨ha', hb'⟩, ⟨hb', ha'⟩, absurd (h2.trans h3.symm) hne]
  refine coarseEquivalent_unknot_of_isUnknottedOutside K he hmem.1 hmem.2
    (forall_mem_image.2 fun t ht => ?_) (fun t => ?_) hun
  · rcases eq_or_ne t a with rfl | hta
    · exact ha.ge
    · rcases eq_or_ne t b with rfl | htb
      · exact hb.ge
      · exact (h1 t ⟨lt_of_le_of_ne ht.1 hta.symm, lt_of_le_of_ne ht.2 htb⟩).le
  · by_cases ht : K 0 t ∈ K 0 '' Ioo a b
    · exact .inl (image_mono Ioo_subset_Icc_self ht)
    · exact .inr (hs t (hin 0 t ht).1)

/-- **A knotted arc cannot be swept around.** Some trefoil runs through the unit ball along a
diameter; its arc outside the ball is knotted, and no loop of it is a sweep-around loop. -/
theorem exists_knotted :
    ∃ (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (a b : ℝ), a < b ∧ b < a + 2 * π ∧
      (∀ t ∈ Ioo a b, 1 < ‖K 0 t‖) ∧
      (∀ t ∈ Icc b (a + 2 * π), ∃ s ∈ Icc (-1 : ℝ) 1, K 0 t = s • EuclideanSpace.single 1 1) ∧
      ¬ IsUnknottedOutside 0 1 (K 0 '' Icc a b) ∧
      ∀ f : Knot.Link.Isotopy K K, ¬ IsSweepAround 0 1 f := by
  obtain ⟨K, a, b, hab, hb, hKa, hKb, hout, hin, hK⟩ := exists_trefoil_diameter
  have hper : ∀ t, K 0 t ∈ K 0 '' Ioo a b ∨
      ∃ s ∈ Icc (-1 : ℝ) 1, K 0 t = s • EuclideanSpace.single 1 1 := fun t => by
    by_cases ht : K 0 t ∈ K 0 '' Ioo a b
    · exact .inl ht
    · obtain ⟨k, hk⟩ := exists_rest ht
      rw [← (K.periodic 0).sub_int_mul_eq k]
      exact .inr (hin _ hk)
  have he : ‖(EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
  refine ⟨K, a, b, hab, hb, hout, hin, fun h => hK ?_, fun f h => hK ?_⟩
  · refine coarseEquivalent_unknot_of_isUnknottedOutside K (A := K 0 '' Icc a b) he
      ⟨a, left_mem_Icc.2 hab.le, hKa⟩ ⟨b, right_mem_Icc.2 hab.le, hKb⟩
      (forall_mem_image.2 fun t ht => ?_) (fun t => (hper t).imp_left
        fun ht => image_mono Ioo_subset_Icc_self ht) h
    rcases eq_or_ne t a with rfl | hta
    · simp [hKa]
    · rcases eq_or_ne t b with rfl | htb
      · simp [hKb]
      · exact (hout t ⟨lt_of_le_of_ne ht.1 hta.symm, lt_of_le_of_ne ht.2 htb⟩).le
  · refine coarseEquivalent_unknot_of_isSweepAround he (fun t ht => ?_) h
    rcases hper t with ⟨s, hs, e⟩ | ⟨s, -, e⟩
    · exact absurd (hout s hs) (by rw [e]; exact ht.not_gt)
    · exact ⟨s, e⟩

/-- A link inside the ball has no arc to sweep with. -/
theorem not_isSweepAround_of_inside {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {c : EuclideanSpace ℝ (Fin 3)} {R : ℝ} (hL : ∀ j θ, dist (L j θ) c ≤ R)
    (f : Knot.Link.Isotopy L L) : ¬ IsSweepAround c R f := by
  rintro ⟨-, h1, i, a, b, hab, -, -, hout, -⟩
  obtain ⟨θ, hθ⟩ := nonempty_Ioo.2 hab
  have := hout 1 θ hθ
  rw [h1] at this
  exact (hL i θ).not_gt this

/-- A loop that shows each of its links at two times is no sweep. -/
theorem not_isSweepAround_of_repeat {n : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {f : Knot.Link.Isotopy L L}
    (h : ∀ t ∈ Ico (0 : ℝ) 1, ∃ t' ∈ Ico (0 : ℝ) 1, t' ≠ t ∧ f.toFun t' = f.toFun t)
    (c : EuclideanSpace ℝ (Fin 3)) (R : ℝ) : ¬ IsSweepAround c R f := by
  rintro ⟨-, -, i, a, b, -, -, -, -, -, -, U, -, ⟨u, hu⟩, honce⟩
  obtain ⟨p, ⟨hp, hp', he⟩, huniq⟩ := honce u hu
  obtain ⟨t', ht', hne, ht⟩ := h p.1 hp
  exact hne (congrArg Prod.fst (huniq (t', p.2) ⟨ht', hp', by rw [ht]; exact he⟩))

/-- The loop at rest sweeps nothing. -/
theorem not_isSweepAround_refl {n : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (c : EuclideanSpace ℝ (Fin 3)) (R : ℝ) :
    ¬ IsSweepAround c R (Knot.Link.Isotopy.refl L) :=
  not_isSweepAround_of_repeat (fun t ht => ⟨(t + 1) / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩,
    by intro h; linarith [ht.2], rfl⟩) c R

/-- The meridian turned twice. -/
def twice : Knot.Link.Isotopy (knot 0) (knot 0) where
  toFun t := knot (2 * angle t)
  contMDiff' _ := Knot.Link.contMDiff_prod_iff_contDiff.2 <| by
    have h : ContDiff ℝ ∞ fun q : ℝ × ℝ => (2 * angle q.1, q.2) :=
      (contDiff_const.mul (contDiff_angle.comp contDiff_fst)).prodMk contDiff_snd
    exact contDiff_point.comp h
  start' := ⟨1 / 4, by norm_num, fun t ht => by rw [angle_of_le ht.le, mul_zero]⟩
  finish' := ⟨1 / 4, by norm_num, fun t ht => by
    rw [angle_of_ge (by linarith), angle_of_ge (by norm_num : (3 : ℝ) / 4 ≤ 1)]⟩
  isReparametrization' := ⟨1, fun _ => id, fun _ => ⟨contDiff_id, fun _ => by simp, fun _ => rfl,
    fun θ => by
      show point (2 * angle 1) θ = point 0 θ
      simp [point, angle_of_ge (by norm_num : (3 : ℝ) / 4 ≤ 1), two_mul, cos_add, sin_add]⟩⟩

/-- Turned twice, the meridian is no sweep-around loop. -/
theorem not_isSweepAround_twice (c : EuclideanSpace ℝ (Fin 3)) (R : ℝ) :
    ¬ IsSweepAround c R twice := by
  have hpi := pi_pos
  have hknot : ∀ x : ℝ, knot (x + 2 * π) = knot x := fun x => Knot.Link.ext fun _ θ => by
    show point (x + 2 * π) θ = point x θ
    simp [point]
  refine not_isSweepAround_of_repeat (fun t ht => ?_) c R
  have hmem : angle t ∈ Icc 0 (2 * π) :=
    ⟨mul_nonneg (by positivity) (smoothTransition.nonneg _),
      mul_le_of_le_one_right (by positivity) (smoothTransition.le_one _)⟩
  rcases lt_or_ge (angle t) π with h | h
  · obtain ⟨t', ⟨ht', he⟩, -⟩ := existsUnique_angle (α := angle t + π)
      ⟨by linarith [hmem.1], by linarith⟩
    refine ⟨t', ⟨by linarith [ht'.1], by linarith [ht'.2]⟩, fun e => ?_, ?_⟩
    · rw [e] at he
      linarith
    · show knot (2 * angle t') = knot (2 * angle t)
      rw [he, mul_add, hknot]
  · obtain ⟨t', ⟨ht', he⟩, -⟩ := existsUnique_angle (α := angle t - π)
      ⟨by linarith, by linarith [hmem.2]⟩
    refine ⟨t', ⟨by linarith [ht'.1], by linarith [ht'.2]⟩, fun e => ?_, ?_⟩
    · rw [e] at he
      linarith
    · show knot (2 * angle t') = knot (2 * angle t)
      rw [he, ← hknot (2 * (angle t - π))]
      congr 1
      ring

/-- Half way through, the outer arc of the example is on the other side of the axis. -/
theorem loop_half (θ : ℝ) :
    loop.toFun (1 / 2) 0 θ 0 = -(width θ) ∧ loop.toFun (1 / 2) 0 θ 2 = height θ := by
  have ha : angle (1 / 2) = π := by
    have h := transition_half
    rw [angle, show (2 : ℝ) * (1 / 2) - 1 / 2 = 1 / 2 by norm_num, h]
    ring
  show point (angle (1 / 2)) θ 0 = _ ∧ point (angle (1 / 2)) θ 2 = _
  rw [ha]
  simp [point]
where
  /-- The transition takes the value one half at one half. -/
  transition_half : smoothTransition (1 / 2 : ℝ) = 1 / 2 := by
    rw [smoothTransition, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    have := expNegInvGlue.pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
    field_simp
    ring

end

end FoamCat.SweepAround.Sanity
