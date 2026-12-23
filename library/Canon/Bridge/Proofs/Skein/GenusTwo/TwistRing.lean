/-
The band of the twist about consecutive holes of the standard surface.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.OpenBand
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HoleCircle
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.RangeCurve

/-!
# The ring round consecutive holes

The annulus of the upper sheet between the radii `M - 1/2` and `M + 1/2` about the centre between
the `i`-th and the `j`-th hole, `M` being the middle radius of the annulus of the twist about
these holes, is a band, and the twist differs from the twist along it by a slide along it.

## Main definitions

* `Canon.StandardSurface.twistRing`: the band.

## Main results

* `Canon.StandardSurface.isAnnularBand_twistRing`,
  `Canon.StandardSurface.range_parallel_twistRing`: the band and its parallels;
* `Canon.StandardSurface.inducedMap_twist_eq_twistRing`: the twist acts on skeins as the twist
  along the band.
-/

noncomputable section

open Set Filter Function
open scoped Topology Manifold ContDiff

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g i j : ℕ}

/-- The radius at a height of the ring. -/
def twistRadius (i j : ℕ) (s : ℝ) : ℝ := middleRadius i j - 3 / 2 + ringRadius s

/-- The horizontal coordinates of a point of the ring. -/
def twistRingPlane (i j : ℕ) (u : ℝ × ℝ) : ℝ × ℝ :=
  (centreBetween i j - twistRadius i j u.2 * Real.cos (2 * Real.pi * u.1),
    -(twistRadius i j u.2 * Real.sin (2 * Real.pi * u.1)))

variable (g) in
/-- The band of the upper sheet round the holes from the `i`-th to before the `j`-th. -/
def twistRing (i j : ℕ) (u : ℝ × ℝ) : Surface g := lift g true (twistRingPlane i j u)

/-- The middle radius of the annulus. -/
theorem middleRadius_eq (i j : ℕ) : middleRadius i j = 3 * ((j : ℝ) - i) / 2 := by
  simp only [middleRadius, innerRadius, outerRadius, centreBetween]; ring

/-- The radii lie within one half of the middle one. -/
theorem twistRadius_mem (h : i < j) (s : ℝ) :
    1 < twistRadius i j s ∧ twistRadius i j s ∈
      Ioo (middleRadius i j - 1 / 2) (middleRadius i j + 1 / 2) := by
  obtain ⟨h1, h2⟩ := ringRadius_mem s
  have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
  refine ⟨?_, ?_, ?_⟩ <;> simp only [twistRadius, middleRadius_eq] <;> linarith

/-- The radii at the ends of the middle strip are those of the annulus. -/
theorem twistRadius_half (i j : ℕ) :
    twistRadius i j (1 / 2) = outerRadius i j ∧ twistRadius i j (-(1 / 2)) = innerRadius i j := by
  obtain ⟨h1, h2⟩ := ringRadius_half
  constructor <;> simp only [twistRadius, h1, h2, middleRadius, innerRadius, outerRadius] <;> ring

/-- The radius is strictly increasing. -/
theorem strictMono_twistRadius (i j : ℕ) : StrictMono (twistRadius i j) :=
  fun _ _ h => by simpa [twistRadius] using strictMono_ringRadius h

/-- The squared distance of a point of the ring to the centre. -/
theorem sqDist_twistRingPlane (i j : ℕ) (u : ℝ × ℝ) :
    sqDist i j (twistRingPlane i j u) = twistRadius i j u.2 ^ 2 := by
  simp only [sqDist, twistRingPlane]
  linear_combination twistRadius i j u.2 ^ 2 * Real.sin_sq_add_cos_sq (2 * Real.pi * u.1)

/-- The points within the radii of the ring lie over the open planar domain. -/
theorem profile_pos_of_sqDist (h : i < j) (hj : j ≤ g) {w : ℝ × ℝ} {r : ℝ}
    (hd : sqDist i j w = r ^ 2)
    (hr : r ∈ Ioo (middleRadius i j - 1 / 2) (middleRadius i j + 1 / 2)) :
    0 < profile g !₂[w.1, w.2, 0] := by
  have hi' : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
  have hj' : (j : ℝ) ≤ g := by exact_mod_cast hj
  obtain ⟨hr1, hr2⟩ := hr
  rw [middleRadius_eq] at hr1 hr2
  have hr0 : 1 < r := by linarith
  rw [sqDist] at hd
  set m := centreBetween i j with hm
  have hm' : m = 3 * ((i : ℝ) + j + 1) / 2 := rfl
  set u := w.1 - m with hu
  have hur : -r ≤ u ∧ u ≤ r := by constructor <;> nlinarith [sq_nonneg w.2]
  refine profile_pos_iff.2 fun k => ?_
  cases k with
  | none =>
    simp [factor]
    have hm0 : 0 ≤ m := by rw [hm']; positivity
    have hlt : r + m < 3 * g + 2 := by linarith
    nlinarith
  | some k =>
    simp [factor]
    set d : ℝ := 3 * (((k : ℕ) : ℝ) + 1) - m with hd'
    have e : (w.1 - 3 * (((k : ℕ) : ℝ) + 1)) ^ 2 + w.2 ^ 2 = r ^ 2 - 2 * u * d + d ^ 2 := by
      rw [← hd, hu, hd']; ring
    rw [e]
    have hud : u * d ≤ r * |d| := by
      rcases le_total 0 d with h0 | h0
      · rw [abs_of_nonneg h0]; nlinarith
      · rw [abs_of_nonpos h0]; nlinarith
    suffices 1 < r - |d| ∨ 1 < |d| - r by
      rcases this with h1 | h1 <;> nlinarith [sq_abs d]
    rcases Nat.lt_or_ge (k : ℕ) i with hk | hk
    · have : ((k : ℕ) : ℝ) + 1 ≤ i := by exact_mod_cast hk
      exact Or.inr (by linarith [neg_le_abs d])
    rcases Nat.lt_or_ge (k : ℕ) j with hk' | hk'
    · have h1 : ((k : ℕ) : ℝ) + 1 ≤ j := by exact_mod_cast hk'
      have h2 : (i : ℝ) ≤ (k : ℕ) := by exact_mod_cast hk
      refine Or.inl ?_
      have : |d| ≤ 3 * ((j : ℝ) - i) / 2 - 3 / 2 := by rw [abs_le]; constructor <;> linarith
      linarith
    · have : (j : ℝ) ≤ (k : ℕ) := by exact_mod_cast hk'
      exact Or.inr (by linarith [le_abs_self d])

/-- The ring lies over the open planar domain. -/
theorem profile_twistRingPlane_pos (h : i < j) (hj : j ≤ g) (u : ℝ × ℝ) :
    0 < profile g !₂[(twistRingPlane i j u).1, (twistRingPlane i j u).2, 0] :=
  profile_pos_of_sqDist h hj (sqDist_twistRingPlane i j u) (twistRadius_mem h u.2).2

/-- The ring lies over the planar region. -/
theorem inRegion_twistRingPlane (h : i < j) (hj : j ≤ g) (u : ℝ × ℝ) :
    InRegion g (twistRingPlane i j u) :=
  fun l => (profile_pos_iff.1 (profile_twistRingPlane_pos h hj u) l).le

/-- The coordinates of the points of the ring. -/
theorem incl_twistRing (h : i < j) (hj : j ≤ g) (u : ℝ × ℝ) : incl (twistRing g i j u) =
    !₂[(twistRingPlane i j u).1, (twistRingPlane i j u).2,
      √(profile g !₂[(twistRingPlane i j u).1, (twistRingPlane i j u).2, 0])] := by
  simpa [twistRing, sign] using incl_lift true (inRegion_twistRingPlane h hj u)

/-- A point of the ring seen from above. -/
theorem plane_twistRing (h : i < j) (hj : j ≤ g) (u : ℝ × ℝ) :
    plane (twistRing g i j u) = twistRingPlane i j u := by
  simp [plane, incl_twistRing h hj]

/-- The horizontal coordinates of the ring are smooth. -/
theorem contDiff_twistRingPlane (i j : ℕ) : ContDiff ℝ ∞ (twistRingPlane i j) := by
  have hr : ContDiff ℝ ∞ fun v : ℝ × ℝ => twistRadius i j v.2 :=
    (contDiff_const.add contDiff_ringRadius).comp contDiff_snd
  exact (contDiff_const.sub (hr.mul (Real.contDiff_cos.comp
    (contDiff_const.mul contDiff_fst)))).prodMk
    (hr.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst))).neg

/-- The plane projection of the ring turns clockwise. -/
theorem det_fderiv_twistRingPlane (h : i < j) (u : ℝ × ℝ) :
    LinearMap.det (fderiv ℝ (twistRingPlane i j) u).toLinearMap < 0 := by
  set d := 2 / ((1 + (2 * u.2) ^ 2) * Real.pi)
  set r := twistRadius i j u.2
  set θ := 2 * Real.pi * u.1
  have hr : HasFDerivAt (fun v : ℝ × ℝ => twistRadius i j v.2)
      (d • ContinuousLinearMap.snd ℝ ℝ ℝ) u :=
    ((hasDerivAt_ringRadius u.2).const_add _).comp_hasFDerivAt u hasFDerivAt_snd
  have hθ : HasFDerivAt (fun v : ℝ × ℝ => 2 * Real.pi * v.1)
      ((2 * Real.pi) • ContinuousLinearMap.fst ℝ ℝ ℝ) u := hasFDerivAt_fst.const_mul _
  have hd : HasFDerivAt (twistRingPlane i j)
      ((-(r • (-Real.sin θ) • ((2 * Real.pi) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
          Real.cos θ • (d • ContinuousLinearMap.snd ℝ ℝ ℝ))).prod
        (-(r • Real.cos θ • ((2 * Real.pi) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
          Real.sin θ • (d • ContinuousLinearMap.snd ℝ ℝ ℝ)))) u :=
    ((hr.mul hθ.cos).const_sub (centreBetween i j)).prodMk (hr.mul hθ.sin).neg
  rw [hd.fderiv, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]
  have hd0 : 0 < d := by positivity
  have hr0 : 0 < r := lt_trans one_pos (twistRadius_mem h u.2).1
  have hs := Real.sin_sq_add_cos_sq θ
  have : 0 < 2 * Real.pi * r * d := by positivity
  nlinarith [mul_pos Real.pi_pos (mul_pos hr0 hd0)]

/-- The band round consecutive holes is a band. -/
theorem isAnnularBand_twistRing (h : i < j) (hj : j ≤ g) :
    IsAnnularBand (𝓡 2) (twistRing g i j) := by
  have hπ : plane (g := g) ∘ twistRing g i j = twistRingPlane i j :=
    funext (plane_twistRing h hj)
  have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (twistRing g i j) := by
    refine contMDiff_of_incl ?_
    rw [show incl ∘ twistRing g i j = fun u => (!₂[(twistRingPlane i j u).1,
      (twistRingPlane i j u).2,
      √(profile g !₂[(twistRingPlane i j u).1, (twistRingPlane i j u).2, 0])] : Space) from
        funext (incl_twistRing h hj)]
    refine ContDiff.contMDiff (contDiff_piLp' 2 fun l => ?_)
    have h1 := contDiff_twistRingPlane i j
    have hq : ContDiff ℝ ∞ fun u : ℝ × ℝ =>
        (!₂[(twistRingPlane i j u).1, (twistRingPlane i j u).2, 0] : Space) := by
      refine contDiff_piLp' 2 fun l => ?_
      fin_cases l
      · simpa using h1.fst
      · simpa using h1.snd
      · simpa using contDiff_const
    fin_cases l
    · simpa using h1.fst
    · simpa using h1.snd
    · simpa using contDiff_iff_contDiffAt.2 fun u =>
        (((contDiff_profile g).comp hq).contDiffAt).sqrt (profile_twistRingPlane_pos h hj u).ne'
  refine ⟨hsm, fun x s => ?_, fun p q e => ?_, fun u => ?_⟩
  · simp [twistRing, twistRingPlane, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · have e' : twistRingPlane i j p = twistRingPlane i j q := by
      rw [← plane_twistRing h hj, e, plane_twistRing h hj]
    have hp := (twistRadius_mem h p.2).1
    have hr : p.2 = q.2 := by
      refine (strictMono_twistRadius i j).injective ?_
      have := sqDist_twistRingPlane i j p
      rw [e', sqDist_twistRingPlane] at this
      nlinarith [(twistRadius_mem h q.2).1]
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e'
    simp only [twistRingPlane, hr, sub_right_inj, neg_inj] at e₁ e₂
    have hne : twistRadius i j q.2 ≠ 0 := (lt_trans one_pos (twistRadius_mem h q.2).1).ne'
    obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (Real.Angle.cos_sin_inj (mul_left_cancel₀ hne e₁) (mul_left_cancel₀ hne e₂))
    exact ⟨hr, -m, mul_left_cancel₀ Real.two_pi_pos.ne' (by push_cast; linear_combination -hm)⟩
  · have hc := mfderiv_comp u (contMDiff_plane.mdifferentiableAt (by simp) :
      MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) (plane (g := g)) (twistRing g i j u))
      (hsm.mdifferentiable (by simp) u)
    rw [hπ, mfderiv_eq_fderiv] at hc
    have hdet : Injective (fderiv ℝ (twistRingPlane i j) u) :=
      ((LinearMap.isUnit_iff_isUnit_det _).2 (det_fderiv_twistRingPlane h u).ne.isUnit |>
        (Module.End.isUnit_iff _).1).1
    have hi : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (twistRing g i j) u) := fun v w hvw =>
      hdet ((congrArg (fun L => L v) hc).trans
        ((congrArg (mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ) (plane (g := g)) (twistRing g i j u)) hvw).trans
          (congrArg (fun L => L w) hc).symm))
    let L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (twistRing g i j) u
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) (by simp)).1 hi⟩

/-- A point of the upper sheet at the distance of the height `s` from the centre is on the
parallel of that height. -/
theorem exists_twistRing_eq (h : i < j) {p : Surface g} (hz : 0 ≤ incl p 2) {s : ℝ}
    (hd : sqDist i j (plane p) = twistRadius i j s ^ 2) : ∃ t, twistRing g i j (t, s) = p := by
  set a := (plane p).1 - centreBetween i j with ha
  set b := (plane p).2 with hb
  set r := twistRadius i j s with hr
  have hr0 : 0 < r := lt_trans one_pos (twistRadius_mem h s).1
  set z : ℂ := ⟨-a / r, -b / r⟩
  have hz1 : ‖z‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one]
    simp only [z]
    field_simp
    rw [sqDist, ← ha, ← hb] at hd
    linear_combination hd
  refine ⟨z.arg / (2 * Real.pi), ?_⟩
  rw [twistRing, show twistRingPlane i j (z.arg / (2 * Real.pi), s) = plane p from ?_]
  · exact lift_plane (by simpa [sign] using hz)
  have e0 := Complex.norm_mul_cos_arg z
  have e1 := Complex.norm_mul_sin_arg z
  rw [hz1, one_mul] at e0 e1
  simp only [twistRingPlane, ← hr,
    show 2 * Real.pi * (z.arg / (2 * Real.pi)) = z.arg by field_simp, e0, e1, z]
  refine Prod.ext ?_ ?_
  · show centreBetween i j - r * (-a / r) = (plane p).1
    rw [ha]; field_simp; ring
  · show -(r * (-b / r)) = (plane p).2
    rw [hb]; field_simp

/-- The points of a parallel. -/
theorem range_parallel_twistRing (h : i < j) (hj : j ≤ g) (s : ℝ) :
    ((isAnnularBand_twistRing h hj).parallel s).range =
      {p | 0 < incl p 2 ∧ sqDist i j (plane p) = twistRadius i j s ^ 2} := by
  refine Subset.antisymm ?_ fun p hp => exists_twistRing_eq h hp.1.le hp.2
  rintro _ ⟨t, rfl⟩
  refine ⟨?_, ?_⟩
  · show 0 < incl (twistRing g i j (t, s)) 2
    simpa [incl_twistRing h hj] using profile_twistRingPlane_pos h hj _
  · show sqDist i j (plane (twistRing g i j (t, s))) = _
    rw [plane_twistRing h hj, sqDist_twistRingPlane]

/-- The amount of the turn of the twist at a height of the ring, less that of the band. -/
def twistRingDefect (i j : ℕ) (n : ℤ) (s : ℝ) : ℝ :=
  n * Real.smoothTransition ((twistRadius i j s ^ 2 - innerRadius i j ^ 2) /
    (outerRadius i j ^ 2 - innerRadius i j ^ 2)) - n * Band.step s

/-- The defect vanishes beyond the middle strip. -/
theorem twistRingDefect_eq_zero (h : i < j) (n : ℤ) {s : ℝ}
    (hs : s ∉ Icc (-(1 / 2) : ℝ) (1 / 2)) : twistRingDefect i j n s = 0 := by
  obtain ⟨h1, h2⟩ := twistRadius_half i j
  obtain ⟨hi0, hio⟩ := radius_lt h
  have hden : 0 < outerRadius i j ^ 2 - innerRadius i j ^ 2 := by nlinarith
  have hpos := (twistRadius_mem h s).1
  rcases lt_or_ge s (-(1 / 2)) with hlt | hge
  · have := strictMono_twistRadius i j hlt
    rw [h2] at this
    rw [twistRingDefect, Real.smoothTransition.zero_of_nonpos, Band.step,
      Real.smoothTransition.zero_of_nonpos (by linarith)]
    · simp
    · exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hden.le
  · have h' : 1 / 2 < s := not_le.1 fun h' => hs ⟨hge, h'⟩
    have := strictMono_twistRadius i j h'
    rw [h1] at this
    rw [twistRingDefect, Real.smoothTransition.one_of_one_le, Band.step,
      Real.smoothTransition.one_of_one_le (by linarith)]
    · simp
    · rw [one_le_div hden]
      nlinarith

/-- The twist is the twist along the ring followed by a slide along it. -/
theorem twist_eq_slide_twistRing (h : i < j) (hj : j ≤ g) (n : ℤ) (p : Surface g) :
    twist g h hj n p =
      Band.slide (twistRing g i j) (twistRingDefect i j n) (Band.twist (twistRing g i j) n p) := by
  have he := isAnnularBand_twistRing h hj
  show twistMap g i j n p = _
  by_cases hp : p ∈ range (twistRing g i j)
  · obtain ⟨u, rfl⟩ := hp
    rw [Band.twist_apply he, Band.slide_apply he]
    have hz : 0 < incl (twistRing g i j u) 2 := by
      simpa [incl_twistRing h hj] using profile_twistRingPlane_pos h hj u
    rw [twistMap, if_pos hz, plane_twistRing h hj]
    show _ = lift g true _
    congr 1
    have hang : angle i j n (twistRingPlane i j u) =
        2 * Real.pi * (n * Band.step u.2 + twistRingDefect i j n u.2) := by
      rw [angle, sqDist_twistRingPlane, twistRingDefect]; ring
    simp only [turn, Band.shear]
    rw [hang]
    simp only [twistRingPlane,
      show 2 * Real.pi * (u.1 + n * Band.step u.2 + twistRingDefect i j n u.2) = 2 * Real.pi * u.1 +
        2 * Real.pi * (n * Band.step u.2 + twistRingDefect i j n u.2) by ring,
      Real.cos_add, Real.sin_add]
    ext <;> simp <;> ring
  · rw [Band.twist_of_notMem hp, Band.slide_of_notMem hp]
    refine twistMap_eq_self h n ?_
    by_contra hcon
    simp only [not_or, not_le] at hcon
    obtain ⟨hz, h1, h2⟩ := hcon
    obtain ⟨e1, e2⟩ := twistRadius_half i j
    obtain ⟨hi0, hio⟩ := radius_lt h
    set r := √(sqDist i j (plane p)) with hr
    have hsq : r ^ 2 = sqDist i j (plane p) := Real.sq_sqrt (by rw [sqDist]; positivity)
    have hr1 : twistRadius i j (-(1 / 2)) < r := by rw [e2]; nlinarith [Real.sqrt_nonneg (sqDist i j (plane p))]
    have hr2 : r < twistRadius i j (1 / 2) := by rw [e1]; nlinarith [Real.sqrt_nonneg (sqDist i j (plane p))]
    have hc : Continuous (twistRadius i j) := continuous_const.add contDiff_ringRadius.continuous
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc (show (-(1 / 2) : ℝ) ≤ 1 / 2 by norm_num)
      hc.continuousOn ⟨hr1.le, hr2.le⟩
    obtain ⟨t, ht⟩ := exists_twistRing_eq h hz.le (s := s) (by rw [hs, hsq])
    exact hp ⟨(t, s), ht⟩

/-- The twist about consecutive holes acts on skeins as the twist along the ring. -/
theorem inducedMap_twist_eq_twistRing (h : i < j) (hj : j ≤ g) (n : ℤ)
    (o : ManifoldOrientation (𝓡 2) (Surface g))
    {R : Type*} [CommRing R] (A : Rˣ) (x : SkeinAlgebra o R A) :
    SkeinAlgebra.inducedMap R A (twist g h hj n).contMDiff (twist g h hj n).injective
        (isOrientationPreserving_of_eventuallyEq_id o _ (twist_eventuallyEq_id h hj n)) x =
      SkeinAlgebra.inducedMap R A (Band.contMDiff_twist (isAnnularBand_twistRing h hj) n)
        (Band.twistHomeomorph (isAnnularBand_twistRing h hj) n).injective
        (Band.isOrientationPreserving_twist o (isAnnularBand_twistRing h hj) n) x :=
  inducedMap_slide_comp A (isAnnularBand_twistRing h hj) (ρ := twistRingDefect i j n)
    ((contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((((contDiff_const.add contDiff_ringRadius).pow 2).sub contDiff_const).div_const _))).sub
        (contDiff_const.mul Band.contDiff_step))
    (fun _ hs => twistRingDefect_eq_zero h n hs) _ _ _ _ _
    (Band.twistHomeomorph (isAnnularBand_twistRing h hj) n).surjective _
    (twist_eq_slide_twistRing h hj n) x

end Canon.StandardSurface

end
