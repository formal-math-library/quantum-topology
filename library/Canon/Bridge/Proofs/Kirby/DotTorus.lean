/-
The solid torus of a component with a dot: its coordinates and its longitude.
-/
import Canon.Bridge.Proofs.Kirby.DottedStraighten.Coordinates
import Canon.Bridge.Proofs.Knot.CircleTube
import Canon.Bridge.Proofs.Topology.TorusMeridianExtension
import Canon.Lemmas.Kirby.DottedConnected
import Canon.Lemmas.Knot.TubeDegrees

/-!
# The solid torus of a component with a dot

The solid torus `{x ∈ S³ | ‖w x - c‖ ≤ ε}` of a component with a dot is the boundary part of the
neighbourhood of the flat disc `{w = c}` of the ball; the rest of the boundary of that
neighbourhood is the solid torus `{p ∈ B⁴ | ‖w p - c‖ = ε}`, with coordinates `(ζ, b) ↦
(√(1 - |c + εb|²) ζ, c + εb)`.  The circles `{w = c + εb}` bound discs in the complement of the
first solid torus, so they are longitudes of every zero-framed tube with that solid torus, and the
change of coordinates between the tube and `(ζ, b)` extends over the solid torus `D² × S¹`.

## Main results

* `Knot.Tube.exists_homeomorph_flatDot`: the homeomorphism of `D² × S¹`.
-/

open scoped Manifold ContDiff
open Set Metric Topology

noncomputable section

namespace Kirby

/-- The second coordinate of a point over the unit disc. -/
theorem secondCoord_overDisc (q : ℂ × ℂ) : secondCoord (overDisc q) = q.2 := rfl

/-- The square of the norm of a point over the unit disc. -/
theorem norm_overDisc_sq {q : ℂ × ℂ} (hw : ‖q.2‖ ≤ 1) :
    ‖overDisc q‖ ^ 2 = (1 - ‖q.2‖ ^ 2) * ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 := by
  rw [DottedCircle.norm_sq_eq, secondCoord_overDisc, Complex.sq_norm q.1, Complex.normSq_apply]
  change (√(1 - ‖q.2‖ ^ 2) * q.1.re) ^ 2 + (√(1 - ‖q.2‖ ^ 2) * q.1.im) ^ 2 + _ = _
  rw [mul_pow, mul_pow, Real.sq_sqrt (by nlinarith [norm_nonneg q.2])]
  ring

/-- Over the open unit disc, a point is on the sphere exactly over the unit circle. -/
theorem norm_overDisc_eq_one_iff {q : ℂ × ℂ} (hw : ‖q.2‖ < 1) :
    ‖overDisc q‖ = 1 ↔ ‖q.1‖ = 1 := by
  have h : (0 : ℝ) < 1 - ‖q.2‖ ^ 2 := by nlinarith [norm_nonneg q.2]
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, norm_overDisc_sq hw.le,
    ← pow_eq_one_iff_of_nonneg (norm_nonneg q.1) two_ne_zero]
  constructor
  · intro h'
    have : (1 - ‖q.2‖ ^ 2) * (‖q.1‖ ^ 2 - 1) = 0 := by linarith
    linarith [(mul_eq_zero.1 this).resolve_left h.ne']
  · intro h'
    rw [h']
    ring

/-- Over the closed unit disc, a point lies in the ball. -/
theorem norm_overDisc_le_one {q : ℂ × ℂ} (hz : ‖q.1‖ ≤ 1) (hw : ‖q.2‖ ≤ 1) :
    ‖overDisc q‖ ≤ 1 := by
  refine (sq_le_one_iff₀ (norm_nonneg _)).1 ?_
  rw [norm_overDisc_sq hw]
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - ‖q.2‖ ^ 2 by nlinarith [norm_nonneg q.2])
    (show (0 : ℝ) ≤ 1 - ‖q.1‖ ^ 2 by nlinarith [norm_nonneg q.1])]

/-- Over the circle, a point lies on the sphere. -/
theorem norm_overDisc_circle (u : Circle) {w : ℂ} (hw : ‖w‖ ≤ 1) : ‖overDisc ((u : ℂ), w)‖ = 1 := by
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, norm_overDisc_sq hw, Circle.norm_coe]
  ring

/-- Points over the open unit disc have one pair of coordinates. -/
theorem overDisc_injOn {q q' : ℂ × ℂ} (hw : ‖q.2‖ < 1) (h : overDisc q = overDisc q') :
    q = q' := by
  have h2 : q.2 = q'.2 := congrArg secondCoord h
  have hs : √(1 - ‖q.2‖ ^ 2) ≠ 0 :=
    (Real.sqrt_pos.2 (by nlinarith [norm_nonneg q.2])).ne'
  refine Prod.ext (Complex.ext ?_ ?_) h2
  · have := congrArg (fun p : EuclideanSpace ℝ (Fin 4) => p 0) h
    change √(1 - ‖q.2‖ ^ 2) * q.1.re = √(1 - ‖q'.2‖ ^ 2) * q'.1.re at this
    exact mul_left_cancel₀ hs (h2 ▸ this)
  · have := congrArg (fun p : EuclideanSpace ℝ (Fin 4) => p 1) h
    change √(1 - ‖q.2‖ ^ 2) * q.1.im = √(1 - ‖q'.2‖ ^ 2) * q'.1.im at this
    exact mul_left_cancel₀ hs (h2 ▸ this)

/-- The map `(ζ, w) ↦ (√(1 - |w|²) ζ, w)` is smooth over the open unit disc. -/
theorem contDiffAt_overDisc {q : ℂ × ℂ} (hw : ‖q.2‖ < 1) : ContDiffAt ℝ ∞ overDisc q := by
  have hs : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => √(1 - ‖q.2‖ ^ 2)) q :=
    (contDiffAt_const.sub (contDiffAt_snd.norm_sq ℝ)).sqrt (by nlinarith [norm_nonneg q.2])
  refine (contDiffAt_piLp 2).2 fun i => ?_
  fin_cases i
  · exact hs.mul (Complex.reCLM.contDiff.contDiffAt.comp q contDiffAt_fst)
  · exact hs.mul (Complex.imCLM.contDiff.contDiffAt.comp q contDiffAt_fst)
  · exact Complex.reCLM.contDiff.contDiffAt.comp q contDiffAt_snd
  · exact Complex.imCLM.contDiff.contDiffAt.comp q contDiffAt_snd

/-- Every point of the ball is over the closed unit disc. -/
theorem exists_overDisc_eq {p : EuclideanSpace ℝ (Fin 4)} (hp : ‖p‖ ≤ 1) :
    ∃ ζ : ℂ, ‖ζ‖ ≤ 1 ∧ overDisc (ζ, secondCoord p) = p := by
  have h : p ∈ hollowBall ∅ 0 := ⟨hp, fun _ ha => ha.elim⟩
  rw [hollowBall_eq_image] at h
  obtain ⟨⟨ζ, w⟩, ⟨hζ, -⟩, rfl⟩ := h
  exact ⟨ζ, mem_closedBall_zero_iff.1 hζ, rfl⟩

/-- The first coordinate of a point over the unit disc. -/
theorem firstCoord_overDisc (q : ℂ × ℂ) :
    firstCoord (overDisc q) = (√(1 - ‖q.2‖ ^ 2) : ℂ) * q.1 :=
  Complex.ext (by simp [firstCoord, overDisc]) (by simp [firstCoord, overDisc])

/-- The centre and radius of a dot: `‖c + εb‖ < 1` on the closed unit disc. -/
theorem norm_add_mul_lt_one {c b : ℂ} {ε : ℝ} (hε : 0 ≤ ε) (hc : ‖c‖ + ε < 1) (hb : ‖b‖ ≤ 1) :
    ‖c + ε * b‖ < 1 := by
  refine lt_of_le_of_lt (norm_add_le _ _) (lt_of_le_of_lt ?_ hc)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε]
  nlinarith

end Kirby

namespace Knot.Tube

open Kirby

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {n : ℕ} {L : Link (𝓡 3) S3 n} (T : Tube L) {i : Fin n} {c : ℂ} {ε : ℝ}

/-- The interior of the solid torus of a dot is the open solid torus of the tube. -/
theorem image_ball_eq_of_dot (hε : 0 < ε) (hc : ‖c‖ + ε < 1)
    (hT : T i '' (univ ×ˢ closedBall (0 : ℂ) 1) = {x : S3 | ‖secondCoord x - c‖ ≤ ε}) :
    T i '' (univ ×ˢ ball (0 : ℂ) 1) = {x : S3 | ‖secondCoord x - c‖ < ε} := by
  have hin : ∀ p : ℝ × ℂ, ‖secondCoord (T i p : EuclideanSpace ℝ (Fin 4)) - c‖ ≤ ε ↔ ‖p.2‖ ≤ 1 := by
    intro p
    refine ⟨fun h => ?_, fun h => hT.subset ⟨p, ⟨trivial, mem_closedBall_zero_iff.2 h⟩, rfl⟩⟩
    obtain ⟨q, ⟨-, hq⟩, hqp⟩ := hT.symm.subset (show T i p ∈ _ from h)
    exact (T.injective hqp).2.1 ▸ mem_closedBall_zero_iff.1 hq
  ext x
  constructor
  · rintro ⟨⟨t, b⟩, ⟨-, hb⟩, rfl⟩
    refine lt_of_le_of_ne ((hin _).2 (mem_ball_zero_iff.1 hb).le) fun he => ?_
    obtain ⟨ζ, -, hζ⟩ :=
      exists_overDisc_eq (p := (T i (t, b) : EuclideanSpace ℝ (Fin 4))) (by simp)
    set w := secondCoord (T i (t, b) : EuclideanSpace ℝ (Fin 4))
    have hw : ‖w‖ < 1 := by linarith [norm_sub_norm_le w c]
    have hζ1 : ‖ζ‖ = 1 := (norm_overDisc_eq_one_iff (q := (ζ, w)) hw).1 (by rw [hζ]; simp)
    let u : Circle := ⟨ζ, mem_sphere_zero_iff_norm.2 hζ1⟩
    let w' : ℝ → ℂ := fun s => c + (1 + max 0 (min s (1 - ε - ‖c‖))) * (w - c)
    have hw' : ∀ s, ‖w' s‖ ≤ 1 := fun s => by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, he, show ((1 : ℂ) + (max 0 (min s (1 - ε - ‖c‖)) : ℝ)) =
        ((1 + max 0 (min s (1 - ε - ‖c‖)) : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      have : max 0 (min s (1 - ε - ‖c‖)) * ε ≤ 1 - ε - ‖c‖ :=
        le_trans (mul_le_of_le_one_right (le_max_left _ _) (by linarith [norm_nonneg c]))
          (max_le (by linarith) (min_le_right _ _))
      linarith
    let x' : ℝ → S3 := fun s => ⟨overDisc ((u : ℂ), w' s),
      mem_sphere_zero_iff_norm.2 (norm_overDisc_circle u (hw' s))⟩
    have hx'c : Continuous x' :=
      (continuous_overDisc.comp (continuous_const.prodMk (by fun_prop))).subtype_mk _
    have hx'0 : x' 0 = T i (t, b) := Subtype.ext (by
      show overDisc (ζ, w' 0) = _
      rw [show w' 0 = w by simp [w'], hζ])
    have hopen : IsOpen (T i '' (univ ×ˢ ball (0 : ℂ) 1)) :=
      T.isOpenMap i _ (isOpen_univ.prod isOpen_ball)
    obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff.1
      ((hx'c.tendsto 0).eventually (hopen.mem_nhds (hx'0.symm ▸ ⟨(t, b), ⟨trivial, hb⟩, rfl⟩)))
    set s := min (δ / 2) (1 - ε - ‖c‖)
    have hs : 0 < s := lt_min (by linarith) (by linarith)
    obtain ⟨q, ⟨-, hq⟩, hqs⟩ := hδs (y := s) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
    have h1 := (hin q).2 (mem_ball_zero_iff.1 hq).le
    rw [hqs] at h1
    change ‖w' s - c‖ ≤ ε at h1
    have h2 : w' s - c = ((1 + s : ℝ) : ℂ) * (w - c) := by
      simp only [w']
      rw [min_eq_left (min_le_right _ _), max_eq_right hs.le]
      push_cast
      ring
    rw [h2, norm_mul, he, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h1
    nlinarith
  · intro hx
    obtain ⟨⟨t, b⟩, ⟨-, hb⟩, rfl⟩ := hT.symm.subset
      (show x ∈ {x : S3 | ‖secondCoord x - c‖ ≤ ε} from (show _ < ε from hx).le)
    rcases (mem_closedBall_zero_iff.1 hb).lt_or_eq with h | h
    · exact ⟨(t, b), ⟨trivial, mem_ball_zero_iff.2 h⟩, rfl⟩
    · exfalso
      have hg : Continuous fun s : ℝ =>
          ‖secondCoord (T i (t, (s : ℂ) * b) : EuclideanSpace ℝ (Fin 4)) - c‖ :=
        (((continuous_secondCoord.comp (continuous_subtype_val.comp
          ((T.continuous i).comp (by fun_prop)))).sub continuous_const)).norm
      obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff.1
        ((hg.tendsto 1).eventually_lt_const (by simpa using hx))
      have h1 := (hin (t, ((1 + δ / 2 : ℝ) : ℂ) * b)).1 (hδs (by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith)).le
      rw [norm_mul, h, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h1
      linarith

/-- **The coordinates of a zero-framed tube of a component with a dot extend over the solid torus**
`D² × S¹`: a homeomorphism `σ` of `D² × S¹` carries the point `(u, v)` of the boundary torus to the
coordinates `(ζ, b)` of the point `T i (arg u, v)`. -/
theorem exists_homeomorph_flatDot (hε : 0 < ε) (hc : ‖c‖ + ε < 1)
    (hT : T i '' (univ ×ˢ closedBall (0 : ℂ) 1) = {x : S3 | ‖secondCoord x - c‖ ≤ ε})
    (h0 : T.HasFraming i 0) :
    ∃ σ : closedBall (0 : ℂ) 1 × Circle ≃ₜ closedBall (0 : ℂ) 1 × Circle,
      (∀ u v : Circle, overDisc (((σ (SolidTorusExtension.circleToDisc u, v)).1 : ℂ),
          c + ε * ((σ (SolidTorusExtension.circleToDisc u, v)).2 : ℂ)) =
        (T i (Complex.arg (u : ℂ), (v : ℂ)) : EuclideanSpace ℝ (Fin 4))) ∧
      ∀ x, ‖((σ x).1 : ℂ)‖ = 1 → ‖(x.1 : ℂ)‖ = 1 := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  have hball := T.image_ball_eq_of_dot hε hc hT
  have htor : ∀ u v : Circle, ‖secondCoord (T.circleTube i (u, (v : ℂ)) :
      EuclideanSpace ℝ (Fin 4)) - c‖ = ε := fun u v => by
    refine le_antisymm (hT.subset ⟨_, ⟨trivial, mem_closedBall_zero_iff.2 v.norm_coe.le⟩, rfl⟩)
      (not_lt.1 fun h => ?_)
    obtain ⟨q, ⟨-, hq⟩, hqp⟩ := hball.symm.subset (show _ ∈ {x : S3 | _ < ε} from h)
    have h1 : q.2 = (v : ℂ) := (T.injective hqp).2.1
    rw [mem_ball_zero_iff, h1, Circle.norm_coe] at hq
    exact lt_irrefl _ hq
  have hfst : ∀ u v : Circle,
      firstCoord (T.circleTube i (u, (v : ℂ)) : EuclideanSpace ℝ (Fin 4)) ≠ 0 := fun u v h => by
    obtain ⟨ζ, -, hζ⟩ := exists_overDisc_eq
      (p := (T.circleTube i (u, (v : ℂ)) : EuclideanSpace ℝ (Fin 4))) (by simp)
    set w := secondCoord (T.circleTube i (u, (v : ℂ)) : EuclideanSpace ℝ (Fin 4))
    have hw : ‖w‖ < 1 := by
      have := norm_sub_norm_le w c
      linarith [htor u v]
    have hζ1 : ‖ζ‖ = 1 := (norm_overDisc_eq_one_iff (q := (ζ, w)) hw).1 (by rw [hζ]; simp)
    rw [← hζ, firstCoord_overDisc, mul_eq_zero, Complex.ofReal_eq_zero] at h
    rcases h with h | h
    · exact (Real.sqrt_pos.2 (show (0 : ℝ) < 1 - ‖w‖ ^ 2 by nlinarith [norm_nonneg w])).ne' h
    · rw [show ζ = 0 from h, norm_zero] at hζ1
      exact zero_ne_one hζ1
  -- the coordinates and their inverse
  let A : Circle × Circle → ℂ := fun x => firstCoord (T.circleTube i (x.1, (x.2 : ℂ)))
  let Bf : Circle × Circle → ℂ := fun x =>
    (secondCoord (T.circleTube i (x.1, (x.2 : ℂ))) - c) / ε
  have hA : ∀ x, ‖A x / (‖A x‖ : ℂ)‖ = 1 := fun x => by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (hfst x.1 x.2))]
  have hB : ∀ x, ‖Bf x‖ = 1 := fun x => by
    rw [norm_div, htor x.1 x.2, Complex.norm_real, Real.norm_of_nonneg hε.le, div_self hε.ne']
  let Γ : Circle × Circle → Circle × Circle := fun x =>
    (⟨A x / (‖A x‖ : ℂ), mem_sphere_zero_iff_norm.2 (hA x)⟩,
      ⟨Bf x, mem_sphere_zero_iff_norm.2 (hB x)⟩)
  have hp : ∀ u v : Circle, ‖c + ε * (v : ℂ)‖ < 1 := fun u v =>
    norm_add_mul_lt_one hε.le hc v.norm_coe.le
  let P : Circle × Circle → S3 := fun x => ⟨overDisc ((x.1 : ℂ), c + ε * (x.2 : ℂ)),
    mem_sphere_zero_iff_norm.2 (norm_overDisc_circle x.1 (hp x.1 x.2).le)⟩
  have hPΓ : ∀ x, P (Γ x) = T.circleTube i (x.1, (x.2 : ℂ)) := fun x => by
    obtain ⟨ζ, -, hζ⟩ := exists_overDisc_eq
      (p := (T.circleTube i (x.1, (x.2 : ℂ)) : EuclideanSpace ℝ (Fin 4))) (by simp)
    have hw : c + ε * Bf x = secondCoord (T.circleTube i (x.1, (x.2 : ℂ))) := by
      simp only [Bf]
      rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hε.ne'), add_sub_cancel]
    have hw1 : ‖secondCoord (T.circleTube i (x.1, (x.2 : ℂ)) : EuclideanSpace ℝ (Fin 4))‖ < 1 :=
      hw ▸ norm_add_mul_lt_one hε.le hc (hB x).le
    have hζ1 : ‖ζ‖ = 1 := (norm_overDisc_eq_one_iff
      (q := (ζ, secondCoord (T.circleTube i (x.1, (x.2 : ℂ)) : EuclideanSpace ℝ (Fin 4)))) hw1).1
      ((congrArg norm hζ).trans (by simp))
    have hs : (0 : ℝ) < √(1 - ‖secondCoord (T.circleTube i (x.1, (x.2 : ℂ)) :
        EuclideanSpace ℝ (Fin 4))‖ ^ 2) :=
      Real.sqrt_pos.2 (by nlinarith [norm_nonneg (secondCoord
        (T.circleTube i (x.1, (x.2 : ℂ)) : EuclideanSpace ℝ (Fin 4)))])
    apply Subtype.ext
    show overDisc (A x / (‖A x‖ : ℂ), c + ε * Bf x) = _
    have hAx : A x / (‖A x‖ : ℂ) = ζ := by
      simp only [A]
      conv_lhs => rw [← hζ]
      rw [firstCoord_overDisc, norm_mul, hζ1, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hs.le, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hs.ne')]
    rw [hw, hAx, hζ]
  have hPmem : ∀ x, ∃ y : Circle × Circle, T.circleTube i (y.1, (y.2 : ℂ)) = P x := fun x => by
    have hn : ‖secondCoord (P x : EuclideanSpace ℝ (Fin 4)) - c‖ = ε := by
      show ‖c + ε * (x.2 : ℂ) - c‖ = ε
      rw [add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hε.le]
    obtain ⟨⟨t, b⟩, ⟨-, hb⟩, hq⟩ := hT.symm.subset (show P x ∈ {x : S3 | _ ≤ ε} from hn.le)
    rcases (mem_closedBall_zero_iff.1 hb).lt_or_eq with h | h
    · exact absurd (hball.subset ⟨(t, b), ⟨trivial, mem_ball_zero_iff.2 h⟩, hq⟩)
        (by simp only [mem_ofPred_eq, hn, lt_irrefl, not_false_eq_true])
    · exact ⟨(Circle.exp t, ⟨b, mem_sphere_zero_iff_norm.2 h⟩), (T.circleTube_exp i t b).trans hq⟩
  choose G hG using hPmem
  have hPinj : Function.Injective P := fun x y h => by
    have h1 := overDisc_injOn (q := ((x.1 : ℂ), c + ε * (x.2 : ℂ))) (hp x.1 x.2)
      (congrArg Subtype.val h)
    refine Prod.ext (Circle.ext (congrArg Prod.fst h1)) (Circle.ext ?_)
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hε.ne')
      (add_left_cancel (congrArg Prod.snd h1))
  have hΓG : ∀ x, Γ (G x) = x := fun x => hPinj ((hPΓ _).trans (hG x))
  have hGΓ : ∀ x, G (Γ x) = x := fun x => by
    have h := T.injective_circleTube i ((hG (Γ x)).trans (hPΓ x))
    exact Prod.ext (congrArg (fun p => p.1) h) (Circle.ext (congrArg (fun p => p.2) h))
  -- smoothness
  have hι : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
      (fun x : Circle × Circle => (x.1, (x.2 : ℂ))) :=
    contMDiff_fst.prodMk ((contMDiff_coe_sphere (E := ℂ) (n := 1)).comp contMDiff_snd)
  have hfl := T.isLocalDiffeomorph_circleTube i
  have hpt : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      (fun x : Circle × Circle => (T.circleTube i (x.1, (x.2 : ℂ)) : EuclideanSpace ℝ (Fin 4))) :=
    contMDiff_coe_sphere.comp (hfl.contMDiff.comp hι)
  have hcd : ∀ j : Fin 4, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 4) => p j := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  have hz : ContDiff ℝ ∞ firstCoord := by
    rw [show firstCoord = fun p : EuclideanSpace ℝ (Fin 4) =>
      ((p 0 : ℝ) : ℂ) + ((p 1 : ℝ) : ℂ) * Complex.I from funext fun p =>
          Complex.mk_eq_add_mul_I _ _]
    exact (Complex.ofRealCLM.contDiff.comp (hcd 0)).add
      ((Complex.ofRealCLM.contDiff.comp (hcd 1)).mul contDiff_const)
  have hΓs : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ Γ := by
    refine (ContMDiff.codRestrict_sphere (f := fun x => A x / (‖A x‖ : ℂ)) (fun x => ?_)
      fun x => mem_sphere_zero_iff_norm.2 (hA x)).prodMk
      (ContMDiff.codRestrict_sphere (f := Bf) ?_ fun x => mem_sphere_zero_iff_norm.2 (hB x))
    · have hn : ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 4) => (‖firstCoord p‖ : ℂ))
          (T.circleTube i (x.1, (x.2 : ℂ)) : EuclideanSpace ℝ (Fin 4)) :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp _ (hz.contDiffAt.norm ℝ (hfst x.1 x.2))
      have h : ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 4) =>
          firstCoord p / (‖firstCoord p‖ : ℂ))
          (T.circleTube i (x.1, (x.2 : ℂ)) : EuclideanSpace ℝ (Fin 4)) := by
        simp only [div_eq_mul_inv]
        exact hz.contDiffAt.mul (hn.inv
          (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hfst x.1 x.2))))
      exact ContDiffAt.comp_contMDiffAt
        (f := fun x : Circle × Circle =>
          (T.circleTube i (x.1, (x.2 : ℂ)) : EuclideanSpace ℝ (Fin 4))) h (hpt x)
    · exact (((DottedCircle.contDiff_secondCoord.sub contDiff_const).div_const
        _).contMDiff).comp hpt
  have hPs : ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 3) ∞ P := by
    refine ContMDiff.codRestrict_sphere
      (f := fun x : Circle × Circle => overDisc ((x.1 : ℂ), c + ε * (x.2 : ℂ))) (fun x => ?_) _
    have h : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => overDisc (q.1, c + ε * q.2))
        ((x.1 : ℂ), (x.2 : ℂ)) :=
      ContDiffAt.comp (g := overDisc) _ (contDiffAt_overDisc (hp x.1 x.2))
        (contDiff_fst.prodMk (contDiff_const.add (contDiff_const.mul contDiff_snd))).contDiffAt
    exact ContDiffAt.comp_contMDiffAt (f := fun x : Circle × Circle => ((x.1 : ℂ), (x.2 : ℂ))) h
      (((contMDiff_coe_sphere (E := ℂ) (n := 1)).comp contMDiff_fst).prodMk_space
        ((contMDiff_coe_sphere (E := ℂ) (n := 1)).comp contMDiff_snd) x)
  have hGs : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ G := by
    have h : ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
        (fun x => ((G x).1, ((G x).2 : ℂ))) := fun x => by
      have hx := (hfl ((G x).1, ((G x).2 : ℂ))).localInverse_contMDiffAt
      rw [hG x] at hx
      refine (hx.comp x (hPs x)).congr_of_eventuallyEq ?_
      have hev := (hfl ((G x).1, ((G x).2 : ℂ))).localInverse_eventuallyEq_right
      rw [hG x] at hev
      filter_upwards [(hPs.continuous.tendsto x).eventually hev] with y hy
      exact T.injective_circleTube i ((hG y).trans hy.symm)
    exact (contMDiff_fst.comp h).prodMk
      (ContMDiff.codRestrict_sphere (f := fun x => ((G x).2 : ℂ)) (contMDiff_snd.comp h)
        fun x => (G x).2.2)
  let g : Circle × Circle ≃ₜ Circle × Circle :=
    { toFun := G, invFun := Γ, left_inv := hΓG, right_inv := hGΓ
      continuous_toFun := hGs.continuous, continuous_invFun := hΓs.continuous }
  -- the circle `w = c + ε` is null-homotopic outside the open solid torus
  have hdeg : Circle.degree (ContinuousMap.snd.comp
      ((g : C(Circle × Circle, Circle × Circle)).comp Torus.loopFst)) = 0 := by
    rw [T.degree_snd_eq_of_nullhomotopic i h0 _ ?_]
    · simp
    obtain ⟨r, ⟨hr, -⟩, hr1⟩ := intermediate_value_Icc (show ε ≤ 2 by linarith [norm_nonneg c])
      (show ContinuousOn (fun r : ℝ => ‖c + r‖) (Icc ε 2) by fun_prop)
      (show (1 : ℝ) ∈ Icc (‖c + ε‖) (‖c + (2 : ℝ)‖) by
        refine ⟨?_, ?_⟩
        · simpa using (norm_add_mul_lt_one hε.le hc (b := 1) (by simp)).le
        · have := norm_sub_norm_le ((2 : ℝ) : ℂ) (-c)
          rw [norm_neg, Complex.norm_real, sub_neg_eq_add, add_comm] at this
          norm_num at this ⊢
          linarith)
    let ρ : unitInterval → ℝ := fun τ => (1 - (τ : ℝ)) * ε + τ * r
    have hρ : ∀ τ, ε ≤ ρ τ := fun τ => by
      simp only [ρ]; nlinarith [τ.2.1, τ.2.2]
    have hρ1 : ∀ τ, ‖c + ρ τ‖ ≤ 1 := fun τ => by
      have h1 : c + ρ τ = (1 - (τ : ℝ)) • (c + ε) + (τ : ℝ) • (c + r) := by
        simp only [ρ, Complex.real_smul]; push_cast; ring
      rw [h1]
      refine mem_closedBall_zero_iff.1 (convex_closedBall (0 : ℂ) 1 ?_ ?_ (by linarith [τ.2.2])
        τ.2.1 (by ring))
      · rw [mem_closedBall_zero_iff]
        simpa using (norm_add_mul_lt_one hε.le hc (b := 1) (by simp)).le
      · exact mem_closedBall_zero_iff.2 (le_of_eq hr1)
    let H : unitInterval × Circle → ↥(range (L i))ᶜ := fun p =>
      ⟨⟨overDisc ((p.2 : ℂ), c + ρ p.1),
        mem_sphere_zero_iff_norm.2 (norm_overDisc_circle p.2 (hρ1 p.1))⟩, fun ⟨t, ht⟩ => by
        have h := hball.subset ⟨(t, 0), ⟨trivial, by simp⟩, (T.core i t).trans ht⟩
        change ‖c + ρ p.1 - c‖ < ε at h
        rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg
          (hε.le.trans (hρ p.1))] at h
        linarith [hρ p.1]⟩
    have hH : Continuous H := Continuous.subtype_mk
      (Continuous.subtype_mk (continuous_overDisc.comp (by fun_prop)) _) _
    refine ⟨H (1, 1), ⟨
      { toFun := H
        continuous_toFun := hH
        map_zero_left := fun u => ?_
        map_one_left := fun u => ?_ }⟩⟩
    · apply Subtype.ext
      show (⟨overDisc ((u : ℂ), c + ρ 0), _⟩ : S3) = T i _
      refine Eq.trans ?_ (hG (u, 1)).symm
      exact Subtype.ext (by simp [P, ρ])
    · have h1 : ρ 1 = r := by simp [ρ]
      refine Subtype.ext (Subtype.ext ?_)
      show overDisc ((u : ℂ), c + ρ 1) = overDisc (((1 : Circle) : ℂ), c + ρ 1)
      have h0' : √(1 - ‖c + (ρ 1 : ℂ)‖ ^ 2) = 0 := by
        rw [h1, show ‖c + (r : ℂ)‖ = 1 from hr1]; simp
      ext j
      fin_cases j <;> simp [overDisc, h0']
  obtain ⟨σ, hσ⟩ := SolidTorusExtension.exists_homeomorph_of_degree_eq_zero g hGs hΓs hdeg
  have hσ' : ∀ u v : Circle, σ.symm (SolidTorusExtension.circleToDisc u, v) =
      (SolidTorusExtension.circleToDisc (Γ (u, v)).1, (Γ (u, v)).2) := fun u v => by
    rw [Homeomorph.symm_apply_eq, hσ, show g ((Γ (u, v)).1, (Γ (u, v)).2) = (u, v) from hGΓ (u, v)]
  refine ⟨σ.symm, fun u v => ?_, fun x hx => ?_⟩
  · rw [hσ']
    exact congrArg Subtype.val (hPΓ (u, v))
  · let u : Circle := ⟨(σ.symm x).1, mem_sphere_zero_iff_norm.2 hx⟩
    have h : σ (SolidTorusExtension.circleToDisc u, (σ.symm x).2) = x := σ.apply_symm_apply x
    rw [hσ] at h
    rw [← h]
    exact Circle.norm_coe _

end Knot.Tube
