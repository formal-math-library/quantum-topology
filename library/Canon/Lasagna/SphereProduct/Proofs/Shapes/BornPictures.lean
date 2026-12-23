/-
Annuli born along moving arcs, beside parallels that move.
-/
import Canon.Lasagna.SphereProduct.Proofs.Shapes.EmbeddedFamilies
import Canon.Lasagna.SphereProduct.Proofs.Shapes.Motions
import Canon.Lasagna.SphereProduct.Proofs.Shapes.Primitives
import Canon.Lemmas.Analysis.SmoothTransition

/-!
# Born pictures

Parallels move along a motion while an annulus is born whose arc moves along with them: the point
at the parameter `t` of the arc at the radius `ρ` is `Γ (φ ρ) t`, for the schedule `φ` of the
motion.  If at the late times of the motion the arc meets no parallel, has different points at
symmetric parameters and does not stop in its middle, this is an embedded picture, and its map
does not change with the schedule, as long as the birth happens at late times.

## Main definitions and results

* `Lasagna.Shape.IsBornMotion`: a motion with a moving arc.
* `Lasagna.Shape.bornPicture`: the picture along a schedule.
* `Lasagna.Shape.exists_bornDiagram`: its diagram.
* `Lasagna.Theory.totalMap_eq_of_bornSchedules`: schedules with equal ends give equal maps.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function Filter

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The parameter of a born arc is antisymmetric about the middle. -/
theorem bornTime_one_sub {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 4) (s : ℝ) :
    bornTime ε (1 - s) = 1 - bornTime ε s := by
  have key : ∀ x ≤ (1 / 2 : ℝ), bornTime ε (1 - x) = 1 - bornTime ε x := fun x hx => by
    rw [bornTime, bornTime,
      show (1 - x - (1 - 2 * ε)) / ε = 1 - (x - ε) / ε by field_simp; ring,
      Real.smoothTransition_one_sub,
      Real.smoothTransition.one_of_one_le (x := (1 - x - ε) / ε)
        ((one_le_div hε).2 (by linarith)),
      Real.smoothTransition.zero_of_nonpos (x := (x - (1 - 2 * ε)) / ε)
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)]
    ring
  rcases le_total s (1 / 2) with h | h
  · exact key s h
  · have := key (1 - s) (by linarith)
    rw [sub_sub_cancel] at this
    linarith

variable {m : ℕ} {σ : Type} {cmp : σ → Fin m} {dir : σ → ℝ} {W : σ → ℝ → ℂ} {i : Fin m}
  {Γ : ℝ → ℝ → ℂ} {s₀ r ε c x y : ℝ} {φ ψ : ℝ → ℝ}

namespace Shape

/-- **A motion with a moving arc**: at the times from `s₀` on, the points of the arc over its
component miss the parallels, those at symmetric parameters differ and the middle moves. -/
structure IsBornMotion (cmp : σ → Fin m) (dir : σ → ℝ) (W : σ → ℝ → ℂ) (i : Fin m)
    (Γ : ℝ → ℝ → ℂ) (s₀ : ℝ) : Prop where
  /-- The parallels make a motion. -/
  motion : IsMotion cmp dir W
  /-- The arc moves smoothly. -/
  contDiff : ContDiff ℝ ∞ fun q : ℝ × ℝ => Γ q.1 q.2
  /-- The arc misses the parallels. -/
  apart : ∀ a, cmp a = i → ∀ s ∈ Icc s₀ 1, ∀ t ∈ Icc (0 : ℝ) 1, Γ s t ≠ W a s
  /-- Symmetric parameters have different points. -/
  symm_ne : ∀ s ∈ Icc s₀ 1, ∀ t ∈ Ico (0 : ℝ) (1 / 2), Γ s t ≠ Γ s (1 - t)
  /-- The arc does not stop in the middle. -/
  middle : ∀ s ∈ Icc s₀ 1, deriv (Γ s) (1 / 2) ≠ 0

/-- The components of parallels with a further pair over the component `i`. -/
def pairComp (cmp : σ → Fin m) (i : Fin m) : σ ⊕ Bool → Fin m := Sum.elim cmp fun _ => i

/-- The directions of parallels with a further pair, `true` the positive one. -/
def pairDir (dir : σ → ℝ) : σ ⊕ Bool → ℝ := Sum.elim dir fun b => if b then 1 else -1

/-- The places of parallels with the ends of the arc. -/
def pairPath (W : σ → ℝ → ℂ) (Γ : ℝ → ℝ → ℂ) : σ ⊕ Bool → ℝ → ℂ :=
  Sum.elim W fun b s => Γ s (if b then 0 else 1)

/-- The parallels with the ends of the arc make a motion over the late times. -/
theorem IsBornMotion.isMotion_pairPath (h : IsBornMotion cmp dir W i Γ s₀)
    (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) :
    IsMotion (pairComp cmp i) (pairDir dir) fun a s => pairPath W Γ a (s₀ + (1 - s₀) * s) := by
  have ha : ContDiff ℝ ∞ fun s : ℝ => s₀ + (1 - s₀) * s :=
    contDiff_const.add (contDiff_const.mul contDiff_id)
  refine ⟨?_, ?_, ?_⟩
  · rintro (a | b)
    · exact (h.motion.contDiff a).comp ha
    · exact h.contDiff.comp (ha.prodMk contDiff_const)
  · rintro (a | (_ | _))
    · exact h.motion.dir_sq a
    all_goals simp [pairDir]
  · intro a b s hs hc e
    have hm : s₀ + (1 - s₀) * s ∈ Icc s₀ 1 := by
      constructor <;> nlinarith [hs.1, hs.2, hs₀.2]
    have ends : ∀ w : Bool, (if w then (0 : ℝ) else 1) ∈ Icc (0 : ℝ) 1 := by
      rintro (_ | _) <;> simp
    have hne := h.symm_ne _ hm 0 ⟨le_rfl, by norm_num⟩
    rw [sub_zero] at hne
    rcases a with a | a <;> rcases b with b | b <;>
      simp only [pairComp, Sum.elim_inl, Sum.elim_inr] at hc <;>
      simp only [pairPath, Sum.elim_inl, Sum.elim_inr] at e
    · exact congrArg _ (h.motion.injective a b _ ⟨hs₀.1.trans hm.1, hm.2⟩ hc e)
    · exact absurd e.symm (h.apart a hc _ hm _ (ends b))
    · exact absurd e (h.apart b hc.symm _ hm _ (ends a))
    · cases a <;> cases b <;> first | rfl | skip
      · exact absurd e.symm hne
      · exact absurd e hne

/-- The curve of a moving born annulus, scaled by `c`, from the negative end to the positive. -/
def movingCurve (Γ : ℝ → ℝ → ℂ) (ε c : ℝ) (φ : ℝ → ℝ) (v : ℝ) : ℝ × ℂ :=
  (c * bornHeight (1 - v), Γ (φ (c * bornHeight (1 - v))) (bornTime ε (1 - v)))

/-- **The picture of a moving born annulus** beside moving parallels. -/
def bornPicture (cmp : σ → Fin m) (dir : σ → ℝ) (W : σ → ℝ → ℂ) (i : Fin m) (Γ : ℝ → ℝ → ℂ)
    (r ε c : ℝ) (φ : ℝ → ℝ) : Shape m :=
  motionShape cmp dir W r φ ∪ arc i (movingCurve Γ ε c φ) (bornInterval c)

/-- The affine parameter of the interval of a born curve. -/
def bornParam (c u : ℝ) : ℝ := 1 - bornEnd c + (2 * bornEnd c - 1) * u

/-- The curves of the picture over the unit interval. -/
def pictureCurve (W : σ → ℝ → ℂ) (dir : σ → ℝ) (Γ : ℝ → ℝ → ℂ) (r ε c : ℝ) (φ : ℝ → ℝ) :
    σ ⊕ Unit → ℝ → ℝ × ℂ
  | .inl a => motionCurve W dir r φ a
  | .inr _ => fun u => movingCurve Γ ε c φ (bornParam c u)

/-- The components of the curves. -/
def pictureComp (cmp : σ → Fin m) (i : Fin m) : σ ⊕ Unit → Fin m := Sum.elim cmp fun _ => i

theorem hasDerivAt_bornParam (c u : ℝ) : HasDerivAt (bornParam c) (2 * bornEnd c - 1) u := by
  have h := ((hasDerivAt_id u).const_mul (2 * bornEnd c - 1)).const_add (1 - bornEnd c)
  rw [mul_one] at h
  exact h

theorem one_sub_bornParam (c u : ℝ) : 1 - bornParam c u = bornParam c (1 - u) := by
  simp only [bornParam]; ring

theorem bornParam_ends (c : ℝ) :
    bornParam c 0 = 1 - bornEnd c ∧ bornParam c 1 = bornEnd c := by
  constructor <;> simp only [bornParam] <;> ring

/-- Radii at symmetric parameters are equal. -/
theorem radius_bornParam_one_sub (c u : ℝ) :
    c * bornHeight (1 - bornParam c (1 - u)) = c * bornHeight (1 - bornParam c u) := by
  rw [← one_sub_bornParam, sub_sub_cancel, bornHeight_one_sub]

/-- The radii of a born curve. -/
theorem radius_bornParam (hc : 0 < c) (hc1 : c ≤ 1) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    c * bornHeight (1 - bornParam c u) ∈ Icc (3 / 4 * c) 1 := by
  have hE := (bornEnd_spec hc hc1).1
  refine ⟨by nlinarith [le_bornHeight (1 - bornParam c u)], (mem_bornInterval hc hc1 _).1 ?_⟩
  constructor <;> simp only [bornParam] <;> nlinarith [hu.1, hu.2]

/-- Nearer the middle the radius is smaller. -/
theorem radius_bornParam_lt (hc : 0 < c) (hc1 : c ≤ 1) {u v : ℝ} (hu : v < u) (hu' : u < 1 - v) :
    c * bornHeight (1 - bornParam c u) < c * bornHeight (1 - bornParam c v) := by
  have hE := (bornEnd_spec hc hc1).1
  refine mul_lt_mul_of_pos_left ?_ hc
  have h2 : 1 / 2 < 1 - bornParam c v := by simp only [bornParam]; nlinarith
  rcases le_total (1 - bornParam c u) (1 / 2) with h | h
  · rw [← bornHeight_one_sub (1 - bornParam c u)]
    exact strictMonoOn_bornHeight (show 1 / 2 ≤ 1 - (1 - bornParam c u) by linarith) h2.le
      (by simp only [bornParam]; nlinarith)
  · exact strictMonoOn_bornHeight h h2.le (by simp only [bornParam]; nlinarith)

theorem contDiff_movingCurve (h : IsBornMotion cmp dir W i Γ s₀) (hφ : ContDiff ℝ ∞ φ)
    (ε c : ℝ) : ContDiff ℝ ∞ (movingCurve Γ ε c φ) := by
  have hH : ContDiff ℝ ∞ fun v => c * bornHeight (1 - v) :=
    contDiff_const.mul (contDiff_bornHeight.comp (contDiff_const.sub contDiff_id))
  exact hH.prodMk (h.contDiff.comp ((hφ.comp hH).prodMk
    ((contDiff_bornTime ε).comp (contDiff_const.sub contDiff_id))))

theorem contDiff_pictureCurve (h : IsBornMotion cmp dir W i Γ s₀) (hφ : ContDiff ℝ ∞ φ)
    (α : σ ⊕ Unit) : ContDiff ℝ ∞ (pictureCurve W dir Γ r ε c φ α) := by
  rcases α with a | _
  · have hm : ContDiff ℝ ∞ (motionRadius r (dir a)) :=
      contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))
    exact hm.prodMk ((h.motion.contDiff a).comp (hφ.comp hm))
  · exact (contDiff_movingCurve h hφ ε c).comp
      (contDiff_const.add (contDiff_const.mul contDiff_id))

/-- **The picture as curves.** -/
theorem ofCurves_pictureCurve (h : IsBornMotion cmp dir W i Γ s₀) (hc : 0 < c) (hc1 : c ≤ 1)
    (hφ : ContDiff ℝ ∞ φ) :
    ofCurves (pictureComp cmp i) (pictureCurve W dir Γ r ε c φ) =
      bornPicture cmp dir W i Γ r ε c φ := by
  have hd : 0 < 2 * bornEnd c - 1 := by linarith [(bornEnd_spec hc hc1).1]
  have hv : ∀ u, deriv (fun w => movingCurve Γ ε c φ (bornParam c w)) u =
      (2 * bornEnd c - 1) • deriv (movingCurve Γ ε c φ) (bornParam c u) := fun u =>
    (((contDiff_movingCurve h hφ ε c).differentiable (by simp) _).hasDerivAt.scomp u
      (hasDerivAt_bornParam c u)).deriv
  ext q
  constructor
  · rintro ⟨a | _, u, hu, s, hs, rfl⟩
    · exact .inl ⟨a, u, hu, s, hs, rfl⟩
    · refine .inr ⟨bornParam c u, ?_, s * (2 * bornEnd c - 1), mul_pos hs hd, ?_⟩
      · constructor <;> simp only [bornParam] <;> nlinarith [hu.1, hu.2]
      · simp only [pictureComp, pictureCurve, Sum.elim_inr, hv, smul_smul]
  · rintro (⟨a, u, hu, s, hs, rfl⟩ | ⟨v, hv', s, hs, rfl⟩)
    · exact ⟨.inl a, u, hu, s, hs, rfl⟩
    · have e : bornParam c ((v - (1 - bornEnd c)) / (2 * bornEnd c - 1)) = v := by
        rw [bornParam, mul_div_cancel₀ _ hd.ne']; ring
      refine ⟨.inr (), (v - (1 - bornEnd c)) / (2 * bornEnd c - 1),
        ⟨div_nonneg (by linarith [hv'.1]) hd.le, (div_le_one hd).2 (by linarith [hv'.2])⟩,
        s / (2 * bornEnd c - 1), div_pos hs hd, ?_⟩
      simp only [pictureComp, pictureCurve, Sum.elim_inr, hv, e, smul_smul,
        div_mul_cancel₀ s hd.ne']

/-- The velocity of a born curve at the turn. -/
theorem deriv_movingCurve_half (h : IsBornMotion cmp dir W i Γ s₀) (hφ : ContDiff ℝ ∞ φ)
    (hε : 0 < ε) (hε' : ε < 1 / 4) :
    deriv (movingCurve Γ ε c φ) (1 / 2) = (0, -deriv (Γ (φ (c * bornHeight (1 / 2)))) (1 / 2)) := by
  have h0 : deriv bornHeight (1 / 2) = 0 :=
    IsLocalMin.deriv_eq_zero (Eventually.of_forall fun s => by
      rw [bornHeight_eq (by norm_num : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1), bornRadius,
        show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
      linarith [le_bornHeight s])
  have ht : HasDerivAt (bornTime ε) 1 (1 / 2) := by
    refine (hasDerivAt_id (1 / 2 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (show 2 * ε < 1 / 2 by linarith)
      (show 1 / 2 < 1 - 2 * ε by linarith)] with v hv
    exact bornTime_of_mem hε ⟨hv.1.le, hv.2.le⟩
  have hH : HasDerivAt (fun v => c * bornHeight (1 - v)) 0 (1 / 2) := by
    have hb : HasDerivAt bornHeight 0 (1 - 1 / 2) := by
      have := ((contDiff_bornHeight.differentiable (by simp)) (1 / 2)).hasDerivAt
      rw [h0] at this
      rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    simpa using (hb.comp (1 / 2 : ℝ) ((hasDerivAt_id (1 / 2 : ℝ)).const_sub 1)).const_mul c
  have hT : HasDerivAt (fun v => bornTime ε (1 - v)) (-1) (1 / 2) := by
    have hb : HasDerivAt (bornTime ε) 1 (1 - 1 / 2) := by
      rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    simpa [Function.comp_def] using
      hb.comp (1 / 2 : ℝ) ((hasDerivAt_id (1 / 2 : ℝ)).const_sub 1)
  have hS := (((hφ.differentiable (by simp)) _).hasDerivAt.comp (1 / 2 : ℝ) hH).congr_deriv
    (mul_zero _)
  have hG : HasFDerivAt (fun q : ℝ × ℝ => Γ q.1 q.2)
      (fderiv ℝ (fun q : ℝ × ℝ => Γ q.1 q.2) (φ (c * bornHeight (1 / 2)), 1 / 2))
      (φ (c * bornHeight (1 / 2)), 1 / 2) :=
    (h.contDiff.differentiable (by simp) _).hasFDerivAt
  have hline := hG.comp_hasDerivAt (1 / 2 : ℝ)
    ((hasDerivAt_const (1 / 2 : ℝ) (φ (c * bornHeight (1 / 2)))).prodMk (hasDerivAt_id _))
  have hcurve := hG.comp_hasDerivAt_of_eq (1 / 2 : ℝ) (hS.prodMk hT) (by
    refine Prod.ext ?_ ?_
    · norm_num
    · norm_num [bornTime_of_mem hε
        (show (1 / 2 : ℝ) ∈ Icc (2 * ε) (1 - 2 * ε) by constructor <;> linarith)])
  refine (hH.prodMk hcurve).deriv.trans ?_
  rw [show deriv (Γ (φ (c * bornHeight (1 / 2)))) (1 / 2) = _ from hline.deriv, ← map_neg]
  simp

/-- Off the turn the radius of a born curve moves. -/
theorem deriv_movingCurve_fst (h : IsBornMotion cmp dir W i Γ s₀) (hφ : ContDiff ℝ ∞ φ) (v : ℝ) :
    (deriv (movingCurve Γ ε c φ) v).1 = -(c * deriv bornHeight (1 - v)) := by
  have h1 := ((contDiff_movingCurve h hφ ε c).differentiable (by simp) v).hasDerivAt
  have h2 : HasDerivAt (fun v => c * bornHeight (1 - v)) (-(c * deriv bornHeight (1 - v))) v := by
    simpa using ((((contDiff_bornHeight.differentiable (by simp)) _).hasDerivAt).comp v
      ((hasDerivAt_id v).const_sub 1)).const_mul c
  exact (((ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt).comp_hasDerivAt v h1).unique h2

/-- The radii of the born curve come at late times. -/
theorem late_of_bornParam (hc : 0 < c) (hc1 : c ≤ 1) (hlate : ∀ ρ, 3 / 4 * c ≤ ρ → s₀ ≤ φ ρ)
    (hφ : IsSchedule r φ x y) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    φ (c * bornHeight (1 - bornParam c u)) ∈ Icc s₀ 1 :=
  ⟨hlate _ (radius_bornParam hc hc1 hu).1, (hφ.mem _).2⟩

/-- The parallels move, radii growing with their directions. -/
theorem deriv_motionCurve_fst_pos (h : IsMotion cmp dir W) (hr : r < 1) (hφ : ContDiff ℝ ∞ φ)
    (a : σ) (u : ℝ) : 0 < dir a * (deriv (motionCurve W dir r φ a) u).1 := by
  rw [deriv_motionCurve h hφ]
  simp only [Prod.smul_fst, smul_eq_mul, mul_one, ← mul_assoc, h.dir_sq]
  linarith

/-- **The curves of a picture do not meet.** -/
theorem pictureCurve_injective (h : IsBornMotion cmp dir W i Γ s₀) (hε : 0 < ε) (hε' : ε < 1 / 4)
    (hr : r < 1) (hc : 0 < c) (hc1 : c ≤ 1) (hφ : IsSchedule r φ x y)
    (hlate : ∀ ρ, 3 / 4 * c ≤ ρ → s₀ ≤ φ ρ) (α β : σ ⊕ Unit) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1)
    (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) (hcomp : pictureComp cmp i α = pictureComp cmp i β)
    (e : pictureCurve W dir Γ r ε c φ α u = pictureCurve W dir Γ r ε c φ β v) :
    α = β ∧ u = v := by
  have hd : 0 < 2 * bornEnd c - 1 := by linarith [(bornEnd_spec hc hc1).1]
  have htime : ∀ w : ℝ, bornTime ε w ∈ Icc (0 : ℝ) 1 := fun w => by
    rcases le_total w (1 / 2) with hw | hw
    · have := (bornTime_bounds hε hε').1 hw
      exact ⟨this.1, this.2.trans (max_le (by linarith) (by norm_num))⟩
    · have := (bornTime_bounds hε hε').2 hw
      exact ⟨le_trans (le_min (by linarith) (by norm_num)) this.1, this.2⟩
  have mixed : ∀ a u v, v ∈ Icc (0 : ℝ) 1 → cmp a = i →
      motionCurve W dir r φ a u ≠ movingCurve Γ ε c φ (bornParam c v) := fun a u v hv hc' he => by
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 he
    simp only [motionCurve, movingCurve] at e1 e2
    rw [e1] at e2
    exact h.apart a hc' _ (late_of_bornParam hc hc1 hlate hφ hv) _ (htime _) e2.symm
  rcases α with a | ⟨⟩ <;> rcases β with b | ⟨⟩ <;>
    simp only [pictureComp, Sum.elim_inl, Sum.elim_inr] at hcomp <;>
    simp only [pictureCurve] at e
  · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    simp only [motionCurve] at e1 e2
    rw [e1] at e2
    obtain rfl := h.motion.injective a b _ (hφ.mem _) hcomp e2
    refine ⟨rfl, ?_⟩
    simp only [motionRadius, add_right_inj] at e1
    have hne : dir a * (1 - r) ≠ 0 := mul_ne_zero
      (fun e0 => by simpa [e0] using h.motion.dir_sq a) (by linarith)
    linarith [mul_left_cancel₀ hne e1]
  · exact absurd e (mixed a u v hv hcomp)
  · exact absurd e.symm (mixed b v u hu hcomp.symm)
  · refine ⟨rfl, ?_⟩
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    simp only [movingCurve] at e1 e2
    rcases eq_or_eq_one_sub_of_bornHeight_eq (mul_left_cancel₀ hc.ne' e1) with e3 | e3
    · simp only [bornParam] at e3
      exact mul_left_cancel₀ hd.ne' (by linarith)
    · have hw := late_of_bornParam hc hc1 hlate hφ hv
      rw [e1] at e2
      set w := 1 - bornParam c v with hw'
      rw [e3, bornTime_one_sub hε hε'] at e2
      rcases lt_trichotomy w (1 / 2) with hlt | heq | hlt
      · have hb := (bornTime_bounds hε hε').1 hlt.le
        refine absurd e2.symm (h.symm_ne _ hw _ ⟨hb.1, hb.2.trans_lt (max_lt hlt ?_)⟩)
        norm_num
      · rw [heq, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← heq, hw'] at e3
        simp only [bornParam] at e3
        exact mul_left_cancel₀ hd.ne' (by linarith)
      · have hb := (bornTime_bounds hε hε').1 (show 1 - w ≤ 1 / 2 by linarith)
        rw [bornTime_one_sub hε hε'] at hb
        refine absurd ?_ (h.symm_ne _ hw _
          ⟨hb.1, hb.2.trans_lt (max_lt (by linarith) (by norm_num))⟩)
        rw [sub_sub_cancel]
        exact e2

variable {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {T : Knot.Tube L} {K K' : SphereLink}

/-- **Born pictures have diagrams**, if the vector `I` is not tangent at the turn. -/
theorem exists_bornDiagram [Fintype σ] (h : IsBornMotion cmp dir W i Γ s₀) (hr : 0 < r)
    (hrc : r < 3 / 4 * c) (hc1 : c ≤ 1) (hε : 0 < ε) (hε' : ε < 1 / 4)
    (hφ : IsSchedule r φ x y) (hlate : ∀ ρ, 3 / 4 * c ≤ ρ → s₀ ≤ φ ρ)
    (hre : (deriv (Γ (φ (3 / 4 * c))) (1 / 2)).re ≠ 0)
    (hK : IsPlaced T K cmp (fun a => W a x) dir)
    (hK' : IsPlaced T K' (pairComp cmp i) (fun a => pairPath W Γ a y) (pairDir dir)) :
    ∃ D : Diagram (fun _ : Unit => K) K', (∀ q, (D.ball ()).toFun q = r • q) ∧
      D.surface.HasShape T (bornPicture cmp dir W i Γ r ε c φ) := by
  have hc : 0 < c := by linarith
  have hr1 : r < 1 := by linarith
  obtain ⟨hE1, hE⟩ := bornEnd_spec hc hc1
  have hd : 0 < 2 * bornEnd c - 1 := by linarith
  obtain ⟨hφr, hφ1⟩ := hφ.ends
  obtain ⟨p0, p1, n0, n1⟩ := motionRadius_ends r
  obtain ⟨b0, b1⟩ := bornParam_ends c
  have hHE : c * bornHeight (1 - bornEnd c) = 1 := by rw [bornHeight_one_sub, hE]
  have t0 : bornTime ε (bornEnd c) = 1 := bornTime_of_ge hε (by linarith)
  have t1 : bornTime ε (1 - bornEnd c) = 0 := bornTime_of_le hε hε' (by linarith)
  have hv : ∀ u, deriv (fun w => movingCurve Γ ε c φ (bornParam c w)) u =
      (2 * bornEnd c - 1) • deriv (movingCurve Γ ε c φ) (bornParam c u) := fun u =>
    (((contDiff_movingCurve h hφ.contDiff ε c).differentiable (by simp) _).hasDerivAt.scomp u
      (hasDerivAt_bornParam c u)).deriv
  have hpos : 0 < c * deriv bornHeight (bornEnd c) :=
    mul_pos hc (deriv_bornHeight_pos (by linarith))
  have hneg : c * deriv bornHeight (1 - bornEnd c) < 0 :=
    mul_neg_of_pos_of_neg hc (deriv_bornHeight_neg (by linarith))
  rw [← ofCurves_pictureCurve h hc hc1 hφ.contDiff]
  refine exists_diagram_of_placed hK hK' ⟨hr, hr1⟩ (contDiff_pictureCurve h hφ.contDiff)
    ?_ ?_ ?_ (pictureCurve_injective h hε hε' hr1 hc hc1 hφ hlate) ?_ ?_ ?_
  · rintro (a | _) u hu
    · exact motionRadius_mem hr1.le (h.motion.dir_sq a) hu
    · exact ⟨hrc.le.trans (radius_bornParam hc hc1 hu).1, (radius_bornParam hc hc1 hu).2⟩
  · rintro (a | _) u hu
    · rcases mul_self_eq_one_iff.1 (h.motion.dir_sq a) with e | e <;>
        simp only [pictureCurve, motionCurve, motionRadius, e] <;> constructor <;>
        nlinarith [hu.1, hu.2, hr1]
    · refine ⟨hrc.trans_le (radius_bornParam hc hc1 (Ioo_subset_Icc_self hu)).1, ?_⟩
      have h0 := radius_bornParam hc hc1 (left_mem_Icc.2 (zero_le_one (α := ℝ)))
      exact (radius_bornParam_lt hc hc1 hu.1 (by linarith [hu.2])).trans_le h0.2
  · rintro (a | _) u hu h0
    · have h' := deriv_motionCurve_fst_pos h.motion hr1 hφ.contDiff a u
      simp only [pictureCurve] at h0
      rw [h0, mul_zero] at h'
      exact absurd h' (lt_irrefl _)
    · simp only [pictureCurve, hv, Prod.smul_fst, smul_eq_mul, mul_eq_zero, hd.ne', false_or,
        deriv_movingCurve_fst h hφ.contDiff, neg_eq_zero, hc.ne'] at h0
      have hhalf : bornParam c u = 1 / 2 := by
        rcases lt_trichotomy (1 - bornParam c u) (1 / 2) with h' | h' | h'
        · exact absurd h0 (deriv_bornHeight_neg h').ne
        · linarith
        · exact absurd h0 (deriv_bornHeight_pos h').ne'
      simp only [pictureCurve, hv, hhalf, deriv_movingCurve_half h hφ.contDiff hε hε',
        Prod.smul_snd, Complex.smul_re, Complex.neg_re, smul_eq_mul]
      refine mul_ne_zero hd.ne' (neg_ne_zero.2 ?_)
      rwa [bornHeight_eq ⟨by norm_num, by norm_num⟩, bornRadius,
        show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two,
        show c * (1 - 1 / 4) = 3 / 4 * c by ring]
  · rintro (a | _) u hu
    · have hd' := deriv_motionCurve_fst_pos h.motion hr1 hφ.contDiff a u
      rcases mul_self_eq_one_iff.1 (h.motion.dir_sq a) with e | e <;> rcases hu with rfl | rfl
      · exact .inl ⟨a, rfl, by simp only [pictureCurve, motionCurve, e, p0, hφr], hd'⟩
      · exact .inr ⟨.inl a, rfl, by simp [pictureCurve, motionCurve, pairPath, e, p1, hφ1], hd'⟩
      · exact .inr ⟨.inl a, rfl, by simp [pictureCurve, motionCurve, pairPath, e, n0, hφ1], hd'⟩
      · exact .inl ⟨a, rfl, by simp only [pictureCurve, motionCurve, e, n1, hφr], hd'⟩
    · rcases hu with rfl | rfl
      · refine .inr ⟨.inr false, rfl, ?_, ?_⟩
        · simp [pictureCurve, movingCurve, pairPath, b0, hE, t0, hφ1]
        · simp only [pictureCurve, hv, b0, pairDir, Sum.elim_inr, Bool.false_eq_true, ↓reduceIte,
            Prod.smul_fst, smul_eq_mul, deriv_movingCurve_fst h hφ.contDiff, sub_sub_cancel]
          nlinarith [mul_pos hd hpos]
      · refine .inr ⟨.inr true, rfl, ?_, ?_⟩
        · simp [pictureCurve, movingCurve, pairPath, b1, hHE, t1, hφ1]
        · simp only [pictureCurve, hv, b1, pairDir, Sum.elim_inr, ↓reduceIte, one_mul,
            Prod.smul_fst, smul_eq_mul, deriv_movingCurve_fst h hφ.contDiff]
          exact mul_pos hd (neg_pos.2 hneg)
  · intro a
    rcases mul_self_eq_one_iff.1 (h.motion.dir_sq a) with e | e
    · exact ⟨.inl a, 0, .inl rfl, rfl, by simp only [pictureCurve, motionCurve, e, p0, hφr]⟩
    · exact ⟨.inl a, 1, .inr rfl, rfl, by simp only [pictureCurve, motionCurve, e, n1, hφr]⟩
  · rintro (a | b)
    · rcases mul_self_eq_one_iff.1 (h.motion.dir_sq a) with e | e
      · exact ⟨.inl a, 1, .inr rfl, rfl, by simp [pictureCurve, motionCurve, pairPath, e, p1, hφ1]⟩
      · exact ⟨.inl a, 0, .inl rfl, rfl, by simp [pictureCurve, motionCurve, pairPath, e, n0, hφ1]⟩
    · cases b
      · exact ⟨.inr (), 0, .inl rfl, rfl,
          by simp [pictureCurve, movingCurve, pairPath, b0, hE, t0, hφ1]⟩
      · exact ⟨.inr (), 1, .inr rfl, rfl,
          by simp [pictureCurve, movingCurve, pairPath, b1, hHE, t1, hφ1]⟩

/-- Outside a middle interval a schedule has its end values along the curves of a picture. -/
theorem exists_rest (h : IsMotion cmp dir W) (hr : r < 1) (hc : 0 < c) (hc1 : c ≤ 1) (hε : 0 < ε)
    (hψ : IsSchedule r ψ x y) :
    ∃ η ∈ Ioo (0 : ℝ) (1 / 2), η * (2 * bornEnd c - 1) ≤ ε ∧
      (∀ a, ∀ u ∈ Icc 0 η, ψ (motionRadius r (dir a) u) = if dir a = 1 then x else y) ∧
      (∀ a, ∀ u ∈ Icc (1 - η) 1, ψ (motionRadius r (dir a) u) = if dir a = 1 then y else x) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, u ≤ η ∨ 1 - η ≤ u →
        ψ (c * bornHeight (1 - bornParam c u)) = y := by
  obtain ⟨hE1, hE⟩ := bornEnd_spec hc hc1
  have hd : 0 < 2 * bornEnd c - 1 := by linarith
  have hr' : 0 < 1 - r := by linarith
  obtain ⟨δ, hδ, lo, hi⟩ := hψ.exists_margin
  let R : ℝ → ℝ := fun u => c * bornHeight (1 - bornParam c u)
  have hR : Continuous R := continuous_const.mul (contDiff_bornHeight.continuous.comp
    (continuous_const.sub (continuous_const.add (continuous_const.mul continuous_id))))
  have hR0 : 1 - δ < R 0 := by
    simp only [R, (bornParam_ends c).1, sub_sub_cancel, hE]
    linarith
  obtain ⟨η₁, hη₁, hnear⟩ :=
    Metric.eventually_nhds_iff.1 (hR.continuousAt.eventually (Ioi_mem_nhds hR0))
  set η : ℝ := min (min (η₁ / 2) (δ / (1 - r))) (min (1 / 4) (ε / (2 * bornEnd c - 1))) with hη
  have e1 : η ≤ η₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have e2 : η * (1 - r) ≤ δ := (le_div_iff₀ hr').1 ((min_le_left _ _).trans (min_le_right _ _))
  have e3 : η ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨η, ⟨lt_min (lt_min (by linarith) (div_pos hδ hr'))
    (lt_min (by norm_num) (div_pos hε hd)), by linarith⟩,
    (le_div_iff₀ hd).1 ((min_le_right _ _).trans (min_le_right _ _)), fun a u hu => ?_,
    fun a u hu => ?_, fun u hu hu' => hi _ ?_⟩
  · rcases mul_self_eq_one_iff.1 (h.dir_sq a) with e | e <;> rw [e]
    · rw [if_pos rfl, lo _ (by simp only [motionRadius]; nlinarith [hu.2])]
    · rw [if_neg (by norm_num), hi _ (by simp only [motionRadius]; nlinarith [hu.2])]
  · rcases mul_self_eq_one_iff.1 (h.dir_sq a) with e | e <;> rw [e]
    · rw [if_pos rfl, hi _ (by simp only [motionRadius]; nlinarith [hu.1])]
    · rw [if_neg (by norm_num), lo _ (by simp only [motionRadius]; nlinarith [hu.1])]
  · have h0 : ∀ w ∈ Icc 0 η, 1 - δ < R w := fun w hw =>
      hnear (by rw [Real.dist_0_eq_abs, abs_of_nonneg hw.1]; linarith [hw.2])
    refine le_of_lt (hu'.elim (fun h' => h0 u ⟨hu.1, h'⟩) fun h' => ?_)
    have := h0 (1 - u) ⟨by linarith [hu.2], by linarith⟩
    simpa only [R, radius_bornParam_one_sub] using this

/-- **The curves of a picture have straight ends.** -/
theorem hasStraightEnds_pictureCurve (h : IsMotion cmp dir W) (hrc : r < 3 / 4 * c)
    (hc : 0 < c) (hc1 : c ≤ 1) (hε : 0 < ε) (hε' : ε < 1 / 4) (hψ : IsSchedule r ψ x y) :
    HasStraightEnds r (pictureCurve W dir Γ r ε c ψ) := by
  have hr : r < 1 := by linarith
  obtain ⟨hE1, hE⟩ := bornEnd_spec hc hc1
  obtain ⟨η, hη, hηε, lo, hi, born⟩ := exists_rest h hr hc hc1 hε hψ
  obtain ⟨hη0, hη2⟩ := hη
  have hR0 : c * bornHeight (1 - bornParam c 0) = 1 := by
    rw [(bornParam_ends c).1, sub_sub_cancel, hE]
  have hR1 : c * bornHeight (1 - bornParam c 1) = 1 := by
    simpa only [sub_zero, hR0] using radius_bornParam_one_sub c 0
  set M : ℝ := c * bornHeight (1 - bornParam c η)
  have hM : M < 1 := hR0 ▸ radius_bornParam_lt hc hc1 (v := 0) hη0 (by linarith)
  refine ⟨η, ⟨hη0, hη2⟩, min (min ((3 / 4 * c - r) / 2) ((1 - M) / 2)) (η * (1 - r) / 2),
    lt_min (lt_min (by linarith) (by linarith)) (by nlinarith), ?_⟩
  have m1 := (min_le_left (min ((3 / 4 * c - r) / 2) ((1 - M) / 2))
    (η * (1 - r) / 2)).trans (min_le_left _ _)
  have m2 := (min_le_left (min ((3 / 4 * c - r) / 2) ((1 - M) / 2))
    (η * (1 - r) / 2)).trans (min_le_right _ _)
  have m3 := min_le_right (min ((3 / 4 * c - r) / 2) ((1 - M) / 2)) (η * (1 - r) / 2)
  have hpos : 0 < η * (1 - r) := mul_pos hη0 (by linarith)
  obtain ⟨p0, p1, n0, n1⟩ := motionRadius_ends r
  rintro (a | _)
  · refine ⟨?_, ?_, fun u hu => ?_,
      fun u hu => congrArg (W a) ((lo a u hu).trans (lo a 0 ⟨le_rfl, hη0.le⟩).symm),
      fun u hu => congrArg (W a) ((hi a u hu).trans (hi a 1 ⟨by linarith, le_rfl⟩).symm)⟩
    · rcases mul_self_eq_one_iff.1 (h.dir_sq a) with e | e <;>
        simp [pictureCurve, motionCurve, e, p0, n0]
    · rcases mul_self_eq_one_iff.1 (h.dir_sq a) with e | e <;>
        simp [pictureCurve, motionCurve, e, p1, n1]
    · rcases mul_self_eq_one_iff.1 (h.dir_sq a) with e | e <;>
        simp only [pictureCurve, motionCurve, motionRadius, e] <;>
        constructor <;> nlinarith [hu.1, hu.2]
  · refine ⟨.inr hR0, .inr hR1, fun u hu => ⟨?_, ?_⟩, fun u hu => ?_, fun u hu => ?_⟩
    · have := (radius_bornParam hc hc1 (u := u) ⟨by linarith [hu.1], by linarith [hu.2]⟩).1
      show r + _ < c * bornHeight (1 - bornParam c u)
      linarith
    · show c * bornHeight (1 - bornParam c u) < 1 - _
      rcases eq_or_lt_of_le hu.1 with rfl | h1
      · linarith
      rcases eq_or_lt_of_le hu.2 with rfl | h2
      · rw [radius_bornParam_one_sub]; linarith
      · linarith [radius_bornParam_lt hc hc1 h1 h2]
    · have h01 : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, by linarith [hu.2]⟩
      have t : ∀ w ≤ η, bornTime ε (1 - bornParam c w) = 1 := fun w hw =>
        bornTime_of_ge hε (by simp only [bornParam]; nlinarith)
      show Γ _ _ = Γ _ _
      rw [t u hu.2, t 0 hη0.le, born u h01 (.inl hu.2), born 0 (by simp) (.inl hη0.le)]
    · have h01 : u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.1], hu.2⟩
      have t : ∀ w, 1 - η ≤ w → bornTime ε (1 - bornParam c w) = 0 := fun w hw =>
        bornTime_of_le hε hε' (by simp only [bornParam]; nlinarith)
      show Γ _ _ = Γ _ _
      rw [t u hu.1, t 1 (by linarith), born u h01 (.inr hu.1),
        born 1 (by simp) (.inr (by linarith))]

/-- The pictures between two schedules are an embedded family. -/
theorem exists_isEmbeddedFamily_picture (h : IsBornMotion cmp dir W i Γ s₀)
    (hr : 0 < r) (hrc : r < 3 / 4 * c) (hc1 : c ≤ 1) (hε : 0 < ε) (hε' : ε < 1 / 4)
    (hφ : IsSchedule r φ x y) (hψ : IsSchedule r ψ x y)
    (hlφ : ∀ ρ, 3 / 4 * c ≤ ρ → s₀ ≤ φ ρ) (hlψ : ∀ ρ, 3 / 4 * c ≤ ρ → s₀ ≤ ψ ρ) :
    ∃ η, IsEmbeddedFamily (pictureComp cmp i) r η (fun α s =>
        pictureCurve W dir Γ r ε c (fun ρ => (1 - s) * φ ρ + s * ψ ρ) α) := by
  have hc : 0 < c := by linarith
  have hr1 : r < 1 := by linarith
  obtain ⟨hE1, hE⟩ := bornEnd_spec hc hc1
  have hd : 0 < 2 * bornEnd c - 1 := by linarith
  obtain ⟨δ, hδ, a₁, b₁⟩ := hφ.exists_margin
  obtain ⟨δ', hδ', a₂, b₂⟩ := hψ.exists_margin
  let Φ : ℝ → ℝ → ℝ := fun s ρ => (1 - s) * φ ρ + s * ψ ρ
  have hΦ : ∀ s ∈ Icc (0 : ℝ) 1, IsSchedule r (Φ s) x y := fun s hs =>
    ⟨(contDiff_const.mul hφ.contDiff).add (contDiff_const.mul hψ.contDiff),
      fun ρ => (convex_Icc (0 : ℝ) 1) (hφ.mem ρ) (hψ.mem ρ) (by linarith [hs.2]) hs.1 (by ring),
      min δ δ', lt_min hδ hδ',
      fun ρ hρ => by
        simp only [Φ]
        rw [a₁ ρ (le_trans hρ (by linarith [min_le_left δ δ'])),
          a₂ ρ (le_trans hρ (by linarith [min_le_right δ δ']))]
        ring,
      fun ρ hρ => by
        simp only [Φ]
        rw [b₁ ρ (le_trans (by linarith [min_le_left δ δ']) hρ),
          b₂ ρ (le_trans (by linarith [min_le_right δ δ']) hρ)]
        ring⟩
  have hlΦ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ ρ, 3 / 4 * c ≤ ρ → s₀ ≤ Φ s ρ := fun s hs ρ hρ =>
    (convex_Ici s₀) (hlφ ρ hρ) (hlψ ρ hρ) (by linarith [hs.2]) hs.1 (by ring)
  obtain ⟨η₁, hη₁, -, lo₁, hi₁, born₁⟩ := exists_rest h.motion hr1 hc hc1 hε hφ
  obtain ⟨η₂, hη₂, -, lo₂, hi₂, born₂⟩ := exists_rest h.motion hr1 hc hc1 hε hψ
  have hη := lt_min hη₁.1 hη₂.1
  refine ⟨min η₁ η₂, ?_, ?_, ?_, ?_, fun s hs α β u hu v hv => ?_, ?_⟩
  · rintro (a | _)
    · have hm : ContDiff ℝ ∞ fun q : ℝ × ℝ => motionRadius r (dir a) q.2 :=
        contDiff_const.add (contDiff_const.mul (contDiff_snd.sub contDiff_const))
      exact hm.prodMk ((h.motion.contDiff a).comp (((contDiff_const.sub contDiff_fst).mul
        (hφ.contDiff.comp hm)).add (contDiff_fst.mul (hψ.contDiff.comp hm))))
    · have hp : ContDiff ℝ ∞ fun q : ℝ × ℝ => 1 - bornParam c q.2 :=
        contDiff_const.sub (contDiff_const.add (contDiff_const.mul contDiff_snd))
      have hH : ContDiff ℝ ∞ fun q : ℝ × ℝ => c * bornHeight (1 - bornParam c q.2) :=
        contDiff_const.mul (contDiff_bornHeight.comp hp)
      exact hH.prodMk (h.contDiff.comp ((((contDiff_const.sub contDiff_fst).mul
        (hφ.contDiff.comp hH)).add (contDiff_fst.mul (hψ.contDiff.comp hH))).prodMk
          ((contDiff_bornTime ε).comp hp)))
  · rintro (a | _) s hs u hu
    · exact motionRadius_mem hr1.le (h.motion.dir_sq a) hu
    · exact ⟨hrc.le.trans (radius_bornParam hc hc1 hu).1, (radius_bornParam hc hc1 hu).2⟩
  · rintro (a | _) s hs u hu
    · rcases mul_self_eq_one_iff.1 (h.motion.dir_sq a) with e | e <;>
        simp only [pictureCurve, motionCurve, motionRadius, e] <;> constructor <;>
        nlinarith [hu.1, hu.2, hr1, hη]
    · have hu01 : u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      refine ⟨hrc.trans_le (radius_bornParam hc hc1 hu01).1,
        (radius_bornParam_lt hc hc1 (v := 0) (by linarith [hu.1]) (by linarith [hu.2])).trans_le
          (radius_bornParam hc hc1 (left_mem_Icc.2 zero_le_one)).2⟩
  · rintro (a | _) s hs u hu h0
    · have h' := deriv_motionCurve_fst_pos h.motion hr1 (hΦ s hs).contDiff a u
      rw [show deriv (motionCurve W dir r (Φ s) a) u = 0 from h0] at h'
      simp at h'
    · have hv' : deriv (fun w => movingCurve Γ ε c (Φ s) (bornParam c w)) u =
          (2 * bornEnd c - 1) • deriv (movingCurve Γ ε c (Φ s)) (bornParam c u) :=
        (((contDiff_movingCurve h (hΦ s hs).contDiff ε c).differentiable (by simp) _).hasDerivAt
          |>.scomp u (hasDerivAt_bornParam c u)).deriv
      have h0' := (smul_eq_zero.1 (hv'.symm.trans h0)).resolve_left hd.ne'
      have h1 := congrArg Prod.fst h0'
      rw [deriv_movingCurve_fst h (hΦ s hs).contDiff, Prod.fst_zero, neg_eq_zero, mul_eq_zero,
        or_iff_right hc.ne'] at h1
      have hhalf : bornParam c u = 1 / 2 := by
        rcases lt_trichotomy (1 - bornParam c u) (1 / 2) with h' | h' | h'
        · exact absurd h1 (deriv_bornHeight_neg h').ne
        · linarith
        · exact absurd h1 (deriv_bornHeight_pos h').ne'
      rw [hhalf, deriv_movingCurve_half h (hΦ s hs).contDiff hε hε', Prod.mk_eq_zero,
        neg_eq_zero] at h0'
      have hl := late_of_bornParam hc hc1 (hlΦ s hs) (hΦ s hs) hu
      rw [hhalf, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hl
      exact h.middle _ hl h0'.2
  · exact pictureCurve_injective h hε hε' hr1 hc hc1 (hΦ s hs) (hlΦ s hs) α β u hu v hv
  · have out : ∀ u, u ∉ Icc (min η₁ η₂) (1 - min η₁ η₂) →
        (u ≤ η₁ ∧ u ≤ η₂) ∨ (1 - η₁ ≤ u ∧ 1 - η₂ ≤ u) := fun u hu' => by
      rcases not_and_or.1 hu' with h' | h' <;> rw [not_le] at h'
      · exact .inl ⟨h'.le.trans (min_le_left _ _), h'.le.trans (min_le_right _ _)⟩
      · exact .inr ⟨by linarith [min_le_left η₁ η₂], by linarith [min_le_right η₁ η₂]⟩
    rintro (a | _) u hu hu' s s'
    · simp only [pictureCurve, motionCurve]
      rcases out u hu' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [lo₁ a u ⟨hu.1, h1⟩, lo₂ a u ⟨hu.1, h2⟩]; ring_nf
      · rw [hi₁ a u ⟨h1, hu.2⟩, hi₂ a u ⟨h2, hu.2⟩]; ring_nf
    · simp only [pictureCurve, movingCurve]
      rw [born₁ u hu ((out u hu').imp And.left And.left),
        born₂ u hu ((out u hu').imp And.right And.right)]
      ring_nf

end Shape

open Shape

variable {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {T : Knot.Tube L} {K K' : SphereLink}
  {R : Type} [CommRing R] {N : ℕ}

/-- **Schedules with equal ends give born pictures equal maps**, where swept diagrams ignore
their framings and the births of both come at late times. -/
theorem Theory.totalMap_eq_of_bornSchedules (A : Theory.{0} R N) (hF : A.IgnoresSweptFields T)
    [Finite σ] (h : IsBornMotion cmp dir W i Γ s₀) (hr : 0 < r) (hrc : r < 3 / 4 * c)
    (hc1 : c ≤ 1) (hε : 0 < ε) (hε' : ε < 1 / 4) (hφ : IsSchedule r φ x y)
    (hψ : IsSchedule r ψ x y) (hlφ : ∀ ρ, 3 / 4 * c ≤ ρ → s₀ ≤ φ ρ)
    (hlψ : ∀ ρ, 3 / 4 * c ≤ ρ → s₀ ≤ ψ ρ) (D D' : Diagram (fun _ : Unit => K) K')
    (hb : ∀ q, (D.ball ()).toFun q = r • q) (hb' : ∀ q, (D'.ball ()).toFun q = r • q)
    (hD : D.surface.HasShape T (bornPicture cmp dir W i Γ r ε c φ))
    (hD' : D'.surface.HasShape T (bornPicture cmp dir W i Γ r ε c ψ)) :
    A.totalMap D' = A.totalMap D := by
  have hc : 0 < c := by linarith
  obtain ⟨η, hη⟩ := exists_isEmbeddedFamily_picture h hr hrc hc1 hε hε' hφ hψ hlφ hlψ
  have hend := hasStraightEnds_pictureCurve (Γ := Γ) h.motion hrc hc hc1 hε hε' hψ
  rw [← ofCurves_pictureCurve h hc hc1 hφ.contDiff] at hD
  rw [← ofCurves_pictureCurve h hc hc1 hψ.contDiff] at hD'
  exact A.totalMap_eq_of_embeddedFamily hF ⟨hr, by linarith⟩ hη (by simpa using hend) D D'
    (fun q _ => hb q) (fun q _ => hb' q) (by simpa using hD.isSweptBy)
    (by simpa using hD'.isSweptBy)

end Lasagna

end
