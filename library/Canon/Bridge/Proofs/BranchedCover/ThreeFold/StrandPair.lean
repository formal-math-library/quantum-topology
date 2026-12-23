/-
A full twist of the two strands at a crossing of any two components.
-/
import Canon.Bridge.Proofs.BranchedCover.ThreeFold.RingedDiagram
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FennRourke.CrossingChange
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FennRourke.TwistStep

/-!
# A full twist of a pair of strands

An ambient isotopy carries a neighbourhood of a crossing of any two components onto the cylinder
of a full twist.  A link that runs through this cylinder in two straight strands is, twisted and
with the circle added, isotopic to the link with the strands switched, the circle fixed.

## Main definitions

* `BranchedCover.pairWindow`, `BranchedCover.IsPairThrough`, `BranchedCover.pairFamily`.

## Main results

* `BranchedCover.exists_pairBall`
* `BranchedCover.IsPairThrough.exists_isotopy`
-/

open Function Set Filter Topology
open scoped ContDiff

noncomputable section

namespace BranchedCover

open Canon Canon.CrossingModel

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The coordinates at a crossing of any two components, read in the cylinder of a twist. -/
def pairWindow (M : Canon.Link) (p q : Fin M.numComponents × ℝ) (c : ℝ) (σ m : ℤ) (x : E) : E :=
  M.crossingLift p.1 q.1 p.2 q.2 c (toSlab σ m x)

/-- In one of the two handednesses an ambient isotopy undoes the coordinates at a crossing on the
cylinder. -/
theorem exists_pairBall {M : Canon.Link} {p q : Fin M.numComponents × ℝ} {c : ℝ}
    (h : M.IsCrossingChart p.1 q.1 p.2 q.2 c) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ (m : ℤ) (_ : m = 1 ∨ m = -1) (ψ : AmbientIsotopy),
      ∀ x ∈ cylinder, ψ.toFun 1 (pairWindow M p q c σ m x) = x := by
  set F := M.crossingLift p.1 q.1 p.2 q.2 c with hF
  set d := LinearMap.det (fderiv ℝ F !₂[0, 3 / 2, 0]).toLinearMap
  have hd0 : d ≠ 0 := fun e =>
    (LinearMap.bot_lt_ker_of_det_eq_zero e).ne' (LinearMap.ker_eq_bot.2
      (h.immersed _ (by simp [Canon.Link.crossingSlab]; norm_num)))
  obtain ⟨m, hm, hmd⟩ : ∃ m : ℤ, (m = 1 ∨ m = -1) ∧ 0 < d * (σ * m) := by
    rcases hd0.lt_or_gt with hl | hl <;> rcases hσ with rfl | rfl
    exacts [⟨-1, .inr rfl, by simpa using hl⟩, ⟨1, .inl rfl, by simpa using hl⟩,
      ⟨1, .inl rfl, by simpa using hl⟩, ⟨-1, .inr rfl, by simpa using hl⟩]
  set g : E → E := fun x => Skein.boxMap 2 2 ((1 / 2 : ℝ) • x)
  have hgs : ContDiff ℝ ∞ g :=
    (Skein.contDiff_boxMap 2 2).comp (contDiff_id.const_smul (1 / 2 : ℝ))
  have hgb : ∀ x j, |g x j| < 6 := fun x j => by
    have := Skein.abs_boxMap_lt (two_ne_zero (α := ℝ)) two_ne_zero ((1 / 2 : ℝ) • x)
    norm_num at this
    fin_cases j
    exacts [this.1, this.2.1, this.2.2]
  have hgid : ∀ x : E, (∀ j, |x j| ≤ 2) → g x = x := fun x hx => by
    have hq : ∀ j, |(2 : ℝ)⁻¹ * x j| ≤ 1 := fun j => by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]; linarith [hx j]
    ext j
    fin_cases j <;> simp [g, Skein.boxMap, Skein.Torus.squash_eq_self (hq 0),
      Skein.Torus.squash_eq_self (hq 1), Skein.Torus.squash_eq_self (hq 2)]
  set φ : E → E := fun x => pairWindow M p q c σ m (g x)
  have hslab : ∀ x, toSlab σ m (g x) ∈ Canon.Link.crossingSlab := fun x =>
    toSlab_mem_crossingSlab hσ hm (hgb x)
  have hgd : ∀ x, Injective (fderiv ℝ g x) := fun x v w e => by
    have hd : HasFDerivAt g ((fderiv ℝ (Skein.boxMap 2 2) ((1 / 2 : ℝ) • x)).comp
        ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E)) x :=
      ((Skein.contDiff_boxMap 2 2).differentiable (by simp) _).hasFDerivAt.comp x
        ((hasFDerivAt_id x).const_smul (1 / 2 : ℝ))
    rw [hd.fderiv] at e
    exact smul_right_injective E (by norm_num : (1 / 2 : ℝ) ≠ 0)
      ((Skein.bijective_fderiv_boxMap two_ne_zero two_ne_zero _).1 e)
  have hchain : ∀ x, fderiv ℝ φ x =
      (fderiv ℝ F (toSlab σ m (g x))).comp ((slabLinear σ m).comp (fderiv ℝ g x)) := fun x =>
    ((Canon.Link.contDiff_crossingLift.differentiable (by simp) _).hasFDerivAt.comp x
      (((slabLinear σ m).hasFDerivAt.add_const _).comp x
        (hgs.differentiable (by simp) x).hasFDerivAt)).fderiv
  have hLinj : Injective (slabLinear σ m) := fun x y e =>
    toSlab_injective hσ hm (by simp [toSlab, e])
  have hpos : 0 < LinearMap.det (fderiv ℝ φ 0).toLinearMap := by
    have he : g =ᶠ[𝓝 (0 : E)] id := by
      filter_upwards [Metric.ball_mem_nhds (0 : E) two_pos] with x hx
      exact hgid x fun j => (PiLp.norm_apply_le x j).trans (mem_ball_zero_iff.1 hx).le
    rw [hchain, he.fderiv_eq, he.self_of_nhds, fderiv_id, ContinuousLinearMap.comp_id]
    show 0 < LinearMap.det
      ((fderiv ℝ F (toSlab σ m 0)).toLinearMap ∘ₗ (slabLinear σ m).toLinearMap)
    rw [LinearMap.det_comp, det_slabLinear,
      show toSlab σ m (0 : E) = !₂[0, 3 / 2, 0] by simp [toSlab]]
    show 0 < d * (3 * (σ * m) / 128)
    nlinarith
  obtain ⟨ψ, hψ⟩ := exists_ambientIsotopy_eqOn
    (Canon.Link.contDiff_crossingLift.comp ((contDiff_toSlab σ m).comp hgs))
    (φ := φ) (fun x y e => smul_right_injective E (by norm_num : (1 / 2 : ℝ) ≠ 0)
      (Skein.injective_boxMap two_ne_zero two_ne_zero
        (toSlab_injective hσ hm (h.injOn (hslab x) (hslab y) e))))
    (fun x => by
      rw [hchain]
      exact (h.immersed _ (hslab x)).comp (hLinj.comp (hgd x)))
    hpos isCompact_cylinder
  refine ⟨m, hm, ψ, fun x hx => ?_⟩
  have := hψ x hx
  rwa [show φ x = pairWindow M p q c σ m x by
    simp only [φ, hgid x (abs_le_two_of_mem_cylinder hx)]] at this

/-- The link meets the cylinder of half height `3 / 2` in two windows alone, which run straight
through it, the second upwards for `σ = 1` and downwards for `σ = -1`. -/
structure IsPairThrough (σ m : ℤ) (L : Canon.Link) (p q : Fin L.numComponents × ℝ) (c : ℝ) :
    Prop where
  dir : σ = 1 ∨ σ = -1
  sign : m = 1 ∨ m = -1
  pos : 0 < c
  small : c < 1
  first : ∀ z, |z| ≤ 2 → L.curve p.1 (p.2 + c * z / 16) = point m (-(straight z / 2)) z
  second : ∀ z, |z| ≤ 2 → L.curve q.1 (q.2 + c * ((σ : ℝ) * z) / 16) = point m (straight z / 2) z
  meets : ∀ k t, L.curve k t 0 ^ 2 + L.curve k t 1 ^ 2 ≤ 1 → |L.curve k t 2| ≤ 3 / 2 →
    SameParam (p.1, p.2 + c * L.curve k t 2 / 16) (k, t) ∨
      SameParam (q.1, q.2 + c * ((σ : ℝ) * L.curve k t 2) / 16) (k, t)

/-- The link with the two strands moved from twisted to switched, at the time `u`. -/
def pairFamily (σ m : ℤ) (L : Canon.Link) (p q : Fin L.numComponents × ℝ) (c u : ℝ)
    (k : Fin L.numComponents) (t : ℝ) : E :=
  L.curve k t + (if k = p.1 then windowOffset p.2 c (fun z => -shift m u z) t else 0) +
    (if k = q.1 then windowOffset q.2 c (fun z => shift m u ((σ : ℝ) * z)) t else 0)

namespace IsPairThrough

variable {σ m : ℤ} {L : Canon.Link} {p q : Fin L.numComponents × ℝ} {c : ℝ}
  (h : IsPairThrough σ m L p q c)
include h

/-- The direction of the second strand keeps distances. -/
theorem abs_dir_mul (z : ℝ) : |(σ : ℝ) * z| = |z| := by
  rcases h.dir with rfl | rfl <;> simp

/-- The direction of the second strand undoes itself. -/
theorem dir_mul_self (z : ℝ) : (σ : ℝ) * ((σ : ℝ) * z) = z := by
  rcases h.dir with rfl | rfl <;> simp

/-- A window is shorter than half a period. -/
theorem abs_window_lt {z : ℝ} (hz : |z| ≤ 2) : |c * z / 16| < 1 / 2 := by
  rw [abs_div, abs_mul, abs_of_pos h.pos, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
  nlinarith [h.small, h.pos, abs_nonneg z]

/-- The change of the second strand vanishes away from the middle. -/
theorem shift_dir_eq_zero (u : ℝ) {z : ℝ} (hz : 1 ≤ |z|) : shift m u ((σ : ℝ) * z) = 0 :=
  shift_eq_zero m u (by rwa [h.abs_dir_mul])

/-- The windows are apart. -/
theorem window_ne {z z' : ℝ} (hz : |z| ≤ 2) (hz' : |z'| ≤ 2) :
    ¬SameParam (p.1, p.2 + c * z / 16) (q.1, q.2 + c * z' / 16) := fun e => by
  have e1 := L.curve_eq_of_sameParam e
  rw [← h.dir_mul_self z'] at e1
  simp only [h.first z hz, h.second _ (show |(σ : ℝ) * z'| ≤ 2 by rwa [h.abs_dir_mul])] at e1
  have := congrArg (fun x : E => x 0) e1
  simp [point, straight] at this
  norm_num at this

/-- In the first window the family follows the deformed strand. -/
theorem family_first {z : ℝ} (hz : |z| ≤ 2) (u : ℝ) {k : Fin L.numComponents} {t : ℝ}
    (ht : SameParam (p.1, p.2 + c * z / 16) (k, t)) :
    pairFamily σ m L p q c u k t = point m (-(between u z / 2)) z := by
  obtain ⟨hk, j, hj⟩ := ht
  simp only at hk hj
  subst hk hj
  have hzero : (if p.1 = q.1 then windowOffset q.2 c (fun z => shift m u ((σ : ℝ) * z))
      (p.2 + c * z / 16 + j) else 0) = 0 := by
    split
    · rename_i hpq
      refine windowOffset_eq_zero h.pos (by linarith [h.small])
        (fun z hz => h.shift_dir_eq_zero u hz) fun z' hz' l e => h.window_ne hz
          (hz'.le.trans one_le_two) ⟨hpq, j - l, ?_⟩
      simp only; push_cast; linarith
    · rfl
  rw [pairFamily, if_pos rfl, hzero, add_zero, L.curve_add_int, h.first z hz,
    windowOffset_apply h.pos (fun z hz => by rw [shift_eq_zero m u hz, neg_zero])
      (h.abs_window_lt hz)]
  ext i; fin_cases i <;> simp [shift, point] <;> ring

/-- In the second window the family follows the deformed strand. -/
theorem family_second {z : ℝ} (hz : |z| ≤ 2) (u : ℝ) {k : Fin L.numComponents} {t : ℝ}
    (ht : SameParam (q.1, q.2 + c * ((σ : ℝ) * z) / 16) (k, t)) :
    pairFamily σ m L p q c u k t = point m (between u z / 2) z := by
  obtain ⟨hk, j, hj⟩ := ht
  simp only at hk hj
  subst hk hj
  have hz' : |(σ : ℝ) * z| ≤ 2 := by rwa [h.abs_dir_mul]
  have hzero : (if q.1 = p.1 then windowOffset p.2 c (fun z => -shift m u z)
      (q.2 + c * ((σ : ℝ) * z) / 16 + j) else 0) = 0 := by
    split
    · rename_i hqp
      refine windowOffset_eq_zero (δ := fun z => -shift m u z) h.pos (by linarith [h.small])
        (fun z hz => by rw [shift_eq_zero m u hz, neg_zero]) fun z'' hz'' l e =>
          h.window_ne (hz''.le.trans one_le_two) hz' ⟨hqp.symm, l - j, ?_⟩
      simp only; push_cast; linarith
    · rfl
  rw [pairFamily, if_pos rfl, hzero, add_zero, L.curve_add_int, h.second z hz,
    windowOffset_apply h.pos (fun z hz => h.shift_dir_eq_zero u hz) (h.abs_window_lt hz'),
    h.dir_mul_self]
  ext i; fin_cases i <;> simp [shift, point] <;> ring

/-- The strands are thin. -/
theorem norm_straight_lt {z : ℝ} (hz : |z| ≤ 2) : ‖straight z / 2‖ < 1 := by
  have := (sq_norm_straight_le hz).1
  rw [norm_div, Complex.norm_ofNat, div_lt_one (by norm_num : (0 : ℝ) < 2)]
  nlinarith [norm_nonneg (straight z)]

/-- The windows lie in the cylinder. -/
theorem radius_window {z : ℝ} (hz : |z| ≤ 2) {k : Fin L.numComponents} {t : ℝ}
    (ht : SameParam (p.1, p.2 + c * z / 16) (k, t) ∨
      SameParam (q.1, q.2 + c * ((σ : ℝ) * z) / 16) (k, t)) :
    L.curve k t 0 ^ 2 + L.curve k t 1 ^ 2 < 1 ∧ L.curve k t 2 = z := by
  have hr := h.norm_straight_lt hz
  rcases ht with ht | ht <;> have e := L.curve_eq_of_sameParam ht <;> simp only at e <;>
    simp only [e, h.first z hz, h.second z hz, radius_point h.sign, point_apply_two, norm_neg,
      and_true] <;> nlinarith [norm_nonneg (straight z / 2)]

/-- Off the cylinder the family stands still. -/
theorem family_eq_self (u : ℝ) {k : Fin L.numComponents} {t : ℝ}
    (ht : ¬(L.curve k t 0 ^ 2 + L.curve k t 1 ^ 2 ≤ 1 ∧ |L.curve k t 2| ≤ 3 / 2)) :
    pairFamily σ m L p q c u k t = L.curve k t := by
  have h₁ : (if k = p.1 then windowOffset p.2 c (fun z => -shift m u z) t else 0) = 0 := by
    split
    · rename_i hk
      refine windowOffset_eq_zero h.pos (by linarith [h.small])
        (fun z hz => by rw [shift_eq_zero m u hz, neg_zero]) fun z hz j e => ht ?_
      obtain ⟨a, b⟩ := h.radius_window (z := z) (hz.le.trans one_le_two)
        (Or.inl ⟨hk.symm, j, e⟩)
      exact ⟨a.le, by rw [b]; linarith⟩
    · rfl
  have h₂ : (if k = q.1 then windowOffset q.2 c (fun z => shift m u ((σ : ℝ) * z)) t else 0)
      = 0 := by
    split
    · rename_i hk
      refine windowOffset_eq_zero h.pos (by linarith [h.small])
        (fun z hz => h.shift_dir_eq_zero u hz) fun z hz j e => ht ?_
      obtain ⟨a, b⟩ := h.radius_window (z := (σ : ℝ) * z) (k := k) (t := t)
        (by rw [h.abs_dir_mul]; linarith) (Or.inr ⟨hk.symm, j, by rwa [h.dir_mul_self]⟩)
      exact ⟨a.le, by rw [b, h.abs_dir_mul]; linarith⟩
    · rfl
  rw [pairFamily, h₁, h₂, add_zero, add_zero]

/-- The link keeps off the wall of the twist. -/
theorem notMem_twistWall (k : Fin L.numComponents) (t : ℝ) : L.curve k t ∉ twistWall :=
  fun ⟨h1, h2⟩ => by
    have h32 := h2.trans (by norm_num : (1 : ℝ) ≤ 3 / 2)
    have := (h.radius_window (h32.trans (by norm_num)) (h.meets k t h1.le h32)).1
    linarith

/-- At the start the family is the twisted link. -/
theorem family_zero (k : Fin L.numComponents) (t : ℝ) :
    pairFamily σ m L p q c 0 k t = fullTwist m (L.curve k t) := by
  by_cases ht : L.curve k t 0 ^ 2 + L.curve k t 1 ^ 2 ≤ 1 ∧ |L.curve k t 2| ≤ 3 / 2
  · have hz : |L.curve k t 2| ≤ 2 := ht.2.trans (by norm_num)
    have hr := h.norm_straight_lt hz
    rcases h.meets k t ht.1 ht.2 with hj | hj
    · have e := L.curve_eq_of_sameParam hj
      simp only at e
      conv_lhs => rw [h.family_first hz 0 hj, between_zero, mul_div_right_comm, ← neg_mul]
      conv_rhs => rw [e, h.first _ hz, fullTwist_point h.sign (by rwa [norm_neg])]
    · have e := L.curve_eq_of_sameParam hj
      simp only at e
      conv_lhs => rw [h.family_second hz 0 hj, between_zero, mul_div_right_comm]
      conv_rhs => rw [e, h.second _ hz, fullTwist_point h.sign hr]
  · rw [h.family_eq_self 0 ht]
    rcases not_and_or.1 ht with h1 | h1
    · rw [fullTwist_of_one_le_radius m (not_le.1 h1).le]
    · rw [fullTwist_of_one_le_abs m (by linarith [not_le.1 h1])]

/-- The family is smooth. -/
theorem contDiff_family (k : Fin L.numComponents) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ => pairFamily σ m L p q c x.1 k x.2 := by
  have hs : ∀ s₀, ContDiff ℝ ∞ fun x : ℝ × ℝ => windowCoord s₀ c x.2 := fun s₀ =>
    (contDiff_windowCoord h.pos (by linarith [h.small])).comp contDiff_snd
  have hd : ∀ g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g → ContDiff ℝ ∞ fun x => shift m x.1 (g x) :=
    fun g hg => contDiff_point (((contDiff_between.comp (contDiff_fst.prodMk hg)).sub
      (contDiff_straight.comp hg)).div_const 2) contDiff_const
  refine (((L.smooth k).comp contDiff_snd).add ?_).add ?_ <;> split
  · exact (hs p.2).fst.smul (hd _ (hs p.2).snd).neg
  · exact contDiff_const
  · exact (hs q.2).fst.smul (hd _ (contDiff_const.mul (hs q.2).snd))
  · exact contDiff_const

/-- Each member of the family has period one. -/
theorem family_periodic (u : ℝ) (k : Fin L.numComponents) :
    Periodic (pairFamily σ m L p q c u k) 1 := fun t => by
  simp only [pairFamily, ← Int.cast_one (R := ℝ), windowOffset_periodic, L.curve_add_int]

/-- Each member of the family is immersed. -/
theorem family_deriv_ne_zero (u : ℝ) (k : Fin L.numComponents) (t : ℝ) :
    deriv (pairFamily σ m L p q c u k) t ≠ 0 := by
  by_cases ht : L.curve k t 0 ^ 2 + L.curve k t 1 ^ 2 ≤ 1 ∧ |L.curve k t 2| ≤ 3 / 2
  · obtain ⟨d, hd, s₀, j, hs₀, hf⟩ : ∃ d : ℝ, d ≠ 0 ∧ ∃ s₀ : ℝ, ∃ j : ℤ,
        t = s₀ + c * (d * L.curve k t 2) / 16 + j ∧ ∀ z, |z| ≤ 2 →
          pairFamily σ m L p q c u k (s₀ + c * (d * z) / 16 + j) 2 = z := by
      rcases h.meets k t ht.1 ht.2 with ⟨hk, j, hj⟩ | ⟨hk, j, hj⟩
      · exact ⟨1, one_ne_zero, p.2, j, by rw [one_mul]; exact hj, fun z hz => by
          rw [one_mul, h.family_first hz u (k := k) (t := p.2 + c * z / 16 + j) ⟨hk, j, rfl⟩,
            point_apply_two]⟩
      · exact ⟨σ, by rcases h.dir with rfl | rfl <;> simp, q.2, j, hj, fun z hz => by
          rw [h.family_second hz u (k := k) (t := q.2 + c * ((σ : ℝ) * z) / 16 + j) ⟨hk, j, rfl⟩,
            point_apply_two]⟩
    intro e
    have hdd := (h.contDiff_family k).comp ((contDiff_const (c := u)).prodMk contDiff_id)
    have h2 : HasDerivAt (fun s => pairFamily σ m L p q c u k s 2) 0 t := by
      have := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
        (hdd.differentiable (by simp) t).hasDerivAt
      rw [show (fun x : ℝ × ℝ => pairFamily σ m L p q c x.1 k x.2) ∘ (fun s => (u, id s)) =
        pairFamily σ m L p q c u k from rfl, e, map_zero] at this
      exact this
    have hc := h.pos.ne'
    have hl : (fun s => pairFamily σ m L p q c u k s 2) =ᶠ[𝓝 t]
        fun s => 16 * (s - j - s₀) / (c * d) := by
      have : ∀ᶠ s in 𝓝 t, |16 * (s - j - s₀) / (c * d)| < 2 := by
        refine ContinuousAt.eventually_lt (by fun_prop) continuousAt_const ?_
        rw [show 16 * (t - j - s₀) / (c * d) = L.curve k t 2 by
          rw [show t - j - s₀ = c * (d * L.curve k t 2) / 16 by linarith]; field_simp]
        linarith [ht.2]
      filter_upwards [this] with s hs
      conv_lhs => rw [show s = s₀ + c * (d * (16 * (s - j - s₀) / (c * d))) / 16 + j by
        field_simp; ring]
      exact hf _ hs.le
    have h16 := (((((hasDerivAt_id t).sub_const (j : ℝ)).sub_const s₀).const_mul 16).div_const
      (c * d))
    have := h2.unique (h16.congr_of_eventuallyEq hl)
    exact (div_ne_zero (show (16 : ℝ) * 1 ≠ 0 by norm_num) (mul_ne_zero hc hd)) this.symm
  · have hev : pairFamily σ m L p q c u k =ᶠ[𝓝 t] L.curve k := by
      have hcl : IsClosed {x : E | x 0 ^ 2 + x 1 ^ 2 ≤ 1 ∧ |x 2| ≤ 3 / 2} :=
        IsClosed.inter (s₁ := {x : E | x 0 ^ 2 + x 1 ^ 2 ≤ 1}) (s₂ := {x : E | |x 2| ≤ 3 / 2})
          (isClosed_le (by fun_prop) continuous_const) (isClosed_le (by fun_prop) continuous_const)
      filter_upwards [(L.smooth k).continuous.continuousAt.preimage_mem_nhds
        (hcl.isOpen_compl.mem_nhds ht)] with s hs using h.family_eq_self u hs
    rw [hev.deriv_eq]
    exact L.deriv_ne_zero k t

/-- Where the link is in the cylinder the family is too, strictly inside the wall. -/
theorem family_mem {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {k : Fin L.numComponents} {t : ℝ}
    (ht : L.curve k t 0 ^ 2 + L.curve k t 1 ^ 2 ≤ 1 ∧ |L.curve k t 2| ≤ 3 / 2) :
    pairFamily σ m L p q c u k t 0 ^ 2 + pairFamily σ m L p q c u k t 1 ^ 2 < 1 ∧
      |pairFamily σ m L p q c u k t 2| ≤ 3 / 2 := by
  have hz : |L.curve k t 2| ≤ 2 := ht.2.trans (by norm_num)
  have hn : ‖between u (L.curve k t 2) / 2‖ < 1 := by
    rw [norm_div, Complex.norm_ofNat, div_lt_one (by norm_num : (0 : ℝ) < 2)]
    exact norm_between_lt hu hz
  have hn2 := mul_self_lt_mul_self (norm_nonneg _) hn
  rcases h.meets k t ht.1 ht.2 with hj | hj
  · rw [h.family_first hz u hj, radius_point h.sign, norm_neg, point_apply_two]
    exact ⟨by nlinarith, ht.2⟩
  · rw [h.family_second hz u hj, radius_point h.sign, point_apply_two]
    exact ⟨by nlinarith, ht.2⟩

/-- Each member of the family is embedded. -/
theorem family_eq_imp {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {k l : Fin L.numComponents} {s t : ℝ}
    (e : pairFamily σ m L p q c u k s = pairFamily σ m L p q c u l t) :
    SameParam (k, s) (l, t) := by
  set B : E → Prop := fun x => x 0 ^ 2 + x 1 ^ 2 ≤ 1 ∧ |x 2| ≤ 3 / 2
  have hmem : ∀ i r, B (L.curve i r) → B (pairFamily σ m L p q c u i r) := fun i r hr =>
    ⟨(h.family_mem hu hr).1.le, (h.family_mem hu hr).2⟩
  by_cases hs : B (L.curve k s) <;> by_cases ht : B (L.curve l t)
  · have hz : |L.curve k s 2| ≤ 2 := hs.2.trans (by norm_num)
    have hz' : |L.curve l t 2| ≤ 2 := ht.2.trans (by norm_num)
    have hne : between u (L.curve k s 2) / 2 ≠ -(between u (L.curve k s 2) / 2) := fun he =>
      between_ne_zero u (L.curve k s 2) (by linear_combination he)
    have same : ∀ {P Q : ℂ} {z z' : ℝ}, point m P z = point m Q z' → z = z' ∧ P = Q :=
      fun {P Q z z'} a => by
        have a0 := congrArg (fun x : E => x 0) a
        have a1 := congrArg (fun x : E => x 1) a
        have a2 := congrArg (fun x : E => x 2) a
        simp [point] at a0 a1 a2
        exact ⟨a2, Complex.ext a0
          (a1.resolve_right (by rcases h.sign with rfl | rfl <;> norm_num))⟩
    rcases h.meets k s hs.1 hs.2 with a | a <;> rcases h.meets l t ht.1 ht.2 with b | b
    · rw [h.family_first hz u a, h.family_first hz' u b] at e
      rw [← (same e).1] at b
      exact a.symm.trans b
    · rw [h.family_first hz u a, h.family_second hz' u b] at e
      obtain ⟨e1, e2⟩ := same e
      rw [← e1] at e2
      exact absurd e2.symm hne
    · rw [h.family_second hz u a, h.family_first hz' u b] at e
      obtain ⟨e1, e2⟩ := same e
      rw [← e1] at e2
      exact absurd e2 hne
    · rw [h.family_second hz u a, h.family_second hz' u b] at e
      rw [← (same e).1] at b
      exact a.symm.trans b
  · exact absurd (h.family_eq_self u ht ▸ e ▸ hmem k s hs) ht
  · exact absurd (h.family_eq_self u hs ▸ e.symm ▸ hmem l t ht) hs
  · rw [h.family_eq_self u hs, h.family_eq_self u ht] at e
    exact L.eq_imp k l s t e

/-- The family keeps off the circle. -/
theorem family_ne_circle {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (k : Fin L.numComponents) (s t : ℝ) :
    HopfPair.horizontalCircle s ≠ pairFamily σ m L p q c u k t := by
  intro e
  have h1 : HopfPair.horizontalCircle s 0 ^ 2 + HopfPair.horizontalCircle s 1 ^ 2 = 1 ∧
      HopfPair.horizontalCircle s 2 = 0 := by simp [HopfPair.horizontalCircle]
  by_cases ht : L.curve k t 0 ^ 2 + L.curve k t 1 ^ 2 ≤ 1 ∧ |L.curve k t 2| ≤ 3 / 2
  · have := (h.family_mem hu ht).1
    rw [← e, h1.1] at this
    exact lt_irrefl _ this
  · rw [h.family_eq_self u ht] at e
    refine h.notMem_twistWall k t ?_
    rw [← e]
    exact ⟨h1.1, by rw [h1.2]; norm_num⟩

/-- An ambient isotopy that fixes the circle carries the twisted link to the one with the strands
switched, parameters kept. -/
theorem exists_isotopy {J : Canon.Link} (e : Option (Fin L.numComponents) ≃ Fin J.numComponents)
    (hcirc : ∀ t, J.curve (e none) t = HopfPair.horizontalCircle t) :
    ∃ χ : AmbientIsotopy,
      (∀ t, χ.toFun 1 (HopfPair.horizontalCircle t) = HopfPair.horizontalCircle t) ∧
      ∀ k t, χ.toFun 1 (fullTwist m (L.curve k t)) = pairFamily σ m L p q c 1 k t := by
  obtain ⟨H, hH0, hHs⟩ : ∃ H : Fin J.numComponents → ℝ → ℝ → E,
      (∀ u, H (e none) u = J.curve (e none)) ∧
      ∀ k u, H (e (some k)) u = pairFamily σ m L p q c u k :=
    ⟨fun i u => (e.symm i).elim (J.curve (e none)) fun k => pairFamily σ m L p q c u k,
      fun u => by simp, fun k u => by simp⟩
  have hH : ∀ i, ContDiff ℝ ∞ (uncurry (H i)) := fun i => by
    obtain ⟨_ | k, rfl⟩ := e.surjective i
    · rw [show uncurry (H (e none)) = fun x : ℝ × ℝ => J.curve (e none) x.2 from
        funext fun x => by simp [uncurry, hH0]]
      exact (J.smooth _).comp contDiff_snd
    · rw [show uncurry (H (e (some k))) = fun x : ℝ × ℝ => pairFamily σ m L p q c x.1 k x.2 from
        funext fun x => by simp [uncurry, hHs]]
      exact h.contDiff_family k
  have hper : ∀ i u, Periodic (H i u) 1 := fun i u => by
    obtain ⟨_ | k, rfl⟩ := e.surjective i
    · rw [hH0]; exact J.periodic _
    · rw [hHs]; exact h.family_periodic u k
  have hder : ∀ i u t, deriv (H i u) t ≠ 0 := fun i u t => by
    obtain ⟨_ | k, rfl⟩ := e.surjective i
    · rw [hH0]; exact J.deriv_ne_zero _ t
    · rw [hHs]; exact h.family_deriv_ne_zero u k t
  have hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i i' s t, H i u s = H i' u t →
      i = i' ∧ ∃ j : ℤ, t = s + j := fun u hu i i' s t e' => by
    obtain ⟨_ | k, rfl⟩ := e.surjective i <;> obtain ⟨_ | l, rfl⟩ := e.surjective i'
    · rw [hH0] at e'
      exact J.eq_imp _ _ s t e'
    · rw [hH0, hHs, hcirc] at e'; exact absurd e' (h.family_ne_circle hu l s t)
    · rw [hH0, hHs, hcirc] at e'; exact absurd e'.symm (h.family_ne_circle hu k t s)
    · rw [hHs, hHs] at e'
      obtain ⟨hkl, j, hj⟩ := h.family_eq_imp hu e'
      exact ⟨congrArg (fun k => e (some k)) hkl, j, hj⟩
  obtain ⟨χ, hχ⟩ := Canon.Link.exists_ambientIsotopy_of_family hH (a := 0) (b := 1)
    fun u hu => ⟨⟨J.numComponents, fun i => H i u, fun i =>
      (hH i).comp (contDiff_const.prodMk contDiff_id), fun i => hper i u, fun i t => hder i u t,
      hinj u (by rwa [uIcc_of_le zero_le_one] at hu)⟩, Equiv.refl _, fun _ => rfl⟩
  refine ⟨χ, fun t => ?_, fun k t => ?_⟩
  · have := hχ (e none) t
    rwa [hH0, hH0, hcirc] at this
  · have := hχ (e (some k)) t
    rwa [hHs, hHs, h.family_zero] at this

end IsPairThrough

end BranchedCover
