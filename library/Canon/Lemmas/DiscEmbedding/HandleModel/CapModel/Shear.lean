/-
The shear of the tube of a corner circle onto the rays of its socket.
-/
import Canon.Lemmas.DiscEmbedding.Good.CornerCircles.Circles
import Canon.Lemmas.DiscEmbedding.HandleModel.StageEmbedding.Transport
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.Socket

/-!
# The shear onto the rays of a socket

In the tube of the circle of a corner the normal from the circle is the ray `Y = 0`, `0 ≤ X` of the
turned frame, and the socket's ray is `Y = -X`.  A homeomorphism of the manifold supported in the
tube takes `(X, Y)` to `(X, Y - max X 0)` near the circle and fixes the side `X ≤ 0`, on which the
discs and the filled corners lie.

## Main definitions

* `DiscEmbedding.CapModel.shearPlace`: the shear of the turned fibre at an offset from the line.

## Main results

* `DiscEmbedding.PlumbedDiscs.CornerPlan.exists_shear`: the homeomorphism.
-/

open Set Metric Complex OpenPartialHomeomorph
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

namespace CapModel

/-- A cut-off of width `R`: one up to `R`, nothing from `2 * R` on. -/
def shearCut (R x : ℝ) : ℝ := max 0 (min 1 ((2 * R - |x|) / R))

/-- How far a point is sheared. -/
def shearAmount (R h X : ℝ) : ℝ := shearCut R h * (shearCut R X * max X 0)

/-- The profile of the shear across. -/
def shearProfile (R s Y : ℝ) : ℝ := Y - s * max 0 (min 1 ((4 * R - |Y|) / (2 * R)))

/-- Its inverse. -/
def unshearProfile (R s Y : ℝ) : ℝ :=
  Y + s * max 0 (min 1 (min ((Y + 4 * R) / (2 * R - s)) ((4 * R - Y) / (2 * R + s))))

/-- The shear of a turned fibre `v` at the offset `h`. -/
def shearPlace (R h : ℝ) (v : ℂ) : ℂ := ⟨v.re, shearProfile R (shearAmount R h v.re) v.im⟩

/-- The shear undone. -/
def unshearPlace (R h : ℝ) (v : ℂ) : ℂ := ⟨v.re, unshearProfile R (shearAmount R h v.re) v.im⟩

variable {R : ℝ}

theorem shearCut_mem (R x : ℝ) : shearCut R x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem shearCut_of_le (hR : 0 < R) {x : ℝ} (hx : |x| ≤ R) : shearCut R x = 1 := by
  rw [shearCut, min_eq_left, max_eq_right zero_le_one]
  rw [le_div_iff₀ hR]
  linarith

theorem shearCut_of_ge (hR : 0 < R) {x : ℝ} (hx : 2 * R ≤ |x|) : shearCut R x = 0 := by
  rw [shearCut, max_eq_left]
  exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hR.le)

theorem shearAmount_mem (hR : 0 < R) (h X : ℝ) : shearAmount R h X ∈ Icc (0 : ℝ) R := by
  obtain ⟨a1, a2⟩ := shearCut_mem R h
  obtain ⟨b1, b2⟩ := shearCut_mem R X
  have key : shearCut R X * max X 0 ≤ R := by
    rcases le_or_gt (2 * R) |X| with h2 | h2
    · rw [shearCut_of_ge hR h2, zero_mul]; exact hR.le
    rcases le_or_gt |X| R with h1 | h1
    · exact (mul_le_of_le_one_left (le_max_right _ _) b2).trans
        (max_le ((le_abs_self X).trans h1) hR.le)
    · rcases le_or_gt X 0 with h0 | h0
      · rw [max_eq_right h0, mul_zero]; exact hR.le
      · rw [abs_of_pos h0] at h1 h2
        have hc : shearCut R X ≤ (2 * R - X) / R := by
          rw [shearCut, abs_of_pos h0]
          exact max_le (div_nonneg (by linarith) hR.le) (min_le_right _ _)
        rw [max_eq_left h0.le]
        refine (mul_le_mul_of_nonneg_right hc h0.le).trans ?_
        rw [div_mul_eq_mul_div, div_le_iff₀ hR]
        nlinarith [sq_nonneg (X - R)]
  exact ⟨mul_nonneg a1 (mul_nonneg b1 (le_max_right _ _)),
    (mul_le_of_le_one_left (mul_nonneg b1 (le_max_right _ _)) a2).trans key⟩

theorem shearAmount_eq_zero (hR : 0 < R) {h X : ℝ} (hs : 2 * R ≤ |h| ∨ 2 * R ≤ |X| ∨ X ≤ 0) :
    shearAmount R h X = 0 := by
  rcases hs with hs | hs | hs
  · rw [shearAmount, shearCut_of_ge hR hs, zero_mul]
  · rw [shearAmount, shearCut_of_ge hR hs, zero_mul, mul_zero]
  · rw [shearAmount, max_eq_right hs, mul_zero, mul_zero]

theorem unshearProfile_shearProfile (hR : 0 < R) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) R) (Y : ℝ) :
    unshearProfile R s (shearProfile R s Y) = Y := by
  have d1 : 0 < 2 * R - s := by linarith [hs.2]
  have d2 : 0 < 2 * R + s := by linarith [hs.1]
  rcases le_or_gt (4 * R) |Y| with h | h
  · have e : max 0 (min 1 ((4 * R - |Y|) / (2 * R))) = 0 :=
      max_eq_left ((min_le_right _ _).trans
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))
    rw [shearProfile, e, mul_zero, sub_zero, unshearProfile, max_eq_left, mul_zero, add_zero]
    refine (min_le_right _ _).trans ?_
    rcases le_or_gt 0 Y with h0 | h0
    · rw [abs_of_nonneg h0] at h
      exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) d2.le)
    · rw [abs_of_neg h0] at h
      exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) d1.le)
  rcases le_or_gt |Y| (2 * R) with h' | h'
  · obtain ⟨y1, y2⟩ := abs_le.1 h'
    have e : max 0 (min 1 ((4 * R - |Y|) / (2 * R))) = 1 := by
      rw [min_eq_left, max_eq_right zero_le_one]
      rw [le_div_iff₀ (by linarith)]; linarith
    rw [shearProfile, e, mul_one, unshearProfile, min_eq_left, max_eq_right zero_le_one]
    · ring
    · refine le_min ?_ ?_
      · rw [le_div_iff₀ d1]; linarith
      · rw [le_div_iff₀ d2]; linarith
  · have hq : (4 * R - |Y|) / (2 * R) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) (by linarith), by rw [div_le_one (by linarith)]; linarith⟩
    rw [shearProfile, min_eq_right hq.2, max_eq_right hq.1, unshearProfile]
    rcases le_or_gt 0 Y with h0 | h0
    · rw [abs_of_nonneg h0] at h h' hq ⊢
      have e : (4 * R - (Y - s * ((4 * R - Y) / (2 * R)))) / (2 * R + s) =
          (4 * R - Y) / (2 * R) := by
        rw [div_eq_div_iff d2.ne' (by linarith)]
        field_simp
        ring
      have : 1 ≤ (Y - s * ((4 * R - Y) / (2 * R)) + 4 * R) / (2 * R - s) := by
        rw [le_div_iff₀ d1]
        nlinarith [mul_le_mul_of_nonneg_left hq.2 hs.1]
      rw [min_eq_right (a := (Y - s * ((4 * R - Y) / (2 * R)) + 4 * R) / (2 * R - s))
        (by rw [e]; linarith [hq.2]), e, min_eq_right hq.2, max_eq_right hq.1]
      ring
    · rw [abs_of_neg h0] at h h' hq ⊢
      have e : (Y - s * ((4 * R - -Y) / (2 * R)) + 4 * R) / (2 * R - s) =
          (4 * R - -Y) / (2 * R) := by
        rw [div_eq_div_iff d1.ne' (by linarith)]
        field_simp
        ring
      have : 1 ≤ (4 * R - (Y - s * ((4 * R - -Y) / (2 * R)))) / (2 * R + s) := by
        rw [le_div_iff₀ d2]
        nlinarith [mul_nonneg hs.1 hq.1, hs.2]
      rw [min_eq_left (b := (4 * R - (Y - s * ((4 * R - -Y) / (2 * R)))) / (2 * R + s))
        (by rw [e]; linarith [hq.2]), e, min_eq_right hq.2, max_eq_right hq.1]
      ring

theorem shearProfile_unshearProfile (hR : 0 < R) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) R) (Y : ℝ) :
    shearProfile R s (unshearProfile R s Y) = Y := by
  have d1 : 0 < 2 * R - s := by linarith [hs.2]
  have d2 : 0 < 2 * R + s := by linarith [hs.1]
  set a := (Y + 4 * R) / (2 * R - s) with ha
  set b := (4 * R - Y) / (2 * R + s) with hb
  have ea : a * (2 * R - s) = Y + 4 * R := div_mul_cancel₀ _ d1.ne'
  have eb : b * (2 * R + s) = 4 * R - Y := div_mul_cancel₀ _ d2.ne'
  rw [unshearProfile, ← ha, ← hb]
  rcases le_or_gt (min a b) 0 with hout | hin
  · have habs : 4 * R ≤ |Y| := by
      rcases min_le_iff.1 hout with h | h
      · have : Y + 4 * R ≤ 0 := ea ▸ mul_nonpos_of_nonpos_of_nonneg h d1.le
        linarith [neg_le_abs Y]
      · have : 4 * R - Y ≤ 0 := eb ▸ mul_nonpos_of_nonpos_of_nonneg h d2.le
        linarith [le_abs_self Y]
    rw [max_eq_left ((min_le_right _ _).trans hout), mul_zero, add_zero, shearProfile,
      max_eq_left ((min_le_right _ _).trans
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))), mul_zero, sub_zero]
  obtain ⟨ha0, hb0⟩ := lt_min_iff.1 hin
  rcases le_or_gt 1 (min a b) with hmid | hlt
  · obtain ⟨ha1, hb1⟩ := le_min_iff.1 hmid
    have hy : |Y + s| ≤ 2 * R :=
      abs_le.2 ⟨by nlinarith, by nlinarith⟩
    rw [min_eq_left hmid, max_eq_right zero_le_one, mul_one, shearProfile, min_eq_left,
      max_eq_right zero_le_one]
    · ring
    · rw [le_div_iff₀ (by linarith)]; linarith
  rw [min_eq_right hlt.le, max_eq_right hin.le, shearProfile]
  suffices e : (4 * R - |Y + s * min a b|) / (2 * R) = min a b by
    rw [e, min_eq_right hlt.le, max_eq_right hin.le]
    ring
  rw [div_eq_iff (by linarith)]
  rcases le_or_gt a b with hab | hab
  · rw [min_eq_left hab] at hlt ⊢
    rw [abs_of_nonpos (by nlinarith)]
    linarith
  · rw [min_eq_right hab.le] at hlt ⊢
    rw [abs_of_nonneg (by nlinarith)]
    linarith

theorem shearPlace_leftInverse (hR : 0 < R) (h : ℝ) (v : ℂ) :
    unshearPlace R h (shearPlace R h v) = v :=
  Complex.ext rfl (unshearProfile_shearProfile hR (shearAmount_mem hR h v.re) v.im)

theorem shearPlace_rightInverse (hR : 0 < R) (h : ℝ) (v : ℂ) :
    shearPlace R h (unshearPlace R h v) = v :=
  Complex.ext rfl (shearProfile_unshearProfile hR (shearAmount_mem hR h v.re) v.im)

theorem continuous_shearAmount (R : ℝ) :
    Continuous fun q : ℝ × ℂ => shearAmount R q.1 q.2.re := by
  unfold shearAmount shearCut
  fun_prop

theorem continuous_shearPlace (R : ℝ) : Continuous fun q : ℝ × ℂ => shearPlace R q.1 q.2 := by
  have := continuous_shearAmount R
  refine Continuous.congr (f := fun q : ℝ × ℂ =>
    (q.2.re : ℂ) + (shearProfile R (shearAmount R q.1 q.2.re) q.2.im : ℂ) * I)
    (by unfold shearProfile; fun_prop) fun q => ?_
  apply Complex.ext <;> simp [shearPlace]

theorem continuous_unshearPlace (hR : 0 < R) :
    Continuous fun q : ℝ × ℂ => unshearPlace R q.1 q.2 := by
  have hs := continuous_shearAmount R
  have d : ∀ q : ℝ × ℂ, 2 * R - shearAmount R q.1 q.2.re ≠ 0 ∧
      2 * R + shearAmount R q.1 q.2.re ≠ 0 := fun q => by
    obtain ⟨h1, h2⟩ := shearAmount_mem hR q.1 q.2.re
    exact ⟨by linarith, by linarith⟩
  have h1 : Continuous fun q : ℝ × ℂ =>
      (q.2.im + 4 * R) / (2 * R - shearAmount R q.1 q.2.re) :=
    Continuous.div (by fun_prop) (by fun_prop) fun q => (d q).1
  have h2 : Continuous fun q : ℝ × ℂ =>
      (4 * R - q.2.im) / (2 * R + shearAmount R q.1 q.2.re) :=
    Continuous.div (by fun_prop) (by fun_prop) fun q => (d q).2
  refine Continuous.congr (f := fun q : ℝ × ℂ =>
    (q.2.re : ℂ) + (unshearProfile R (shearAmount R q.1 q.2.re) q.2.im : ℂ) * I)
    (by unfold unshearProfile; fun_prop) fun q => ?_
  apply Complex.ext <;> simp [unshearPlace]

/-- The shear fixes everything out of its box, and the side `X ≤ 0`. -/
theorem shearPlace_eq_self (hR : 0 < R) {h : ℝ} {v : ℂ}
    (hv : 2 * R ≤ |h| ∨ 2 * R ≤ |v.re| ∨ v.re ≤ 0 ∨ 4 * R ≤ |v.im|) : shearPlace R h v = v := by
  refine Complex.ext rfl (show shearProfile R _ _ = v.im from ?_)
  rcases or_assoc.2 (hv.imp_right or_assoc.2) with hs | hY
  · rw [shearAmount_eq_zero hR hs, shearProfile, zero_mul, sub_zero]
  · rw [shearProfile, max_eq_left ((min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))), mul_zero, sub_zero]

/-- Near the circle the shear carries the normal to the ray. -/
theorem shearPlace_near (hR : 0 < R) {h : ℝ} {v : ℂ} (hh : |h| ≤ R) (hX : |v.re| ≤ R)
    (hY : |v.im| ≤ 2 * R) : shearPlace R h v = ⟨v.re, v.im - max v.re 0⟩ := by
  refine Complex.ext rfl ?_
  show shearProfile R (shearAmount R h v.re) v.im = v.im - max v.re 0
  rw [shearAmount, shearCut_of_le hR hh, shearCut_of_le hR hX, one_mul, one_mul, shearProfile,
    min_eq_left, max_eq_right zero_le_one, mul_one]
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- Outside its box the shear is the identity, inside it stays inside. -/
theorem norm_shearPlace_le (hR : 0 < R) (h : ℝ) (v : ℂ) :
    shearPlace R h v = v ∨ (|h| ≤ 2 * R ∧ ‖v‖ ≤ 6 * R ∧ ‖shearPlace R h v‖ ≤ 7 * R) := by
  by_cases hv : 2 * R ≤ |h| ∨ 2 * R ≤ |v.re| ∨ v.re ≤ 0 ∨ 4 * R ≤ |v.im|
  · exact Or.inl (shearPlace_eq_self hR hv)
  · push Not at hv
    obtain ⟨h1, h2, -, h4⟩ := hv
    refine Or.inr ⟨h1.le, (norm_le_abs_re_add_abs_im v).trans (by linarith), ?_⟩
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    obtain ⟨s1, s2⟩ := shearAmount_mem hR h v.re
    have hm : shearAmount R h v.re * max 0 (min 1 ((4 * R - |v.im|) / (2 * R))) ≤ R :=
      (mul_le_of_le_one_right s1 (max_le zero_le_one (min_le_left _ _))).trans s2
    have hm' := mul_nonneg s1 (le_max_left 0 (min 1 ((4 * R - |v.im|) / (2 * R))))
    show |v.re| + |v.im - _| ≤ 7 * R
    have := abs_sub v.im (shearAmount R h v.re * max 0 (min 1 ((4 * R - |v.im|) / (2 * R))))
    rw [abs_of_nonneg hm'] at this
    linarith

/-- The turned fibre of a place determines it. -/
theorem univBall_symm_circleFibre (w : ℝ) (ρ : ℂ) :
    (univBall (0 : ℂ) w).symm (cornerPhase * circleFibre w ρ) = ρ := by
  rw [circleFibre, ← mul_assoc, mul_comm cornerPhase, conj_cornerPhase_mul, one_mul]
  exact (univBall (0 : ℂ) w).left_inv (by simp)

theorem circleFibre_univBall_symm {w : ℝ} (hw : 0 < w) {v : ℂ} (hv : ‖v‖ < w) :
    circleFibre w ((univBall (0 : ℂ) w).symm (cornerPhase * v)) = v := by
  rw [circleFibre, (univBall (0 : ℂ) w).right_inv, ← mul_assoc, conj_cornerPhase_mul, one_mul]
  rw [univBall_target _ hw, mem_ball_zero_iff, norm_mul, norm_cornerPhase, one_mul]
  exact hv

theorem norm_circleFibre_lt {w : ℝ} (hw : 0 < w) (ρ : ℂ) : ‖circleFibre w ρ‖ < w := by
  rw [circleFibre, norm_mul, norm_conj, norm_cornerPhase, one_mul, ← mem_ball_zero_iff,
    ← univBall_target (0 : ℂ) hw]
  exact (univBall (0 : ℂ) w).map_source (by simp)

/-- The turned fibre is small only near the circle. -/
theorem norm_le_of_circleFibre_le {w : ℝ} (hw : 0 < w) {ρ : ℂ} {q : ℝ} (hq : 2 * q ≤ w)
    (h : ‖circleFibre w ρ‖ ≤ q) : ‖ρ‖ ≤ 2 * q / w := by
  have hq0 : 0 ≤ q := (norm_nonneg _).trans h
  rw [circleFibre, norm_mul, norm_conj, norm_cornerPhase, one_mul] at h
  simp [univBall, hw, univUnitBall_apply, unitBallBall, abs_of_pos hw] at h
  rw [le_div_iff₀ hw]
  set x := ‖ρ‖
  have hx : 0 ≤ x := norm_nonneg _
  rw [abs_of_nonneg (by positivity), mul_left_comm, inv_mul_le_iff₀ (by positivity)] at h
  have hs : √(1 + x ^ 2) ≤ 1 + x := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  nlinarith [mul_nonneg hx (sub_nonneg.2 hq), (norm_nonneg ρ), h,
    mul_le_mul_of_nonneg_left hs hq0]

theorem abs_le_of_bandOffset_le {w : ℝ} (hw : 0 < w) {k q : ℝ} (hq : 2 * q ≤ w)
    (h : |bandOffset w k| ≤ q) : |k| ≤ 2 * q / w := by
  have hq0 : 0 ≤ q := (abs_nonneg _).trans h
  rw [bandOffset, abs_mul, abs_of_pos hw, abs_mul, abs_of_pos (by positivity), mul_left_comm,
    inv_mul_le_iff₀ (by positivity)] at h
  rw [le_div_iff₀ hw]
  have hk := abs_nonneg k
  have hs : √(1 + k ^ 2) ≤ 1 + |k| := Real.sqrt_le_iff.2
    ⟨by linarith, by rw [← sq_abs k]; nlinarith⟩
  nlinarith [mul_nonneg hk (sub_nonneg.2 hq),
    mul_le_mul_of_nonneg_left hs hq0]

end CapModel

namespace PlumbedDiscs.CornerPlan

open CapModel

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}
  {C : PlumbedDiscs J M ι} (P : C.CornerPlan) {pq : (ι × ℂ) × (ι × ℂ)}

/-- **The shear.** A homeomorphism of the manifold, supported in the thin tube of a corner circle,
which shears the turned fibre of the loop: near the circle `(X, Y)` goes to `(X, Y - max X 0)`,
and the side `X ≤ 0` stays. -/
theorem exists_shear [T2Space M] [IsManifold J ∞ M] {w R : ℝ}
    (htube : IsTube J circlePeriods (P.circle w pq)) (hR : 0 < R) (hw : 16 * R ≤ w) :
    ∃ H : M ≃ₜ M,
      (∀ s h : ℝ, |h| < w → ∀ v : ℂ, ‖v‖ < w →
        H (P.loop pq ((s : ℂ) + (h : ℂ) * I, cornerPhase * v)) =
          P.loop pq ((s : ℂ) + (h : ℂ) * I, cornerPhase * shearPlace R h v)) ∧
      ∀ y, y ∉ tubeBox (P.circle w pq) (12 * R / w) → H y = y := by
  have hw0 : 0 < w := by linarith
  set U := univBall (0 : ℂ) w with hU
  have hball : ∀ h v, ‖v‖ < w → ‖shearPlace R h v‖ < w ∧ ‖unshearPlace R h v‖ < w := by
    intro h v hv
    refine ⟨?_, ?_⟩
    · rcases norm_shearPlace_le hR h v with e | ⟨-, -, e⟩
      · rwa [e]
      · linarith
    · rcases norm_shearPlace_le hR h (unshearPlace R h v) with e | ⟨-, e, -⟩
      · rw [shearPlace_rightInverse hR] at e
        rwa [← e]
      · linarith
  have hc : ∀ f : ℝ → ℂ → ℂ, Continuous (fun q : ℝ × ℂ => f q.1 q.2) →
      (∀ h v, ‖v‖ < w → ‖f h v‖ < w) → Continuous fun p : ℂ × ℂ =>
        (p.1, U.symm (cornerPhase * f (bandOffset w p.1.im) (circleFibre w p.2))) := by
    intro f hf hfw
    have hb : Continuous (bandOffset w) :=
      (continuous_univBall (0 : ℝ) w).congr (univBall_eq_bandOffset hw0)
    have hv : Continuous fun ρ : ℂ => circleFibre w ρ :=
      continuous_const.mul (continuous_univBall (0 : ℂ) w)
    refine continuous_fst.prodMk (U.continuousOn_symm.comp_continuous
      (continuous_const.mul (hf.comp ((hb.comp (continuous_im.comp continuous_fst)).prodMk
        (hv.comp continuous_snd)))) fun p => ?_)
    rw [hU, univBall_target _ hw0, mem_ball_zero_iff, norm_mul, norm_cornerPhase, one_mul]
    exact hfw _ _ (norm_circleFibre_lt hw0 _)
  set W : ℂ × ℂ → ℂ × ℂ := fun p =>
    (p.1, U.symm (cornerPhase * shearPlace R (bandOffset w p.1.im) (circleFibre w p.2))) with hW
  set V : ℂ × ℂ → ℂ × ℂ := fun p =>
    (p.1, U.symm (cornerPhase * unshearPlace R (bandOffset w p.1.im) (circleFibre w p.2))) with hV
  have hVW : Function.LeftInverse V W := fun p => by
    simp only [hV, hW, hU, circleFibre_univBall_symm hw0 ((hball _ _ (norm_circleFibre_lt hw0 _)).1),
      shearPlace_leftInverse hR, univBall_symm_circleFibre]
  have hWV : Function.RightInverse V W := fun p => by
    simp only [hV, hW, hU, circleFibre_univBall_symm hw0 ((hball _ _ (norm_circleFibre_lt hw0 _)).2),
      shearPlace_rightInverse hR, univBall_symm_circleFibre]
  set E : ℂ × ℂ ≃ₜ ℂ × ℂ :=
    { toFun := W, invFun := V, left_inv := hVW, right_inv := hWV
      continuous_toFun := hc _ (continuous_shearPlace R) fun h v hv => (hball h v hv).1
      continuous_invFun := hc _ (continuous_unshearPlace hR) fun h v hv => (hball h v hv).2 }
  have hfix : ∀ p : ℂ × ℂ,
      shearPlace R (bandOffset w p.1.im) (circleFibre w p.2) = circleFibre w p.2 → E p = p :=
    fun p e => by
      show W p = p
      simp only [hW, e, hU, univBall_symm_circleFibre]
  obtain ⟨H, hH, hHfix⟩ := htube.exists_homeomorph E (fun p n => by
      show W _ = ((W p).1 + n, (W p).2)
      simp [hW])
    (K := 12 * R / w) fun p hp => hfix p (by
      rcases norm_shearPlace_le hR (bandOffset w p.1.im) (circleFibre w p.2) with e | ⟨e1, e2, -⟩
      · exact e
      · exfalso
        have k1 := abs_le_of_bandOffset_le hw0 (by linarith) e1
        have k2 := norm_le_of_circleFibre_le hw0 (by linarith) e2
        have k3 : 2 * (2 * R) / w ≤ 12 * R / w :=
          div_le_div_of_nonneg_right (by linarith) hw0.le
        rw [show 2 * (6 * R) = 12 * R by ring] at k2
        rcases hp with hp | hp <;> linarith)
  refine ⟨H, fun s h hh v hv => ?_, fun y hy => hHfix y hy⟩
  obtain ⟨k, rfl⟩ : ∃ k, bandOffset w k = h := ⟨(univBall (0 : ℝ) w).symm h, by
    rw [← univBall_eq_bandOffset hw0, (univBall (0 : ℝ) w).right_inv]
    rw [univBall_target _ hw0, mem_ball_zero_iff]
    exact hh⟩
  have e := hH (⟨s, k⟩, U.symm (cornerPhase * v))
  rw [P.circle_eq_loop hw0, hU, circleFibre_univBall_symm hw0 hv] at e
  rw [e]
  show P.circle w pq (W (⟨s, k⟩, _)) = _
  simp only [hW, hU, circleFibre_univBall_symm hw0 hv, P.circle_eq_loop hw0,
    circleFibre_univBall_symm hw0 (hball _ _ hv).1]

end PlumbedDiscs.CornerPlan

end DiscEmbedding
