/-
Flat cobordisms retimed over a grid.
-/
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Staged.GridLevel
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Staged.ImageShadows
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Staged.RetimedFixing
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Staged.UprightField
import Canon.Bridge.Proofs.Knot.Movie.Exist.Image
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.Assembly

/-!
# Grid retimings

A flat cobordism in Morse position is isotopic to one that shows over each place at each time its
slice at another level: the staircase of a fine grid, lessened outside small discs about the
critical points by tents over their cells.  The field that lifts the time is upright where the
cobordism only rests, so the shadows are homeomorphic fixing the resting rim.

## Main results

* `FloerLinks.EventValues.IsFlatMorse.exists_gridRetimed`: the retimed cobordism.
-/

noncomputable section

open FoamCat Set Filter GlFoam Canon Canon.LinkCobordism
open scoped Manifold ContDiff Topology

namespace FloerLinks.EventValues

open FlatMap

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- The columns about marked points, cut off outside a ball. -/
private def cutColumn (M : ℝ) (p : SpaceTime) (a b : ℝ) : Set SpaceTime :=
  {z | distSq (planeProj p.1) z.1 < a ∧ |z.2 - p.2| < b ∧ ‖z.1‖ < M}

private theorem isOpen_cutColumn (M : ℝ) (p : SpaceTime) (a b : ℝ) :
    IsOpen (cutColumn M p a b) :=
  (isOpen_lt ((contDiff_distSq _).continuous.comp continuous_fst) continuous_const).inter
    ((isOpen_lt (f := fun z : SpaceTime => |z.2 - p.2|) (by fun_prop) continuous_const).inter
      (isOpen_lt (f := fun z : SpaceTime => ‖z.1‖) (by fun_prop) continuous_const))

/-- Fields that lift the time at unit speed in a box but for columns of any small height about
the critical points, upright on a closed set, and bounded independently of that height outside
columns of fixed height. -/
private theorem exists_gridField {L₀ L₁ : Canon.Link} (T : Canon.LinkCobordism L₀ L₁)
    {P : Finset SpaceTime} (hP : ∀ p, p ∈ P ↔ T.IsCriticalPoint p) {A : Set SpaceTime}
    (hA : IsClosed A) (hAT : ∀ z ∈ A, z.2 ∈ Ioo (0 : ℝ) 1 →
      z ∈ T.carrier ∧ ((0, 1) : SpaceTime) ∈ tangentSpan T.carrier z)
    {M η a δ : ℝ} (hη : 0 < η) (ha : 0 < a) (hδ : 0 < δ) (hM : ∀ z ∈ T.carrier, ‖z.1‖ < M)
    (hM0 : 0 < M) (hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 2 * δ < |p.2 - q.2|) :
    ∃ Nb : ℝ, ∀ e : ℝ, 0 < e → ∃ W : SpaceTime → SpaceTime, ContDiff ℝ ∞ W ∧
      HasCompactSupport W ∧ (∀ p ∈ T.carrier, W p ∈ tangentSpan T.carrier p) ∧
      (∀ p : SpaceTime, p.2 ∉ Ioo (0 : ℝ) 1 → W p = 0) ∧ (∀ p ∈ A, (W p).1 = 0) ∧
      (∀ z : SpaceTime, ‖z.1‖ ≤ M + 2 → z.2 ∈ Icc (η / 8) (1 - η / 8) →
        (∀ p ∈ P, distSq (planeProj p.1) z.1 < a → e ≤ |z.2 - p.2|) → (W z).2 = 1) ∧
      ∀ z : SpaceTime, (∀ p ∈ P, distSq (planeProj p.1) z.1 < a → |z.2 - p.2| < δ / 2 →
        M + 1 / 2 ≤ ‖z.1‖) → ‖(W z).1‖ ≤ Nb := by
  classical
  set box : Set SpaceTime :=
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (M + 2) ×ˢ Icc (η / 8) (1 - η / 8)
  have hfield : ∀ a' b', 0 < a' → 0 < b' → ∃ W : SpaceTime → SpaceTime, ContDiff ℝ ∞ W ∧
      HasCompactSupport W ∧ (∀ p ∈ T.carrier, W p ∈ tangentSpan T.carrier p) ∧
      (∀ p : SpaceTime, p.2 ∉ Ioo (0 : ℝ) 1 → W p = 0) ∧
      (∀ z ∈ box, (∀ p ∈ P, z ∉ cutColumn M p a' b') → (W z).2 = 1) ∧
      ∀ p ∈ A, (W p).1 = 0 := fun a' b' ha' hb' => by
    obtain ⟨W, h₁, h₂, h₃, h₄, h₅, h₆⟩ := exists_uprightField T
      (K := box \ ⋃ p ∈ P, cutColumn M p a' b')
      (((ProperSpace.isCompact_closedBall _ _).prod isCompact_Icc).diff
        (isOpen_biUnion fun p _ => isOpen_cutColumn _ _ _ _))
      (fun z hz => ⟨by linarith [hz.1.2.1], by linarith [hz.1.2.2]⟩)
      (fun z hz hc => hz.2 (mem_iUnion₂.2 ⟨z, (hP z).2 hc,
        show distSq (planeProj z.1) z.1 < a' by simpa [distSq, planeProj] using ha',
        show |z.2 - z.2| < b' by simpa using hb', hM z hc.1⟩))
      hA hAT
    exact ⟨W, h₁, h₂, h₃, h₄, fun z hz hU => h₅ z ⟨hz, by simpa using hU⟩, h₆⟩
  obtain ⟨W₀, hW₀, hW₀c, hW₀t, hW₀e, hW₀u, hW₀A⟩ :=
    hfield (a / 4) (δ / 4) (by positivity) (by positivity)
  obtain ⟨Nb, hNb⟩ := hW₀c.exists_bound_of_continuous hW₀.continuous
  refine ⟨|Nb|, fun e he => ?_⟩
  obtain ⟨W₁, hW₁, hW₁c, hW₁t, hW₁e, hW₁u, hW₁A⟩ := hfield a e ha he
  let β₁ : ContDiffBump (0 : ℝ) := ⟨a / 4, a, by positivity, by linarith⟩
  let β₂ : ContDiffBump (0 : ℝ) := ⟨δ / 4, δ / 2, by linarith, by linarith⟩
  let B₀ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) := ⟨M, M + 1 / 2, hM0, by linarith⟩
  let φ : SpaceTime → ℝ := fun z =>
    ∑ p ∈ P, β₁ (distSq (planeProj p.1) z.1) * (β₂ (z.2 - p.2) * B₀ z.1)
  have hφ : ContDiff ℝ ∞ φ := ContDiff.sum fun p _ =>
    (β₁.contDiff.comp ((contDiff_distSq _).comp contDiff_fst)).mul
      ((β₂.contDiff.comp (contDiff_snd.sub contDiff_const)).mul (B₀.contDiff.comp contDiff_fst))
  refine ⟨fun z => W₀ z + φ z • (W₁ z - W₀ z), hW₀.add (hφ.smul (hW₁.sub hW₀)),
    hW₀c.add ((hW₁c.sub hW₀c).smul_left (f := φ)),
    fun p hp => add_mem (hW₀t p hp) (Submodule.smul_mem _ _ (sub_mem (hW₁t p hp) (hW₀t p hp))),
    fun p hp => by simp [hW₀e p hp, hW₁e p hp], fun p hp => by simp [hW₀A p hp, hW₁A p hp],
    fun z hzn hzt he' => ?_, fun z hz => ?_⟩
  · have hzb : z ∈ box := ⟨mem_closedBall_zero_iff.2 hzn, hzt⟩
    have h₁ : (W₁ z).2 = 1 :=
      hW₁u z hzb fun p hp h => absurd (he' p hp h.1) (not_le.2 h.2.1)
    by_cases hU : ∀ p ∈ P, z ∉ cutColumn M p (a / 4) (δ / 4)
    · simp [h₁, hW₀u z hzb hU]
    · push Not at hU
      obtain ⟨p, hp, hd, ht, hn⟩ := hU
      have hφ1 : φ z = 1 := by
        refine (Finset.sum_eq_single_of_mem p hp fun q hq hqp => ?_).trans ?_
        · have : β₂ (z.2 - q.2) = 0 := β₂.zero_of_le_dist (by
            show δ / 2 ≤ dist (z.2 - q.2) 0
            simp only [Real.dist_eq, sub_zero]
            linarith [ht, hsep q hq p hp hqp, abs_sub_le q.2 z.2 p.2, abs_sub_comm q.2 z.2])
          simp [this]
        · simp [β₁.one_of_mem_closedBall (x := distSq (planeProj p.1) z.1)
              (by simpa [Real.dist_eq, abs_of_nonneg (distSq_nonneg _ _)] using hd.le),
            β₂.one_of_mem_closedBall (x := z.2 - p.2) (by simpa [Real.dist_eq] using ht.le),
            B₀.one_of_mem_closedBall (x := z.1) (by simpa using hn.le)]
      simp [h₁, hφ1]
  · have hφ0 : φ z = 0 := Finset.sum_eq_zero fun p hp => by
      by_cases hd : distSq (planeProj p.1) z.1 < a
      swap
      · rw [β₁.zero_of_le_dist (show a ≤ dist (distSq (planeProj p.1) z.1) 0 by
          simpa [Real.dist_eq, abs_of_nonneg (distSq_nonneg _ _)] using hd), zero_mul]
      by_cases ht : |z.2 - p.2| < δ / 2
      swap
      · rw [β₂.zero_of_le_dist (show δ / 2 ≤ dist (z.2 - p.2) 0 by
          simpa [Real.dist_eq] using ht), zero_mul, mul_zero]
      rw [B₀.zero_of_le_dist (show M + 1 / 2 ≤ dist z.1 0 by
        simpa using hz p hp hd ht), mul_zero, mul_zero]
    simp only [hφ0, zero_smul, add_zero]
    exact (le_max_left _ _).trans ((hNb z).trans (le_abs_self _))

variable {N : ℕ} {P : Finset SpaceTime} {idx : SpaceTime → ℕ} {w Φ : ℝ → ℝ}

/-- The differential in space of the displacement towards the levels. -/
private theorem fderiv_displacement {B : EuclideanSpace ℝ (Fin 3) → ℝ} (hB : ContDiff ℝ ∞ B)
    (hΦ : ContDiff ℝ ∞ Φ) (hw : ContDiff ℝ ∞ w) (z : SpaceTime) (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun z : SpaceTime => B z.1 * (Φ z.2 * (gridLevel N P idx w z.1 z.2 - z.2))) z (v, 0) =
      Φ z.2 * ((gridLevel N P idx w z.1 z.2 - z.2) * fderiv ℝ B z.1 v + B z.1 *
        ∑ p ∈ P, tent N (idx p) z.2 *
          fderiv ℝ (fun y => w (distSq (planeProj p.1) y)) z.1 v) := by
  have hθ : ContDiff ℝ ∞
      fun z : SpaceTime => B z.1 * (Φ z.2 * (gridLevel N P idx w z.1 z.2 - z.2)) :=
    (hB.comp contDiff_fst).mul ((hΦ.comp contDiff_snd).mul
      ((contDiff_gridLevel hw).sub contDiff_snd))
  have hd : DifferentiableAt ℝ
      (fun z : SpaceTime => B z.1 * (Φ z.2 * (gridLevel N P idx w z.1 z.2 - z.2))) z :=
    hθ.differentiable (by simp) z
  have hl : HasFDerivAt (fun e : EuclideanSpace ℝ (Fin 3) => ((e, z.2) : SpaceTime))
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 3)) ℝ) z.1 :=
    hasFDerivAt_prodMk_left z.1 z.2
  have h2 : HasFDerivAt (fun y => B y * (Φ z.2 * (gridLevel N P idx w y z.2 - z.2)))
      ((fderiv ℝ
        (fun z : SpaceTime => B z.1 * (Φ z.2 * (gridLevel N P idx w z.1 z.2 - z.2))) z).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)) z.1 :=
    by have h := hd.hasFDerivAt.comp z.1 hl; exact h
  have h3 := (hB.differentiable (by simp) z.1).hasFDerivAt.mul
    (((hasFDerivAt_gridLevel (N := N) (P := P) (idx := idx) hw z.1 z.2).sub_const z.2).const_mul
      (Φ z.2))
  have h := DFunLike.congr_fun (h2.unique h3) v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] at h
  rw [h]
  simp only [add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]
  ring

/-- The bound on that differential. -/
private theorem abs_fderiv_displacement_le {B : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hB : ContDiff ℝ ∞ B) (hB01 : ∀ x, B x ∈ Icc (0 : ℝ) 1) (hΦ : ContDiff ℝ ∞ Φ)
    (hw : ContDiff ℝ ∞ w) (hw01 : ∀ a, w a ∈ Icc (0 : ℝ) 1) (hN : 0 < N) {z : SpaceTime}
    (hΦ01 : Φ z.2 ∈ Icc (0 : ℝ) 1) (hz : z.2 ∈ Icc (0 : ℝ) 1) (v : EuclideanSpace ℝ (Fin 3))
    {CB : ℝ} (hCB : ‖fderiv ℝ B z.1‖ ≤ CB) {CW : SpaceTime → ℝ} (hCW0 : ∀ p, 0 ≤ CW p)
    (hCW : B z.1 ≠ 0 → ∀ p ∈ P, ‖fderiv ℝ (fun y => w (distSq (planeProj p.1) y)) z.1‖ ≤ CW p) :
    |fderiv ℝ (fun z : SpaceTime => B z.1 * (Φ z.2 * (gridLevel N P idx w z.1 z.2 - z.2))) z
      (v, 0)| ≤ ((P.card + 1) * CB + ∑ p ∈ P, CW p) / N * ‖v‖ := by
  rw [fderiv_displacement hB hΦ hw, abs_mul, abs_of_nonneg hΦ01.1, add_div, add_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) hΦ01.2).trans
    ((abs_add_le _ _).trans (add_le_add ?_ ?_))
  · rw [abs_mul, mul_comm (_ + _) CB, mul_div_assoc, mul_comm CB, mul_assoc]
    exact mul_le_mul (abs_gridLevel_sub_le hN hw01 z.1 hz)
      (((fderiv ℝ B z.1).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right hCB (norm_nonneg v))) (abs_nonneg _) (by positivity)
  · by_cases hBz : B z.1 = 0
    · rw [hBz, zero_mul, abs_zero]
      have := Finset.sum_nonneg (s := P) fun p _ => hCW0 p
      positivity
    rw [abs_mul, abs_of_nonneg (hB01 _).1, Finset.sum_div, Finset.sum_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hB01 _).2).trans
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_))
    rw [abs_mul, div_mul_eq_mul_div, mul_div_right_comm, ← one_div_mul_eq_div, mul_assoc]
    exact mul_le_mul (abs_tent_le _ _) (((fderiv ℝ _ z.1).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hCW hBz p hp) (norm_nonneg v))) (abs_nonneg _) (by positivity)

/-- Non-degenerate critical points only depend on the surface nearby. -/
private theorem isNondegenerateCriticalPoint_of_eventually {L₀ L₁ L₀' L₁' : Canon.Link}
    {T : Canon.LinkCobordism L₀ L₁} {T' : Canon.LinkCobordism L₀' L₁'} {p : SpaceTime}
    (h : ∀ᶠ z in 𝓝 p, z ∈ T'.carrier ↔ z ∈ T.carrier) (hp : T.IsNondegenerateCriticalPoint p) :
    T'.IsNondegenerateCriticalPoint p := by
  obtain ⟨hc, ht, f, hf, hf0, hinj, hmem, hhess⟩ := hp
  refine ⟨⟨h.self_of_nhds.2 hc.1, ?_⟩, ht, f, hf, hf0, hinj, ?_, hhess⟩
  · rw [tangentSpan_congr (nhdsWithin_eq_iff_eventuallyEq.2 (eventuallyEq_set.2 h))]
    exact hc.2
  · filter_upwards [hmem, hf.continuousAt.preimage_mem_nhds (hf0.symm ▸ h)] with y hy hy'
    exact hy'.2 hy

variable {X Y : DrawnLink} {E : Knot.LinkCobordism X.link Y.link} {V : Set (ℝ × ℝ)} {z₀ : ℝ}

/-- **A flat cobordism in Morse position retimed over a fine grid.** -/
theorem IsFlatMorse.exists_gridRetimed (hE : IsFlatMorse E V z₀) {r δ η : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hη : 0 < η) (hΦ : ContDiff ℝ ∞ Φ)
    (hΦ01 : ∀ τ, Φ τ ∈ Icc (0 : ℝ) 1) (hΦ0 : ∀ τ ∉ Ioo (η / 4) (1 - η / 4), Φ τ = 0)
    (hw : ContDiff ℝ ∞ w) (hw01 : ∀ a, w a ∈ Icc (0 : ℝ) 1)
    (hw1 : ∀ a, 0 ≤ a → a ≤ r ^ 2 / 4 → w a = 1)
    (hP : ∀ p, p ∈ P ↔ E.toSlab.IsCriticalPoint p)
    (hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 2 * δ < |p.2 - q.2|) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ idx : SpaceTime → ℕ, (∀ p ∈ P, p.2 * N = idx p + 2 / 3) →
      ∃ S : Knot.LinkCobordism X.link Y.link, E.IsotopicB S ∧ IsFlatOver S V z₀ ∧
        (∀ τ ∈ Icc (0 : ℝ) 1, ∀ x, τ + Φ τ * (gridLevel N P idx w x τ - τ) ∈ Icc (0 : ℝ) 1 ∧
          ((x, τ) ∈ S.carrier ↔
            (x, τ + Φ τ * (gridLevel N P idx w x τ - τ)) ∈ E.carrier)) ∧
        (∀ p, S.toSlab.IsCriticalPoint p → E.toSlab.IsCriticalPoint p) ∧
        (∀ p ∈ P, S.toSlab.IsNondegenerateCriticalPoint p) ∧
        ∀ Z : Set (ℝ × ℝ), Z ∩ V ⊆ closure (planeProj '' X.link.carrier \ V) →
          ∃ f g, IsRelHomeomorph (pieceRim Z) (flatShadow S V) (flatShadow E V) f g := by
  set T := E.toSlab with hT
  have hflat := hE.toIsFlatOver
  -- space
  obtain ⟨M, hM, hTM⟩ := (T.isCompact.image continuous_fst).isBounded.subset_ball_lt 0
    (0 : EuclideanSpace ℝ (Fin 3))
  have hTM' : ∀ z ∈ T.carrier, ‖z.1‖ < M := fun z hz =>
    mem_ball_zero_iff.1 (hTM (mem_image_of_mem _ hz))
  let B : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) := ⟨M + 1, M + 2, by linarith, by linarith⟩
  -- the columns of what only rests
  set C : Set (EuclideanSpace ℝ (Fin 3)) := closure {x ∈ X.link.carrier | planeProj x ∉ V}
  have hcol : ∀ x ∈ C, ∀ τ ∈ Icc (0 : ℝ) 1, ((x, τ) : SpaceTime) ∈ T.carrier := fun x hx τ hτ =>
    closure_minimal (s := {x ∈ X.link.carrier | planeProj x ∉ V})
      (t := (fun y => ((y, τ) : SpaceTime)) ⁻¹' T.carrier)
      (fun y hy => ⟨(hflat.rest τ hτ y hy.2).2 hy.1, hτ⟩)
      (T.isCompact.isClosed.preimage (by fun_prop)) hx
  have hAT : ∀ z ∈ C ×ˢ (univ : Set ℝ), z.2 ∈ Ioo (0 : ℝ) 1 →
      z ∈ T.carrier ∧ ((0, 1) : SpaceTime) ∈ tangentSpan T.carrier z := fun z hz hzt =>
    ⟨hcol z.1 hz.1 z.2 (Ioo_subset_Icc_self hzt),
      mem_tangentSpan_of_hasDerivWithinAt (A := Icc (0 : ℝ) 1)
        (γ := fun t => ((z.1, t) : SpaceTime))
        ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)).hasDerivWithinAt
        (uniqueDiffOn_Icc one_pos z.2 (Ioo_subset_Icc_self hzt)).accPt fun t ht =>
          hcol z.1 hz.1 t ht⟩
  obtain ⟨Nb, hfield⟩ := exists_gridField T hP (isClosed_closure.prod isClosed_univ) hAT hη
    (a := r ^ 2 / 4) (by positivity) hδ hTM' hM hsep
  obtain ⟨CB, hCB⟩ := (B.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (B.contDiff.continuous_fderiv (n := ∞) (by simp))
  have hWt : ∀ p : SpaceTime,
      ContDiff ℝ ∞ fun y => w (distSq (planeProj p.1) y) := fun p => hw.comp (contDiff_distSq _)
  choose CW hCW using fun p : SpaceTime =>
    (ProperSpace.isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) (M + 2))
      |>.exists_bound_of_continuousOn ((hWt p).continuous_fderiv (n := ∞) (by simp)).continuousOn
  set D : ℝ := (P.card + 1) * |CB| + ∑ p ∈ P, |CW p| with hD
  have hD0 : 0 ≤ D := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt
    (D * |Nb| + (P.card + 4) * (8 / η + 8 / δ))
  refine ⟨N₀, fun N hN idx hidx => ?_⟩
  have hNR : D * |Nb| + (P.card + 4) * (8 / η + 8 / δ) < N :=
    hN₀.trans_le (Nat.cast_le.2 hN)
  have hNpos : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hNR
  have hN0 : 0 < N := Nat.cast_pos.1 hNpos
  obtain ⟨hNη, hNδ, hNV⟩ : (P.card + 4 : ℝ) / N ≤ η / 8 ∧ (P.card + 4 : ℝ) / N ≤ δ / 8 ∧
      D / N * |Nb| < 1 := by
    have h₁ : 0 ≤ D * |Nb| := by positivity
    have h₂ : 0 ≤ 8 / η := by positivity
    have h₃ : 0 ≤ 8 / δ := by positivity
    refine ⟨?_, ?_, ?_⟩
    · rw [div_le_iff₀ hNpos]
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left
        (show (P.card + 4 : ℝ) * (8 / η) ≤ N by
          nlinarith [(P.card.cast_nonneg : (0 : ℝ) ≤ P.card)]) (by positivity : 0 ≤ η / 8))
      field_simp
    · rw [div_le_iff₀ hNpos]
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left
        (show (P.card + 4 : ℝ) * (8 / δ) ≤ N by
          nlinarith [(P.card.cast_nonneg : (0 : ℝ) ≤ P.card)]) (by positivity : 0 ≤ δ / 8))
      field_simp
    · rw [div_mul_eq_mul_div, div_lt_one hNpos]
      nlinarith [(P.card.cast_nonneg : (0 : ℝ) ≤ P.card)]
  have hone : ∀ p ∈ P, ∀ τ : ℝ, |τ - p.2| ≤ δ → ∀ q ∈ P, q ≠ p → tent N (idx q) τ = 0 :=
    fun p hp τ hτ q hq hqp => tent_eq_zero_of_far hN0 (hidx q hq) (by
      have : (3 : ℝ) / N ≤ δ / 8 :=
        (div_le_div_of_nonneg_right (by linarith [(P.card.cast_nonneg : (0 : ℝ) ≤ P.card)])
          hNpos.le).trans hNδ
      linarith [abs_sub_le q.2 τ p.2, hsep q hq p hp hqp, abs_sub_comm q.2 τ])
  -- the displacement
  set θ : SpaceTime → ℝ := fun z =>
    B z.1 * (Φ z.2 * (gridLevel N P idx w z.1 z.2 - z.2)) with hθdef
  have hθ : ContDiff ℝ ∞ θ := (B.contDiff.comp contDiff_fst).mul
    ((hΦ.comp contDiff_snd).mul ((contDiff_gridLevel hw).sub contDiff_snd))
  have hsupp : ∀ z, θ z ≠ 0 → z.2 ∈ Ioo (η / 4) (1 - η / 4) ∧ ‖z.1‖ ≤ M + 2 := fun z hz => by
    refine ⟨by_contra fun h => hz (by simp [θ, hΦ0 z.2 h]), le_of_not_gt fun h => hz ?_⟩
    simp [θ, B.zero_of_le_dist (show M + 2 ≤ dist z.1 0 by simpa using h.le)]
  have hθc : HasCompactSupport θ := HasCompactSupport.intro
    ((ProperSpace.isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) (M + 2)).prod
      (isCompact_Icc (a := η / 4) (b := 1 - η / 4))) fun z hz => by_contra fun h =>
    hz ⟨mem_closedBall_zero_iff.2 (hsupp z h).2, Ioo_subset_Icc_self (hsupp z h).1⟩
  have hΦI : ∀ τ, Φ τ ≠ 0 → τ ∈ Icc (0 : ℝ) 1 := fun τ h => by
    have := by_contra fun h' => h (hΦ0 τ h')
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hsmall' : ∀ x τ, |Φ τ * (gridLevel N P idx w x τ - τ)| ≤ (P.card + 4 : ℝ) / N :=
      fun x τ => by
    by_cases h : Φ τ = 0
    · simp only [h, zero_mul, abs_zero]
      positivity
    rw [abs_mul, abs_of_nonneg (hΦ01 τ).1]
    exact ((mul_le_of_le_one_left (abs_nonneg _) (hΦ01 τ).2).trans
      (abs_gridLevel_sub_le hN0 hw01 x (hΦI τ h))).trans
        (div_le_div_of_nonneg_right (by linarith) hNpos.le)
  have hθsmall : ∀ z, ∀ s ∈ Icc (0 : ℝ) 1, |s * θ z| ≤ (P.card + 4 : ℝ) / N := fun z s hs => by
    rw [abs_mul, abs_of_nonneg hs.1]
    refine (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans ?_
    rw [abs_mul, abs_of_nonneg B.nonneg]
    exact (mul_le_of_le_one_left (abs_nonneg _) B.le_one).trans (hsmall' _ _)
  -- near the time of a marked point, inside its column, the level is the time
  have hself : ∀ p ∈ P, ∀ z : SpaceTime, ∀ l ∈ Icc (0 : ℝ) 1,
      distSq (planeProj p.1) z.1 ≤ r ^ 2 / 4 → |z.2 - p.2| ≤ δ →
      |z.2 + l * θ z - p.2| < 1 / (16 * N) → θ z = 0 := fun p hp z l hl hd ht hlt => by
    by_contra hθz
    refine hθz ?_
    have := gridLevel_eq_self hN0 (hidx p hp) (x := z.1) (w := w)
      (hw1 _ (distSq_nonneg _ _) hd) (hone p hp z.2 ht)
      (hΦI _ fun h => hθz (by simp [θ, h])) (l := l * (B z.1 * Φ z.2))
      ⟨mul_nonneg hl.1 (mul_nonneg B.nonneg (hΦ01 _).1),
        mul_le_one₀ hl.2 (mul_nonneg B.nonneg (hΦ01 _).1)
          (mul_le_one₀ B.le_one (hΦ01 _).1 (hΦ01 _).2)⟩ (by simpa [θ, mul_assoc] using hlt)
    simp [θ, this]
  obtain ⟨W, hW, hWc, hWt', hWe, hWA, hWu, hWb⟩ :=
    hfield (1 / (16 * N)) (by positivity)
  have hWunit : ∀ z, θ z ≠ 0 → ∀ s ∈ Icc (0 : ℝ) 1, (W (z.1, z.2 + s * θ z)).2 = 1 :=
      fun z hz s hs => by
    obtain ⟨hzt, hzn⟩ := hsupp z hz
    obtain ⟨h₁, h₂⟩ := abs_le.1 ((hθsmall z s hs).trans hNη)
    refine hWu _ hzn ⟨by show η / 8 ≤ z.2 + s * θ z; linarith [hzt.1],
      by show z.2 + s * θ z ≤ 1 - η / 8; linarith [hzt.2]⟩ fun p hp hd => ?_
    by_contra! ht
    refine hz (hself p hp z s hs hd.le ?_ ht)
    have hN1 : 1 / (16 * N : ℝ) ≤ (P.card + 4 : ℝ) / N := by
      rw [div_le_div_iff₀ (by positivity) hNpos]
      nlinarith [(P.card.cast_nonneg : (0 : ℝ) ≤ P.card)]
    obtain ⟨h₃, h₄⟩ := abs_le.1 ((hθsmall z s hs).trans hNδ)
    obtain ⟨h₅, h₆⟩ := abs_lt.1 ht
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hWsmall : ∀ z, ∀ s ∈ Icc (0 : ℝ) 1,
      s * fderiv ℝ θ z ((W (z.1, z.2 + s * θ z)).1, 0) < 1 := fun z s hs => by
    by_cases hfar : ∀ p ∈ P, distSq (planeProj p.1) z.1 < r ^ 2 / 4 →
        |z.2 + s * θ z - p.2| < δ / 2 → M + 1 / 2 ≤ ‖z.1‖
    · have hv := (hWb (z.1, z.2 + s * θ z) hfar).trans (le_abs_self Nb)
      by_cases hΦz : Φ z.2 = 0
      · have h0 : fderiv ℝ θ z ((W (z.1, z.2 + s * θ z)).1, 0) = 0 := by
          rw [hθdef, fderiv_displacement B.contDiff hΦ hw, hΦz, zero_mul]
        simp [h0]
      refine lt_of_le_of_lt (le_abs_self _) (lt_of_le_of_lt ?_ hNV)
      rw [abs_mul, abs_of_nonneg hs.1]
      refine (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans
        ((abs_fderiv_displacement_le B.contDiff (fun x => ⟨B.nonneg, B.le_one⟩) hΦ hw hw01 hN0
          (hΦ01 _) (hΦI _ hΦz) _ ((hCB z.1).trans (le_abs_self CB))
          (CW := fun p => |CW p|) (fun p => abs_nonneg _) fun hBz p _ =>
            (hCW p z.1 (mem_closedBall_zero_iff.2 (le_of_not_gt fun h => hBz (B.zero_of_le_dist
              (show M + 2 ≤ dist z.1 0 by simpa using h.le))))).trans (le_abs_self _)).trans ?_)
      exact mul_le_mul_of_nonneg_left hv (by positivity)
    · push Not at hfar
      obtain ⟨p, hp, hd, ht, hn⟩ := hfar
      have h0 : fderiv ℝ θ z ((W (z.1, z.2 + s * θ z)).1, 0) = 0 := by
        rw [hθdef, fderiv_displacement B.contDiff hΦ hw, Finset.sum_eq_zero fun q hq => ?_]
        · have hB1 : fderiv ℝ B z.1 = 0 := by
            rw [Filter.EventuallyEq.fderiv_eq (f := fun _ => (1 : ℝ)) ?_, fderiv_const_apply]
            filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
              (show z.1 ∈ {y : EuclideanSpace ℝ (Fin 3) | ‖y‖ < M + 1} from by
                show ‖z.1‖ < M + 1
                linarith)] with y hy
            exact B.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (le_of_lt hy))
          simp [hB1]
        rcases eq_or_ne q p with rfl | hqp
        · rw [Filter.EventuallyEq.fderiv_eq (f := fun _ => (1 : ℝ)) ?_, fderiv_const_apply]
          · simp
          filter_upwards [(isOpen_lt (contDiff_distSq (planeProj q.1)).continuous
            continuous_const).mem_nhds hd] with y hy
          exact hw1 _ (distSq_nonneg _ _) (le_of_lt hy)
        · obtain ⟨h₃, h₄⟩ := abs_le.1 ((hθsmall z s hs).trans hNδ)
          obtain ⟨h₅, h₆⟩ := abs_lt.1 ht
          rw [hone p hp z.2 (abs_le.2 ⟨by linarith, by linarith⟩) q hq hqp, zero_mul]
      simp [h0]
  -- the isotopy
  obtain ⟨F, hF, hF', hF0, hF2, hFfix, hFup, hFimg⟩ :=
    exists_retimed_fixing T hW hWc hWt' hWe hθ hθc hWunit hWsmall
  have hwin : IsWindowIsotopy (η / 8) (1 - η / 8) F :=
    ⟨hF, hF', hF0, hF2, fun s z hz => hFfix s z (by_contra fun h => hz
      ⟨by linarith [(hsupp z h).1.1], by linarith [(hsupp z h).1.2]⟩)⟩
  obtain ⟨Ψ, hΨ⟩ := hwin.exists_map (L₀ := X.link.toPeriodOne) (L₁ := Y.link.toPeriodOne)
    (by linarith) (by linarith)
  obtain ⟨hcar, -, hrel, -, -⟩ := hΨ T
  obtain ⟨S, hiso, hS⟩ := E.exists_isotopicB_toSlab_eq hrel
  have hcar' : S.toSlab.carrier = F 1 '' T.carrier := by rw [hS]; exact hcar
  have hlevI : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x,
      τ + Φ τ * (gridLevel N P idx w x τ - τ) ∈ Icc (0 : ℝ) 1 := fun τ hτ x => by
    by_cases h : Φ τ = 0
    · simpa [h] using hτ
    have h1 := by_contra fun h' => h (hΦ0 τ h')
    obtain ⟨h2, h3⟩ := abs_le.1 ((hsmall' x τ).trans hNη)
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hmemS : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x, (x, τ) ∈ S.carrier ↔
      (x, τ + Φ τ * (gridLevel N P idx w x τ - τ)) ∈ E.carrier := fun τ hτ x => by
    have key : (x, τ) ∈ S.toSlab.carrier ↔
        (x, τ + Φ τ * (gridLevel N P idx w x τ - τ)) ∈ T.carrier := by
      rw [hcar', hFimg, mem_ofPred_eq]
      by_cases hx : x ∈ Prod.fst '' T.carrier
      · simp [θ, B.one_of_mem_closedBall (x := x) (mem_closedBall_zero_iff.2
          ((mem_ball_zero_iff.1 (hTM hx)).le.trans (by show M ≤ M + 1; linarith)))]
      · exact iff_of_false (fun h => hx ⟨_, h, rfl⟩) fun h => hx ⟨_, h, rfl⟩
    exact ⟨fun h => (key.1 ⟨h, hτ⟩).1, fun h => (key.2 ⟨h, hlevI τ hτ x⟩).1⟩
  have hflatS : IsFlatOver S V z₀ :=
    ⟨fun τ hτ x hx => (hmemS τ hτ x).trans (hflat.rest _ (hlevI τ hτ x) x hx),
      fun τ hτ x hx h => hflat.height _ (hlevI τ hτ x) x hx ((hmemS τ hτ x).1 h)⟩
  -- near a critical point nothing changes
  have hθ0 : ∀ p ∈ P, ∀ᶠ z in 𝓝 p, θ z = 0 := fun p hp => by
    filter_upwards [(isOpen_cutColumn M p (r ^ 2 / 4) (min δ (1 / (16 * N)))).mem_nhds
      ⟨by simpa [distSq, planeProj] using (by positivity : 0 < r ^ 2 / 4),
        by simp [hδ, hNpos], hTM' p ((hP p).1 hp).1⟩] with z hz
    exact hself p hp z 0 ⟨le_rfl, zero_le_one⟩ hz.1.le (hz.2.1.le.trans (min_le_left _ _))
      (by simpa using hz.2.1.trans_le (min_le_right _ _))
  refine ⟨S, hiso, hflatS, fun τ hτ x => ⟨hlevI τ hτ x, hmemS τ hτ x⟩, fun p hp => ?_,
    fun p hp => ?_, fun Z hZ => ?_⟩
  · have h := hp.of_image ((contDiff_apply_one hF).differentiable (by simp))
      ((contDiff_symm_apply_one hF').differentiable (by simp)) (hF2 1) hcar'
    have hfix := hFfix 1 _ ((hθ0 _ ((hP _).2 h)).self_of_nhds)
    rw [Equiv.apply_symm_apply] at hfix
    rwa [← hfix] at h
  · refine isNondegenerateCriticalPoint_of_eventually ?_ (hE.critical p ((hP p).1 hp)).2
    filter_upwards [hθ0 p hp] with z hz
    rw [hcar', hFimg, mem_ofPred_eq, hz, add_zero]
  · exact exists_isRelHomeomorph_image hflatS hflat (F 1) (contDiff_apply_one hF).continuous
      (contDiff_symm_apply_one hF').continuous (hF2 1) hcar'
      (fun z hz => hFfix 1 z (by_contra fun h => by
        rcases hz with hz | hz <;> linarith [(hsupp z h).1.1, (hsupp z h).1.2]))
      (fun x hx τ => hFup 1 (x, τ) fun u _ => hWA _ ⟨hx, trivial⟩) hZ

end FloerLinks.EventValues

end
