/-
The piece of a non-separating cut pushed into the column.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.ColumnPlace
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.FigureCut
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.RadialPush
import Canon.Lemmas.RibbonGraph.InManifoldFigure
import Canon.Lemmas.RibbonGraph.InManifoldMap
import Canon.Other.Proofs.Skein.RibbonDrawing
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The piece pushed into the column

The balls of a non-separating cut show the coupons with radial legs.  Changes of their radii push
the two coupons into the column across the sphere, that of the first ball below and that of the
second above, and keep the legs on their rays.  The pushed graph is embedded by the map of the
exterior.

## Main definitions

* `DGGPR.SphereSum.legPiece`: radial legs in a ball of radius four.
* `DGGPR.SphereSum.IsBallPush`, `DGGPR.SphereSum.IsColumnPush`: the pushes.

## Main results

* `DGGPR.SphereSum.IsBallPush.pushStrand_image_legs`,
  `DGGPR.SphereSum.IsBallPush.isSameCoupon_square`: what a push does to the figure of a row.
* `DGGPR.SphereSum.exists_columnPush`: the pushes exist, for all coupons at once.
* `DGGPR.SphereSum.IsSelfFigureCut.strands_push`: the legs that are left.
* `DGGPR.SphereSum.IsSelfFigureCut.coupons_push`: the coupons in the column.
* `DGGPR.SphereSum.IsSelfFigureCut.injOn_push`: the exterior embeds the pushed graph.
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Metric Function Filter RibbonGraphB DGGPR.Spanning
open Canon.Skein (flatCoupon)
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace DGGPR.SphereSum

universe v u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {C : Type u} {N : Type} [TopologicalSpace N] [ChartedSpace E3 N]

/-- Radial legs in the ball of radius four of the chart `φ`, from the radius `a` on: the rays
through the points `u j`, directed along them by the signs `σ j`, with normals on the side of
`w`. -/
def legPiece {n : ℕ} (φ : EuclideanSpace ℝ (Fin 3) → N) (u : Fin n → EuclideanSpace ℝ (Fin 3))
    (σ : Fin n → ℝ) (w : EuclideanSpace ℝ (Fin 3)) (κ : Fin n → C) (a : ℝ) :
    Set (Σ x : N, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) :=
  {z | ∃ (j : Fin n) (s ρ b l : ℝ), 0 < s ∧ 0 < ρ ∧ 0 < b ∧ ‖s • u j‖ ∈ Icc a 4 ∧
    z = ⟨φ (s • u j), mfderiv (𝓡 3) (𝓡 3) φ (s • u j) ((ρ * σ j) • u j),
      mfderiv (𝓡 3) (𝓡 3) φ (s • u j) (b • w + l • u j), κ j⟩}

/-- In the ball of radius four of `φ` the map `D` is a change of radius that carries the radii
`coneRadius (1/8)` and `coneRadius (1/4)` to `a` and `b` and keeps the radius four. -/
def IsBallPush (φ : EuclideanSpace ℝ (Fin 3) → N) (D : N → N) (a b : ℝ) : Prop :=
  ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ t, 0 < deriv f t) ∧ f (coneRadius (1 / 8)) = a ∧
    f (coneRadius (1 / 4)) = b ∧ f 4 = 4 ∧
    ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 4,
      D ∘ φ =ᶠ[𝓝 v] φ ∘ fun x => (f ‖x‖ / ‖x‖) • x

/-- A push of the piece into the column of height `k`: it rests off two smaller balls and carries
the coupon of the first ball to the heights `[1/5, 2/5]`, that of the second to `[3/5, 4/5]`. -/
structure IsColumnPush (φ₁ φ₂ : EuclideanSpace ℝ (Fin 3) → N) (k : ℝ → ℝ) (D : N → N) : Prop where
  /-- Off two smaller balls nothing moves. -/
  rest : ∀ y ∉ φ₁ '' closedBall 0 (7 / 2) ∪ φ₂ '' closedBall 0 (7 / 2), D =ᶠ[𝓝 y] id
  /-- The first ball. -/
  ball₁ : IsBallPush φ₁ D (heightRadius (k (2 / 5))) (heightRadius (k (1 / 5)))
  /-- The second ball, through the turn. -/
  ball₂ : IsBallPush φ₂ D (4 / heightRadius (k (3 / 5))) (4 / heightRadius (k (4 / 5)))

private theorem coneRadius_eighth_pos : 0 < coneRadius (1 / 8) :=
  coneRadius_pos ⟨by norm_num, by norm_num⟩

private theorem coneRadius_eighth_lt : coneRadius (1 / 8) < coneRadius (1 / 4) :=
  strictMonoOn_coneRadius ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)

private theorem four_div_heightRadius_mem (y : ℝ) : 4 / heightRadius y ∈ Ioo (4 / 3 : ℝ) 2 := by
  obtain ⟨h1, h2⟩ := heightRadius_mem y
  constructor
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_iff₀ (by linarith)]; linarith

/-- **The pushes exist**, independently of the coupons. -/
theorem exists_columnPush {M Y : BordismB.ClosedOrientedManifold 3} {φ₁ φ₂ : E3 → Y.carrier}
    {e : Y.carrier → M.carrier} (h : IsSelfJoined M.toOther Y.toOther φ₁ φ₂ e) {n : ℕ}
    {f k : ℝ → ℝ} (hp : IsColumnProfile n f k) :
    ∃ D : Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y.carrier,
      Y.orientation.Preserves Y.orientation D ∧ IsColumnPush φ₁ φ₂ k D := by
  set l := coneRadius (1 / 8) / 2 with hl
  have hc := coneRadius_eighth_pos
  have hc1 : coneRadius (1 / 4) < 1 := coneRadius_quarter_lt_one
  have hcc := coneRadius_eighth_lt
  obtain ⟨g₁, hg₁, hg₁', hfix₁, hv₁⟩ := exists_radiusProfile
    (a' := heightRadius (k (2 / 5))) (b' := heightRadius (k (1 / 5))) (r := 7 / 2)
    (show l < coneRadius (1 / 8) by rw [hl]; linarith) hcc (by linarith)
    (by linarith [(heightRadius_mem (k (2 / 5))).1]) (hp.heightRadius_lt_iff.2 (by norm_num))
    (by linarith [(heightRadius_mem (k (1 / 5))).2])
  obtain ⟨g₂, hg₂, hg₂', hfix₂, hv₂⟩ := exists_radiusProfile
    (a' := 4 / heightRadius (k (3 / 5))) (b' := 4 / heightRadius (k (4 / 5))) (r := 7 / 2)
    (show l < coneRadius (1 / 8) by rw [hl]; linarith) hcc (by linarith)
    (by linarith [(four_div_heightRadius_mem (k (3 / 5))).1])
    (div_lt_div_of_pos_left four_pos (by linarith [(heightRadius_mem (k (4 / 5))).1])
      (hp.heightRadius_lt_iff.2 (by norm_num)))
    (by linarith [(four_div_heightRadius_mem (k (4 / 5))).2])
  obtain ⟨D, hD, hrest, -, hgerm⟩ := exists_radialPush h.isLocalDiffeomorph.1 h.injective.1
    h.isLocalDiffeomorph.2 h.injective.2 h.disjoint (show 0 < l by positivity)
    (show (7 / 2 : ℝ) < 4 by norm_num) hg₁ hg₁' hfix₁ hg₂ hg₂' hfix₂
  -- up to the sphere of radius four
  have key : ∀ (φ : E3 → Y.carrier) (g : ℝ → ℝ), IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ →
      (∀ t ∉ Ioo l (7 / 2), g t = t) →
      (∀ v ∈ closedBall (0 : E3) 4, 7 / 2 < ‖v‖ →
        φ v ∉ φ₁ '' closedBall 0 (7 / 2) ∪ φ₂ '' closedBall 0 (7 / 2)) →
      (∀ v ∈ ball (0 : E3) 4, D ∘ φ =ᶠ[𝓝 v] φ ∘ fun x => (g ‖x‖ / ‖x‖) • x) →
      ∀ v ∈ closedBall (0 : E3) 4, D ∘ φ =ᶠ[𝓝 v] φ ∘ fun x => (g ‖x‖ / ‖x‖) • x :=
    fun φ g hφ hg hout hin v hv => by
      by_cases hv4 : ‖v‖ < 4
      · exact hin v (mem_ball_zero_iff.2 hv4)
      have h1 : D ∘ φ =ᶠ[𝓝 v] φ := (hrest _ (hout v hv (by linarith))).comp_tendsto
        hφ.contMDiff.continuous.continuousAt
      refine h1.trans ?_
      filter_upwards [(isOpen_lt (continuous_const (y := (7 / 2 : ℝ))) continuous_norm).mem_nhds
        (show (7 / 2 : ℝ) < ‖v‖ by linarith)] with z (hz : 7 / 2 < ‖z‖)
      rw [comp_apply, hg _ fun h' => by linarith [h'.2], div_self (by linarith : (‖z‖ : ℝ) ≠ 0),
        one_smul]
  have h74 : closedBall (0 : E3) (7 / 2) ⊆ closedBall 0 4 :=
    closedBall_subset_closedBall (by norm_num)
  refine ⟨D, (Manifold.Orientation.preserves_toOther_iff _ _ _).1 hD,
    ⟨hrest, ⟨g₁, hg₁, hg₁', ?_, ?_, hfix₁ 4 fun h' => by linarith [h'.2], ?_⟩,
      ⟨g₂, hg₂, hg₂', ?_, ?_, hfix₂ 4 fun h' => by linarith [h'.2], ?_⟩⟩⟩
  · rw [hv₁ _ (left_mem_Icc.2 hcc.le)]; ring
  · rw [hv₁ _ (right_mem_Icc.2 hcc.le), div_mul_cancel₀ _ (sub_pos.2 hcc).ne']; ring
  · refine key φ₁ g₁ h.isLocalDiffeomorph.1 hfix₁ (fun v hv h7 hm => ?_) fun v hv => (hgerm v hv).1
    rcases hm with ⟨w, hw, he⟩ | hm
    · rw [h.injective.1 he] at hw
      linarith [mem_closedBall_zero_iff.1 hw]
    · exact disjoint_left.1 h.disjoint (mem_image_of_mem _ hv) (image_mono h74 hm)
  · rw [hv₂ _ (left_mem_Icc.2 hcc.le)]; ring
  · rw [hv₂ _ (right_mem_Icc.2 hcc.le), div_mul_cancel₀ _ (sub_pos.2 hcc).ne']; ring
  · refine key φ₂ g₂ h.isLocalDiffeomorph.2 hfix₂ (fun v hv h7 hm => ?_) fun v hv => (hgerm v hv).2
    rcases hm with hm | ⟨w, hw, he⟩
    · exact disjoint_left.1 h.disjoint (image_mono h74 hm) (mem_image_of_mem _ hv)
    · rw [h.injective.2 he] at hw
      linarith [mem_closedBall_zero_iff.1 hw]

/-- A point of a strand where a map rests is not moved. -/
theorem pushStrand_of_eventuallyEq {D : N → N}
    {z : Σ x : N, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C} (h : D =ᶠ[𝓝 z.1] id) :
    pushStrand D z = z := by
  obtain ⟨x, τ, ν, c⟩ := z
  have hd : ∀ a : E3, (mfderiv (𝓡 3) (𝓡 3) D x a : E3) = a := fun a => by
    rw [h.mfderiv_eq, mfderiv_id]
    rfl
  exact RibbonGraphB.sigma_tangent_ext h.self_of_nhds
    (Prod.ext (hd τ) (Prod.ext (hd ν) rfl))

variable {n : ℕ} {φ : E3 → N} {u : Fin n → E3} {σ : Fin n → ℝ} {w : E3} {κ : Fin n → C}

/-- The legs from a larger radius are those outside its ball. -/
private theorem legPiece_eq_sep (hi : Injective φ) {a b : ℝ} (hab : a ≤ b) :
    legPiece φ u σ w κ b = {z ∈ legPiece φ u σ w κ a | z.1 ∉ φ '' ball 0 b} := by
  ext z
  constructor
  · rintro ⟨j, s, ρ, c, l, hs, hρ, hc, hn, rfl⟩
    refine ⟨⟨j, s, ρ, c, l, hs, hρ, hc, ⟨hab.trans hn.1, hn.2⟩, rfl⟩, ?_⟩
    rintro ⟨v, hv, he⟩
    rw [hi he] at hv
    linarith [mem_ball_zero_iff.1 hv, hn.1]
  · rintro ⟨⟨j, s, ρ, c, l, hs, hρ, hc, hn, rfl⟩, hm⟩
    exact ⟨j, s, ρ, c, l, hs, hρ, hc,
      ⟨not_lt.1 fun hlt => hm ⟨_, mem_ball_zero_iff.2 hlt, rfl⟩, hn.2⟩, rfl⟩

/-- **A push keeps the legs on their rays.** -/
private theorem pushStrand_image_legPiece (hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ)
    {D : N → N} (hD : MDifferentiable (𝓡 3) (𝓡 3) D) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf' : ∀ t, 0 < deriv f t) (hu : ∀ j, u j ≠ 0) (hw : ∀ j, ⟪u j, w⟫ = 0) {a : ℝ} (ha : 0 < a)
    (ha4 : a ≤ 4) (hfa : 0 < f a) (hf4 : f 4 = 4)
    (hgerm : ∀ v ∈ closedBall (0 : E3) 4, D ∘ φ =ᶠ[𝓝 v] φ ∘ fun x => (f ‖x‖ / ‖x‖) • x) :
    pushStrand D '' legPiece φ u σ w κ a = legPiece φ u σ w κ (f a) := by
  have hm := strictMono_of_deriv_pos hf'
  -- one element
  have key : ∀ (j : Fin n) (s ρ b l : ℝ), 0 < s → ‖s • u j‖ ∈ Icc a 4 →
      let r := ‖s • u j‖
      pushStrand D (⟨φ (s • u j), mfderiv (𝓡 3) (𝓡 3) φ (s • u j) ((ρ * σ j) • u j),
          mfderiv (𝓡 3) (𝓡 3) φ (s • u j) (b • w + l • u j), κ j⟩ :
            Σ x : N, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) =
        ⟨φ (((f r / r) * s) • u j),
          mfderiv (𝓡 3) (𝓡 3) φ (((f r / r) * s) • u j) (((ρ * deriv f r) * σ j) • u j),
          mfderiv (𝓡 3) (𝓡 3) φ (((f r / r) * s) • u j)
            ((b * (f r / r)) • w + (l * deriv f r) • u j), κ j⟩ := by
    intro j s ρ b l hs hn r
    set v := s • u j with hv
    have hv0 : v ≠ 0 := smul_ne_zero hs.ne' (hu j)
    have hv4 : v ∈ closedBall (0 : E3) 4 := mem_closedBall_zero_iff.2 hn.2
    set P : E3 → E3 := fun x => (f ‖x‖ / ‖x‖) • x
    have hP := differentiableAt_radial hv0 (hf.differentiable (by simp) ‖v‖)
    have hPv : P v = ((f r / r) * s) • u j := by
      show (f ‖v‖ / ‖v‖) • v = _
      rw [hv, smul_smul]
    have hPu : fderiv ℝ P v (u j) = deriv f r • u j := by
      have e : fderiv ℝ P v v = deriv f r • v :=
        fderiv_radial_self hv0 (hf.differentiable (by simp) ‖v‖)
      rw [hv, map_smul, ← hv, smul_comm] at e
      exact smul_right_injective E3 hs.ne' e
    have hPw : fderiv ℝ P v w = (f r / r) • w := fderiv_radial_of_inner_eq_zero hv0
      (hf.differentiable (by simp) ‖v‖) (by rw [hv, inner_smul_left, hw j]; simp)
    have hd : ∀ x : E3, (mfderiv (𝓡 3) (𝓡 3) D (φ v) (mfderiv (𝓡 3) (𝓡 3) φ v x) : E3) =
        mfderiv (𝓡 3) (𝓡 3) φ (P v) (fderiv ℝ P v x) := fun x => by
      have h1 : mfderiv (𝓡 3) (𝓡 3) (D ∘ φ) v = mfderiv (𝓡 3) (𝓡 3) (φ ∘ P) v :=
        (hgerm v hv4).mfderiv_eq
      rw [mfderiv_comp v (hD _) ((hφ v).mdifferentiableAt (by simp)),
        mfderiv_comp v ((hφ _).mdifferentiableAt (by simp)) hP.mdifferentiableAt,
        mfderiv_eq_fderiv] at h1
      exact DFunLike.congr_fun h1 x
    refine RibbonGraphB.sigma_tangent_ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl))
    · show D (φ v) = _
      rw [← hPv]
      exact (hgerm v hv4).self_of_nhds
    · show (mfderiv (𝓡 3) (𝓡 3) D (φ v) (mfderiv (𝓡 3) (𝓡 3) φ v _) : E3) = _
      rw [hd, map_smul, hPu, smul_smul, hPv, mul_right_comm]
    · show (mfderiv (𝓡 3) (𝓡 3) D (φ v) (mfderiv (𝓡 3) (𝓡 3) φ v _) : E3) = _
      rw [hd, map_add, map_smul, map_smul, hPu, hPw, smul_smul, smul_smul, hPv]
  ext z
  constructor
  · rintro ⟨_, ⟨j, s, ρ, b, l, hs, hρ, hb, hn, rfl⟩, rfl⟩
    set r := ‖s • u j‖ with hr
    have hr0 : 0 < r := ha.trans_le hn.1
    have hfr : 0 < f r := hfa.trans_le (hm.monotone hn.1)
    refine ⟨j, (f r / r) * s, ρ * deriv f r, b * (f r / r), l * deriv f r, by positivity,
      mul_pos hρ (hf' r), by positivity, ?_, key j s ρ b l hs hn⟩
    rw [← smul_smul, norm_smul, ← hr, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hr0.ne']
    exact ⟨hm.monotone hn.1, hf4 ▸ hm.monotone hn.2⟩
  · rintro ⟨j, s', ρ', b', l', hs', hρ', hb', hn', rfl⟩
    obtain ⟨r, hr, hfr⟩ :=
      intermediate_value_Icc ha4 hf.continuous.continuousOn ⟨hn'.1, hn'.2.trans hf4.ge⟩
    have hu0 : 0 < ‖u j‖ := norm_pos_iff.2 (hu j)
    have hr0 : 0 < r := ha.trans_le hr.1
    have hfr0 : 0 < f r := hfa.trans_le (hm.monotone hr.1)
    set s := r / ‖u j‖ with hsdef
    have hs : 0 < s := by positivity
    have hnr : ‖s • u j‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hs.le, hsdef, div_mul_cancel₀ _ hu0.ne']
    refine ⟨_, ⟨j, s, ρ' / deriv f r, b' / (f r / r), l' / deriv f r, hs,
      div_pos hρ' (hf' r), div_pos hb' (by positivity), hnr.symm ▸ hr, rfl⟩, ?_⟩
    rw [key j s _ _ _ hs (hnr.symm ▸ hr), hnr, div_mul_cancel₀ _ (hf' r).ne',
      div_mul_cancel₀ _ (hf' r).ne', div_mul_cancel₀ b' (by positivity : f r / r ≠ 0)]
    have hs's : f r / r * s = s' := by
      rw [hfr, norm_smul, Real.norm_of_nonneg hs'.le, hsdef]
      field_simp
    rw [hs's]

/-- The coordinates of the second ball, linearly. -/
def turnedPointL : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Skein.ofCoords3.comp ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((-((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).prod
      (-((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))))

/-- The linear coordinates of the second ball are the turned ones. -/
theorem turnedPoint_eq : turnedPoint = ⇑turnedPointL := rfl

/-- In both coordinates the leg through the place `x` has the length `√(1 + x ^ 2)`. -/
theorem norm_legPoint_ofCoords3 (x : ℝ) :
    ‖Skein.ofCoords3 (x, -1, 0)‖ = √(1 + x ^ 2) ∧ ‖turnedPointL (x, -1, 0)‖ = √(1 + x ^ 2) := by
  constructor <;>
    · simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, turnedPointL, Skein.ofCoords3_apply]
      ring_nf

/-- In both coordinates the legs are normal to the third axis. -/
theorem inner_legPoint_ofCoords3 (x : ℝ) :
    ⟪Skein.ofCoords3 (x, -1, 0), Skein.ofCoords3 (0, 0, 1)⟫ = 0 ∧
      ⟪turnedPointL (x, -1, 0), turnedPointL (0, 0, 1)⟫ = 0 := by
  simp [turnedPointL, Skein.ofCoords3_apply, PiLp.inner_apply, Fin.sum_univ_three]

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The image of the legs of a figure. -/
private theorem image_legFigure_fst {g : (ℝ × ℝ × ℝ) →L[ℝ] E3}
    (hg : ∀ x, ‖g (x, -1, 0)‖ = √(1 + x ^ 2)) (hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ)
    (row : List (C × Bool)) (hrow : row ≠ []) (out : Bool)
    (ψ : (if false = out then rowObj row else 𝟙_ C) ⟶ (if true = out then rowObj row else 𝟙_ C)) :
    (Figure.image (𝓡 3) (φ ∘ g) (legFigure row hrow out ψ)).1 =
      legPiece φ (fun j => g (legRay row.length j))
        (fun j => outward out * outward (row.get j).2) ((-outward out) • g (0, 0, 1))
        (fun j => (row.get j).1) (coneRadius (1 / 4)) := by
  have hd : ∀ p a : ℝ × ℝ × ℝ, (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (φ ∘ g) p a : E3) =
      mfderiv (𝓡 3) (𝓡 3) φ (g p) (g a) := fun p a => by
    rw [mfderiv_comp p ((hφ _).mdifferentiableAt (by simp)) g.differentiableAt.mdifferentiableAt,
      g.hasFDerivAt.hasMFDerivAt.mfderiv]
    rfl
  have hgu : ∀ (j : Fin row.length) (s : ℝ), 0 ≤ s →
      ‖s • g (legRay row.length j)‖ = s * √(1 + (legPlace row.length j - 1 / 2) ^ 2) :=
    fun j s hs => by rw [norm_smul, Real.norm_of_nonneg hs, legRay, hg]
  have hel : ∀ (j : Fin row.length) (s ρ a l : ℝ),
      (⟨(φ ∘ g) (s • legRay row.length j),
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (φ ∘ g) (s • legRay row.length j)
          ((outward out * outward (row.get j).2 * ρ) • legRay row.length j),
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (φ ∘ g) (s • legRay row.length j)
          ((-outward out * a) • ((0, 0, 1) : ℝ × ℝ × ℝ) + l • legRay row.length j),
        (row.get j).1⟩ : Σ x : N, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) =
      ⟨φ (s • g (legRay row.length j)),
        mfderiv (𝓡 3) (𝓡 3) φ (s • g (legRay row.length j))
          ((ρ * (outward out * outward (row.get j).2)) • g (legRay row.length j)),
        mfderiv (𝓡 3) (𝓡 3) φ (s • g (legRay row.length j))
          (a • ((-outward out) • g (0, 0, 1)) + l • g (legRay row.length j)), (row.get j).1⟩ :=
    fun j s ρ a l => by
    refine RibbonGraphB.sigma_tangent_ext (congrArg φ (map_smul g s _))
      (Prod.ext ?_ (Prod.ext ?_ rfl))
    · show (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (φ ∘ g) _ _ : E3) = _
      rw [hd, map_smul g s, map_smul g, mul_comm ρ]
    · show (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (φ ∘ g) _ _ : E3) = _
      rw [hd, map_smul g s, map_add g, map_smul g, map_smul g, smul_smul, mul_comm a]
  ext z
  constructor
  · rintro ⟨z₀, hz₀, rfl⟩
    obtain ⟨j, s, ρ, a, l, hρ, ha, hn, rfl⟩ := (mem_legFigure_fst_iff z₀).1 hz₀
    have hs : 0 < s := pos_of_mul_pos_left
      ((coneRadius_pos (t := 1 / 4) ⟨by norm_num, by norm_num⟩).trans_le hn.1) (Real.sqrt_nonneg _)
    exact ⟨j, s, ρ, a, l, hs, hρ, ha, hgu j s hs.le ▸ hn, hel j s ρ a l⟩
  · rintro ⟨j, s, ρ, a, l, hs, hρ, ha, hn, rfl⟩
    exact ⟨_, (mem_legFigure_fst_iff _).2 ⟨j, s, ρ, a, l, hρ, ha, hgu j s hs.le ▸ hn, rfl⟩,
      hel j s ρ a l⟩

/-- **A push shortens the legs of a ball**: those of the figure of a row are left beyond the
radius to which it carries their ends. -/
theorem IsBallPush.pushStrand_image_legs {g : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hg : ∀ x, ‖g (x, -1, 0)‖ = √(1 + x ^ 2)) (hperp : ∀ x, ⟪g (x, -1, 0), g (0, 0, 1)⟫ = 0)
    (hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ) (hi : Injective φ) {D : N → N}
    (hdiff : MDifferentiable (𝓡 3) (𝓡 3) D) {a b : ℝ} (hD : IsBallPush φ D a b)
    (hb : coneRadius (1 / 4) ≤ b) (row : List (C × Bool)) (hrow : row ≠ []) (out : Bool)
    (ψ : (if false = out then rowObj row else 𝟙_ C) ⟶ (if true = out then rowObj row else 𝟙_ C))
    {S : Set (Σ x : N, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C)}
    (hS : {z ∈ S | z.1 ∈ φ '' closedBall 0 4} =
      (Figure.image (𝓡 3) (φ ∘ g) (legFigure row hrow out ψ)).1) :
    pushStrand D '' {z ∈ S | z.1 ∈ φ '' closedBall 0 4} =
      {z ∈ S | z.1 ∈ φ '' closedBall 0 4 ∧ z.1 ∉ φ '' ball 0 b} := by
  obtain ⟨f, hf, hf', -, hfb, hf4, hgerm⟩ := hD
  have hc : 0 < coneRadius (1 / 4) := coneRadius_pos ⟨by norm_num, by norm_num⟩
  have hS' := hS.trans (image_legFigure_fst hg hφ row hrow out ψ)
  rw [hS', pushStrand_image_legPiece hφ hdiff hf hf'
    (fun j e0 => (Real.sqrt_pos.2 (show (0 : ℝ) < 1 + (legPlace row.length j - 1 / 2) ^ 2 by
      positivity)).ne' (by rw [← hg]; exact norm_eq_zero.2 e0))
    (fun j => by rw [inner_smul_right, legRay, hperp]; simp) hc
    (by linarith [coneRadius_quarter_lt_one]) (by linarith) hf4 hgerm, hfb,
    legPiece_eq_sep hi hb, ← hS']
  ext z
  exact and_assoc

/-- Two increasing functions with the same values at the ends of the unit interval differ by a
change of parameter. -/
private theorem exists_reparam {F G : ℝ → ℝ} (hF : ContinuousOn F (Icc 0 1))
    (hG : ContinuousOn G (Icc 0 1)) (hFm : StrictMonoOn F (Icc 0 1))
    (hGm : StrictMonoOn G (Icc 0 1)) (h0 : F 0 = G 0) (h1 : F 1 = G 1) :
    ∃ r : Icc (0 : ℝ) 1 ≃ₜ Icc (0 : ℝ) 1, (∀ t, G (r t) = F t) ∧ Monotone r ∧
      ∀ t, ((r t : ℝ) = 0 ↔ (t : ℝ) = 0) ∧ ((r t : ℝ) = 1 ↔ (t : ℝ) = 1) := by
  have him : F '' Icc 0 1 = G '' Icc 0 1 := by
    rw [hF.image_Icc_of_monotoneOn zero_le_one hFm.monotoneOn,
      hG.image_Icc_of_monotoneOn zero_le_one hGm.monotoneOn, h0, h1]
  let eF := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn F (Icc 0 1) hFm.injOn)
    (hF.domRestrict.subtype_mk fun t => mem_image_of_mem F t.2)
  let eG := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn G (Icc 0 1) hGm.injOn)
    (hG.domRestrict.subtype_mk fun t => mem_image_of_mem G t.2)
  let r := (eF.trans (Homeomorph.setCongr him)).trans eG.symm
  have hr : ∀ t, G (r t) = F t := fun t => by
    have : eG (r t) = Homeomorph.setCongr him (eF t) := eG.apply_symm_apply _
    exact congrArg Subtype.val this
  refine ⟨r, hr, fun a b hab => ?_, fun t => ⟨?_, ?_⟩⟩
  · exact (hGm.le_iff_le (r a).2 (r b).2).1 (by
      rw [hr, hr]; exact hFm.monotoneOn a.2 b.2 hab)
  all_goals
    have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have ho : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  · exact ⟨fun e => hFm.injOn t.2 hz (by rw [← hr, e, h0]),
      fun e => hGm.injOn (r t).2 hz (by rw [hr, e, h0])⟩
  · exact ⟨fun e => hFm.injOn t.2 ho (by rw [← hr, e, h1]),
      fun e => hGm.injOn (r t).2 ho (by rw [hr, e, h1])⟩

/-- Two squares of rays that differ in the parameters only are one coupon. -/
private theorem isSameCoupon_rays {X : Type*} (P : ℝ → ℝ → X) {c c' ρ ρ' : ℝ → ℝ}
    (hc : ContinuousOn c (Icc 0 1)) (hc' : ContinuousOn c' (Icc 0 1))
    (hcm : StrictMonoOn c (Icc 0 1)) (hcm' : StrictMonoOn c' (Icc 0 1)) (c0 : c 0 = c' 0)
    (c1 : c 1 = c' 1) (hρ : ContinuousOn ρ (Icc 0 1)) (hρ' : ContinuousOn ρ' (Icc 0 1))
    (hρm : StrictMonoOn ρ (Icc 0 1)) (hρm' : StrictMonoOn ρ' (Icc 0 1)) (r0 : ρ 0 = ρ' 0)
    (r1 : ρ 1 = ρ' 1) :
    IsSameCoupon (fun q : unitSquare => P (c' q.1.1) (ρ' q.1.2))
      fun q : unitSquare => P (c q.1.1) (ρ q.1.2) := by
  obtain ⟨a, ha, ham, -⟩ := exists_reparam hc hc' hcm hcm' c0 c1
  obtain ⟨b, hb, -, hb01⟩ := exists_reparam hρ hρ' hρm hρm' r0 r1
  let s := Homeomorph.Set.prod (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1)
  refine ⟨s.trans ((a.prodCongr b).trans s.symm), fun q => ?_, fun q => hb01 ⟨q.1.2, q.2.2⟩,
    fun q q' _ _ h => ham (show (⟨q.1.1, q.2.1⟩ : Icc (0 : ℝ) 1) ≤ ⟨q'.1.1, q'.2.1⟩ from h)⟩
  show P _ _ = P (c' (a ⟨q.1.1, q.2.1⟩)) (ρ' (b ⟨q.1.2, q.2.2⟩))
  rw [ha, hb]

variable {row : List (C × Bool)} {hrow : row ≠ []} {f k : ℝ → ℝ}

/-- The point of radius `r` on the ray through the place `c`. -/
private def rayPoint (g : (ℝ × ℝ × ℝ) → E3) (c r : ℝ) : E3 :=
  (r / √(1 + c ^ 2)) • g (c, -1, 0)

omit [TopologicalSpace N] [ChartedSpace E3 N] in
/-- A push carries a coupon of rays to one of rays. -/
private theorem push_coupon {g : (ℝ × ℝ × ℝ) →L[ℝ] E3}
    (hg : ∀ x, ‖g (x, -1, 0)‖ = √(1 + x ^ 2)) {D : N → N} {g₀ : ℝ → ℝ}
    (hgerm : ∀ v ∈ closedBall (0 : E3) 4, D ∘ φ =ᶠ[𝓝 v] φ ∘ fun x => (g₀ ‖x‖ / ‖x‖) • x)
    {c r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 4) :
    D (φ (rayPoint g c r)) = φ (rayPoint g c (g₀ r)) := by
  have hN : 0 < √(1 + c ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hn : ‖rayPoint g c r‖ = r := by
    rw [rayPoint, norm_smul, hg, Real.norm_of_nonneg (div_nonneg hr.1.le hN.le),
      div_mul_cancel₀ _ hN.ne']
  rw [show D (φ (rayPoint g c r)) = _ from
    (hgerm _ (mem_closedBall_zero_iff.2 (hn.trans_le hr.2))).self_of_nhds]
  show φ ((g₀ ‖rayPoint g c r‖ / ‖rayPoint g c r‖) • rayPoint g c r) = _
  rw [hn, rayPoint, rayPoint, smul_smul]
  congr 2
  have := hr.1.ne'
  field_simp

variable [IsManifold (𝓡 3) ∞ N]

/-- The radii of the coupon in the cone. -/
private theorem coneRadius_facts (out : Bool) :
    ContinuousOn (fun q => coneRadius (coneTime out (couponHeight out q))) (Icc 0 1) ∧
      (∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a < b →
        if out then coneRadius (coneTime out (couponHeight out a)) <
            coneRadius (coneTime out (couponHeight out b))
        else coneRadius (coneTime out (couponHeight out b)) <
            coneRadius (coneTime out (couponHeight out a))) ∧
      ∀ q ∈ Icc (0 : ℝ) 1, coneRadius (coneTime out (couponHeight out q)) ∈
        Icc (coneRadius (1 / 8)) (coneRadius (1 / 4)) := by
  have hmem : ∀ q ∈ Icc (0 : ℝ) 1, coneTime out (couponHeight out q) ∈ Icc (1 / 8 : ℝ) (1 / 4) :=
    fun q hq => by
      rw [coneTime_couponHeight]
      cases out <;> simp only [Bool.false_eq_true, if_false, if_true] <;> constructor <;>
        linarith [hq.1, hq.2]
  have hI : Icc (1 / 8 : ℝ) (1 / 4) ⊆ Ico 0 1 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨?_, fun a ha b hb hab => ?_, fun q hq => ⟨?_, ?_⟩⟩
  · intro q hq
    refine ContinuousAt.continuousWithinAt ?_
    have h1 := hmem q hq
    simp only [coneTime_couponHeight, coneRadius] at h1 ⊢
    refine ContinuousAt.div (by cases out <;> simp <;> fun_prop)
      (Real.continuous_sqrt.continuousAt.comp (by cases out <;> simp <;> fun_prop))
      (Real.sqrt_pos.2 (by nlinarith [h1.1, h1.2])).ne'
  · have h : ∀ s t, s ∈ Icc (1 / 8 : ℝ) (1 / 4) → t ∈ Icc (1 / 8 : ℝ) (1 / 4) → s < t →
        coneRadius s < coneRadius t := fun s t hs ht => strictMonoOn_coneRadius (hI hs) (hI ht)
    have hma := hmem a ha
    have hmb := hmem b hb
    cases out
    · simp only [Bool.false_eq_true, if_false]
      refine h _ _ hmb hma ?_
      simp only [coneTime_couponHeight, Bool.false_eq_true, if_false]
      linarith
    · simp only [if_true]
      refine h _ _ hma hmb ?_
      simp only [coneTime_couponHeight, if_true]
      linarith
  · exact strictMonoOn_coneRadius.monotoneOn (hI ⟨le_rfl, by norm_num⟩) (hI (hmem q hq))
      (hmem q hq).1
  · exact strictMonoOn_coneRadius.monotoneOn (hI (hmem q hq)) (hI ⟨by norm_num, le_rfl⟩)
      (hmem q hq).2

omit [TopologicalSpace N] [ChartedSpace E3 N] [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [IsManifold (𝓡 3) ∞ N] in
/-- **A push carries the square of a figure onto every square of rays with the same sides.** -/
theorem IsBallPush.isSameCoupon_square {g : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hg : ∀ x, ‖g (x, -1, 0)‖ = √(1 + x ^ 2)) {D : N → N} {a b : ℝ} (hD : IsBallPush φ D a b)
    (out : Bool) {n : ℕ} (hn : 0 < n) {c r : ℝ → ℝ} (hc : ContinuousOn c (Icc 0 1))
    (hcm : StrictMonoOn c (Icc 0 1)) (hc0 : c 0 = couponMargin n - 1 / 2)
    (hc1 : c 1 = 1 / 2 - couponMargin n) (hr : ContinuousOn r (Icc 0 1))
    (hrm : StrictMonoOn (fun q => outward out * r q) (Icc 0 1))
    (hr0 : r 0 = if out then a else b) (hr1 : r 1 = if out then b else a) :
    IsSameCoupon (fun q : unitSquare =>
        φ ((r q.1.2 / √(1 + c q.1.1 ^ 2)) • g (c q.1.1, -1, 0)))
      (fun q : unitSquare => D (φ (g
        ((coneRadius (coneTime out (couponHeight out q.1.2)) /
          √(1 + (couponMargin n + q.1.1 * (1 - 2 * couponMargin n) - 1 / 2) ^ 2)) •
          ((couponMargin n + q.1.1 * (1 - 2 * couponMargin n) - 1 / 2, -1, 0) :
            ℝ × ℝ × ℝ))))) := by
  obtain ⟨f, hf, hf', ha, hb, -, hgerm⟩ := hD
  obtain ⟨hρ, hρm, hρI⟩ := coneRadius_facts out
  have hfm := strictMono_of_deriv_pos hf'
  have hw := couponWidth_pos hn
  have ho : ∀ x : ℝ, outward out * (outward out * x) = x := fun x => by
    cases out <;> simp [outward]
  have hsrc : ∀ q : unitSquare, D (φ (g ((coneRadius (coneTime out (couponHeight out q.1.2)) /
      √(1 + (couponMargin n + q.1.1 * (1 - 2 * couponMargin n) - 1 / 2) ^ 2)) •
        ((couponMargin n + q.1.1 * (1 - 2 * couponMargin n) - 1 / 2, -1, 0) : ℝ × ℝ × ℝ)))) =
      φ (rayPoint g (couponMargin n + q.1.1 * (1 - 2 * couponMargin n) - 1 / 2) (outward out *
        (outward out * f (coneRadius (coneTime out (couponHeight out q.1.2)))))) := fun q => by
    have hq := hρI _ q.2.2
    rw [ho, map_smul g]
    exact push_coupon hg hgerm
      ⟨coneRadius_eighth_pos.trans_le hq.1, by linarith [hq.2, coneRadius_quarter_lt_one]⟩
  have htgt : ∀ q : unitSquare, φ ((r q.1.2 / √(1 + c q.1.1 ^ 2)) • g (c q.1.1, -1, 0)) =
      φ (rayPoint g (c q.1.1) (outward out * (outward out * r q.1.2))) := fun q => by
    rw [ho]; rfl
  simp only [htgt, hsrc]
  refine isSameCoupon_rays (fun c r => φ (rayPoint g c (outward out * r)))
    (c := fun x => couponMargin n + x * (1 - 2 * couponMargin n) - 1 / 2) (c' := c)
    (Continuous.continuousOn (by fun_prop)) hc
    (fun x _ y _ hxy => by simp only; nlinarith [mul_lt_mul_of_pos_right hxy hw]) hcm
    (by rw [hc0]; ring) (by rw [hc1]; ring)
    (ρ := fun q => outward out * f (coneRadius (coneTime out (couponHeight out q))))
    (ρ' := fun q => outward out * r q)
    (continuousOn_const.mul (hf.continuous.comp_continuousOn hρ)) (continuousOn_const.mul hr)
    (fun x hx y hy hxy => ?_) hrm ?_ ?_
  · have := hρm x hx y hy hxy
    cases out <;> simp [outward] at this ⊢ <;> exact hfm this
  · rw [hr0, ← ha, ← hb]
    cases out <;> simp [coneTime_couponHeight]
  · rw [hr1, ← ha, ← hb]
    cases out <;> simp [coneTime_couponHeight] <;> norm_num

omit [TopologicalSpace N] [ChartedSpace E3 N] [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [IsManifold (𝓡 3) ∞ N] in
/-- The coupon at the incoming end goes to the lower coupon of the column. -/
private theorem isSameCoupon_cap (hrow : row ≠ []) (hp : IsColumnProfile row.length f k)
    {D : N → N} (hD : IsBallPush φ D (heightRadius (k (2 / 5))) (heightRadius (k (1 / 5)))) :
    IsSameCoupon (fun q : unitSquare => φ (columnPlace f k
        (flatCoupon !₂[-(3 / 8), 1 / 5, 0] (3 / 4) (1 / 5) q)))
      (fun q : unitSquare => D (φ (Skein.ofCoords3
        ((coneRadius (coneTime false (couponHeight false q.1.2)) /
          √(1 + (couponMargin row.length +
            q.1.1 * (1 - 2 * couponMargin row.length) - 1 / 2) ^ 2)) •
          ((couponMargin row.length + q.1.1 * (1 - 2 * couponMargin row.length) - 1 / 2, -1, 0) :
            ℝ × ℝ × ℝ))))) := by
  have hm := strictMono_of_deriv_pos hp.deriv_place
  have htgt : ∀ q : unitSquare,
      columnPlace f k (flatCoupon !₂[-(3 / 8), 1 / 5, 0] (3 / 4) (1 / 5) q) =
      (heightRadius (k (1 / 5 + 1 / 5 * q.1.2)) / √(1 + f (-(3 / 8) + 3 / 4 * q.1.1) ^ 2)) •
        Skein.ofCoords3 (f (-(3 / 8) + 3 / 4 * q.1.1), -1, 0) := fun q => by
    rw [show flatCoupon !₂[-(3 / 8), 1 / 5, 0] (3 / 4) (1 / 5) q =
        !₂[-(3 / 8) + 3 / 4 * q.1.1, 1 / 5 + 1 / 5 * q.1.2, 0] by
      ext i; fin_cases i <;> simp [flatCoupon], columnPlace_mid, Skein.ofCoords3_apply]
  simp only [htgt]
  refine hD.isSameCoupon_square (fun x => (norm_legPoint_ofCoords3 x).1) false
    (List.length_pos_iff.2 hrow) (c := fun x => f (-(3 / 8) + 3 / 4 * x))
    (r := fun y => heightRadius (k (1 / 5 + 1 / 5 * y)))
    (hp.contDiff_place.continuous.comp (by fun_prop)).continuousOn
    (fun x _ y _ hxy => hm (by linarith)) ?_ ?_
    (continuous_heightRadius.comp
      (hp.contDiff_height.continuous.comp (by fun_prop))).continuousOn
    (fun x _ y _ hxy => ?_) (by norm_num) (by norm_num)
  · simp [hp.left]
  · norm_num [hp.right]
  · simpa [outward] using hp.heightRadius_lt_iff.2 (show 1 / 5 + 1 / 5 * x < 1 / 5 + 1 / 5 * y by
      linarith)

omit [TopologicalSpace N] [ChartedSpace E3 N] [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [IsManifold (𝓡 3) ∞ N] in
/-- The coupon at the outgoing end goes, through the turn, to the upper coupon of the column. -/
private theorem isSameCoupon_cup (hrow : row ≠ []) (hp : IsColumnProfile row.length f k)
    {D : N → N}
    (hD : IsBallPush φ D (4 / heightRadius (k (3 / 5))) (4 / heightRadius (k (4 / 5)))) :
    IsSameCoupon (fun q : unitSquare => φ (Canon.sphereTurn (columnPlace f k
        (flatCoupon !₂[-(3 / 8), 3 / 5, 0] (3 / 4) (1 / 5) q))))
      (fun q : unitSquare => D (φ (turnedPoint
        ((coneRadius (coneTime true (couponHeight true q.1.2)) /
          √(1 + (couponMargin row.length +
            q.1.1 * (1 - 2 * couponMargin row.length) - 1 / 2) ^ 2)) •
          ((couponMargin row.length + q.1.1 * (1 - 2 * couponMargin row.length) - 1 / 2, -1, 0) :
            ℝ × ℝ × ℝ))))) := by
  have hm := strictMono_of_deriv_pos hp.deriv_place
  have hR : ∀ y, 0 < heightRadius (k y) := fun y => by linarith [(heightRadius_mem (k y)).1]
  have htgt : ∀ q : unitSquare, Canon.sphereTurn (columnPlace f k
      (flatCoupon !₂[-(3 / 8), 3 / 5, 0] (3 / 4) (1 / 5) q)) =
      (4 / heightRadius (k (3 / 5 + 1 / 5 * q.1.2)) / √(1 + f (-(3 / 8) + 3 / 4 * q.1.1) ^ 2)) •
        turnedPointL (f (-(3 / 8) + 3 / 4 * q.1.1), -1, 0) := fun q => by
    rw [show flatCoupon !₂[-(3 / 8), 3 / 5, 0] (3 / 4) (1 / 5) q =
        !₂[-(3 / 8) + 3 / 4 * q.1.1, 3 / 5 + 1 / 5 * q.1.2, 0] by
      ext i; fin_cases i <;> simp [flatCoupon]]
    rw [Canon.sphereTurn, norm_columnPlace, columnPlace_mid, map_smul, smul_smul]
    have h0 := (hR (3 / 5 + 1 / 5 * q.1.2)).ne'
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    congr 1
    · field_simp
    · simp [turnedPointL, Skein.ofCoords3_apply, Canon.ModifiedStrand.mirror_apply_o]
  simp only [htgt, turnedPoint_eq]
  refine hD.isSameCoupon_square (fun x => (norm_legPoint_ofCoords3 x).2) true
    (List.length_pos_iff.2 hrow) (c := fun x => f (-(3 / 8) + 3 / 4 * x))
    (r := fun y => 4 / heightRadius (k (3 / 5 + 1 / 5 * y)))
    (hp.contDiff_place.continuous.comp (by fun_prop)).continuousOn
    (fun x _ y _ hxy => hm (by linarith)) ?_ ?_
    (continuousOn_const.div (continuous_heightRadius.comp
      (hp.contDiff_height.continuous.comp (by fun_prop))).continuousOn fun q _ => (hR _).ne')
    (fun x _ y _ hxy => ?_) (by norm_num) (by norm_num)
  · simp [hp.left]
  · norm_num [hp.right]
  · simpa [outward] using div_lt_div_of_pos_left four_pos (hR _)
      (hp.heightRadius_lt_iff.2 (show 3 / 5 + 1 / 5 * x < 3 / 5 + 1 / 5 * y by linarith))

variable {M Y : BordismB.ClosedOrientedManifold 3} {φ₁ φ₂ : E3 → Y.carrier}
  {e : Y.carrier → M.carrier} {TX : InManifold C M.orientation} {T : InManifold C Y.orientation}
  {a : rowObj row ⟶ 𝟙_ C} {b : 𝟙_ C ⟶ rowObj row}
  {D : Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y.carrier}

/-- **The pushed strands**: what is left of the strands outside the balls of the coupons. -/
theorem IsSelfFigureCut.strands_push
    (h : IsSelfFigureCut M Y φ₁ φ₂ e TX T (capFigure row hrow a) (cupFigure row hrow b))
    (hD : IsColumnPush φ₁ φ₂ k D) (hDo : Y.orientation.Preserves Y.orientation D) :
    (T.mapDiffeomorph D hDo).strands = {z ∈ T.strands | z.1 ∉
      φ₁ '' ball 0 (heightRadius (k (1 / 5))) ∪ φ₂ '' ball 0 (4 / heightRadius (k (4 / 5)))} := by
  have hc1 := coneRadius_quarter_lt_one
  have hR₁ := heightRadius_mem (k (1 / 5))
  have hR₂ := four_div_heightRadius_mem (k (4 / 5))
  have hpush₁ := hD.ball₁.pushStrand_image_legs (fun x => (norm_legPoint_ofCoords3 x).1)
    (fun x => (inner_legPoint_ofCoords3 x).1) h.cut.isLocalDiffeomorph.1 h.cut.injective.1
    (D.mdifferentiable (by simp)) (by linarith [hR₁.1]) row hrow false a
    (congrArg Prod.fst h.ball₁)
  have hpush₂ := hD.ball₂.pushStrand_image_legs (fun x => (norm_legPoint_ofCoords3 x).2)
    (fun x => (inner_legPoint_ofCoords3 x).2) h.cut.isLocalDiffeomorph.2 h.cut.injective.2
    (D.mdifferentiable (by simp)) (by linarith [hR₂.1]) row hrow true b
    (congrArg Prod.fst h.ball₂)
  have hout₁ : ball (0 : E3) (heightRadius (k (1 / 5))) ⊆ closedBall 0 4 :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [hR₁.2]))
  have hout₂ : ball (0 : E3) (4 / heightRadius (k (4 / 5))) ⊆ closedBall 0 4 :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [hR₂.2]))
  have h74 : closedBall (0 : E3) (7 / 2) ⊆ closedBall 0 4 :=
    closedBall_subset_closedBall (by norm_num)
  have hrest : ∀ z : Σ x : Y.carrier, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C,
      z.1 ∉ φ₁ '' closedBall 0 4 → z.1 ∉ φ₂ '' closedBall 0 4 → pushStrand D z = z :=
    fun z h1 h2 => pushStrand_of_eventuallyEq (hD.rest _ fun hm =>
      hm.elim (fun hm => h1 (image_mono h74 hm)) fun hm => h2 (image_mono h74 hm))
  show pushStrand D '' T.strands = _
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    by_cases hy₁ : y.1 ∈ φ₁ '' closedBall 0 4
    · obtain ⟨hz, hz1, hz2⟩ := hpush₁.le (mem_image_of_mem _ ⟨hy, hy₁⟩)
      exact ⟨hz, fun hb => hb.elim hz2 fun hb =>
        disjoint_left.1 h.cut.disjoint hz1 (image_mono hout₂ hb)⟩
    by_cases hy₂ : y.1 ∈ φ₂ '' closedBall 0 4
    · obtain ⟨hz, hz1, hz2⟩ := hpush₂.le (mem_image_of_mem _ ⟨hy, hy₂⟩)
      exact ⟨hz, fun hb => hb.elim
        (fun hb => disjoint_left.1 h.cut.disjoint (image_mono hout₁ hb) hz1) hz2⟩
    rw [hrest y hy₁ hy₂]
    exact ⟨hy, fun hb => hb.elim (fun hb => hy₁ (image_mono hout₁ hb))
      fun hb => hy₂ (image_mono hout₂ hb)⟩
  · rintro ⟨hz, hzb⟩
    by_cases hz₁ : z.1 ∈ φ₁ '' closedBall 0 4
    · exact image_mono (fun _ h => h.1) (hpush₁.ge ⟨hz, hz₁, fun hb => hzb (.inl hb)⟩)
    by_cases hz₂ : z.1 ∈ φ₂ '' closedBall 0 4
    · exact image_mono (fun _ h => h.1) (hpush₂.ge ⟨hz, hz₂, fun hb => hzb (.inr hb)⟩)
    exact ⟨z, hz, hrest z hz₁ hz₂⟩

/-- A coupon of the piece lies in a unit ball or avoids both open balls of radius four. -/
private theorem coupon_trichotomy {F₁ F₂ : Figure C}
    (h : IsSelfFigureCut M Y φ₁ φ₂ e TX T F₁ F₂) {w : (unitSquare → Y.carrier) × Arrow C}
    (hw : w ∈ T.coupons) :
    (∀ q, w.1 q ∈ φ₁ '' closedBall 0 1) ∨ (∀ q, w.1 q ∈ φ₂ '' closedBall 0 1) ∨
      ∀ q, w.1 q ∉ φ₁ '' ball 0 4 ∪ φ₂ '' ball 0 4 := by
  refine (h.coupon_cases hw).imp (fun h1 q => ?_) (Or.imp (fun h2 q => ?_) fun h3 q hq => ?_)
  · exact image_mono ball_subset_closedBall (h1 (mem_range_self q))
  · exact image_mono ball_subset_closedBall (h2 (mem_range_self q))
  · exact disjoint_left.1 h3 (mem_range_self q)
      (hq.imp (image_mono ball_subset_closedBall ·) (image_mono ball_subset_closedBall ·))

/-- A coupon off the unit balls is off the open balls of radius four. -/
private theorem notMem_ball_four {F₁ F₂ : Figure C}
    (h : IsSelfFigureCut M Y φ₁ φ₂ e TX T F₁ F₂) {w : (unitSquare → Y.carrier) × Arrow C}
    (hw : w ∈ T.coupons) :
    (∀ q, w.1 q ∉ φ₁ '' ball 0 4 ∪ φ₂ '' ball 0 4) ↔
      ∀ q, w.1 q ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1 := by
  have h14 : closedBall (0 : E3) 1 ⊆ ball 0 4 := closedBall_subset_ball (by norm_num)
  refine ⟨fun h1 q hq => h1 q (hq.imp (image_mono h14 ·) (image_mono h14 ·)), fun h1 => ?_⟩
  have q₀ : unitSquare := ⟨(0, 0), left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩
  rcases coupon_trichotomy h hw with h2 | h2 | h2
  · exact (h1 q₀ (.inl (h2 q₀))).elim
  · exact (h1 q₀ (.inr (h2 q₀))).elim
  · exact h2

/-- **The pushed coupons**: those off the balls and two squares of the column. -/
theorem IsSelfFigureCut.coupons_push
    (h : IsSelfFigureCut M Y φ₁ φ₂ e TX T (capFigure row hrow a) (cupFigure row hrow b))
    (hp : IsColumnProfile row.length f k) (hD : IsColumnPush φ₁ φ₂ k D)
    (hDo : Y.orientation.Preserves Y.orientation D) :
    (T.mapDiffeomorph D hDo).coupons =
      {w ∈ T.coupons | ∀ q, w.1 q ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1} ∪
      {w | w.2 = Arrow.mk a ∧ IsSameCoupon (fun q : unitSquare => φ₁ (columnPlace f k
        (flatCoupon !₂[-(3 / 8), 1 / 5, 0] (3 / 4) (1 / 5) q))) w.1} ∪
      {w | w.2 = Arrow.mk b ∧ IsSameCoupon (fun q : unitSquare => φ₂ (Canon.sphereTurn
        (columnPlace f k (flatCoupon !₂[-(3 / 8), 3 / 5, 0] (3 / 4) (1 / 5) q)))) w.1} := by
  set tgt₁ := fun q : unitSquare => φ₁ (columnPlace f k
    (flatCoupon !₂[-(3 / 8), 1 / 5, 0] (3 / 4) (1 / 5) q))
  set tgt₂ := fun q : unitSquare => φ₂ (Canon.sphereTurn (columnPlace f k
    (flatCoupon !₂[-(3 / 8), 3 / 5, 0] (3 / 4) (1 / 5) q)))
  set s₁ := fun q : unitSquare => (coneRadius (coneTime false (couponHeight false q.1.2)) /
      √(1 + (couponMargin row.length + q.1.1 * (1 - 2 * couponMargin row.length) - 1 / 2) ^ 2)) •
    ((couponMargin row.length + q.1.1 * (1 - 2 * couponMargin row.length) - 1 / 2, -1, 0) :
      ℝ × ℝ × ℝ)
  set s₂ := fun q : unitSquare => (coneRadius (coneTime true (couponHeight true q.1.2)) /
      √(1 + (couponMargin row.length + q.1.1 * (1 - 2 * couponMargin row.length) - 1 / 2) ^ 2)) •
    ((couponMargin row.length + q.1.1 * (1 - 2 * couponMargin row.length) - 1 / 2, -1, 0) :
      ℝ × ℝ × ℝ)
  have hb₁ : ∀ w, (w ∈ T.coupons ∧ ∀ q, w.1 q ∈ φ₁ '' closedBall 0 4) ↔
      w.2 = Arrow.mk a ∧ IsSameCoupon ((φ₁ ∘ Skein.ofCoords3) ∘ s₁) w.1 := fun w => by
    refine (Set.ext_iff.1 (congrArg Prod.snd h.ball₁) w).trans
      ⟨?_, fun hw => ⟨(s₁, Arrow.mk a), ?_, hw⟩⟩
    · rintro ⟨w₀, hw₀, hw⟩
      rw [capFigure_snd, mem_singleton_iff] at hw₀
      subst hw₀
      exact hw
    · rw [capFigure_snd]
      exact mem_singleton _
  have hb₂ : ∀ w, (w ∈ T.coupons ∧ ∀ q, w.1 q ∈ φ₂ '' closedBall 0 4) ↔
      w.2 = Arrow.mk b ∧ IsSameCoupon ((φ₂ ∘ turnedPoint) ∘ s₂) w.1 := fun w => by
    refine (Set.ext_iff.1 (congrArg Prod.snd h.ball₂) w).trans
      ⟨?_, fun hw => ⟨(s₂, Arrow.mk b), ?_, hw⟩⟩
    · rintro ⟨w₀, hw₀, hw⟩
      rw [cupFigure_snd, mem_singleton_iff] at hw₀
      subst hw₀
      exact hw
    · rw [cupFigure_snd]
      exact mem_singleton _
  have h14 : closedBall (0 : E3) 1 ⊆ closedBall 0 4 := closedBall_subset_closedBall (by norm_num)
  have hfix : ∀ w : (unitSquare → Y.carrier) × Arrow C,
      (∀ q, w.1 q ∉ φ₁ '' ball 0 4 ∪ φ₂ '' ball 0 4) → D ∘ w.1 = w.1 := fun w hw =>
    funext fun q => (hD.rest _ fun hm => hw q (hm.imp
      (image_mono (closedBall_subset_ball (by norm_num)) ·)
      (image_mono (closedBall_subset_ball (by norm_num)) ·))).self_of_nhds
  have hcap : IsSameCoupon tgt₁ (⇑D ∘ ((φ₁ ∘ Skein.ofCoords3) ∘ s₁)) :=
    isSameCoupon_cap hrow hp hD.ball₁
  have hcup : IsSameCoupon tgt₂ (⇑D ∘ ((φ₂ ∘ turnedPoint) ∘ s₂)) :=
    isSameCoupon_cup hrow hp hD.ball₂
  show (fun w => (D ∘ w.1, w.2)) '' T.coupons = _
  ext w
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases coupon_trichotomy h hy with h1 | h1 | h1
    · obtain ⟨hc, hs⟩ := (hb₁ y).1 ⟨hy, fun q => image_mono h14 (h1 q)⟩
      exact .inl (.inr ⟨hc, hcap.trans (hs.comp_left D)⟩)
    · obtain ⟨hc, hs⟩ := (hb₂ y).1 ⟨hy, fun q => image_mono h14 (h1 q)⟩
      exact .inr ⟨hc, hcup.trans (hs.comp_left D)⟩
    · show (⇑D ∘ y.1, y.2) ∈ _
      rw [show (⇑D ∘ y.1, y.2) = y from Prod.ext (hfix y h1) rfl]
      exact .inl (.inl ⟨hy, (notMem_ball_four h hy).1 h1⟩)
  · have hback : ∀ {s : unitSquare → Y.carrier} {tgt : unitSquare → Y.carrier},
        IsSameCoupon tgt (⇑D ∘ s) → IsSameCoupon tgt w.1 → IsSameCoupon s (⇑D.symm ∘ w.1) :=
      fun {s tgt} h1 h2 => by
        have := (h1.symm.trans h2).comp_left D.symm
        rwa [← comp_assoc, show (⇑D.symm ∘ ⇑D) = id from funext D.symm_apply_apply,
          id_comp] at this
    have hcancel : ⇑D ∘ (⇑D.symm ∘ w.1) = w.1 := funext fun q => D.apply_symm_apply _
    rintro ((⟨hy, h1⟩ | ⟨hc, hs⟩) | ⟨hc, hs⟩)
    · exact ⟨w, hy, Prod.ext (hfix w ((notMem_ball_four h hy).2 h1)) rfl⟩
    · exact ⟨(⇑D.symm ∘ w.1, w.2), ((hb₁ (⇑D.symm ∘ w.1, w.2)).2 ⟨hc, hback hcap hs⟩).1,
        Prod.ext hcancel rfl⟩
    · exact ⟨(⇑D.symm ∘ w.1, w.2), ((hb₂ (⇑D.symm ∘ w.1, w.2)).2 ⟨hc, hback hcup hs⟩).1,
        Prod.ext hcancel rfl⟩

/-- The points of the pushed graph in the two balls are beyond the coupons. -/
theorem IsSelfFigureCut.le_norm_of_mem_push
    (h : IsSelfFigureCut M Y φ₁ φ₂ e TX T (capFigure row hrow a) (cupFigure row hrow b))
    (hp : IsColumnProfile row.length f k) (hD : IsColumnPush φ₁ φ₂ k D)
    (hDo : Y.orientation.Preserves Y.orientation D) {v : E3} (hv : v ∈ closedBall (0 : E3) 4) :
    (φ₁ v ∈ (T.mapDiffeomorph D hDo).carrier → heightRadius (k (2 / 5)) ≤ ‖v‖) ∧
      (φ₂ v ∈ (T.mapDiffeomorph D hDo).carrier → 4 / heightRadius (k (3 / 5)) ≤ ‖v‖) := by
  have hR : ∀ y, 0 < heightRadius (k y) := fun y => by linarith [(heightRadius_mem (k y)).1]
  have hflat : ∀ (y₀ : ℝ) (q : unitSquare),
      ‖columnPlace f k (flatCoupon !₂[-(3 / 8), y₀, 0] (3 / 4) (1 / 5) q)‖ =
        heightRadius (k (y₀ + 1 / 5 * q.1.2)) := fun y₀ q => by
    rw [norm_columnPlace]
    simp [flatCoupon]
  have hle : ∀ {y y' : ℝ}, y ≤ y' → heightRadius (k y') ≤ heightRadius (k y) :=
    fun {y y'} hy => not_lt.1 fun hlt => by linarith [hp.heightRadius_lt_iff.1 hlt]
  rw [← InManifold.support_eq_carrier, InManifold.support_eq_figure, h.strands_push hD hDo,
    h.coupons_push hp hD hDo]
  constructor <;> rintro (⟨z, ⟨-, hz⟩, he⟩ | hm)
  · refine (hle (show (1 / 5 : ℝ) ≤ 2 / 5 by norm_num)).trans (not_lt.1 fun hlt => hz (.inl ?_))
    exact he ▸ ⟨v, mem_ball_zero_iff.2 hlt, rfl⟩
  · obtain ⟨w, (⟨hwT, hw⟩ | ⟨-, hw⟩) | ⟨-, hw⟩, q, hq⟩ := mem_iUnion₂.1 hm
    · refine le_trans ?_ (not_lt.1 fun hlt => (notMem_ball_four h hwT).2 hw q
        (.inl (hq ▸ ⟨v, mem_ball_zero_iff.2 hlt, rfl⟩)))
      linarith [(heightRadius_mem (k (2 / 5))).2]
    · obtain ⟨q', hq'⟩ := hw.range_eq.le (mem_range_self q)
      rw [← h.cut.injective.1 (hq'.trans hq), hflat]
      exact hle (by linarith [q'.2.2.2])
    · obtain ⟨q', hq'⟩ := hw.range_eq.le (mem_range_self q)
      refine (disjoint_left.1 h.cut.disjoint (mem_image_of_mem _ hv) ⟨_, ?_, hq'.trans hq⟩).elim
      rw [mem_closedBall_zero_iff, Canon.norm_sphereTurn, hflat]
      linarith [(four_div_heightRadius_mem (k (3 / 5 + 1 / 5 * q'.1.2))).2]
  · refine le_trans ?_ (not_lt.1 fun hlt => hz (.inr (he ▸ ⟨v, mem_ball_zero_iff.2 hlt, rfl⟩)))
    exact div_le_div_of_nonneg_left four_pos.le (hR _)
      (hle (show (3 / 5 : ℝ) ≤ 4 / 5 by norm_num))
  · obtain ⟨w, (⟨hwT, hw⟩ | ⟨-, hw⟩) | ⟨-, hw⟩, q, hq⟩ := mem_iUnion₂.1 hm
    · refine le_trans ?_ (not_lt.1 fun hlt => (notMem_ball_four h hwT).2 hw q
        (.inr (hq ▸ ⟨v, mem_ball_zero_iff.2 hlt, rfl⟩)))
      linarith [(four_div_heightRadius_mem (k (3 / 5))).2]
    · obtain ⟨q', hq'⟩ := hw.range_eq.le (mem_range_self q)
      refine (disjoint_left.1 h.cut.disjoint ⟨_, ?_, hq'.trans hq⟩ (mem_image_of_mem _ hv)).elim
      rw [mem_closedBall_zero_iff, hflat]
      linarith [(heightRadius_mem (k (1 / 5 + 1 / 5 * q'.1.2))).2]
    · obtain ⟨q', hq'⟩ := hw.range_eq.le (mem_range_self q)
      rw [← h.cut.injective.2 (hq'.trans hq), Canon.norm_sphereTurn, hflat]
      exact div_le_div_of_nonneg_left four_pos.le (hR _) (hle (by linarith [q'.2.2.1]))

/-- **The exterior embeds the pushed graph.** -/
theorem IsSelfFigureCut.injOn_push
    (h : IsSelfFigureCut M Y φ₁ φ₂ e TX T (capFigure row hrow a) (cupFigure row hrow b))
    (hp : IsColumnProfile row.length f k) (hD : IsColumnPush φ₁ φ₂ k D)
    (hDo : Y.orientation.Preserves Y.orientation D) :
    Disjoint (T.mapDiffeomorph D hDo).carrier (φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1) ∧
      InjOn e (T.mapDiffeomorph D hDo).carrier := by
  have h14 : closedBall (0 : E3) 1 ⊆ closedBall 0 4 := closedBall_subset_closedBall (by norm_num)
  have hdis : ∀ p ∈ (T.mapDiffeomorph D hDo).carrier,
      p ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1 := by
    rintro p hp' (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
    · linarith [(h.le_norm_of_mem_push hp hD hDo (h14 hv)).1 hp',
        (heightRadius_mem (k (2 / 5))).1, mem_closedBall_zero_iff.1 hv]
    · linarith [(h.le_norm_of_mem_push hp hD hDo (h14 hv)).2 hp',
        (four_div_heightRadius_mem (k (3 / 5))).1, mem_closedBall_zero_iff.1 hv]
  refine ⟨disjoint_left.2 hdis, fun p hp₁ q hq₁ he => ?_⟩
  have hcol : ∀ v ∈ Canon.collarShell, φ₁ v ∈ (T.mapDiffeomorph D hDo).carrier →
      φ₂ (Canon.sphereTurn v) ∈ (T.mapDiffeomorph D hDo).carrier → False := fun v hv h1 h2 => by
    have hv' := Canon.sphereTurn_mem_collarShell hv
    have a1 := (h.le_norm_of_mem_push hp hD hDo (mem_closedBall_zero_iff.2 hv.2.le)).1 h1
    have a2 := (h.le_norm_of_mem_push hp hD hDo (mem_closedBall_zero_iff.2 hv'.2.le)).2 h2
    rw [Canon.norm_sphereTurn, div_le_div_iff₀ (by linarith [(heightRadius_mem (k (3 / 5))).1])
      (zero_lt_one.trans hv.1)] at a2
    linarith [hp.heightRadius_lt_iff.2 (show (2 / 5 : ℝ) < 3 / 5 by norm_num)]
  rcases h.cut.eq_iff p (hdis p hp₁) q (hdis q hq₁) he with
    e' | ⟨v, hv, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact e'
  · exact (hcol v hv hp₁ hq₁).elim
  · exact (hcol v hv hq₁ hp₁).elim

end DGGPR.SphereSum

end
