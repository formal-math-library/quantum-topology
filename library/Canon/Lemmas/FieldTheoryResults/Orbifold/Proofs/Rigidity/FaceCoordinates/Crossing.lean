/-
Coordinates with a crease made smooth where a framed curve crosses the crease.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.AxisChart
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.Crease
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.Twist

/-!
# A crossing of a crease

Coordinates `σ` of space are once differentiable on both closed halves and a smooth framed curve
`S` crosses their plane, advancing in the coordinates on both sides.  A homeomorphism `e` with
small support makes `e ∘ σ` smooth at the crossing, once differentiable off the plane, with `S`
the axis near the crossing, framed by the first direction, and still advancing on both sides.

## Main definitions

* `FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates.IsFramedCrossing`: the curve in the coordinates.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates.exists_crossing_change`
-/

open Set Filter Function Metric RibbonGraphB
open scoped Topology ContDiff Manifold

noncomputable section

namespace FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates

/-- The closed half of space above the plane, or below it. -/
def halfSpace (up : Bool) : Set (ℝ × ℝ × ℝ) :=
  if up then {x | 0 ≤ x.2.2} else {x | x.2.2 ≤ 0}

/-- The parameters of a side of the crossing. -/
def sideInterval (up : Bool) (a : ℝ) : Set ℝ :=
  if up then Icc 0 a else Icc (-a) 0

theorem uniqueDiffOn_halfSpace (up : Bool) : UniqueDiffOn ℝ (halfSpace up) := by
  cases up
  · exact uniqueDiffOn_convex (convex_halfSpace_le ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0)
      ⟨(0, 0, -1), mem_interior.2 ⟨{y | y.2.2 < 0}, fun y hy => le_of_lt (α := ℝ) hy,
        isOpen_lt (by fun_prop) continuous_const, by norm_num⟩⟩
  · exact uniqueDiffOn_convex (convex_halfSpace_ge ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0)
      ⟨(0, 0, 1), mem_interior.2 ⟨{y | 0 < y.2.2}, fun y hy => le_of_lt (α := ℝ) hy,
        isOpen_lt continuous_const (by fun_prop), by norm_num⟩⟩

theorem uniqueDiffOn_ball_inter (up : Bool) (x : ℝ × ℝ × ℝ) (R : ℝ) :
    UniqueDiffOn ℝ (ball x R ∩ halfSpace up) :=
  inter_comm (halfSpace up) (ball x R) ▸ (uniqueDiffOn_halfSpace up).inter isOpen_ball

theorem zero_mem_halfSpace (up : Bool) : (0 : ℝ × ℝ × ℝ) ∈ halfSpace up := by
  cases up <;> simp [halfSpace]

theorem mem_sideInterval_iff {a t : ℝ} :
    t ∈ Icc (-a) a ↔ (0 ≤ a ∧ ∃ up, t ∈ sideInterval up a) := by
  refine ⟨fun h => ⟨by linarith [h.1, h.2], ?_⟩, ?_⟩
  · rcases le_total 0 t with h0 | h0
    · exact ⟨true, h0, h.2⟩
    · exact ⟨false, h.1, h0⟩
  · rintro ⟨ha, up, h⟩
    cases up <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- The framed curve `(S, Fr)` crosses the crease of `σ` at `σ 0`, is `z` in the coordinates and
advances there on both sides. -/
structure IsFramedCrossing (σ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (R : ℝ) (S Fr : ℝ → ℝ × ℝ × ℝ)
    (z : ℝ → ℝ × ℝ × ℝ) (a : ℝ) : Prop where
  radius_pos : 0 < R
  contDiffOn : ∀ up, ContDiffOn ℝ 1 σ (ball 0 R ∩ halfSpace up)
  injOn : InjOn σ (ball 0 R)
  bijective : ∀ up, ∀ x ∈ ball (0 : ℝ × ℝ × ℝ) R ∩ halfSpace up,
    Bijective (fderivWithin ℝ σ (ball 0 R ∩ halfSpace up) x)
  contDiff_curve : ContDiff ℝ ∞ S
  contDiff_framing : ContDiff ℝ ∞ Fr
  length_pos : 0 < a
  injOn_curve : InjOn S (Icc (-a) a)
  coord_zero : z 0 = 0
  contDiffOn_coord : ∀ up, ContDiffOn ℝ 1 z (sideInterval up a)
  coord_mem : ∀ up, ∀ t ∈ sideInterval up a, z t ∈ ball (0 : ℝ × ℝ × ℝ) R ∩ halfSpace up
  coord_apply : ∀ t ∈ Icc (-a) a, σ (z t) = S t
  coord_plane : ∀ t ∈ Ioo (-a) a, t ≠ 0 → (z t).2.2 ≠ 0
  ascends : ∀ up, ∀ t ∈ sideInterval up a, 0 < (derivWithin z (sideInterval up a) t).2.2
  independent : LinearIndependent ℝ ![deriv S 0, Fr 0]
  framed : ∀ t ∈ Ioo (-a) a, t ≠ 0 → ∀ v, fderiv ℝ σ (z t) v = Fr t →
    0 < det3 (deriv z t) sheetDir v

namespace IsFramedCrossing

variable {σ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {R : ℝ} {S Fr z : ℝ → ℝ × ℝ × ℝ} {a : ℝ}

/-- The differential of the coordinates within one side, along the curve. -/
def sideDeriv (_h : IsFramedCrossing σ R S Fr z a) (up : Bool) (t : ℝ) :
    (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  fderivWithin ℝ σ (ball 0 R ∩ halfSpace up) (z t)

/-- The velocity in the coordinates on one side. -/
def sideVel (_h : IsFramedCrossing σ R S Fr z a) (up : Bool) (t : ℝ) : ℝ × ℝ × ℝ :=
  derivWithin z (sideInterval up a) t

variable (h : IsFramedCrossing σ R S Fr z a)
include h

theorem uniqueDiff_side (up : Bool) : UniqueDiffOn ℝ (sideInterval up a) := by
  have := h.length_pos
  cases up <;> exact uniqueDiffOn_Icc (by linarith)

theorem zero_mem_side (up : Bool) : (0 : ℝ) ∈ sideInterval up a := by
  have := h.length_pos
  cases up <;> exact ⟨by linarith, by linarith⟩

theorem side_subset (up : Bool) : sideInterval up a ⊆ Icc (-a) a := fun _ ht =>
  mem_sideInterval_iff.2 ⟨h.length_pos.le, up, ht⟩

theorem bijective_sideDeriv (up : Bool) {t : ℝ} (ht : t ∈ sideInterval up a) :
    Bijective (h.sideDeriv up t) :=
  h.bijective up _ (h.coord_mem up t ht)

theorem sideDeriv_sideVel (up : Bool) {t : ℝ} (ht : t ∈ sideInterval up a) :
    h.sideDeriv up t (h.sideVel up t) = deriv S t := by
  have h1 := (((h.contDiffOn up).differentiableOn one_ne_zero) _
    (h.coord_mem up t ht)).hasFDerivWithinAt.comp_hasDerivWithinAt t
    ((h.contDiffOn_coord up).differentiableOn one_ne_zero t ht).hasDerivWithinAt
    (fun x hx => h.coord_mem up x hx)
  have h2 := ((h.contDiff_curve.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt
    (s := sideInterval up a)).congr (fun x hx => h.coord_apply x (h.side_subset up hx))
      (h.coord_apply t (h.side_subset up ht))
  exact (h.uniqueDiff_side up t ht).eq_deriv _ h1 h2

theorem continuousOn_sideDeriv (up : Bool) :
    ContinuousOn (h.sideDeriv up) (sideInterval up a) :=
  ((h.contDiffOn up).continuousOn_fderivWithin (uniqueDiffOn_ball_inter up 0 R) le_rfl).comp
    (h.contDiffOn_coord up).continuousOn fun t ht => h.coord_mem up t ht

theorem continuousOn_sideVel (up : Bool) : ContinuousOn (h.sideVel up) (sideInterval up a) :=
  (h.contDiffOn_coord up).continuousOn_derivWithin (h.uniqueDiff_side up) le_rfl

theorem isInvertible_sideDeriv (up : Bool) {t : ℝ} (ht : t ∈ sideInterval up a) :
    (h.sideDeriv up t).IsInvertible :=
  ⟨(LinearEquiv.ofBijective (h.sideDeriv up t : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ)
    (h.bijective_sideDeriv up ht)).toContinuousLinearEquiv, rfl⟩

/-- Vectors read in the coordinates on one side move continuously. -/
theorem continuousOn_inverse_apply (up : Bool) {f : ℝ → ℝ × ℝ × ℝ} (hf : Continuous f) :
    ContinuousOn (fun t => (h.sideDeriv up t).inverse (f t)) (sideInterval up a) := by
  intro t ht
  have hi : ContinuousAt ContinuousLinearMap.inverse (h.sideDeriv up t) :=
    ((h.isInvertible_sideDeriv up ht).contDiffAt_map_inverse (n := 0)).continuousAt
  exact (hi.comp_continuousWithinAt (h.continuousOn_sideDeriv up t ht)).clm_apply
    hf.continuousWithinAt

/-- Inside an open half the differential within the side is that of space. -/
theorem sideDeriv_eq_fderiv (up : Bool) {t : ℝ} (ht : t ∈ sideInterval up a)
    (ht' : t ∈ Ioo (-a) a) (h0 : t ≠ 0) :
    h.sideDeriv up t = fderiv ℝ σ (z t) ∧ h.sideVel up t = deriv z t := by
  obtain ⟨hb, hs⟩ := h.coord_mem up t ht
  refine ⟨fderivWithin_of_mem_nhds (inter_mem (isOpen_ball.mem_nhds hb) ?_),
    derivWithin_of_mem_nhds ?_⟩
  · have hne := h.coord_plane t ht' h0
    have hcont : Continuous fun y : ℝ × ℝ × ℝ => y.2.2 := continuous_snd.snd
    cases up
    · exact mem_of_superset ((isOpen_Iio.preimage hcont).mem_nhds
        (lt_of_le_of_ne (show (z t).2.2 ≤ 0 from hs) hne)) fun y hy => le_of_lt (α := ℝ) hy
    · exact mem_of_superset ((isOpen_Ioi.preimage hcont).mem_nhds
        (lt_of_le_of_ne (show 0 ≤ (z t).2.2 from hs) (Ne.symm hne)))
          fun y hy => le_of_lt (α := ℝ) hy
  · cases up
    · exact Icc_mem_nhds ht'.1 (lt_of_le_of_ne ht.2 h0)
    · exact Icc_mem_nhds (lt_of_le_of_ne ht.1 (Ne.symm h0)) ht'.2

/-- At the crossing the two sides agree on the plane. -/
theorem sideDeriv_plane (up : Bool) (v : ℝ × ℝ) :
    h.sideDeriv up 0 (v.1, v.2, 0) =
      fderiv ℝ (fun u : ℝ × ℝ => σ (u.1, u.2, 0)) 0 v := by
  let inc : (ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)
  have hd := (((h.contDiffOn up).differentiableOn one_ne_zero) 0
    ⟨mem_ball_self h.radius_pos, zero_mem_halfSpace up⟩).hasFDerivWithinAt
  rw [← map_zero inc] at hd
  have h1 := hd.comp (f := inc) (0 : ℝ × ℝ) inc.hasFDerivAt.hasFDerivWithinAt
    (s := inc ⁻¹' ball (0 : ℝ × ℝ × ℝ) R) (fun u hu => ⟨hu, by cases up <;> simp [halfSpace, inc]⟩)
  have h2 := (h1.hasFDerivAt ((isOpen_ball.preimage inc.continuous).mem_nhds
    (show inc 0 ∈ ball (0 : ℝ × ℝ × ℝ) R by rw [map_zero]; exact mem_ball_self h.radius_pos))
    ).fderiv
  rw [map_zero] at h2
  rw [sideDeriv, h.coord_zero, show (fun u : ℝ × ℝ => σ (u.1, u.2, 0)) = σ ∘ inc from rfl, h2]
  rfl

/-- The curve stays away from its crossing away from the parameter of the crossing. -/
theorem exists_nhds_curve {η : ℝ} (hη : 0 < η) :
    ∃ O ∈ 𝓝 (S 0), ∀ t ∈ Icc (-a) a, S t ∈ O → |t| < η := by
  have hc : IsCompact (S '' (Icc (-a) a ∩ {t | η ≤ |t|})) :=
    (isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)).image
      h.contDiff_curve.continuous
  refine ⟨_, hc.isClosed.isOpen_compl.mem_nhds ?_, fun t ht hO => lt_of_not_ge fun hle =>
    hO (mem_image_of_mem _ ⟨ht, hle⟩)⟩
  rintro ⟨t, ⟨ht, hle⟩, he⟩
  have hle' : η ≤ |t| := hle
  rw [h.injOn_curve ht ⟨by linarith [h.length_pos], h.length_pos.le⟩ he, abs_zero] at hle'
  linarith

end IsFramedCrossing

theorem diffeo_mem_nhds {c : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hc : ContinuousAt c 0)
    {O : Set (ℝ × ℝ × ℝ)} (hO : O ∈ 𝓝 (c 0)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), c '' closedBall 0 r ⊆ O := by
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hc hO)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)] with r' hr'
  exact image_subset_iff.2 ((closedBall_subset_closedBall (le_of_lt hr')).trans hsub)

/-- **A crossing straightened.**  A homeomorphism `e` with small support, under which the
coordinates become smooth at the crossing with the curve as axis, framed by the first direction,
stay once differentiable off the plane, and see the curve advancing on both sides, unchanged away
from a small ball. -/
theorem exists_crossing_change {σ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {R : ℝ} {S Fr z : ℝ → ℝ × ℝ × ℝ}
    {a : ℝ} (h : IsFramedCrossing σ R S Fr z a) {U : Set (ℝ × ℝ × ℝ)} (hU : U ∈ 𝓝 (σ 0))
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (e : (ℝ × ℝ × ℝ) ≃ₜ ℝ × ℝ × ℝ) (w : ℝ → ℝ × ℝ × ℝ),
      (∀ x ∉ U, e x = x) ∧
      (∀ x ∈ ball (0 : ℝ × ℝ × ℝ) R, x.2.2 ≠ 0 →
        ContDiffAt ℝ 1 (e ∘ σ) x ∧ Bijective (fderiv ℝ (e ∘ σ) x)) ∧
      (∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ (e ∘ σ) x ∧ Bijective (fderiv ℝ (e ∘ σ) x)) ∧
      (∀ t ∈ Icc (-a) a, w t ∈ ball (0 : ℝ × ℝ × ℝ) R ∧ e (σ (w t)) = S t ∧
        (0 < (z t).2.2 ↔ 0 < (w t).2.2) ∧ (w t = z t ∨ ‖w t‖ ≤ ρ)) ∧
      (∀ t ∈ Ioo (-a) a, t ≠ 0 → DifferentiableAt ℝ w t ∧ 0 < (deriv w t).2.2 ∧
        ∀ v, fderiv ℝ (e ∘ σ) (w t) v = Fr t → 0 < det3 (deriv w t) sheetDir v) ∧
      ∀ᶠ t in 𝓝 0, w t = (0, 0, t) ∧
        ∃ c : ℝ, fderiv ℝ (e ∘ σ) (0, 0, t) (1, 0, 0) = Fr t + c • deriv S t := by
  classical
  have hR := h.radius_pos
  have ha := h.length_pos
  -- the chart along the curve
  set D₀ := fun up => h.sideDeriv up 0 with hD₀
  set va := D₀ true (1, 0, 0) with hva
  set vb := D₀ true (0, 1, 0) with hvb
  have hplane : ∀ up x y, D₀ up (x, y, 0) = x • va + y • vb := fun up x y => by
    have e : ∀ up, D₀ up (x, y, 0) = x • D₀ up (1, 0, 0) + y • D₀ up (0, 1, 0) := fun up => by
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      ext <;> simp
    have h1 := h.sideDeriv_plane up (x, y)
    have h2 := h.sideDeriv_plane true (x, y)
    rw [hva, hvb, ← e true]
    exact h1.trans h2.symm
  set δ₀ := fun up => h.sideVel up 0 with hδ₀
  have hδpos : ∀ up, 0 < (δ₀ up).2.2 := fun up => h.ascends up 0 (h.zero_mem_side up)
  have hDδ : ∀ up, D₀ up (δ₀ up) = deriv S 0 := fun up =>
    h.sideDeriv_sideVel up (h.zero_mem_side up)
  have hdecomp : ∀ up (x : ℝ × ℝ × ℝ), x =
      ((x - (x.2.2 / (δ₀ up).2.2) • δ₀ up).1, (x - (x.2.2 / (δ₀ up).2.2) • δ₀ up).2.1, 0) +
        (x.2.2 / (δ₀ up).2.2) • δ₀ up := fun up x => by
    have := (hδpos up).ne'
    ext <;> simp
    field_simp
  have hframe : Bijective fun x : ℝ × ℝ × ℝ => x.1 • va + x.2.1 • vb + x.2.2 • deriv S 0 := by
    have hb : Bijective fun x : ℝ × ℝ × ℝ =>
        ((x.1, x.2.1, 0) : ℝ × ℝ × ℝ) + x.2.2 • δ₀ true := by
      refine ⟨fun x y hxy => ?_, fun x => ⟨((x - (x.2.2 / (δ₀ true).2.2) • δ₀ true).1,
        (x - (x.2.2 / (δ₀ true).2.2) • δ₀ true).2.1, x.2.2 / (δ₀ true).2.2),
          (hdecomp true x).symm⟩⟩
      have h3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hxy
      simp [(hδpos true).ne'] at h3
      have h1 := congrArg (fun p : ℝ × ℝ × ℝ => p.1) hxy
      have h2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hxy
      simp [h3] at h1 h2
      exact Prod.ext h1 (Prod.ext h2 h3)
    convert (h.bijective_sideDeriv true (h.zero_mem_side true)).comp hb using 1
    funext x
    show _ = D₀ true _
    rw [map_add, map_smul, hplane, hDδ]
  obtain ⟨c, r₁, hr₁, hcS, hcD⟩ := exists_axis_chart h.contDiff_curve va vb hframe
  have hcs : ContDiff ℝ ∞ c := c.contMDiff.contDiff
  have hcis : ContDiff ℝ ∞ c.symm := c.symm.contMDiff.contDiff
  have hcD' : ∀ y x, fderiv ℝ c.symm (c y) (fderiv ℝ c y x) = x := fun y x => by
    rw [← ContinuousLinearMap.comp_apply,
      ← fderiv_comp y (hcis.differentiable (by simp) _) (hcs.differentiable (by simp) _),
      show c.symm ∘ c = id from funext c.symm_apply_apply, fderiv_id]
    rfl
  have hcD'' : ∀ y x, fderiv ℝ c y (fderiv ℝ c.symm (c y) x) = x := fun y x => by
    conv_lhs => rw [show fderiv ℝ c y = fderiv ℝ c (c.symm (c y)) by rw [c.symm_apply_apply]]
    rw [← ContinuousLinearMap.comp_apply,
      ← fderiv_comp _ (hcs.differentiable (by simp) _) (hcis.differentiable (by simp) _),
      show c ∘ c.symm = id from funext c.apply_symm_apply, fderiv_id]
    rfl
  have hc0 : c 0 = σ 0 := by
    have h1 : c 0 = S 0 := hcS 0 (by simpa using hr₁)
    rw [h1, ← h.coord_apply 0 ⟨by linarith, ha.le⟩, h.coord_zero]
  -- the framing in the chart
  let k : ℝ → ℝ × ℝ × ℝ := fun t => fderiv ℝ c.symm (c (0, 0, t)) (Fr t)
  have hk : ContDiff ℝ ∞ k := ((hcis.fderiv_right (m := ∞) (by simp)).comp
    (hcs.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)))).clm_apply
      h.contDiff_framing
  have hkD : ∀ t, |t| < r₁ →
      (k t).1 • va + (k t).2.1 • vb + (k t).2.2 • deriv S t = Fr t := fun t ht => by
    rw [← hcD t ht]
    exact hcD'' _ _
  let f : ℝ → ℝ × ℝ := fun t => ((k t).1, (k t).2.1)
  have hf : ContDiff ℝ ∞ f := hk.fst.prodMk hk.snd.fst
  -- the two framings in the coordinates of a side
  let V : Bool → ℝ → ℝ × ℝ × ℝ := fun up t => (h.sideDeriv up t).inverse (Fr t)
  let V₁ : Bool → ℝ → ℝ × ℝ × ℝ := fun up t => (h.sideDeriv up t).inverse va
  have hinv : ∀ up, ∀ t ∈ sideInterval up a, ∀ x,
      h.sideDeriv up t ((h.sideDeriv up t).inverse x) = x ∧
        (h.sideDeriv up t).inverse (h.sideDeriv up t x) = x := fun up t ht x => by
    obtain ⟨L, hL⟩ := h.isInvertible_sideDeriv up ht
    rw [← hL, ContinuousLinearMap.inverse_equiv]
    exact ⟨L.apply_symm_apply x, L.symm_apply_apply x⟩
  have hV₁0 : ∀ up, V₁ up 0 = (1, 0, 0) := fun up => by
    have : va = D₀ up (1, 0, 0) := by simp [hplane up 1 0]
    show (h.sideDeriv up 0).inverse va = _
    rw [this]
    exact (hinv up 0 (h.zero_mem_side up) _).2
  have hdetc : ∀ up, ∀ g : ℝ → ℝ × ℝ × ℝ, ContinuousOn g (sideInterval up a) →
      ContinuousOn (fun t => det3 (h.sideVel up t) sheetDir (g t)) (sideInterval up a) :=
    fun up g hg => by
      have h1 := h.continuousOn_sideVel up
      simp only [det3, sheetDir]
      fun_prop
  have hpos₁ : ∀ up, ∀ᶠ t in 𝓝[sideInterval up a] 0,
      0 < det3 (h.sideVel up t) sheetDir (V₁ up t) := fun up => by
    refine (hdetc up _ (h.continuousOn_inverse_apply up continuous_const) 0
      (h.zero_mem_side up)).eventually (Ioi_mem_nhds ?_)
    show 0 < det3 (δ₀ up) sheetDir (V₁ up 0)
    rw [hV₁0, det3_sheetDir_e1]
    linarith [hδpos up]
  obtain ⟨η₁, hη₁, hη₁r, hη₁a, hη₁pos⟩ : ∃ η > 0, η < r₁ ∧ η < a ∧
      ∀ up, ∀ t ∈ sideInterval up a, |t| < η → 0 < det3 (h.sideVel up t) sheetDir (V₁ up t) := by
    obtain ⟨e₁, he₁, h₁⟩ := Metric.mem_nhdsWithin_iff.1 (hpos₁ true)
    obtain ⟨e₂, he₂, h₂⟩ := Metric.mem_nhdsWithin_iff.1 (hpos₁ false)
    refine ⟨min (min e₁ e₂) (min r₁ a) / 2, by positivity, ?_, ?_, fun up t ht htη => ?_⟩
    · linarith [min_le_right (min e₁ e₂) (min r₁ a), min_le_left r₁ a]
    · linarith [min_le_right (min e₁ e₂) (min r₁ a), min_le_right r₁ a]
    · have hm := lt_of_lt_of_le htη ((half_le_self (by positivity)).trans (min_le_left _ _))
      cases up
      · exact h₂ ⟨by simpa using hm.trans_le (min_le_right _ _), ht⟩
      · exact h₁ ⟨by simpa using hm.trans_le (min_le_left _ _), ht⟩
  have hVpos : ∀ up, ∀ t ∈ sideInterval up a, t ∈ Ioo (-a) a → t ≠ 0 →
      0 < det3 (h.sideVel up t) sheetDir (V up t) := fun up t ht ht' h0 => by
    obtain ⟨e₁, e₂⟩ := h.sideDeriv_eq_fderiv up ht ht' h0
    rw [e₂]
    exact h.framed t ht' h0 _ (e₁ ▸ (hinv up t ht _).1)
  have hVge : ∀ up, 0 ≤ det3 (δ₀ up) sheetDir (V up 0) := fun up => by
    by_contra hlt
    obtain ⟨e₁, he₁, hlt'⟩ := Metric.mem_nhdsWithin_iff.1
      ((hdetc up _ (h.continuousOn_inverse_apply up h.contDiff_framing.continuous) 0
        (h.zero_mem_side up)).eventually (Iio_mem_nhds (not_le.1 hlt)))
    have hm : 0 < min e₁ a / 2 := by positivity
    have hma : min e₁ a / 2 < a := by linarith [min_le_right e₁ a]
    have hme : min e₁ a / 2 < e₁ := by linarith [min_le_left e₁ a]
    cases up
    · refine lt_asymm (hlt' ⟨?_, (⟨by linarith, by linarith⟩ :
          -(min e₁ a / 2) ∈ sideInterval false a)⟩)
        (hVpos false _ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith))
      simpa [abs_div, abs_of_pos (lt_min he₁ ha)] using hme
    · refine lt_asymm (hlt' ⟨?_, (⟨by linarith, by linarith⟩ :
          min e₁ a / 2 ∈ sideInterval true a)⟩)
        (hVpos true _ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith))
      simpa [abs_div, abs_of_pos (lt_min he₁ ha)] using hme
  have hne : ∀ t, |t| < η₁ → ∀ l ∈ Icc (0 : ℝ) 1,
      (1 - l) • f t + l • ((1 : ℝ), (0 : ℝ)) ≠ 0 := by
    intro t ht l hl hz
    obtain ⟨hz1, hz2⟩ := Prod.ext_iff.1 hz
    simp [f] at hz1 hz2
    have htr : |t| < r₁ := ht.trans hη₁r
    have htI : t ∈ Icc (-a) a := abs_le.1 (ht.trans hη₁a).le
    obtain ⟨-, up, hts⟩ := mem_sideInterval_iff.1 htI
    have e : (1 - l) • Fr t + l • va = ((1 - l) * (k t).2.2) • deriv S t := by
      rcases hz2 with hz2 | hz2
      · simp [hz2] at hz1 ⊢
        simp [hz1]
      · rw [← hkD t htr, hz2]
        rw [show va = (1 : ℝ) • va from (one_smul ℝ va).symm]
        simp only [zero_smul, add_zero, smul_add, smul_smul, mul_one]
        rw [add_right_comm, ← add_smul, hz1, zero_smul, zero_add]
    have e' : (1 - l) • V up t + l • V₁ up t = ((1 - l) * (k t).2.2) • h.sideVel up t := by
      have h1 := congrArg (h.sideDeriv up t).inverse e
      rw [map_add, map_smul, map_smul, map_smul, ← h.sideDeriv_sideVel up hts,
        (hinv up t hts _).2] at h1
      exact h1
    have e'' := congrArg (det3 (h.sideVel up t) sheetDir) e'
    rw [det3_sheetDir_combination, show ∀ s : ℝ, det3 (h.sideVel up t) sheetDir
      (s • h.sideVel up t) = 0 from fun s => by simp [det3, sheetDir]; ring] at e''
    have h₁ := hη₁pos up t hts ht
    by_cases h0 : t = 0
    · subst h0
      have h₀ := hVge up
      rcases hl.1.eq_or_lt with h' | h'
      · subst h'
        simp at e
        obtain ⟨-, h2⟩ := LinearIndependent.pair_iff.1 h.independent (-(k 0).2.2) 1
          (by rw [e]; simp)
        norm_num at h2
      · linarith [mul_nonneg (sub_nonneg.2 hl.2) h₀, mul_pos h' h₁]
    · have h₀ := hVpos up t hts (abs_lt.1 (ht.trans hη₁a)) h0
      rcases hl.1.eq_or_lt with h' | h'
      · subst h'
        simp at e''
        linarith
      · linarith [mul_nonneg (sub_nonneg.2 hl.2) h₀.le, mul_pos h' h₁]
  -- where the twist happens
  obtain ⟨O₁, hO₁, hO₁t⟩ := h.exists_nhds_curve hη₁
  have hS0 : σ 0 = S 0 := by rw [← h.coord_apply 0 ⟨by linarith, ha.le⟩, h.coord_zero]
  have hU₁ : interior U ∩ O₁ ∈ 𝓝 (c 0) := by
    rw [hc0]
    exact inter_mem (interior_mem_nhds.2 hU) (hS0 ▸ hO₁)
  obtain ⟨η, ⟨hηsub, hηlt⟩, hη⟩ :=
    ((diffeo_mem_nhds hcs.continuous.continuousAt hU₁).and
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hη₁))).and self_mem_nhdsWithin |>.exists
  let β : ContDiffBump (0 : ℝ) := ⟨η / 4, η / 2, by linarith, by linarith⟩
  let g : ℝ → ℝ × ℝ := fun t => (1 - β t) • f t + β t • ((1 : ℝ), (0 : ℝ))
  have hg : ContDiff ℝ ∞ g :=
    ((contDiff_const.sub β.contDiff).smul hf).add (β.contDiff.smul contDiff_const)
  have hnorm : ∀ t : ℝ, ‖((0, 0, t) : ℝ × ℝ × ℝ)‖ = |t| := fun t => by simp [Prod.norm_def]
  obtain ⟨φ, hφout, -, hφ⟩ := exists_twist hf hg (a := η / 2)
    (fun t ht => by simp [g, β.zero_of_le_dist (x := t) (by simpa using ht.le)])
    (isCompact_closedBall (0 : ℝ × ℝ × ℝ) η)
    (fun t ht => ball_subset_interior_closedBall (mem_ball_zero_iff.2 (by
      rw [hnorm]; linarith)))
    (fun t ht s hs => by
      have h1 := hne t (lt_of_le_of_lt (hnorm t ▸ mem_closedBall_zero_iff.1 ht) hηlt) (s * β t)
        ⟨mul_nonneg hs.1 β.nonneg, mul_le_one₀ hs.2 β.nonneg β.le_one⟩
      convert h1 using 1
      simp only [g]
      module)
  set Φ := (c.symm.trans φ).trans c with hΦdef
  have hΦ : ∀ x, Φ x = c (φ (c.symm x)) := fun x => rfl
  have hΦout : ∀ x ∉ c '' closedBall 0 η, Φ x = x := fun x hx => by
    rw [hΦ, hφout _ (fun h' => hx ⟨_, h', c.apply_symm_apply x⟩), c.apply_symm_apply]
  -- the framing after the twist, in the coordinates of a side
  let Fr' : ℝ → ℝ × ℝ × ℝ := fun t => fderiv ℝ Φ (S t) (Fr t)
  have hFr' : Continuous Fr' :=
    ((Φ.contMDiff.contDiff.continuous_fderiv (by simp)).comp
      h.contDiff_curve.continuous).clm_apply h.contDiff_framing.continuous
  let u : Bool → ℝ → ℝ × ℝ × ℝ := fun up t => (h.sideDeriv up t).inverse (Fr' t)
  have hΦfix : ∀ t ∈ Icc (-a) a, Φ (S t) = S t := fun t ht => by
    by_cases hx : S t ∈ c '' closedBall 0 η
    · rw [← hcS t ((hO₁t t ht (hηsub hx).2).trans hη₁r), hΦ, c.symm_apply_apply, (hφ t).1]
    · exact hΦout _ hx
  have hu : ∀ up, ∀ t ∈ sideInterval up a,
      (∃ l ∈ Icc (0 : ℝ) 1, ∃ m : ℝ,
        u up t = (1 - l) • V up t + l • V₁ up t + m • h.sideVel up t ∧ (t = 0 → l = 1) ∧
        (l ≠ 0 → |t| < η₁)) := by
    intro up t ht
    have htI := h.side_subset up ht
    by_cases hx : S t ∈ c '' closedBall 0 η
    · have htη := hO₁t t htI (hηsub hx).2
      refine ⟨β t, ⟨β.nonneg, β.le_one⟩, β t * (k t).2.2, ?_, fun h0 => by
        subst h0; exact β.one_of_mem_closedBall (mem_closedBall_self β.rIn_pos.le), fun _ => htη⟩
      have hΦd : fderiv ℝ Φ (S t) = (fderiv ℝ c (0, 0, t)).comp
          ((fderiv ℝ φ (0, 0, t)).comp (fderiv ℝ c.symm (c (0, 0, t)))) := by
        rw [← hcS t (htη.trans hη₁r)]
        show fderiv ℝ (c ∘ (φ ∘ c.symm)) _ = _
        rw [fderiv_comp _ (hcs.differentiable (by simp) _)
            ((φ.contMDiff.contDiff.comp hcis).differentiable (by simp) _),
          fderiv_comp _ (φ.contMDiff.contDiff.differentiable (by simp) _)
            (hcis.differentiable (by simp) _), Function.comp_apply, c.symm_apply_apply, (hφ t).1]
      have e : Fr' t = (1 - β t) • Fr t + β t • va + (β t * (k t).2.2) • deriv S t := by
        show fderiv ℝ Φ (S t) (Fr t) = _
        rw [hΦd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
        show fderiv ℝ c (0, 0, t) (fderiv ℝ φ (0, 0, t) (k t)) = _
        have ek : k t = ((f t).1, (f t).2, 0) + (k t).2.2 • ((0, 0, 1) : ℝ × ℝ × ℝ) := by
          ext <;> simp [f]
        conv_lhs => rw [ek]
        rw [map_add, map_smul, (hφ t).2.2, (hφ t).2.1, hcD t (htη.trans hη₁r),
          ← hkD t (htη.trans hη₁r)]
        simp [g, f]
        module
      show (h.sideDeriv up t).inverse (Fr' t) = _
      rw [e, map_add, map_add, map_smul, map_smul, map_smul, ← h.sideDeriv_sideVel up ht,
        (hinv up t ht _).2]
    · refine ⟨0, left_mem_Icc.2 zero_le_one, 0, ?_, fun h0 => absurd ?_ hx, fun h' => absurd rfl h'⟩
      · show (h.sideDeriv up t).inverse (Fr' t) = _
        have e : Fr' t = Fr t := by
          show fderiv ℝ Φ (S t) (Fr t) = _
          have hev : (Φ : (ℝ × ℝ × ℝ) → _) =ᶠ[𝓝 (S t)] id :=
            eventually_of_mem (((isCompact_closedBall 0 η).image
              hcs.continuous).isClosed.isOpen_compl.mem_nhds hx) hΦout
          rw [hev.fderiv_eq, fderiv_id]
          rfl
        rw [e]
        simp [V]
      · subst h0
        exact ⟨0, mem_closedBall_self hη.le, (hcS 0 (by simpa using hr₁))⟩
  have hu_pos : ∀ up, ∀ t ∈ sideInterval up a, t ∈ Ioo (-a) a → t ≠ 0 →
      0 < det3 (h.sideVel up t) sheetDir (u up t) := fun up t ht ht' h0 => by
    obtain ⟨l, hl, m, e, -, hlη⟩ := hu up t ht
    rw [e, det3_sheetDir_add_smul, det3_sheetDir_combination]
    have h₀ := hVpos up t ht ht' h0
    rcases hl.1.eq_or_lt with h' | h'
    · subst h'
      simpa using h₀
    · have h₁ := hη₁pos up t ht (hlη h'.ne')
      linarith [mul_nonneg (sub_nonneg.2 hl.2) h₀.le, mul_pos h' h₁]
  -- the plane
  let q₀ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := c.symm ∘ σ
  have hq₀ : ∀ up, ContDiffOn ℝ 1 q₀ (ball 0 R ∩ halfSpace up) := fun up =>
    (hcis.of_le (by simp)).comp_contDiffOn (h.contDiffOn up)
  have hq₀0 : q₀ 0 = 0 := by simp [q₀, ← hc0]
  have hq₀d : ∀ up, HasFDerivWithinAt q₀ ((fderiv ℝ c.symm (σ 0)).comp (D₀ up))
      (halfSpace up) 0 := fun up => by
    have h1 := (((h.contDiffOn up).differentiableOn one_ne_zero) 0
      ⟨mem_ball_self hR, zero_mem_halfSpace up⟩).hasFDerivWithinAt.mono_of_mem_nhdsWithin
      (inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hR)) self_mem_nhdsWithin :
        ball (0 : ℝ × ℝ × ℝ) R ∩ halfSpace up ∈ 𝓝[halfSpace up] 0)
    have h2 := (hcis.differentiable (by simp) (σ 0)).hasFDerivAt.comp_hasFDerivWithinAt _ h1
    simpa [hD₀, IsFramedCrossing.sideDeriv, h.coord_zero] using h2
  set Dq := fun up => (fderiv ℝ c.symm (σ 0)).comp (D₀ up)
  have hDqv : ∀ up x, Dq up ((x.1, x.2.1, 0) + x.2.2 • δ₀ up) = x := fun up x => by
    show fderiv ℝ c.symm (σ 0) (D₀ up _) = x
    rw [map_add, map_smul, hplane, hDδ, ← hcD 0 (by simpa using hr₁),
      show σ 0 = c (0, 0, 0) from hc0.symm]
    exact hcD' _ _
  have hDqfix : ∀ up x y, Dq up (x, y, 0) = (x, y, 0) := fun up x y => by
    simpa using hDqv up (x, y, 0)
  have hDqδ : ∀ up, Dq up (δ₀ up) = (0, 0, 1) := fun up => by
    simpa [show ((0, 0, 0) : ℝ × ℝ × ℝ) = 0 from rfl] using hDqv up (0, 0, 1)
  let inc : (ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)
  have hincP : ∀ up u, inc u ∈ halfSpace up := fun up u => by
    cases up <;> simp [halfSpace, inc]
  have hUf : inc ⁻¹' ball 0 R ∈ 𝓝 (0 : ℝ × ℝ) :=
    (isOpen_ball.preimage inc.continuous).mem_nhds
      (show inc 0 ∈ ball (0 : ℝ × ℝ × ℝ) R by rw [map_zero]; exact mem_ball_self hR)
  have hfd : ∀ v, fderiv ℝ (q₀ ∘ inc) 0 v = (v.1, v.2, 0) := fun v => by
    have h1 : HasFDerivWithinAt (q₀ ∘ inc) ((Dq true).comp inc) (inc ⁻¹' ball 0 R) 0 :=
      HasFDerivWithinAt.comp (g := q₀) (f := inc) (0 : ℝ × ℝ)
        (by rw [map_zero]; exact hq₀d true) inc.hasFDerivAt.hasFDerivWithinAt
        fun u _ => hincP true u
    rw [(h1.hasFDerivAt hUf).fderiv]
    exact hDqfix true v.1 v.2
  obtain ⟨κ, hκ, hκout, hκd, hκaxis, hκflat, -⟩ := exists_axis_flatten (ε := 1 / 2)
    hUf ((hq₀ true).comp inc.contDiff.contDiffOn fun u hu => ⟨hu, hincP true u⟩)
    (show (q₀ ∘ inc) 0 = 0 by simp [hq₀0]) hfd (by norm_num) hη
  have hκn : ∀ x, ‖fderiv ℝ κ x‖₊ ≤ 1 / 2 := fun x => by
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    push_cast
    exact hκd x
  obtain ⟨Ki, hKi, hKl, hKr⟩ := IsotopyExtension.exists_contDiff_inverse_id_add one_ne_zero hκ
    (c := 1 / 2) (by rw [← NNReal.coe_lt_coe]; norm_num) hκn
  let Pψ : (ℝ × ℝ × ℝ) ≃ₜ ℝ × ℝ × ℝ :=
    { toFun := fun x => x + κ x
      invFun := Ki
      left_inv := hKl
      right_inv := hKr
      continuous_toFun := continuous_id.add hκ.continuous
      continuous_invFun := hKi.continuous }
  have hPψs : ContDiff ℝ 1 Pψ := contDiff_id.add hκ
  have hPψaxis : ∀ t : ℝ, Pψ (0, 0, t) = (0, 0, t) ∧
      fderiv ℝ Pψ (0, 0, t) = ContinuousLinearMap.id ℝ _ := fun t => by
    refine ⟨show _ + κ _ = _ by rw [(hκaxis t).1, add_zero], ?_⟩
    show fderiv ℝ (fun x => x + κ x) _ = _
    rw [show fderiv ℝ (fun x => x + κ x) ((0, 0, t) : ℝ × ℝ × ℝ) = _ from
        ((hasFDerivAt_id (𝕜 := ℝ) _).add (hκ.differentiable one_ne_zero _).hasFDerivAt).fderiv,
      (hκaxis t).2, add_zero]
  let q : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := Pψ ∘ q₀
  have hq : ∀ up, ContDiffOn ℝ 1 q (ball 0 R ∩ halfSpace up) := fun up =>
    hPψs.comp_contDiffOn (hq₀ up)
  have hqd : ∀ up, HasFDerivWithinAt q (Dq up) (halfSpace up) 0 := fun up => by
    have h1 := ((hPψs.differentiable one_ne_zero (q₀ 0)).hasFDerivAt.comp_hasFDerivWithinAt _
      (hq₀d up))
    rwa [show fderiv ℝ Pψ (q₀ 0) = ContinuousLinearMap.id ℝ _ by
      rw [hq₀0]; exact (hPψaxis 0).2, ContinuousLinearMap.id_comp] at h1
  obtain ⟨R', hR', hR'R, hqplane⟩ : ∃ R' > 0, R' ≤ R ∧
      ∀ x ∈ ball (0 : ℝ × ℝ × ℝ) R', x.2.2 = 0 → q x = x := by
    obtain ⟨e₁, he₁, hev⟩ := Metric.eventually_nhds_iff_ball.1 hκflat
    refine ⟨min e₁ R, lt_min he₁ hR, min_le_right _ _, fun x hx h0 => ?_⟩
    have hx1 : ((x.1, x.2.1) : ℝ × ℝ) ∈ ball (0 : ℝ × ℝ) e₁ := by
      rw [mem_ball_zero_iff] at hx ⊢
      refine lt_of_le_of_lt ?_ (lt_of_lt_of_le hx (min_le_left _ _))
      exact max_le (norm_fst_le x) ((norm_fst_le x.2).trans (norm_snd_le x))
    have e : inc (x.1, x.2.1) = x := Prod.ext rfl (Prod.ext rfl h0.symm)
    have h1 := hev _ hx1
    simp only [comp_apply, e] at h1
    show q₀ x + κ (q₀ x) = x
    rw [h1]
    exact e
  have hqR : ∀ up, ContDiffOn ℝ 1 q (ball 0 R' ∩ halfSpace up) := fun up =>
    (hq up).mono (inter_subset_inter_left _ (ball_subset_ball hR'R))
  have hDqpos : ∀ up, 0 < (Dq up (0, 0, 1)).2.2 := fun up => by
    have e := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (hDqδ up)
    rw [apply_of_fixed_plane (hDqfix up) (δ₀ up)] at e
    simp only at e
    nlinarith [hδpos up]
  -- a local form of the coordinates
  obtain ⟨H₀, -, -, -, hH₀q, -⟩ := exists_crease_change hR' (hqR true) (hqR false) hqplane
    (hqd true) (hqd false) (hDqfix true) (hDqfix false) (hDqpos true) (hDqpos false)
    isOpen_univ isOpen_univ (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) one_pos
  let Θ : (ℝ × ℝ × ℝ) ≃ₜ ℝ × ℝ × ℝ := (H₀.trans Pψ.symm).trans c.toHomeomorph
  obtain ⟨r₂, hr₂, hr₂R, hΘ⟩ : ∃ r₂ > 0, r₂ ≤ R ∧ ∀ x ∈ ball (0 : ℝ × ℝ × ℝ) r₂, σ x = Θ x := by
    obtain ⟨e₁, he₁, hev⟩ := Metric.eventually_nhds_iff_ball.1 hH₀q
    refine ⟨min e₁ R, lt_min he₁ hR, min_le_right _ _, fun x hx => ?_⟩
    show σ x = c (Pψ.symm (H₀ x))
    rw [hev x (ball_subset_ball (min_le_left _ _) hx)]
    show σ x = c (Pψ.symm (Pψ (c.symm (σ x))))
    rw [Pψ.symm_apply_apply, c.apply_symm_apply]
  -- the sides at the crossing
  have hu0 : ∀ up, ∃ m : ℝ, u up 0 = (1, 0, 0) + m • δ₀ up := fun up => by
    obtain ⟨l, -, m, e, hl, -⟩ := hu up 0 (h.zero_mem_side up)
    exact ⟨m, by rw [e, hl rfl, hV₁0]; simp [hδ₀]⟩
  choose m₀ hm₀ using hu0
  obtain ⟨Up, hUp, hsegp, hUpb, hadvp⟩ :=
    exists_advancing_nhds (hDqfix true) (hδpos true) (hDqδ true) (hm₀ true)
  obtain ⟨Um, hUm, hsegm, hUmb, hadvm⟩ :=
    exists_advancing_nhds (hDqfix false) (hδpos false) (hDqδ false) (hm₀ false)
  let UU : Bool → Set ((ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) := fun up => if up then Up else Um
  obtain ⟨η₂, hη₂, hη₂adv⟩ : ∃ η₂ > 0, ∀ up, ∀ t ∈ sideInterval up a, |t| < η₂ →
      ∀ A ∈ UU up, IsAdvancing (A (h.sideVel up t)) (A (u up t)) := by
    have key : ∀ up, ∀ᶠ t in 𝓝[sideInterval up a] 0, ∀ A ∈ UU up,
        IsAdvancing (A (h.sideVel up t)) (A (u up t)) := fun up => by
      have hc : ContinuousWithinAt (fun t => (h.sideVel up t, u up t)) (sideInterval up a) 0 :=
        (h.continuousOn_sideVel up 0 (h.zero_mem_side up)).prodMk
          (h.continuousOn_inverse_apply up hFr' 0 (h.zero_mem_side up))
      cases up
      · exact hc.eventually hadvm
      · exact hc.eventually hadvp
    obtain ⟨e₁, he₁, h₁⟩ := Metric.mem_nhdsWithin_iff.1 (key true)
    obtain ⟨e₂, he₂, h₂⟩ := Metric.mem_nhdsWithin_iff.1 (key false)
    refine ⟨min e₁ e₂, lt_min he₁ he₂, fun up t ht htη => ?_⟩
    cases up
    · exact h₂ ⟨by simpa using htη.trans_le (min_le_right _ _), ht⟩
    · exact h₁ ⟨by simpa using htη.trans_le (min_le_left _ _), ht⟩
  obtain ⟨O₂, hO₂, hO₂t⟩ := h.exists_nhds_curve hη₂
  -- the support of the crease
  have hΘ0 : Θ 0 = σ 0 := (hΘ 0 (mem_ball_self hr₂)).symm
  obtain ⟨ρ₁, ⟨⟨hρ₁sub, hρ₁r⟩, hρ₁ρ⟩, hρ₁⟩ :=
    (((diffeo_mem_nhds Θ.continuous.continuousAt
      (show interior U ∩ O₂ ∈ 𝓝 (Θ 0) by
        rw [hΘ0]; exact inter_mem (interior_mem_nhds.2 hU) (hS0 ▸ hO₂))).and
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr₂))).and
        (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hρ))).and self_mem_nhdsWithin |>.exists
  replace hρ₁ : 0 < ρ₁ := hρ₁
  obtain ⟨H, hHout, hHplane, hHsign, hHq, hHp, hHm, hHpU, hHmU⟩ := exists_crease_change hR'
    (hqR true) (hqR false) hqplane (hqd true) (hqd false) (hDqfix true) (hDqfix false)
    (hDqpos true) (hDqpos false) hUp hUm hsegp hsegm hρ₁
  have hHside : ∀ up, ∀ x ∈ halfSpace up, x.2.2 ≠ 0 → ContDiffAt ℝ 1 H x ∧
      fderiv ℝ H x ∈ UU up ∧ Bijective (fderiv ℝ H x) := by
    intro up x hx h0
    have hcont : Continuous fun y : ℝ × ℝ × ℝ => y.2.2 := continuous_snd.snd
    cases up
    · have hn : halfSpace false ∈ 𝓝 x := mem_of_superset ((isOpen_Iio.preimage hcont).mem_nhds
        (lt_of_le_of_ne (show x.2.2 ≤ 0 from hx) h0)) fun y hy => le_of_lt (α := ℝ) hy
      have h1 := hHmU x hx
      rw [show {y : ℝ × ℝ × ℝ | y.2.2 ≤ 0} = halfSpace false from rfl,
        fderivWithin_of_mem_nhds hn] at h1
      exact ⟨hHm.contDiffAt hn, h1, hUmb _ h1⟩
    · have hn : halfSpace true ∈ 𝓝 x := mem_of_superset ((isOpen_Ioi.preimage hcont).mem_nhds
        (lt_of_le_of_ne (show 0 ≤ x.2.2 from hx) (Ne.symm h0))) fun y hy => le_of_lt (α := ℝ) hy
      have h1 := hHpU x hx
      rw [show {y : ℝ × ℝ × ℝ | 0 ≤ y.2.2} = halfSpace true from rfl,
        fderivWithin_of_mem_nhds hn] at h1
      exact ⟨hHp.contDiffAt hn, h1, hUpb _ h1⟩
  have hsides : ∀ x : ℝ × ℝ × ℝ, ∃ up, x ∈ halfSpace up := fun x => by
    rcases le_total 0 x.2.2 with h0 | h0
    exacts [⟨true, h0⟩, ⟨false, h0⟩]
  have hgne : ∀ x : ℝ × ℝ × ℝ, x.2.2 ≠ 0 → (H.symm x).2.2 ≠ 0 := fun x hx h0 => by
    have := hHplane _ h0
    rw [H.apply_symm_apply] at this
    exact hx (this ▸ h0)
  have hgout : ∀ x, ρ₁ < ‖x‖ → H.symm x = x := fun x hx => by
    conv_lhs => rw [← hHout x hx, H.symm_apply_apply]
  have hgR : ∀ x ∈ ball (0 : ℝ × ℝ × ℝ) R, H.symm x ∈ ball (0 : ℝ × ℝ × ℝ) R := fun x hx => by
    by_cases hx' : ρ₁ < ‖x‖
    · rwa [hgout x hx']
    · rw [mem_ball_zero_iff]
      by_contra hge
      have h2 := hHout (H.symm x) (lt_of_lt_of_le (hρ₁r.trans_le hr₂R) (not_lt.1 hge))
      rw [H.apply_symm_apply] at h2
      rw [← h2] at hge
      exact hge (mem_ball_zero_iff.1 hx)
  let G : (ℝ × ℝ × ℝ) ≃ₜ ℝ × ℝ × ℝ := (Θ.symm.trans H.symm).trans Θ
  have hG : ∀ x ∈ ball (0 : ℝ × ℝ × ℝ) R, G (σ x) = σ (H.symm x) := fun x hx => by
    show Θ (H.symm (Θ.symm (σ x))) = _
    by_cases hin : Θ.symm (σ x) ∈ closedBall (0 : ℝ × ℝ × ℝ) ρ₁
    · have hy : Θ.symm (σ x) ∈ ball (0 : ℝ × ℝ × ℝ) r₂ := closedBall_subset_ball hρ₁r hin
      have e : σ (Θ.symm (σ x)) = σ x := by rw [hΘ _ hy, Θ.apply_symm_apply]
      have e' := h.injOn (ball_subset_ball hr₂R hy) hx e
      rw [e'] at hy ⊢
      refine (hΘ _ ?_).symm
      by_cases hx' : ρ₁ < ‖x‖
      · rwa [hgout x hx']
      · rw [mem_ball_zero_iff]
        by_contra hge
        have h2 := hHout (H.symm x) (lt_of_lt_of_le hρ₁r (not_lt.1 hge))
        rw [H.apply_symm_apply] at h2
        rw [← h2] at hge
        linarith [not_lt.1 hx']
    · rw [hgout _ (by simpa using hin), Θ.apply_symm_apply, hgout x]
      by_contra hx'
      refine hin ?_
      rw [hΘ x (mem_ball_zero_iff.2 (lt_of_le_of_lt (not_lt.1 hx') hρ₁r)), Θ.symm_apply_apply]
      exact mem_closedBall_zero_iff.2 (not_lt.1 hx')
  let Ψ : (ℝ × ℝ × ℝ) ≃ₜ ℝ × ℝ × ℝ := (c.symm.toHomeomorph.trans Pψ).trans c.toHomeomorph
  have hΨs : ContDiff ℝ 1 Ψ := (hcs.of_le (by simp)).comp (hPψs.comp (hcis.of_le (by simp)))
  have hΨout : ∀ x ∉ c '' closedBall 0 η, Ψ x = x := fun x hx => by
    show c (Pψ (c.symm x)) = x
    have : κ (c.symm x) = 0 := hκout _ (not_le.1 fun h' =>
      hx ⟨_, mem_closedBall_zero_iff.2 h', c.apply_symm_apply x⟩)
    show c (c.symm x + κ (c.symm x)) = x
    rw [this, add_zero, c.apply_symm_apply]
  let e : (ℝ × ℝ × ℝ) ≃ₜ ℝ × ℝ × ℝ := (G.trans Ψ).trans Φ.symm.toHomeomorph
  have he : ∀ x, e x = Φ.symm (Ψ (G x)) := fun x => rfl
  have heσ : ∀ x ∈ ball (0 : ℝ × ℝ × ℝ) R, e (σ x) = Φ.symm (Ψ (σ (H.symm x))) := fun x hx => by
    rw [he, hG x hx]
  -- the curve is fixed with its tangent vectors
  have hfixS : ∀ t ∈ Icc (-a) a, Ψ (S t) = S t ∧
      fderiv ℝ Ψ (S t) = ContinuousLinearMap.id ℝ _ ∧ Φ.symm (S t) = S t := fun t ht => by
    refine ⟨?_, ?_, ?_⟩
    · by_cases hx : S t ∈ c '' closedBall 0 η
      · rw [← hcS t ((hO₁t t ht (hηsub hx).2).trans hη₁r)]
        show c (Pψ (c.symm (c _))) = _
        rw [c.symm_apply_apply, (hPψaxis t).1]
      · exact hΨout _ hx
    · by_cases hx : S t ∈ c '' closedBall 0 η
      · rw [← hcS t ((hO₁t t ht (hηsub hx).2).trans hη₁r)]
        show fderiv ℝ (c ∘ (Pψ ∘ c.symm)) _ = _
        rw [fderiv_comp _ (hcs.differentiable (by simp) _)
            ((hPψs.differentiable one_ne_zero _).comp _ (hcis.differentiable (by simp) _)),
          fderiv_comp _ (hPψs.differentiable one_ne_zero _) (hcis.differentiable (by simp) _),
          Function.comp_apply, c.symm_apply_apply, (hPψaxis t).1, (hPψaxis t).2,
          ContinuousLinearMap.id_comp]
        exact ContinuousLinearMap.ext fun v => by simpa using hcD'' (0, 0, t) v
      · have hev : (Ψ : (ℝ × ℝ × ℝ) → _) =ᶠ[𝓝 (S t)] id :=
          eventually_of_mem (((isCompact_closedBall 0 η).image
            hcs.continuous).isClosed.isOpen_compl.mem_nhds hx) hΨout
        rw [hev.fderiv_eq, fderiv_id]
    · conv_lhs => rw [← hΦfix t ht, Φ.symm_apply_apply]
  have hgC : ∀ x : ℝ × ℝ × ℝ, x.2.2 ≠ 0 → ContDiffAt ℝ 1 H.symm x ∧
      ∀ v, fderiv ℝ H (H.symm x) (fderiv ℝ H.symm x v) = v := fun x hx => by
    obtain ⟨up, hup⟩ := hsides (H.symm x)
    obtain ⟨hC, -, hb⟩ := hHside up _ hup (hgne x hx)
    set L := (LinearEquiv.ofBijective (fderiv ℝ H (H.symm x) : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ)
      hb).toContinuousLinearEquiv
    have hL : HasFDerivAt H (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) (H.symm x) :=
      (hC.differentiableAt one_ne_zero).hasFDerivAt
    have hsymm : ContDiffAt ℝ 1 H.symm x :=
      H.toOpenPartialHomeomorph.contDiffAt_symm (mem_univ x) hL hC
    refine ⟨hsymm, fun v => ?_⟩
    rw [← ContinuousLinearMap.comp_apply,
      ← fderiv_comp x (hC.differentiableAt one_ne_zero) (hsymm.differentiableAt one_ne_zero),
      show H ∘ H.symm = id from funext H.apply_symm_apply, fderiv_id]
    rfl
  have hσC : ∀ x ∈ ball (0 : ℝ × ℝ × ℝ) R, x.2.2 ≠ 0 →
      ContDiffAt ℝ 1 σ x ∧ Bijective (fderiv ℝ σ x) := fun x hx h0 => by
    obtain ⟨up, hup⟩ := hsides x
    have hn : ball (0 : ℝ × ℝ × ℝ) R ∩ halfSpace up ∈ 𝓝 x := by
      refine inter_mem (isOpen_ball.mem_nhds hx) ?_
      have hcont : Continuous fun y : ℝ × ℝ × ℝ => y.2.2 := continuous_snd.snd
      cases up
      · exact mem_of_superset ((isOpen_Iio.preimage hcont).mem_nhds
          (lt_of_le_of_ne (show x.2.2 ≤ 0 from hup) h0)) fun y hy => le_of_lt (α := ℝ) hy
      · exact mem_of_superset ((isOpen_Ioi.preimage hcont).mem_nhds
          (lt_of_le_of_ne (show 0 ≤ x.2.2 from hup) (Ne.symm h0)))
            fun y hy => le_of_lt (α := ℝ) hy
    refine ⟨(h.contDiffOn up).contDiffAt hn, ?_⟩
    have hb := h.bijective up x ⟨hx, hup⟩
    rwa [fderivWithin_of_mem_nhds hn] at hb
  have hΦis : ContDiff ℝ 1 Φ.symm := Φ.symm.contMDiff.contDiff.of_le (by simp)
  have hevσ : ∀ x ∈ ball (0 : ℝ × ℝ × ℝ) R,
      e ∘ σ =ᶠ[𝓝 x] Φ.symm ∘ (Ψ ∘ (σ ∘ H.symm)) := fun x hx =>
    eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy => heσ y hy
  have hderiv : ∀ x ∈ ball (0 : ℝ × ℝ × ℝ) R, x.2.2 ≠ 0 →
      ContDiffAt ℝ 1 (e ∘ σ) x ∧ fderiv ℝ (e ∘ σ) x =
        (fderiv ℝ Φ.symm (Ψ (σ (H.symm x)))).comp ((fderiv ℝ Ψ (σ (H.symm x))).comp
          ((fderiv ℝ σ (H.symm x)).comp (fderiv ℝ H.symm x))) := fun x hx h0 => by
    have h1 := (hσC _ (hgR x hx) (hgne x h0)).1
    have h2 : ContDiffAt ℝ 1 (σ ∘ H.symm) x := h1.comp x (hgC x h0).1
    have h3 : ContDiffAt ℝ 1 (Ψ ∘ (σ ∘ H.symm)) x := hΨs.contDiffAt.comp x h2
    refine ⟨(hΦis.contDiffAt.comp x h3).congr_of_eventuallyEq (hevσ x hx), ?_⟩
    rw [(hevσ x hx).fderiv_eq, fderiv_comp x (hΦis.differentiable one_ne_zero _)
      (h3.differentiableAt one_ne_zero), fderiv_comp x (hΨs.differentiable one_ne_zero _)
      (h2.differentiableAt one_ne_zero), fderiv_comp x (h1.differentiableAt one_ne_zero)
      ((hgC x h0).1.differentiableAt one_ne_zero)]
    rfl
  have hinj_left : ∀ (F G' : (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ), Differentiable ℝ F →
      Differentiable ℝ G' → (∀ y, G' (F y) = y) → ∀ y, Injective (fderiv ℝ F y) :=
    fun F G' hF hG' hleft y => LeftInverse.injective (g := fderiv ℝ G' (F y)) fun v => by
      rw [← ContinuousLinearMap.comp_apply, ← fderiv_comp y (hG' _) (hF y),
        show G' ∘ F = id from funext hleft, fderiv_id]
      rfl
  have hΨis : ContDiff ℝ 1 Ψ.symm :=
    (hcs.of_le (by simp)).comp (hKi.comp (hcis.of_le (by simp)))
  have hbij : ∀ {L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ}, Injective L → Bijective L := fun {L} hL =>
    ⟨hL, LinearMap.injective_iff_surjective.1 (show Injective
      (L : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) from hL)⟩
  let w : ℝ → ℝ × ℝ × ℝ := fun t => H (z t)
  have hwg : ∀ t, H.symm (w t) = z t := fun t => H.symm_apply_apply _
  have hzR : ∀ t ∈ Icc (-a) a, z t ∈ ball (0 : ℝ × ℝ × ℝ) R := fun t ht => by
    obtain ⟨-, up, hts⟩ := mem_sideInterval_iff.1 ht
    exact (h.coord_mem up t hts).1
  have hwcase : ∀ x, H x = x ∨ ‖H x‖ ≤ ρ₁ ∧ ‖x‖ ≤ ρ₁ := fun x => by
    by_cases hx : ρ₁ < ‖x‖
    · exact Or.inl (hHout _ hx)
    · refine Or.inr ⟨le_of_not_gt fun hlt => hx ?_, not_lt.1 hx⟩
      rwa [H.injective (hHout (H x) hlt)] at hlt
  have hwR : ∀ t ∈ Icc (-a) a, w t ∈ ball (0 : ℝ × ℝ × ℝ) R := fun t ht => by
    rcases hwcase (z t) with e₁ | ⟨e₁, -⟩
    · show H (z t) ∈ _
      rw [e₁]
      exact hzR t ht
    · exact mem_ball_zero_iff.2 (lt_of_le_of_lt e₁ (hρ₁r.trans_le hr₂R))
  refine ⟨e, w, fun x hx => ?_, fun x hx h0 => ⟨(hderiv x hx h0).1, hbij ?_⟩, ?_,
    fun t ht => ⟨hwR t ht, ?_, hHsign _, ?_⟩, fun t ht h0 => ?_, ?_⟩
  · have h1 : x ∉ Θ '' closedBall 0 ρ₁ := fun h' => hx (interior_subset (hρ₁sub h').1)
    have h2 : x ∉ c '' closedBall 0 η := fun h' => hx (interior_subset (hηsub h').1)
    have hGx : G x = x := by
      show Θ (H.symm (Θ.symm x)) = x
      rw [hgout _ (not_le.1 fun hle => h1 ⟨_, mem_closedBall_zero_iff.2 hle, Θ.apply_symm_apply x⟩),
        Θ.apply_symm_apply]
    rw [he, hGx, hΨout x h2]
    conv_lhs => rw [← hΦout x h2, Φ.symm_apply_apply]
  · rw [(hderiv x hx h0).2]
    refine ((hinj_left _ Φ (hΦis.differentiable one_ne_zero)
      (Φ.contMDiff.contDiff.differentiable (by simp)) Φ.apply_symm_apply _).comp
      ((hinj_left _ Ψ.symm (hΨs.differentiable one_ne_zero) (hΨis.differentiable one_ne_zero)
        Ψ.symm_apply_apply _).comp ((hσC _ (hgR x hx) (hgne x h0)).2.1.comp ?_)))
    exact LeftInverse.injective (hgC x h0).2
  · have hg0 : Tendsto H.symm (𝓝 0) (𝓝 0) :=
      H.symm.continuous.tendsto' 0 0 (H.injective (by rw [H.apply_symm_apply, hHplane 0 rfl]))
    have hev : e ∘ σ =ᶠ[𝓝 0] Φ.symm ∘ c := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hR), hg0.eventually hHq] with x hx hxq
      rw [comp_apply, heσ x hx]
      show Φ.symm (c (q (H.symm x))) = _
      rw [← hxq, H.apply_symm_apply]
      rfl
    filter_upwards [eventually_eventually_nhds.2 hev] with x hx
    have hd : ContDiff ℝ ∞ (Φ.symm ∘ c) := Φ.symm.contMDiff.contDiff.comp hcs
    refine ⟨hd.contDiffAt.congr_of_eventuallyEq hx, ?_⟩
    rw [Filter.EventuallyEq.fderiv_eq hx]
    exact hbij (hinj_left _ (c.symm ∘ Φ) (hd.differentiable (by simp))
      ((hcis.comp Φ.contMDiff.contDiff).differentiable (by simp))
      (fun y => by simp) x)
  · rw [heσ _ (hwR t ht), hwg, h.coord_apply t ht, (hfixS t ht).1, (hfixS t ht).2.2]
  · exact (hwcase (z t)).imp id fun h' => h'.1.trans hρ₁ρ.le
  · have htI : t ∈ Icc (-a) a := Ioo_subset_Icc_self ht
    obtain ⟨-, up, hts⟩ := mem_sideInterval_iff.1 htI
    obtain ⟨e₁, e₂⟩ := h.sideDeriv_eq_fderiv up hts ht h0
    have hzne := h.coord_plane t ht h0
    obtain ⟨hHC, hHU, -⟩ := hHside up _ (h.coord_mem up t hts).2 hzne
    have hzd : DifferentiableAt ℝ z t := by
      refine ((h.contDiffOn_coord up).differentiableOn one_ne_zero t hts).differentiableAt ?_
      cases up
      · exact Icc_mem_nhds ht.1 (lt_of_le_of_ne hts.2 h0)
      · exact Icc_mem_nhds (lt_of_le_of_ne hts.1 (Ne.symm h0)) ht.2
    have hwd : HasDerivAt w (fderiv ℝ H (z t) (deriv z t)) t :=
      (hHC.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t hzd.hasDerivAt
    have hadv : IsAdvancing (fderiv ℝ H (z t) (h.sideVel up t))
        (fderiv ℝ H (z t) (u up t)) := by
      by_cases hx : ρ₁ < ‖z t‖
      · have hev : (H : (ℝ × ℝ × ℝ) → _) =ᶠ[𝓝 (z t)] id :=
          eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hx)
            fun y hy => hHout y hy
        rw [hev.fderiv_eq, fderiv_id]
        exact ⟨h.ascends up t hts, hu_pos up t hts ht h0⟩
      · have hS : S t ∈ Θ '' closedBall 0 ρ₁ :=
          ⟨z t, mem_closedBall_zero_iff.2 (not_lt.1 hx), by
            rw [← hΘ _ (mem_ball_zero_iff.2 (lt_of_le_of_lt (not_lt.1 hx) hρ₁r)),
              h.coord_apply t htI]⟩
        exact hη₂adv up t hts (hO₂t t htI (hρ₁sub hS).2) _ hHU
    rw [e₂] at hadv
    refine ⟨hwd.differentiableAt, hwd.deriv ▸ hadv.1, fun v hv => ?_⟩
    rw [hwd.deriv]
    convert hadv.2 using 2
    -- the framing read in the changed coordinates
    have hwne : (w t).2.2 ≠ 0 := fun h' => hzne (by
      have := hHplane _ h'
      rw [show z t = w t from H.injective this.symm]
      exact h')
    rw [(hderiv _ (hwR t htI) hwne).2, hwg, h.coord_apply t htI, (hfixS t htI).1,
      (hfixS t htI).2.1, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply] at hv
    have hg2 := (hgC (w t) hwne).2 v
    rw [hwg] at hg2
    have e3 : fderiv ℝ σ (z t) (fderiv ℝ H.symm (w t) v) = Fr' t := by
      show _ = fderiv ℝ Φ (S t) (Fr t)
      rw [← hv]
      have h4 : ∀ y, fderiv ℝ Φ (S t) (fderiv ℝ Φ.symm (S t) y) = y := fun y => by
        rw [← ContinuousLinearMap.comp_apply]
        conv_lhs =>
          rw [show fderiv ℝ Φ (S t) = fderiv ℝ Φ (Φ.symm (S t)) by rw [(hfixS t htI).2.2]]
        rw [← fderiv_comp _ (Φ.contMDiff.contDiff.differentiable (by simp) _)
          (hΦis.differentiable one_ne_zero _), show Φ ∘ Φ.symm = id from
            funext Φ.apply_symm_apply, fderiv_id]
        rfl
      exact (h4 _).symm
    conv_rhs => rw [show u up t = fderiv ℝ H.symm (w t) v from by
      show (h.sideDeriv up t).inverse (Fr' t) = _
      rw [← e3, ← e₁, (hinv up t hts _).2]]
    exact hg2.symm
  · have hz0 : Tendsto z (𝓝[Icc (-a) a] 0) (𝓝 0) := by
      have e : Icc (-a) a = Icc (-a) 0 ∪ Icc 0 a := (Icc_union_Icc_eq_Icc (by linarith) ha.le).symm
      rw [e, nhdsWithin_union]
      refine tendsto_sup.2 ⟨?_, ?_⟩
      · simpa [ContinuousWithinAt, h.coord_zero, sideInterval] using
          (h.contDiffOn_coord false).continuousOn 0 (h.zero_mem_side false)
      · simpa [ContinuousWithinAt, h.coord_zero, sideInterval] using
          (h.contDiffOn_coord true).continuousOn 0 (h.zero_mem_side true)
    rw [nhdsWithin_eq_nhds.2 (Icc_mem_nhds (by linarith) ha)] at hz0
    have hlim : Tendsto (fun t : ℝ => |t|) (𝓝 0) (𝓝 0) := continuous_abs.tendsto' 0 0 abs_zero
    have hg0 : Tendsto H.symm (𝓝 0) (𝓝 0) :=
      H.symm.continuous.tendsto' 0 0 (H.injective (by rw [H.apply_symm_apply, hHplane 0 rfl]))
    have hev : e ∘ σ =ᶠ[𝓝 0] Φ.symm ∘ c := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hR), hg0.eventually hHq] with x hx hxq
      rw [comp_apply, heσ x hx]
      show Φ.symm (c (q (H.symm x))) = _
      rw [← hxq, H.apply_symm_apply]
      rfl
    have hax : Tendsto (fun t : ℝ => ((0, 0, t) : ℝ × ℝ × ℝ)) (𝓝 0) (𝓝 0) :=
      (by fun_prop : Continuous fun t : ℝ => ((0, 0, t) : ℝ × ℝ × ℝ)).tendsto' 0 0 rfl
    filter_upwards [hz0.eventually hHq, hlim.eventually (Iio_mem_nhds hr₁),
      hlim.eventually (Iio_mem_nhds (show 0 < η / 4 by linarith)),
      hax.eventually (eventually_eventually_nhds.2 hev),
      Icc_mem_nhds (show -a < 0 by linarith) ha] with t htq htr htη hev' htI
    refine ⟨?_, -(k t).2.2, ?_⟩
    · show H (z t) = _
      rw [htq]
      show Pψ (c.symm (σ (z t))) = _
      rw [h.coord_apply t htI, ← hcS t htr, c.symm_apply_apply, (hPψaxis t).1]
    · rw [Filter.EventuallyEq.fderiv_eq hev',
        fderiv_comp _ (hΦis.differentiable one_ne_zero _) (hcs.differentiable (by simp) _),
        ContinuousLinearMap.comp_apply, hcS t htr]
      have hg1 : g t = ((1 : ℝ), (0 : ℝ)) := by
        simp [g, β.one_of_mem_closedBall (x := t) (by simpa using htη.le)]
      have e : fderiv ℝ Φ (S t) (Fr t) =
          fderiv ℝ c (0, 0, t) (1, 0, 0) + (k t).2.2 • deriv S t := by
        rw [← hcS t htr]
        show fderiv ℝ (c ∘ (φ ∘ c.symm)) _ _ = _
        rw [fderiv_comp _ (hcs.differentiable (by simp) _)
            ((φ.contMDiff.contDiff.comp hcis).differentiable (by simp) _),
          fderiv_comp _ (φ.contMDiff.contDiff.differentiable (by simp) _)
            (hcis.differentiable (by simp) _), ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_apply, Function.comp_apply, c.symm_apply_apply, (hφ t).1]
        show fderiv ℝ c (0, 0, t) (fderiv ℝ φ (0, 0, t) (k t)) = _
        have ek : k t = ((f t).1, (f t).2, 0) + (k t).2.2 • ((0, 0, 1) : ℝ × ℝ × ℝ) := by
          ext <;> simp [f]
        conv_lhs => rw [ek]
        rw [map_add, map_smul, (hφ t).2.2, (hφ t).2.1, map_add, map_smul, hg1]
        congr 1
        simp [hcD t htr]
      have h4 : ∀ y, fderiv ℝ Φ.symm (S t) (fderiv ℝ Φ (S t) y) = y := fun y => by
        rw [← ContinuousLinearMap.comp_apply]
        conv_lhs =>
          rw [show fderiv ℝ Φ.symm (S t) = fderiv ℝ Φ.symm (Φ (S t)) by rw [hΦfix t htI]]
        rw [← fderiv_comp _ (hΦis.differentiable one_ne_zero _)
          (Φ.contMDiff.contDiff.differentiable (by simp) _), show Φ.symm ∘ Φ = id from
            funext Φ.symm_apply_apply, fderiv_id]
        rfl
      have hS' : fderiv ℝ Φ.symm (S t) (deriv S t) = deriv S t := by
        have h1 := ((hΦis.differentiable one_ne_zero (S t)).hasFDerivAt).comp_hasDerivAt t
          (h.contDiff_curve.differentiable (by simp) t).hasDerivAt
        refine h1.unique
          ((h.contDiff_curve.differentiable (by simp) t).hasDerivAt.congr_of_eventuallyEq ?_)
        have hI : Icc (-a) a ∈ 𝓝 t := by
          have ht4 : |t| < a := lt_of_lt_of_le htη (by linarith [hη₁a, hηlt])
          exact mem_of_superset (Ioo_mem_nhds (by linarith [abs_lt.1 ht4])
            (by linarith [abs_lt.1 ht4])) Ioo_subset_Icc_self
        filter_upwards [hI] with s hs
        exact (hfixS s hs).2.2
      have e5 := congrArg (fderiv ℝ Φ.symm (S t)) e
      rw [h4, map_add, map_smul, hS'] at e5
      rw [e5]
      module

end FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates

end
