import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.BottomEnds
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.FrameTurning
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.HandleSystem
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.PlanarAction
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ForgetBordism

/-!
# Capping the surface of a framed cell from circles to nothing

The surface of a framed 2-bordism from parametrised circles to a bordism without points is capped
at the bottom cylinders. Read in a cap, the velocity of a circle and the radial vector are the
velocity of the circle of the source and a positive multiple of the vector along the heights, so
the framing turns round the end as the framing of the source does along the circle.

## Main definitions

* `CobordismLow.FramedBordism.circlePoint`: the points of a parametrised circle at height zero.

## Main results

* `CobordismLow.exists_capping`
* `CobordismLow.exists_capping_hasDegree`: the degrees of the ends of the capped surface.
* `CobordismLow.exists_deriv_capHeight_neg`
-/

noncomputable section

open Set Function Filter Topology Bundle
open scoped Manifold ContDiff

namespace CobordismLow

open Canon Canon.SignedSubmanifold

/-- The height of a cap falls strictly with the distance from the centre. -/
theorem exists_deriv_capHeight_neg {r : ℝ} (hr : 0 < r) :
    ∃ d < 0, HasDerivAt capHeight d r := by
  have hs : (0 : ℝ) < 1 + r ^ 2 := by positivity
  have heq : capHeight =ᶠ[𝓝 r] fun s => (Real.log (1 + s ^ 2) / 2 - Real.log s) / (2 * Real.pi) :=
      by
    filter_upwards [eventually_gt_nhds hr] with s hs0
    have : (0 : ℝ) < 1 + s ^ 2 := by positivity
    rw [capHeight, Real.log_mul (by positivity) hs0.ne', Real.log_inv, Real.log_sqrt this.le]
    ring
  refine ⟨(2 * r / (1 + r ^ 2) / 2 - r⁻¹) / (2 * Real.pi), div_neg_of_neg_of_pos ?_ (by positivity),
    ?_⟩
  · have h1 : 2 * r / (1 + r ^ 2) / 2 * r < 1 := by
      field_simp
      nlinarith
    rw [sub_neg, inv_eq_one_div, lt_div_iff₀ hr]
    exact h1
  · refine HasDerivAt.congr_of_eventuallyEq ?_ heq
    have h2 : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).const_add 1
    exact (((h2.log hs.ne').div_const 2).sub (Real.hasDerivAt_log hr.ne')).div_const _

variable {X Y : FramedPoints} {M N : FramedBordism X Y}

/-- The points at height zero of a parametrised circle of the curve of a bordism. -/
def FramedBordism.circlePoint (M : FramedBordism X Y)
    (γ : SimpleClosedCurve (𝓡 1) M.oriented.toSubmanifold.Space) (t : ℝ) : SurfaceSpace :=
  (0, M.oriented.toSubmanifold.incl (γ.toFun t))

/-- The velocity of a parametrised circle is the derivative of its points. -/
theorem FramedBordism.hasDerivAt_circle (M : FramedBordism X Y)
    (γ : SimpleClosedCurve (𝓡 1) M.oriented.toSubmanifold.Space) (t : ℝ) :
    HasDerivAt (fun s => M.oriented.toSubmanifold.incl (γ.toFun s))
      (deriv (fun s => M.oriented.toSubmanifold.incl (γ.toFun s)) t) t :=
  ((contMDiff_iff_contDiff.1 ((M.oriented.toSubmanifold.contMDiff_incl).comp
    γ.contMDiff_toFun)).differentiable (by simp) t).hasDerivAt

/-- Along an end read as the product of a circle with the heights of a cap, the velocity of the
circle and the radial vector are that velocity and a positive multiple of the upward vector. -/
private theorem tangentMap_capEnd (S : FramedTwoBordism M N) {δ : ℝ → ℝ × Ambient}
    (hδ : ContDiff ℝ ∞ δ) {a r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {E : ℝ × ℝ → S.toSurface.orientation.Space}
    (hincl : ∀ p : ℝ × ℝ, 0 < p.2 → p.2 < R → S.toSurface.orientation.incl (E p) =
      (a - Real.exp (capHeight p.2 - 1), δ p.1)) :
    ∃ k : ℝ, 0 < k ∧ ∀ t (w : ℝ × ℝ),
      S.toSurface.orientation.incl (E (t, r)) = (a - Real.exp (capHeight r - 1), δ t) ∧
      S.toSurface.orientation.tangentMap (E (t, r))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) E (t, r) w) = (w.2 * k, w.1 • deriv δ t) := by
  obtain ⟨hd0, hdd⟩ := (exists_deriv_capHeight_neg hr).choose_spec
  refine ⟨-(Real.exp (capHeight r - 1) * (exists_deriv_capHeight_neg hr).choose),
    by nlinarith [Real.exp_pos (capHeight r - 1)], fun t w => ?_⟩
  refine ⟨hincl (t, r) hr hrR, ?_⟩
  let f : ℝ × ℝ → SurfaceSpace := fun p => (a - Real.exp (capHeight p.2 - 1), δ p.1)
  have hev : S.toSurface.orientation.incl ∘ E =ᶠ[𝓝 (t, r)] f := by
    filter_upwards [(isOpen_Ioo.preimage (continuous_snd (X := ℝ) (Y := ℝ))).mem_nhds
      (show (t, r) ∈ Prod.snd ⁻¹' Ioo 0 R from ⟨hr, hrR⟩)] with p hp
    exact hincl p hp.1 hp.2
  have hf : HasFDerivAt f (((-(Real.exp (capHeight r - 1) *
        (exists_deriv_capHeight_neg hr).choose)) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (deriv δ t))) (t, r) := by
    refine HasFDerivAt.prodMk ?_ ?_
    · exact HasDerivAt.comp_hasFDerivAt (f := @Prod.snd ℝ ℝ) (t, r)
        (((hdd.sub_const 1).exp).const_sub a) hasFDerivAt_snd
    · refine (((hδ.differentiable (by simp) t).hasDerivAt).hasFDerivAt.comp (t, r)
        (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (t, r)))).congr_fderiv ?_
      ext <;> simp
  have hfs : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, SurfaceSpace) ∞ f (t, r) := by
    refine ContDiffAt.contMDiffAt (ContDiffAt.prodMk ?_ ?_)
    · refine contDiffAt_const.sub (ContDiffAt.exp (ContDiffAt.sub ?_ contDiffAt_const))
      have hs : (0 : ℝ) < 1 + r ^ 2 := by positivity
      unfold capHeight
      refine ((ContDiffAt.log (ContDiffAt.mul (ContDiffAt.inv ?_ ?_) contDiffAt_snd) ?_).neg
        ).div_const _
      · exact (contDiffAt_const.add (contDiffAt_snd.pow 2)).sqrt hs.ne'
      · exact (Real.sqrt_pos.2 hs).ne'
      · change (√(1 + r ^ 2))⁻¹ * r ≠ 0
        positivity
    · exact hδ.contDiffAt.comp (t, r) contDiffAt_fst
  have hEs : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ E (t, r) :=
    S.toSurface.orientation.contMDiffAt_of_incl (hfs.congr_of_eventuallyEq hev)
  have h1 := mfderiv_comp (t, r)
    ((S.toSurface.orientation.contMDiff_incl _).mdifferentiableAt (by simp))
    (hEs.mdifferentiableAt (by simp))
  rw [hev.mfderiv_eq, mfderiv_eq_fderiv, hf.fderiv] at h1
  refine (DFunLike.congr_fun h1 w).symm.trans ?_
  change ((-(Real.exp (capHeight r - 1) * _)) * w.2, w.1 • deriv δ t) = _
  rw [mul_comm]

/-- The surface of a framed 2-bordism from parametrised circles to nothing has a capping keeping
its orientation, in whose discs the coframing of the surface turns along every loop round a
centre as the framing of the source along the circle, the radial vector being to the left of the
loop whenever the height is to the left of the circle. -/
theorem exists_capping (S : FramedTwoBordism M N) (hX : X.carrier = ∅) (hY : Y.carrier = ∅)
    (hN : N.toSurface.carrier = ∅) {ι : Type} [Finite ι]
    (γ : ι → SimpleClosedCurve (𝓡 1) M.oriented.toSubmanifold.Space)
    (hd : Pairwise (Disjoint on fun l => (γ l).range)) (hcover : ⋃ l, (γ l).range = univ) :
    ∃ C : EndCapping S.toSurface.orientation.Space ι,
      IsOrientationPreserving S.toSurface.orientation.orientation C.surface.orientation C.incl ∧
      ∀ (l : ι) (R : ℝ) (E : ℝ × ℝ → S.toSurface.orientation.Space),
        (∀ p : ℝ × ℝ, 0 < p.2 → p.2 < R → C.incl (E p) = C.disc l (turnPolar p)) →
        ∀ r, 0 < r → r < R →
          (turning S.toSurface.coframe
              (fun t => tangentMap 𝓘(ℝ, ℝ × ℝ) (𝓡 2) E ⟨(t, r), (1, 0)⟩) 0 1 =
            M.toSurface.pathTurning (M.circlePoint (γ l))
              (fun t => (0, deriv (fun s => M.oriented.toSubmanifold.incl ((γ l).toFun s)) t))
              0 1) ∧
          ∀ t, IsPositiveFor S.toSurface.coframe
              (tangentMap 𝓘(ℝ, ℝ × ℝ) (𝓡 2) E ⟨(t, r), (1, 0)⟩)
              (tangentMap 𝓘(ℝ, ℝ × ℝ) (𝓡 2) E ⟨(t, r), (0, 1)⟩) ↔
            0 < ((starRingEnd ℂ) (frameCoord (M.toSurface.frame (M.circlePoint (γ l) t))
                (0, deriv (fun s => M.oriented.toSubmanifold.incl ((γ l).toFun s)) t)) *
              frameCoord (M.toSurface.frame (M.circlePoint (γ l) t)) (1, 0)).im := by
  obtain ⟨a, ha⟩ := S.exists_bottom
  have hao : AgreeOn (Iio a ×ˢ univ) S.oriented.toSubmanifold M.oriented.toSubmanifold.cylinder :=
    M.cylinder_oriented.symm ▸ ha.orientation.mono fun q hq => hq.1
  have hX' : X.orientedPoints.toSubmanifold.carrier = ∅ := by
    rw [FramedPoints.carrier_orientedPoints, hX, Finset.coe_empty]
  have hY' : Y.orientedPoints.toSubmanifold.carrier = ∅ := by
    rw [FramedPoints.carrier_orientedPoints, hY, Finset.coe_empty]
  have hN' : N.oriented.toSubmanifold.carrier = ∅ := by
    ext q
    simp [FramedBordism.mem_oriented, hN]
  obtain ⟨C, hCo, hC⟩ := exists_endCapping_of_circles S.oriented hX' hY' hN'
    S.toSurface.orientation.orientation γ hd hcover hao
  refine ⟨C, hCo, fun l R E hE r hr hrR => ?_⟩
  have hincl : ∀ p : ℝ × ℝ, 0 < p.2 → p.2 < R → S.toSurface.orientation.incl (E p) =
      (a - Real.exp (capHeight p.2 - 1), M.oriented.toSubmanifold.incl ((γ l).toFun p.1)) := by
    intro p hp hpR
    obtain ⟨x, hx, hd⟩ := hC l p.2 p.1 hp
    obtain rfl := C.injective_incl ((hE p hp hpR).trans hd)
    exact hx
  -- the map along the end, read in the ambient space
  set δ : ℝ → ℝ × Ambient := fun s => M.oriented.toSubmanifold.incl ((γ l).toFun s)
  obtain ⟨k, hkpos, hvec⟩ := tangentMap_capEnd (δ := δ) S (contMDiff_iff_contDiff.1
    (M.oriented.toSubmanifold.contMDiff_incl.comp (γ l).contMDiff_toFun)) hr hrR hincl
  have hframe : ∀ t, S.toSurface.frame (a - Real.exp (capHeight r - 1), δ t) =
      M.toSurface.frame (M.circlePoint (γ l) t) := fun t => by
    rw [(ha _ (show a - Real.exp (capHeight r - 1) < a by
      linarith [Real.exp_pos (capHeight r - 1)])).2]
    have h := congrArg (fun T : FramedSurface => T.frame (a - Real.exp (capHeight r - 1), δ t))
      (M.isHeightInvariant (a - Real.exp (capHeight r - 1)))
    refine h.symm.trans (congrArg M.toSurface.frame ?_)
    simp [FramedBordism.circlePoint, δ]
  have hcoord : ∀ t w, S.toSurface.coframe (tangentMap 𝓘(ℝ, ℝ × ℝ) (𝓡 2) E ⟨(t, r), w⟩) =
      frameCoord (M.toSurface.frame (M.circlePoint (γ l) t)) (w.2 * k, w.1 • deriv δ t) := by
    intro t w
    change frameCoord (S.toSurface.frame (S.toSurface.orientation.incl (E (t, r))))
      (S.toSurface.orientation.tangentMap (E (t, r)) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) E (t, r) w)) = _
    rw [(hvec t w).1, (hvec t w).2, hframe]
  have h10 : ∀ t, S.toSurface.coframe (tangentMap 𝓘(ℝ, ℝ × ℝ) (𝓡 2) E ⟨(t, r), (1, 0)⟩) =
      frameCoord (M.toSurface.frame (M.circlePoint (γ l) t)) (0, deriv δ t) := fun t => by
    refine (hcoord t (1, 0)).trans ?_
    simp only [zero_mul, one_smul]
  have h01 : ∀ t, S.toSurface.coframe (tangentMap 𝓘(ℝ, ℝ × ℝ) (𝓡 2) E ⟨(t, r), (0, 1)⟩) =
      k • frameCoord (M.toSurface.frame (M.circlePoint (γ l) t)) (1, 0) := fun t => by
    refine (hcoord t (0, 1)).trans ?_
    rw [← frameCoord_smul]
    simp
  refine ⟨?_, fun t => ?_⟩
  · unfold turning FramedSurface.pathTurning
    rw [show (S.toSurface.coframe ∘ fun t => tangentMap 𝓘(ℝ, ℝ × ℝ) (𝓡 2) E ⟨(t, r), (1, 0)⟩) =
      _ from funext h10]
  · unfold IsPositiveFor
    rw [h10, h01, Complex.real_smul, mul_left_comm, Complex.im_ofReal_mul]
    exact mul_pos_iff_of_pos_left hkpos

/-- The surface of a framed 2-bordism from parametrised circles to nothing has a capping keeping
its orientation in every chart of which an end has degree `q` once the velocity of its circle turns
`s * (q - 1)` times, `s` being the sense of the circle for the upward vector. -/
theorem exists_capping_hasDegree (S : FramedTwoBordism M N) (hX : X.carrier = ∅)
    (hY : Y.carrier = ∅) (hN : N.toSurface.carrier = ∅) {ι : Type} [Finite ι]
    (γ : ι → SimpleClosedCurve (𝓡 1) M.oriented.toSubmanifold.Space)
    (hd : Pairwise (Disjoint on fun l => (γ l).range)) (hcover : ⋃ l, (γ l).range = univ) :
    ∃ C : EndCapping S.toSurface.orientation.Space ι,
      IsOrientationPreserving S.toSurface.orientation.orientation C.surface.orientation C.incl ∧
      ∀ (g n : ℕ) (e : Fin g → ℝ × ℝ → S.toSurface.orientation.Space) (K : CutChart C e n),
        (∀ i, IsAnnularBand (𝓡 2) (e i)) → K.IsPositive S.toSurface.coframe →
        ∀ (l : ι) (q : ℤ) (s : ℤˣ) (t : ℝ),
          0 < (s : ℤ) * ((starRingEnd ℂ) (frameCoord (M.toSurface.frame (M.circlePoint (γ l) t))
              (0, deriv (fun s => M.oriented.toSubmanifold.incl ((γ l).toFun s)) t)) *
            frameCoord (M.toSurface.frame (M.circlePoint (γ l) t)) (1, 0)).im →
          M.toSurface.pathTurning (M.circlePoint (γ l))
              (fun t => (0, deriv (fun s => M.oriented.toSubmanifold.incl ((γ l).toFun s)) t))
              0 1 = (s : ℤ) * (q - 1) →
          K.HasDegree S.toSurface.coframe (.inr l) q := by
  obtain ⟨C, hCo, hC⟩ := exists_capping S hX hY hN γ hd hcover
  refine ⟨C, hCo, fun g n e K he hpos l q s t hs hq => ?_⟩
  obtain ⟨hturn, hsign⟩ := hC l K.radius
    (fun p => K.toFun (AxisPunctures.endPoint (K.endEquiv (.inr l)) p.2
      ((K.sign (.inr l) : ℤ) * p.1)))
    (fun p hp hpR => K.incl_toFun_endPoint l p.2 p.1 hp hpR) _ (half_pos K.radius_pos)
    (half_lt_self K.radius_pos)
  have hΘ := S.toSurface.isCoframing_coframe
  have hend := K.endSense_mul_pos hΘ hpos (.inr l) (half_pos K.radius_pos)
    (half_lt_self K.radius_pos) t
  refine K.hasDegree_of_turning he hΘ hpos _ q (half_pos K.radius_pos)
    (half_lt_self K.radius_pos) s (t := t) ?_ (hturn.trans hq)
  have hiff : 0 < (starRingEnd ℂ (S.toSurface.coframe (K.endVector (.inr l) (K.radius / 2) t
      (1, 0))) * S.toSurface.coframe (K.endVector (.inr l) (K.radius / 2) t (0, 1))).im ↔
      0 < ((starRingEnd ℂ) (frameCoord (M.toSurface.frame (M.circlePoint (γ l) t))
          (0, deriv (fun s => M.oriented.toSubmanifold.incl ((γ l).toFun s)) t)) *
        frameCoord (M.toSurface.frame (M.circlePoint (γ l) t)) (1, 0)).im := hsign t
  rcases Int.units_eq_one_or s with rfl | rfl
  · simpa using hiff.2 (by simpa using hs)
  · rcases Int.units_eq_one_or (K.endSense (.inr l)) with h | h <;> rw [h] at hend
    · have := hiff.1 (by simpa using hend)
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at hs
      linarith
    · exact hend

end CobordismLow

end
