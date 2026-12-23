/-
The signs of curves with a band or a hole at a node.
-/
import Canon.Lemmas.BareCurves.Linear.ClosedSign
import Canon.Lemmas.BareCurves.Neck.BandAdapted
import Canon.Lemmas.BareCurves.Neck.BandModel
import Canon.Lemmas.BareCurves.Neck.BandPinching
import Canon.Lemmas.BareCurves.Neck.BandTurns
import Canon.Lemmas.BareCurves.Neck.HoleFrames
import Canon.Lemmas.BareCurves.Neck.HoleModel
import Canon.Lemmas.BareCurves.Neck.HolePinching
import Canon.Lemmas.BareCurves.Neck.HoleTurns
import Canon.Lemmas.BareCurves.Neck.NodeSign
import Canon.Lemmas.BareCurves.Neck.Polar
import Canon.Lemmas.BareCurves.Neck.PositiveCharts
import Canon.Lemmas.BareCurves.RealVolumes

/-!
# Signs at the walls

While a curve with boundary on a threefold moves, two of its boundary points may cross, or an
interior point may pass the threefold.  At this time new curves appear, or vanish: with a band at
the double point, or with a hole in place of the interior point.  Their signs are given by the sign
of the curve, the sign of the crossing, and the side on which they live.

## Main results

* `BareCurves.Band.eventually_hasSignFor`: the signs of the curves with a band.
* `BareCurves.Hole.eventually_hasSignFor`: the signs of the curves with a hole.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {i : M → X} {o : Manifold.Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop}

/-- What holds for small squares holds for small numbers. -/
private theorem eventually_nhdsGT_of_sq {p : ℝ → Prop} (h : ∀ᶠ e in 𝓝[>] 0, p (e ^ 2)) :
    ∀ᶠ r in 𝓝[>] 0, p r := by
  have h1 : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact (Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr using Real.sqrt_pos.2 hr
  filter_upwards [h1.eventually h, self_mem_nhdsWithin] with r h2 hr
  rwa [Real.sq_sqrt (le_of_lt hr)] at h2

section

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S] {J' : ℝ → EndoField E X} {u : S → X}
  {I : S → E →L[ℝ] E} {v : ℝ → BareMap (range i)} {σ τ : ℤˣ}

/-- The signs of the curves of a pinching, when its rotations are adapted to frames. -/
private theorem Pinching.eventually_hasSignFor (P : Pinching J' i u I v) (hJ : IsSmoothFamily J' 0)
    (hu : IsBorderedCurve (J' 0) i u) (hI : IsBoundaryRotation (J' 0) i u I)
    (hσ : HasRotationSign (J' 0) i u I σ)
    (hΩ : ∀ᶠ r in 𝓝[>] 0, ∃ Ω, IsRealVolumeForm (J' r) i Ω)
    (hf : ∀ᶠ r in 𝓝[>] 0, ∃ f : C((𝓡∂ 2).boundary (v r).carrier, OrientedFrameBundle o),
      IsFrameFor (E := E) i closes (v r).toFun f ∧ IsAdapted (J' r) (v r).toFun i (P.turn r) f)
    {z : S → E} (hz : z ∈ normalSections u i I)
    (hp : ∀ p, normalOperator (J' 0) u I 0 z p = P.pole p) (hτ : 0 < (τ : ℝ) * P.jump z) :
    ∀ᶠ r in 𝓝[>] 0, HasSignFor (J' r) i closes (v r).toFun (σ * τ) := by
  have h1 := P.eventually_hasRotationSign hJ hu hI hσ ((P.isBorderedCurve.and hΩ).mono
    fun r ⟨h, Ω, hΩ⟩ => ⟨_, hΩ.isRealVolume h.contMDiff⟩) hz hp hτ
  filter_upwards [h1, hf, P.isBorderedCurve, P.isBoundaryRotation] with r h1 ⟨f, hf, hA⟩ h2 h3
  exact hasSignFor_iff.2 ⟨h2.isHolomorphic, _, f, h3.1, hf, hA, h1⟩

end

omit [FiniteDimensional ℝ E] [T2Space X] in
/-- At the node of a hole the rotation along the curve differs from the almost complex structure. -/
private theorem Hole.Turns.exists_ne {J' : ℝ → EndoField E X} {t₀ : ℝ} {u : BareMap (range i)}
    {B : Hole J' i t₀ u} {N W : ℂ → (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)} (T : B.Turns N W)
    (hp : IsPositiveAt (E := E) o i (B.chart 0) (u.toFun (B.disc 0))) :
    ∃ v, T.limit (B.disc 0) v ≠ -T.limit (B.disc 0) (T.limit (B.disc 0)
      (structureAt (J' t₀) (u.toFun (B.disc 0)) v)) := by
  obtain ⟨m, a, -, ha, -⟩ := hp
  have h0 := B.path_disc 0 (mem_ball_self (pow_pos B.radius_pos 2)) 0
    (mem_ball_self B.radius_pos) (by simp)
  rw [B.path_zero] at h0
  obtain ⟨D, hD, -, hDJ⟩ := B.isFlatChart.exists_hasMFDerivAt h0.1
  have hD : chartVector (E := E) (B.chart 0) (u.toFun (B.disc 0)) = D := hD.mfderiv
  have h1 := T.limit_disc 0 (mem_ball_self T.size_pos)
  refine ⟨threefoldDeriv i m (a 2), fun h => ?_⟩
  have h2 := congrFun (congrArg (chartVector (B.chart 0) (u.toFun (B.disc 0))) h) 0
  have h3 : D (structureAt (J' t₀) (u.toFun (B.disc 0)) (threefoldDeriv i m (a 2))) =
      Complex.I • Pi.single 2 1 := by
    rw [← ha 2, hD, ← hDJ, B.time_zero]
    rfl
  rw [map_neg, h1, h1, h1, hD, h3, ← hD, ha 2] at h2
  simp at h2

variable {J' : ℝ → EndoField E X} {t₀ : ℝ} {u : BareMap (range i)} {σ c ε : ℤˣ}
  {w : ℝ → u.carrier → X} (hJ : IsSmoothFamily J' t₀)
  (hr : ∀ᶠ t in 𝓝 t₀, ∀ m v w,
    threefoldDeriv (E := E) i m v = structureAt (J' t) (i m) (threefoldDeriv i m w) → v = 0)
  (hΩ : ∀ᶠ t in 𝓝 t₀, ∃ Ω, IsRealVolumeForm (J' t) i Ω) (hc : IsSpinTest closes)
  (hu : IsBorderedCurve (J' t₀) i u.toFun) (hσ : HasSignFor (J' t₀) i closes u.toFun σ)
  (hw : IsMotion J' t₀ u w)

include hJ hr hΩ hc hu hσ hw

/-- **The signs of the curves with a band**: they depend on the sign `σ` of the curve, the sign `c`
of the crossing, and the direction `ε` in which the time moves. -/
theorem Band.eventually_hasSignFor (hn : IsHyperbolic E t₀ u w) (hw' : HasBandSign E i o t₀ u w c)
    (B : Band J' i t₀ u)
    (hB : ∀ᶠ r in 𝓝[>] 0, (B.curve r).IsHolomorphic fun _ => J' (B.time r))
    (hε : 0 < (ε : ℝ) * deriv B.time 0) :
    ∀ᶠ r in 𝓝[>] 0, HasSignFor (J' (B.time r)) i closes (B.curve r).toFun (-(σ * c * ε)) := by
  obtain ⟨B', ht, hcu, hp⟩ := B.exists_isPositiveAt (o := o) hu
  rw [← ht] at hB hε ⊢
  rw [← hcu] at hB ⊢
  clear ht hcu B
  obtain ⟨N, W, e, hN, hW⟩ := exists_isBandModel
  obtain ⟨T, f, n, hf, hA, hs⟩ := B'.exists_turns hJ hr hc hu hB hp hN
  obtain ⟨P, hPT, hP⟩ := T.exists_pinching hJ hu hr hB hN hW
  obtain ⟨n', h, h', hn', hh⟩ := B'.exists_isPolar hJ hu hw hB
  obtain ⟨z, hz, hzP, hzj⟩ := hP n' h h' hn'
  have hI := T.isBoundaryRotation_limit
  have hσI := hσ.hasRotationSign hu hc hI.1 hf (hA.isAdapted (empty_subset _))
  have h1 := T.eventually_isAdapted hN hc hu P.isBorderedCurve hp hf hA hs
  have h2 : 0 < ((-(c * ε) : ℤˣ) : ℝ) * P.jump z := by
    have h3 := mul_pos hε (B'.mul_velocity_pos hu hp hn hw')
    rw [hzj, ← Complex.sub_re, hh, ← Complex.ofReal_neg, Complex.re_ofReal_mul]
    push_cast
    linarith
  have h3 : J' (B'.time (0 ^ 2)) = J' t₀ := by simp [B'.time_zero]
  rw [← h3] at hu hI hσI hzP
  rw [mul_assoc, ← mul_neg]
  exact eventually_nhdsGT_of_sq <| P.eventually_hasSignFor (B'.isSmoothFamily hJ) hu hI hσI
    (B'.tendsto_time.mono_left nhdsWithin_le_nhds |>.eventually hΩ) (hPT ▸ h1) hz hzP h2

/-- **The signs of the curves with a hole**: they depend on the sign `σ` of the curve, the sign `c`
of the interior point on the threefold, and the direction `ε` in which the time moves. -/
theorem Hole.eventually_hasSignFor (hn : IsElliptic E t₀ u w)
    (hw' : HasHoleSign (J' t₀) i o t₀ u w c) (B : Hole J' i t₀ u)
    (hB : ∀ᶠ r in 𝓝[>] 0, (B.curve r).IsHolomorphic fun _ => J' (B.time r))
    (hε : 0 < (ε : ℝ) * deriv B.time 0) :
    ∀ᶠ r in 𝓝[>] 0, HasSignFor (J' (B.time r)) i closes (B.curve r).toFun (-(σ * c * ε)) := by
  obtain ⟨B', ht, hcu, hp⟩ := B.exists_isPositiveAt (o := o) hu
  rw [← ht] at hB hε ⊢
  rw [← hcu] at hB ⊢
  clear ht hcu B
  obtain ⟨N, W, e, hN, hW⟩ := exists_isHoleModel
  obtain ⟨T, f, n, hf, hA, hs⟩ := B'.exists_turns hJ hr hc hu hB hN
  obtain ⟨P, hPT, hP⟩ := T.exists_pinching hJ hu hr hB hN hW
  obtain ⟨n', h, hn', hh⟩ := B'.exists_isPolar hJ hu hw hB
  obtain ⟨z, hz, hzP, hzj⟩ := hP n' h hn'
  have hI := T.isBoundaryRotation_limit
  obtain ⟨v, hv⟩ := T.exists_ne hp
  have hσI := hσ.hasRotationSign_of_isAdaptedAt hu hc hI.1 hf hA.isAdaptedAt hv
  have h1 := T.eventually_isAdapted hN hc hu P.isBorderedCurve hp hf hA hs
  have h2 : 0 < ((-(closedSign (B'.disc 0) * c * ε) : ℤˣ) : ℝ) * P.jump z := by
    have h3 := mul_neg_of_pos_of_neg hε (B'.mul_velocity_neg hu hp hn hw')
    rw [hzj, hh]
    push_cast at h3 ⊢
    linarith
  have h3 : J' (B'.time (0 ^ 2)) = J' t₀ := by simp [B'.time_zero]
  rw [← h3] at hu hI hσI hzP
  have h4 : -(σ * c * ε) = closedSign (B'.disc 0) * σ * -(closedSign (B'.disc 0) * c * ε) := by
    rw [mul_neg, ← mul_assoc, mul_mul_mul_comm, Int.units_mul_self, one_mul]
  rw [h4]
  exact eventually_nhdsGT_of_sq <| P.eventually_hasSignFor (B'.isSmoothFamily hJ) hu hI hσI
    (B'.tendsto_time.mono_left nhdsWithin_le_nhds |>.eventually hΩ) (hPT ▸ h1) hz hzP h2

end BareCurves
