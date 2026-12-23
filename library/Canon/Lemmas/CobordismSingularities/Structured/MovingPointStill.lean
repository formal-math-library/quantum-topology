import Canon.CobordismSingularities.Structured.Smoothing
import Canon.Lemmas.Bordism.Higher.LocalEquation
import Canon.Lemmas.CobordismSingularities.Structured.MovingPoint

/-!
# The moving point left where it is

The point at the place `|x|` over the label `x`, left where it is, is moved by a fibrewise
injective immersion.  It is no smoothing: the family of its places is not smooth in the parameter
where the label passes through zero.

## Main results

* `CobordismSingularities.MovingPoint.isSmoothingMap_stay`: leaving it is one.
* `CobordismSingularities.MovingPoint.not_isSmoothing_stay`: it is no smoothing.
-/

namespace CobordismSingularities.MovingPoint

open Bundle HigherBord Filter

open scoped Topology ContDiff

/-- The absolute value of a function is not differentiable at a simple zero of the function. -/
theorem not_hasDerivAt_abs_comp {g : ℝ → ℝ} {a d : ℝ} (hg : HasDerivAt g d 0) (h0 : g 0 = 0)
    (hd : d ≠ 0) : ¬ HasDerivAt (fun t => |g t|) a 0 := fun h => by
  have hmin : IsLocalMin (fun t => |g t|) 0 := Eventually.of_forall fun t => by simp [h0]
  have ha : a = 0 := hmin.hasDerivAt_eq_zero h
  have h1 := (hasDerivAt_iff_tendsto_slope.1 hg).abs
  have h2 := (hasDerivAt_iff_tendsto_slope.1 h).abs
  refine hd (abs_eq_zero.1 ?_)
  rw [← abs_zero, ← ha]
  exact tendsto_nhds_unique h1 (h2.congr fun t => by simp [slope, h0, abs_mul])

/-- Leaving the point where it is moves it by a fibrewise injective immersion. -/
theorem isSmoothingMap_stay : IsSmoothingMap 0 (movingDatum.smoothingDomain movingFrames 0)
    {w | w.1.2 = (place (w.1.1.1 0), 0) ∧ w.2 = w.1.2} := by
  have hD : ∀ p : ExtSimplex 1 × PointVector,
      p ∈ movingDatum.smoothingDomain movingFrames 0 ↔ p.2 = (place (p.1.1 0), 0) := fun p =>
    linkVectors_movingShape (p.1.1 0) p.2
  have hz : (0 : ℕ → ℝ) = extendZero 1 (0 : Fin 1 → ℝ) := funext fun i => by simp [extendZero]
  refine ⟨Prod.snd, ?_, continuous_snd.continuousOn,
    fun p _ q _ h => Prod.ext (congrArg Prod.fst h :) (congrArg Prod.snd h :), fun p hp q => ?_,
    fun s₀ => ⟨Set.univ, isOpen_univ, trivial, 1, 1, fun s _ _ => |s.1 0|,
      isSmoothFamily_const Set.univ (continuous_pi fun _ =>
        ((continuous_apply 0).comp continuous_subtype_val).abs),
      fun p hp _ => ⟨fun _ => |p.1.1 0|, 0, ((hD p).1 hp).trans (Prod.ext (place_eq _) hz),
        ((hD p).1 hp).trans (Prod.ext (place_eq _) (hz.trans (by simp)))⟩⟩⟩
  · ext w
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨w.1, (hD _).2 h1, Prod.ext rfl h2.symm⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(hD _).1 hp, rfl⟩
  · have hq : bodySlot 0 q ≠ 0 := by simp [bodySlot]; omega
    rw [(hD p).1 hp]
    refine ⟨?_, rfl⟩
    show place (p.1.1 0) (bodySlot 0 q) = 0
    rw [place_eq]
    exact dif_neg (by omega)

/-- **A move that is no smoothing.** The moving point left where it is gives no smooth family. -/
theorem not_isSmoothing_stay : ¬ movingDatum.IsSmoothing movingFrames
    fun _ => {w | w.1.2 = (place (w.1.1.1 0), 0) ∧ w.2 = w.1.2} := by
  rintro ⟨-, h⟩
  obtain ⟨r, σ, -, hσ⟩ := (StructuredShape.isTuple_zero_iff _ _ _ _).1 h
  obtain ⟨-, -, hG⟩ := hσ 0
  let s₀ : ExtSimplex 1 := ⟨![0, 1], by simp⟩
  let z₀ : movingDatum.below.toStructuredShape.Graph 0 1 :=
    (((place 0, (fun _ => (7 / 8 : ℝ), s₀)), (0, 0)),
      (⟨(0 : ℝ), WithLp.toLp 2 fun _ => (0 : ℝ)⟩ : (movingShape.bundle 0).Total))
  have hz₀ : z₀ ∈ movingDatum.smoothedCylinder movingFrames
      (fun _ => {w | w.1.2 = (place (w.1.1.1 0), 0) ∧ w.2 = w.1.2}) 0 := by
    refine ⟨fun d => ?_, fun d hd => absurd hd (Nat.not_lt_zero _), (place 0, 0),
      ⟨rfl, rfl⟩, 0, 0, ?_, rfl, rfl⟩
    · obtain rfl : d = 0 := Fin.fin_one_eq_zero d
      simp [z₀, StructuredSingularityDatum.linkIntervalsOver, linkIntervals, upperInterval,
        IntSimplex.spatial]
      norm_num
    · funext d
      simp [z₀, linkDirection, Fin.fin_one_eq_zero d]
  obtain ⟨x, hx, hzx⟩ := hG.exists_mem (z := z₀) hz₀
  -- every point of the family lies at the absolute value of the label
  have hM : ∀ y ∈ (σ 0).M, extendZero r y.1 0 = |y.2.2.1 0| := by
    intro y hy
    obtain ⟨F, -, -, hGF⟩ := hG
    obtain ⟨-, -, e, ⟨he, he'⟩, -⟩ := (Set.ext_iff.1 hGF _).2
      ⟨⟨(y, 0), ⟨hy, Submodule.zero_mem _⟩, fun p hp => absurd hp (Nat.not_lt_zero _)⟩, rfl⟩
    have h1 : extendZero r y.1 = place (y.2.2.1 0) :=
      (congrArg Prod.fst he' :).trans (congrArg Prod.fst he :)
    rw [h1, place_eq]
    simp [extendZero]
  obtain ⟨-, c, F, -, hF, -, hT⟩ := (σ 0).submersion x hx
  obtain ⟨e, he, hpe⟩ := hT ![1, -1] (by simp [simplexDirection])
  obtain ⟨γ, hγ, hγ0, hγM⟩ := hF.exists_curve ⟨x, hx, rfl⟩ he
  have hg : HasDerivAt (fun t => (γ t).2.2 0) 1 0 := by
    have := hasDerivAt_pi.1 hγ.snd.snd 0
    rwa [show e.2.2 0 = 1 from congrFun hpe 0] at this
  have hg0 : (γ 0).2.2 0 = 0 := by
    rw [hγ0]
    exact congrFun (congrArg (fun q : TotalInf 1 1 => q.2.2.1) hzx).symm 0
  by_cases hr : 0 < r
  · refine not_hasDerivAt_abs_comp hg hg0 one_ne_zero (a := e.1 ⟨0, hr⟩) ?_
    refine (hasDerivAt_pi.1 hγ.fst ⟨0, hr⟩).congr_of_eventuallyEq ?_
    filter_upwards [hγM] with t ht
    obtain ⟨y, hy, hyt⟩ := ht
    have := hM y hy
    rw [extendZero, dif_pos hr] at this
    rw [← hyt]
    exact this.symm
  · have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (γ t).2.2 0 = 0 := by
      filter_upwards [hγM] with t ht
      obtain ⟨y, hy, hyt⟩ := ht
      have := hM y hy
      rw [extendZero, dif_neg hr, eq_comm, abs_eq_zero] at this
      rw [← hyt]
      exact this
    exact one_ne_zero (hg.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev))

end CobordismSingularities.MovingPoint
