/-
Lemmas only: the signed triangle maps of a small finger.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.WaveTriple
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.FingerMove
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.TriangleMaps

/-!
# The signed triangle maps of a small finger

The two waves of a small finger meet on the cores where the sine vanishes, off the lower circles,
and with them the lower circles form an admissible triple, as a rigid marking is a witness off
the bands.  So the maps of both directions follow from signed ends, base systems, the cycle at
the top of two waves and one triangle to each short shift (Ozsváth and Szabó, Theorem 7.3).

## Main results

* `FarFloer.Signs.HasWaveTopCycle`, `FarFloer.Signs.HasFingerCounts`: the inputs.
* `FarFloer.Signs.isAdmissible_waves`: the triple is admissible.
* `FarFloer.Signs.hasFingerTriangleMaps_of_counts`: the maps.
-/

open Set Function Filter Topology Finsupp HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.BP
open FloerAnalysis.Isotopy
open scoped Manifold ContDiff Real

noncomputable section

namespace FarFloer.Signs

/-- The top of two waves in bands off both kinds of points is a cycle of some system at some path
near the complex structure in each generic set. -/
def HasWaveTopCycle : Prop :=
  ∀ (D : PointedDiagram) (z : Finset D.Surface) (G : Fin D.d → ℝ × ℝ → D.Surface) (v v' : ℝ × ℝ),
    IsBandFamily (range D.w ∪ ↑z) G → |v.1| + |v.2| < 1 → |v'.1| + |v'.2| < 1 → v ≠ v' →
    (∀ i, range (D.lower i) = range (bandCurve G v i)) →
    (∀ i, range (D.upper i) = range (bandCurve G v' i)) →
    ∀ (A : AnalyticData D) (θ : D.Generator),
      θ.1 = SymmetricProductSpace.mk (topPoint G v v') →
    ∀ Good : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) → Prop,
      A.HoldsForGenericPath Good →
    ∀ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d)),
      ∃ J ∈ O, A.IsPath J ∧ Good J ∧
        ∃ o : CoherentOrientation {K | A.IsPath K} (torus (range ∘ D.lower))
            (torus (range ∘ D.upper)),
          blockedDifferential z o J (single θ 1) = 0

/-- Across a small finger, near the complex structure one triangle goes through the top to each
short shift. -/
def HasFingerCounts : Prop :=
  ∀ (D : PointedDiagram) (z : Finset D.Surface), IsRigid D z →
    ∀ (G : Fin D.d → ℝ × ℝ → D.Surface) (a : ℝ) (i₀ : Fin D.d) (u₀ : ℝ)
      (q : ℝ → ℝ) (ρ : ℝ), IsBandFamily (range D.w ∪ ↑z) G →
      IsTangencyAt G (fun _ u => a * Real.sin u) (fun j => D.lower j ∘ Circle.exp) i₀ u₀ q ρ →
      ∃ δ > (0 : ℝ), ∀ᶠ c in 𝓝[>] (0 : ℝ),
        ∀ (hX : IsDiagramFamily D (bandCurve G (-(c * a), 0)))
          (hY : IsDiagramFamily D (bandCurve G (c * a, 0)))
          (hxX : CurveFamily.Crosses D.lower (bandCurve G (-(c * a), 0)))
          (hxY : CurveFamily.Crosses D.lower (bandCurve G (c * a, 0))),
        IsRigid (withCircles (isDiagramFamily_lower D) hX hxX) z →
        IsRigid (withCircles (isDiagramFamily_lower D) hY hxY) z →
          ∀ T, IsBandShift G δ D.lower (bandCurve G (-(c * a), 0)) (bandCurve G (c * a, 0)) T →
            ∀ hXY h3, ∀ Δ : MultiAnalyticData
                (moveTriple (isDiagramFamily_lower D) hX hY hxX hXY hxY h3),
              HasNearTriangleCounts z Δ
                (SymmetricProductSpace.mk (topPoint G (-(c * a), 0) (c * a, 0)))
                (IsTranslateBy D.lower T)

variable {D : PointedDiagram} {z : Finset D.Surface}

/-- A rigid marking off the bands makes the triple of the lower circles and two nearby waves
admissible. -/
theorem isAdmissible_waves {G : Fin D.d → ℝ × ℝ → D.Surface}
    (hG : IsBandFamily (range D.w ∪ ↑z) G) {v v' : ℝ × ℝ}
    (hsum : |v.1| + |v.2| + (|v'.1 - v.1| + |v'.2 - v.2|) < 1) (hne : v ≠ v')
    {hX : IsDiagramFamily D (bandCurve G v)} {hY : IsDiagramFamily D (bandCurve G v')}
    {hxX : CurveFamily.Crosses D.lower (bandCurve G v)}
    {hxY : CurveFamily.Crosses D.lower (bandCurve G v')}
    (hRX : IsRigid (withCircles (isDiagramFamily_lower D) hX hxX) z)
    (hXY : CurveFamily.Crosses (bandCurve G v) (bandCurve G v'))
    (h3 : circleSet D.lower ∩ circleSet (bandCurve G v) ∩ circleSet (bandCurve G v') = ∅) :
    (moveTriple (isDiagramFamily_lower D) hX hY hxX hXY hxY h3).IsAdmissible := by
  have hv : |v.1| + |v.2| < 1 := by linarith [abs_nonneg (v'.1 - v.1), abs_nonneg (v'.2 - v.2)]
  set M := moveTriple (isDiagramFamily_lower D) hX hY hxX hXY hxY h3
  have hwit := isCircleWitness_of_isRigid hRX
  have : ConnectedSpace D.Surface := D.isOfType.connectedSpace
  have hzero : ∀ {φ : D.Surface → ℤ}, M.IsMultiPeriodicDomain φ →
      (∀ p ∉ ⋃ i, ⋃ r, range (M.curve i r), 0 ≤ φ p) →
      ∀ p ∉ ⋃ i, ⋃ r, range (M.curve i r), φ p = 0 := fun {φ} hφ hpos p hp => by
    have hall : ∀ i, p ∉ ⋃ r, range (M.curve i r) := fun i hi => hp (mem_iUnion.2 ⟨i, hi⟩)
    have hb0 : (range D.w).Nonempty :=
      let ⟨m, _, _⟩ := M.component 0 p (hall 0)
      ⟨_, mem_range_self m⟩
    exact eq_zero_of_nonneg_waves hG hv (by linarith) hne (M.isCurveFamily_curve 0) h3
      (M.finite_inter (show (0 : Fin 3) ≠ 2 by decide))
      (fun y hy => (withCircles (isDiagramFamily_lower D) hX hxX).exists_isCrossingChart hy)
      Subset.rfl hb0 hwit hφ.isSplit (fun y hy => (hφ 0).2.1 y hy)
      (fun x hx => hpos x fun hm => (mem_iUnion.1 hm).elim hx) hall
  exact fun φ hφ ⟨p, hp, hφp⟩ =>
    ⟨by
      by_contra hneg
      push Not at hneg
      exact hφp (neg_eq_zero.1 (hzero hφ.neg (fun x hx => neg_nonneg.2 (hneg x hx)) p hp)), by
      by_contra hneg
      push Not at hneg
      exact hφp (hzero hφ hneg p hp)⟩

/-- The signed triangle maps of two nearby waves from the counts at their top. -/
theorem hasSignedTriangleMaps_waves (hends : HasSignedEnds) (hbase : HasBaseTriangleSystems)
    (hcycle : HasWaveTopCycle) {G : Fin D.d → ℝ × ℝ → D.Surface}
    (hG : IsBandFamily (range D.w ∪ ↑z) G) {v v' : ℝ × ℝ}
    (hsum : |v.1| + |v.2| + (|v'.1 - v.1| + |v'.2 - v.2|) < 1) (hv' : |v'.1| + |v'.2| < 1)
    (hne : v ≠ v') {hX : IsDiagramFamily D (bandCurve G v)}
    {hY : IsDiagramFamily D (bandCurve G v')}
    {hxX : CurveFamily.Crosses D.lower (bandCurve G v)}
    {hxY : CurveFamily.Crosses D.lower (bandCurve G v')}
    (hRX : IsRigid (withCircles (isDiagramFamily_lower D) hX hxX) z)
    (hRY : IsRigid (withCircles (isDiagramFamily_lower D) hY hxY) z)
    (hmeet : ∀ i t, wave (v - v') t = 0 → G i (t, wave v' t) ∉ circleSet D.lower)
    (R : SymmetricProductSpace D.Surface D.d → SymmetricProductSpace D.Surface D.d → Prop)
    (hcount : ∀ hXY h3, ∀ Δ : MultiAnalyticData
        (moveTriple (isDiagramFamily_lower D) hX hY hxX hXY hxY h3),
      HasNearTriangleCounts z Δ (SymmetricProductSpace.mk (topPoint G v v')) R) :
    HasSignedTriangleMaps z (isDiagramFamily_lower D) hX hY hxX hxY
      (SymmetricProductSpace.mk (topPoint G v v')) R := by
  have hv : |v.1| + |v.2| < 1 := by linarith [abs_nonneg (v'.1 - v.1), abs_nonneg (v'.2 - v.2)]
  have hXY : CurveFamily.Crosses (bandCurve G v) (bandCurve G v') :=
    (hG.isTransverse_waveGraph hv hv' hne).velocity_circleDescent (hG.isCircleSystem_waveGraph hv)
      (hG.isCircleSystem_waveGraph hv')
  have h3 := Based.Isotopy.inter_waves_eq_empty hG hv hv' (A := circleSet D.lower) hmeet
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData
    (moveTriple (isDiagramFamily_lower D) hX hY hxX hXY hxY h3)
  have hadm := isAdmissible_waves (hY := hY) (hxY := hxY) hG hsum hne hRX hXY h3
  refine hasSignedTriangleMaps_of_triple hends hbase hadm
    (fun p hp => ⟨fun h => hRX.notMem_circleSet hp (Or.inl h),
      fun h => hRX.notMem_circleSet hp (Or.inr h), fun h => hRY.notMem_circleSet hp (Or.inr h)⟩)
    (exists_sum_degree_bandCurve hG (fun k => (hX.isSmoothEmbedding k).isEmbedding.continuous)
      fun k => (hY.isSmoothEmbedding k).isEmbedding.continuous)
    (fun y y' => nonempty_whitneyClass_bandCurve hG hv hv' y.2.1 y.2.2 y'.2.1 y'.2.2)
    ⟨_, ⟨_, fun k => (topPoint_mem hG v v' k).1, rfl⟩, _, fun k => (topPoint_mem hG v v' k).2, rfl⟩
    R Δ (hcycle (withCircles hX hY hXY) z G v v' hG hv hv' hne (fun _ => rfl) (fun _ => rfl)
      (Δ.pairData 1 2 (by decide)) _ rfl) (hcount hXY h3 Δ)

/-- **The signed triangle maps of small fingers**, from signed ends, base systems, the cycle at
the top and the counts of the short shifts. -/
theorem hasFingerTriangleMaps_of_counts (hends : HasSignedEnds) (hbase : HasBaseTriangleSystems)
    (hcycle : HasWaveTopCycle) (hcounts : HasFingerCounts) : HasFingerTriangleMaps := by
  intro D z hR G a i₀ u₀ q ρ hG W
  have ha : a ≠ 0 := fun h => by simpa [h] using W.birth
  obtain ⟨δ, hδ, hc⟩ := hcounts D z hR G a i₀ u₀ q ρ hG W
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hc, self_mem_nhdsWithin,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (3 * |a|) by positivity)]
    with c hc hc₀ hc₁ hX hY hxX hxY hRX hRY T hT
  have h3a : 3 * |c * a| < 1 := by
    rw [abs_mul, abs_of_pos hc₀]
    have := (lt_div_iff₀ (by positivity)).1 hc₁.2
    linarith
  have hne : ((-(c * a), 0) : ℝ × ℝ) ≠ (c * a, 0) := fun e => by
    have : c * a = 0 := by linarith [congrArg Prod.fst e]
    exact mul_ne_zero hc₀.ne' ha this
  have hmeet : ∀ r : ℝ, ∀ i t, wave ((r, 0) - (-r, 0)) t = 0 → r ≠ 0 →
      G i (t, wave (-r, 0) t) ∉ circleSet D.lower := fun r i t h hr hm => by
    have ht : Real.sin t = 0 := by
      simp only [wave, Prod.fst_sub, Prod.snd_sub, sub_neg_eq_add, sub_zero, zero_mul, add_zero,
        mul_eq_zero] at h
      exact h.resolve_left fun h => hr (by linarith)
    obtain ⟨j, s, hs⟩ := mem_iUnion.1 hm
    obtain ⟨σ, rfl⟩ := Circle.exp_surjective s
    exact W.ne_of_eq_zero i j σ t (by simp [ht]) (hs.trans (by simp [wave, ht]))
  have habs : |c * a - -(c * a)| = 2 * |c * a| := by
    rw [sub_neg_eq_add, ← two_mul, abs_mul, abs_two]
  have hca := mul_ne_zero hc₀.ne' ha
  have hX₀ : ∀ i t, wave ((-(c * a), 0) - (c * a, 0)) t = 0 →
      G i (t, wave (c * a, 0) t) ∉ circleSet D.lower := fun i t h => by
    have := hmeet (-(c * a)) i t (by rwa [neg_neg]) (neg_ne_zero.2 hca)
    rwa [neg_neg] at this
  exact hasSignedTriangleMaps_waves hends hbase hcycle hG
    (by simp only [abs_neg, abs_zero, add_zero, sub_zero, habs]; linarith)
    (by simp only [abs_zero, add_zero]; linarith [abs_nonneg (c * a)]) hne hRX hRY hX₀ _
    (hc hX hY hxX hxY hRX hRY T hT)

end FarFloer.Signs

end
