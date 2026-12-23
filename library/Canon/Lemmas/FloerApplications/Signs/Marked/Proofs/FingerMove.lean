/-
Lemmas only: the two sides of a small finger are joined by triangles, from windows and signed
triangle maps.
-/
import Canon.Lemmas.FloerApplications.Signs.Finger.Slices
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.FingerPair
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.Isotopy
import Canon.Lemmas.FloerApplications.Signs.Triangle.FreeJumps
import Canon.Lemmas.FloerAnalysis.ISO.BandTops

/-!
# A small finger and triangles

At a small finger the lens between the two new crossings avoids both kinds of marked points, as
the bands do, so near the complex structure it gives units of the blocked differential on the
pairs of new generators.  With windows about the crossings and their shifts along the bands, and
a signed triangle map with units on the shifts, that map is then bijective in homology (Ozsváth and
Szabó, the proof of Theorem 7.3).

## Main results

* `FarFloer.Signs.HasFingerShifts`, `FarFloer.Signs.HasFingerTriangleMaps`: the two inputs.
* `FarFloer.Signs.eventually_hasPairUnits_finger`: the units on the pairs of a small finger.
* `FarFloer.Signs.hasJoinedFingers_of_triangleMaps`: the fingers.
-/

open Set Function Filter Topology HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.BP
  FloerAnalysis.Isotopy PointedDiagram FurtherNotions.SignedKnotFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FarFloer.Signs

/-- The crossings of a small finger shift along the bands as little as wished and, with the two
born at the tangency, have windows. -/
def HasFingerShifts : Prop :=
  ∀ (D : PointedDiagram) (z : Finset D.Surface), IsRigid D z →
    ∀ (G : Fin D.d → ℝ × ℝ → D.Surface) (a : ℝ) (i₀ : Fin D.d) (u₀ : ℝ)
      (q : ℝ → ℝ) (ρ : ℝ), IsBandFamily (range D.w ∪ ↑z) G →
      IsTangencyAt G (fun _ u => a * Real.sin u) (fun j => D.lower j ∘ Circle.exp) i₀ u₀ q ρ →
      ∀ δ > (0 : ℝ), ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ (hX : IsDiagramFamily D (bandCurve G (-(c * a), 0)))
        (hY : IsDiagramFamily D (bandCurve G (c * a, 0)))
        (hxX : CurveFamily.Crosses D.lower (bandCurve G (-(c * a), 0)))
        (hxY : CurveFamily.Crosses D.lower (bandCurve G (c * a, 0))),
        IsRigid (withCircles (isDiagramFamily_lower D) hX hxX) z →
        IsRigid (withCircles (isDiagramFamily_lower D) hY hxY) z →
        ∀ s ∈ Ioo (u₀ - ρ) u₀, ∀ t ∈ Ioo u₀ (u₀ + ρ),
          q s = c * (a * Real.sin s) → q t = c * (a * Real.sin t) →
          (∀ u ∈ Ioo s t, q u ≠ c * (a * Real.sin u)) →
            ∃ T, IsBandShift G δ D.lower (bandCurve G (-(c * a), 0)) (bandCurve G (c * a, 0)) T ∧
              HasFingerWindows D z D.lower (bandCurve G (-(c * a), 0)) (bandCurve G (c * a, 0)) T
                (G i₀ (s, q s)) (G i₀ (t, q t))

/-- Across a small finger there are signed triangle maps through the top crossings with units on all
short shifts. -/
def HasFingerTriangleMaps : Prop :=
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
            HasSignedTriangleMaps z (isDiagramFamily_lower D) hX hY hxX hxY
              (SymmetricProductSpace.mk (topPoint G (-(c * a), 0) (c * a, 0)))
              (IsTranslateBy D.lower T)

variable {D : PointedDiagram} {z : Finset D.Surface}

/-- **The pairs of a small finger.**  The two crossings born at the tangency carry units, in one
of the two orders. -/
theorem eventually_hasPairUnits_finger {G : Fin D.d → ℝ × ℝ → D.Surface} {h : Fin D.d → ℝ → ℝ}
    {i₀ : Fin D.d} {u₀ ρ : ℝ} {q : ℝ → ℝ} (hG : IsBandFamily (range D.w ∪ ↑z) G)
    (W : IsTangencyAt G h (fun j => D.lower j ∘ Circle.exp) i₀ u₀ q ρ) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ (Y : Fin D.d → Circle → D.Surface) (hY : IsDiagramFamily D Y)
      (hxY : CurveFamily.Crosses D.lower Y), (∀ i, range (Y i) = range (bandGraph G h c i)) →
      IsRigid (withCircles (isDiagramFamily_lower D) hY hxY) z →
        ∃ s ∈ Ioo (u₀ - ρ) u₀, ∃ t ∈ Ioo u₀ (u₀ + ρ), q s = c * h i₀ s ∧ q t = c * h i₀ t ∧
          (∀ u ∈ Ioo s t, q u ≠ c * h i₀ u) ∧
          ∃ p p', ({p, p'} : Set D.Surface) = {G i₀ (s, q s), G i₀ (t, q t)} ∧
            HasPairUnits (withCircles (isDiagramFamily_lower D) hY hxY) z p p' := by
  have hα : IsCircleSystem (∅ : Set D.Surface) fun j => D.lower j ∘ Circle.exp :=
    isCircleSystem_comp_exp D.lower_isSmoothEmbedding D.lower_disjoint fun i => disjoint_empty _
  filter_upwards [nhdsWithin_le_nhds
      (W.exists_crossings hG hα (U := fun _ => univ) fun _ => univ_mem).2,
    nhdsWithin_le_nhds (W.eventually_isGraphLens hG hα), self_mem_nhdsWithin]
    with c hcross hlens hc Y hY hxY hYr hRY
  obtain ⟨-, -, T, -, -, -, hpos⟩ := hcross hc.ne'
  obtain ⟨s, hs, t, ht, hqs, hqt, hne, -⟩ := hpos hc
  obtain ⟨lo, hi, L, hbox⟩ := hlens hc s hs t ht hqs hqt hne
  refine ⟨s, hs, t, ht, hqs, hqt, hne, ?_⟩
  set E := withCircles (isDiagramFamily_lower D) hY hxY
  have hlow : ∀ u ∈ Ioo lo hi, ∀ v, |v| < ρ →
      (G i₀ (u, v) ∈ circleSet E.lower ↔ v = q u) := fun u hu v hv => by
    rw [← (hbox u hu v hv).1, show (⋃ j, range (D.lower j ∘ Circle.exp)) = circleSet E.lower from
      iUnion_congr fun j => Circle.exp_surjective.range_comp (D.lower j)]
  have hupp : ∀ u ∈ Ioo lo hi, ∀ v, |v| < ρ →
      (G i₀ (u, v) ∈ circleSet E.upper ↔ v = c * h i₀ u) := fun u hu v hv => by
    rw [← (hbox u hu v hv).2, show (⋃ i, range (bandGraph G h c i)) = circleSet E.upper from
      iUnion_congr fun i => (hYr i).symm]
  have hoff : ∀ x ∈ range D.w ∪ (z : Set D.Surface),
      x ∉ G i₀ '' openGraphLens q (fun u => c * h i₀ u) s t := by
    rintro x hx ⟨y, hy, rfl⟩
    exact hG.notMem i₀ y ((abs_lt.2 (L.openGraphLens_subset hy).2).trans_le L.height) hx
  obtain ⟨p, p', -, hpair, hu⟩ := L.exists_isUnit_blockedDifferential (D := E) hRY (hG.isBand i₀)
    hlow hupp (fun m => hoff _ (Or.inl ⟨m, rfl⟩)) fun p hp => hoff p (Or.inr hp)
  exact ⟨p, p', hpair, hu⟩

/-- A rigid diagram with upper circles on small waves is joined to that with the waves. -/
theorem exists_bandCurve_copy {G : Fin D.d → ℝ × ℝ → D.Surface}
    (hG : IsBandFamily (range D.w ∪ ↑z) G) {v : ℝ × ℝ} (hv : |v.1| + |v.2| < 1)
    {X : Fin D.d → Circle → D.Surface} {hX : IsDiagramFamily D X}
    {hxX : CurveFamily.Crosses D.lower X} (hr : ∀ i, range (X i) = range (bandCurve G v i))
    (hRX : IsRigid (withCircles (isDiagramFamily_lower D) hX hxX) z) :
    ∃ (h : IsDiagramFamily D (bandCurve G v)) (hx : CurveFamily.Crosses D.lower (bandCurve G v)),
      IsRigid (withCircles (isDiagramFamily_lower D) h hx) z ∧
      AreJoinedByTriangles ⟨withCircles (isDiagramFamily_lower D) hX hxX, z⟩
        ⟨withCircles (isDiagramFamily_lower D) h hx, z⟩ := by
  set E := withCircles (isDiagramFamily_lower D) hX hxX
  have hs := hG.isCircleSystem_waveGraph hv
  have hr' : range (range ∘ X) = range (range ∘ bandCurve G v) := congrArg range (funext hr)
  have hdis : Pairwise fun i j => Disjoint (range (bandCurve G v i)) (range (bandCurve G v j)) :=
    fun i j hij => by
      simpa only [hr] using hX.disjoint hij
  have hoff : ∀ i, Disjoint (range (X i)) (range D.w ∪ ↑z) := fun i => by
    rw [hr i, hG.range_bandCurve]
    exact disjoint_left.2 fun x ⟨u, hu⟩ => hu ▸ hs.notMem i u
  have hi : IsSmoothCircleIsotopy (range D.w ∪ ↑z) X (bandCurve G v) :=
    isSmoothCircleIsotopy_range_eq_right ⟨fun i p => X i p.2,
      fun i => (hX.isSmoothEmbedding i).contMDiff.comp contMDiff_snd, rfl, rfl,
      fun _ _ => ⟨fun i => ⟨hX.isSmoothEmbedding i, hoff i⟩, hX.disjoint⟩⟩ hr'
  have h : IsDiagramFamily D (bandCurve G v) :=
    hX.move ((finite_range D.w).union z.finite_toSet).isClosed subset_union_left hi
      (fun i => hs.isSmoothEmbedding_circleDescent i) hdis
  have hx : CurveFamily.Crosses D.lower (bandCurve G v) :=
    crosses_of_range_eq D.lower_isSmoothEmbedding D.lower_disjoint hX.isSmoothEmbedding hX.disjoint
      (fun i => hs.isSmoothEmbedding_circleDescent i) hdis hxX hr'.symm
  exact ⟨h, hx, isRigid_withUpper (D := E) hRX (disjoint_lower_of_isRigid hRX)
      ⟨h.isSmoothEmbedding, h.disjoint, h.w_notMem, h.component⟩ hx hi,
    areJoinedByTriangles_of_range_eq (D := E) hRX
      (isSmoothCircleIsotopy_range_eq_right hi hr'.symm) hr'
      ⟨hX.isSmoothEmbedding, hX.disjoint, hX.w_notMem, hX.component⟩
      ⟨h.isSmoothEmbedding, h.disjoint, h.w_notMem, h.component⟩ hxX hx⟩

/-- The top crossings of two small waves are on both families. -/
theorem mk_topPoint_mem {G : Fin D.d → ℝ × ℝ → D.Surface}
    (hG : IsBandFamily (range D.w ∪ ↑z) G) (v v' : ℝ × ℝ) :
    SymmetricProductSpace.mk (topPoint G v v') ∈
      torus (range ∘ bandCurve G v) ∩ torus (range ∘ bandCurve G v') :=
  ⟨⟨_, fun k => (topPoint_mem hG v v' k).1, rfl⟩, _, fun k => (topPoint_mem hG v v' k).2, rfl⟩

/-- **The sides of small fingers are joined by triangles**, from windows, signed triangle maps and
differentials that square to zero. -/
theorem hasJoinedFingers_of_triangleMaps
    (hsq : ∀ (D : PointedDiagram) (z : Finset D.Surface), IsRigid D z → HasBlockedSquareZero D z)
    (hshift : HasFingerShifts) (hmaps : HasFingerTriangleMaps) : HasJoinedFingers := by
  intro D z hR G a i₀ u₀ q ρ hG htan
  have ha : a ≠ 0 := fun h => by simpa [h] using htan.birth
  have hrange : ∀ c : ℝ, bandGraph G (fun _ u => a * Real.sin u) c = waveGraph G (c * a, 0) :=
    fun c => funext₂ fun i u => by simp [bandGraph, waveGraph, wave, mul_assoc]
  obtain ⟨δ, hδ, hmap⟩ := hmaps D z hR G a i₀ u₀ q ρ hG htan
  filter_upwards [eventually_hasPairUnits_finger hG htan, hmap,
    hshift D z hR G a i₀ u₀ q ρ hG htan δ hδ, self_mem_nhdsWithin,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / |a| by positivity)]
    with c hpairs hc hwins hc₀ hc₁ X Y hX hY hxX hxY hXr hYr hRX hRY
  have hsmall : |c * a| + |(0 : ℝ)| < 1 := by
    rw [abs_zero, add_zero, abs_mul, abs_of_pos hc₀]
    exact (lt_div_iff₀ (abs_pos.2 ha)).1 hc₁.2
  have hsmall' : |-(c * a)| + |(0 : ℝ)| < 1 := by rwa [abs_neg]
  have hne : ((-(c * a), 0) : ℝ × ℝ) ≠ (c * a, 0) := fun e => by
    have : c * a = 0 := by linarith [congrArg Prod.fst e]
    exact mul_ne_zero hc₀.ne' ha this
  have hXr' : ∀ i, range (X i) = range (bandCurve G (-(c * a), 0) i) := fun i => by
    rw [hXr i, hG.range_bandCurve, hrange, neg_mul]
    rfl
  have hYr' : ∀ i, range (Y i) = range (bandCurve G (c * a, 0) i) := fun i => by
    rw [hYr i, hG.range_bandCurve, hrange]
    rfl
  -- the families of the waves in place of the given ones
  obtain ⟨hX₀, hxX₀, hRX₀, hXX⟩ := exists_bandCurve_copy hG hsmall' hXr' hRX
  obtain ⟨hY₀, hxY₀, hRY₀, hYY⟩ := exists_bandCurve_copy hG hsmall hYr' hRY
  have hθ := mk_topPoint_mem hG (-(c * a), 0) (c * a, 0)
  obtain ⟨s, hs, t, ht, hqs, hqt, hst, p, p', hpp, hpair⟩ :=
    hpairs _ hY₀ hxY₀ (fun i => by rw [hG.range_bandCurve, hrange]; rfl) hRY₀
  obtain ⟨T, hTs, hwin⟩ := hwins hX₀ hY₀ hxX₀ hxY₀ hRX₀ hRY₀ s hs t ht hqs hqt hst
  have hwin' : HasFingerWindows D z D.lower (bandCurve G (-(c * a), 0)) (bandCurve G (c * a, 0))
      T p p' := by
    rcases Set.pair_eq_pair_iff.1 hpp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hwin, hwin.symm]
  have hxy : CurveFamily.Crosses (bandCurve G (-(c * a), 0)) (bandCurve G (c * a, 0)) :=
    (hG.isTransverse_waveGraph hsmall' hsmall hne).velocity_circleDescent
      (hG.isCircleSystem_waveGraph hsmall') (hG.isCircleSystem_waveGraph hsmall)
  exact (hXX.trans (areJoinedByTriangles_of_birth hRX₀ hRY₀ hxy hθ.1 hθ.2
    (hasFreeJumps_bandCurve subset_rfl hG hsmall' hsmall hne hθ.1 hθ.2) hwin' hpair (hsq _ _ hRY₀)
    (hsq _ _ hRX₀) (hc hX₀ hY₀ hxX₀ hxY₀ hRX₀ hRY₀ T hTs)).symm).trans hYY.symm

end FarFloer.Signs

end
