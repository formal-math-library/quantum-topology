/-
Lemmas only: one triangle to each short shift of a small finger.
-/
import Canon.Lemmas.FloerApplications.Signs.Counts.Proofs.RegionTriangle
import Canon.Lemmas.FloerApplications.Signs.Finger.Proofs.FingerRegions
import Canon.Lemmas.FloerApplications.Signs.Finger.ShiftDomains
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.FingerMaps
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.NearCounts

/-!
# The counts of a small finger

The crossings along a short shift and the top of the two waves bound small regions, which stay off
the angles opposite the top.  So they give the only non-negative class between these generators
that avoids the basepoints and the marked points, and every disc at the three vertices is seen
outside them.  Hence near the complex structure one triangle goes to each short shift.

## Main results

* `FarFloer.Signs.hasNearTriangleCounts_waves`: the counts at given regions.
* `FarFloer.Signs.hasFingerCounts`: the counts of small fingers.
-/

open Set Function Filter Metric Topology Complex HeegaardFloer Manifold3 FloerAnalysis
open FloerAnalysis.BP FloerAnalysis.Isotopy FloerAnalysis.HS
open scoped Manifold ContDiff Real ENNReal

noncomputable section

namespace FarFloer.Signs

variable {D : PointedDiagram} {z : Finset D.Surface}

/-- **The counts at given regions.** -/
theorem hasNearTriangleCounts_waves {G : Fin D.d → ℝ × ℝ → D.Surface}
    (hG : IsBandFamily (range D.w ∪ ↑z) G) {b : ℝ} (hb : b ≠ 0) (hb1 : 3 * |b| < 1)
    {v v' : ℝ × ℝ} (hv : v = (-b, 0)) (hv' : v' = (b, 0))
    {hX : IsDiagramFamily D (bandCurve G v)} {hY : IsDiagramFamily D (bandCurve G v')}
    {hxX : CurveFamily.Crosses D.lower (bandCurve G v)}
    {hxY : CurveFamily.Crosses D.lower (bandCurve G v')}
    (hRX : IsRigid (withCircles (isDiagramFamily_lower D) hX hxX) z)
    (hRY : IsRigid (withCircles (isDiagramFamily_lower D) hY hxY) z)
    {hXY : CurveFamily.Crosses (bandCurve G v) (bandCurve G v')}
    {h3 : circleSet D.lower ∩ circleSet (bandCurve G v) ∩ circleSet (bandCurve G v') = ∅}
    (Δ : MultiAnalyticData (moveTriple (isDiagramFamily_lower D) hX hY hxX hXY hxY h3))
    {ε : ℝ} (hε : 0 < ε)
    {R : SymmetricProductSpace D.Surface D.d → SymmetricProductSpace D.Surface D.d → Prop}
    (hR : ∀ (x : (withCircles (isDiagramFamily_lower D) hX hxX).Generator)
        (u : (withCircles (isDiagramFamily_lower D) hY hxY).Generator), R x.1 u.1 →
      ∃ r r' : Fin D.d → D.Surface,
        SymmetricProductSpace.mk r = x.1 ∧ SymmetricProductSpace.mk r' = u.1 ∧
          ∀ k, ∃ i, r k ∈ range (bandCurve G v i) ∧
            HasWaveRegion G D.lower ε v v' k i (r k) (r' k)) :
    HasNearTriangleCounts z Δ (SymmetricProductSpace.mk (topPoint G v v')) R := by
  subst hv hv'
  have habs : |b - -b| = 2 * |b| := by rw [sub_neg_eq_add, ← two_mul, abs_mul, abs_two]
  have hv : |((-b, 0) : ℝ × ℝ).1| + |((-b, 0) : ℝ × ℝ).2| < 1 := by
    simp only [abs_neg, abs_zero, add_zero]; linarith [abs_nonneg b]
  have hv' : |((b, 0) : ℝ × ℝ).1| + |((b, 0) : ℝ × ℝ).2| < 1 := by
    simp only [abs_zero, add_zero]; linarith [abs_nonneg b]
  have hne : ((-b, 0) : ℝ × ℝ) ≠ (b, 0) := fun e => hb (by linarith [congrArg Prod.fst e])
  let M := moveTriple (isDiagramFamily_lower D) hX hY hxX hXY hxY h3
  have hadm : M.IsAdmissible := isAdmissible_waves hG
    (by simp only [abs_neg, abs_zero, add_zero, sub_zero, habs]; linarith) hne hRX hXY h3
  let θ : M.Generator 1 2 := ⟨_, ⟨_, fun k => (topPoint_mem hG (-b, 0) (b, 0) k).1, rfl⟩,
    _, fun k => (topPoint_mem hG (-b, 0) (b, 0) k).2, rfl⟩
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  refine hasNearTriangleCounts_of_eventually Δ fun x u hxu => ?_
  obtain ⟨r, r', hrx, hru, hreg⟩ := hR x u hxu
  choose ι hrι Kr Er Φ Ψ χ hreg hKr hΨx hΨv hΨy using hreg
  -- the bands of the regions are a permutation
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin D.d), ∀ k, r k ∈ range (bandCurve G (-b, 0) (σ k)) := by
    obtain ⟨q, hq, he⟩ := x.2.2
    obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff q r).1 (he.trans hrx.symm)
    exact ⟨σ, fun k => hq (σ k)⟩
  obtain rfl : ι = σ := funext fun k => by_contra fun hne' =>
    disjoint_left.1 (hX.disjoint hne') (hrι k) (hσ k)
  set E := ⋃ k, Kr k
  have hKc : ∀ k, IsCompact (Kr k) := fun k => by
    rw [← (hreg k).region.image_eq]
    exact (isCompact_closedBall 0 1).image_of_continuousOn (hreg k).region.inv_continuousOn
  have hEc : IsClosed E := isClosed_iUnion_of_finite fun k => (hKc k).isClosed
  have hEs : E ⊆ ⋃ i, G i '' {q | |q.2| < 1 ∧
      ε - 1 < Real.cos (q.1 - topAngle G (-b, 0) (b, 0) i)} :=
    iUnion_subset fun k => (hKr k).trans fun y hy => mem_iUnion.2 ⟨σ k, hy⟩
  have hdisj : Pairwise (onFun Disjoint Kr) := fun k k' hkk => disjoint_left.2 fun y hy hy' => by
    obtain ⟨q, hq, rfl⟩ := hKr k hy
    obtain ⟨q', hq', e⟩ := hKr k' hy'
    exact hkk (σ.injective (hG.eq_of_apply_eq _ _ q' q hq'.1 hq.1 e).symm)
  have key : ∀ {w : ℝ × ℝ}, |w.1| + |w.2| < 1 → ∀ k,
      circleSet (bandCurve G w) ∩ Kr k ⊆ range (bandCurve G w (σ k)) := by
    rintro w hw k _ ⟨hm, hy⟩
    obtain ⟨q, hq, rfl⟩ := hKr k hy
    obtain ⟨l, hl⟩ := mem_iUnion.1 hm
    have hl' := hl
    rw [hG.range_bandCurve] at hl'
    obtain ⟨t, ht⟩ := hl'
    obtain rfl := hG.eq_of_apply_eq l (σ k) (t, wave w t) q
      ((abs_wave_le w t).trans_lt hw) hq.1 ht
    exact hl
  have hother : ∀ k, ∀ y ∈ Kr k, y ∈ circleSet (bandCurve G (-b, 0)) ∪
      circleSet (bandCurve G (b, 0)) →
      y ∈ range (bandCurve G (-b, 0) (σ k)) ∪ range (bandCurve G (b, 0) (σ k)) := fun k y hy h =>
    h.imp (fun h => key hv k ⟨h, hy⟩) fun h => key hv' k ⟨h, hy⟩
  have hband : ∀ {y}, y ∈ range D.w ∪ ↑z → y ∉ E := fun {y} hy hm => by
    obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 (hEs hm)
    exact hG.notMem i q hq.1 hy
  have hoffw : ∀ {y}, y ∈ range D.w ∪ ↑z → y ∉ ⋃ i, circleSet (M.curve i) := by
    rintro y hy hm
    obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    rcases hy with ⟨m, rfl⟩ | hy
    · exact M.w_notMem m i hi
    · fin_cases i
      exacts [hRX.notMem_circleSet hy (Or.inl hi), hRX.notMem_circleSet hy (Or.inr hi),
        hRY.notMem_circleSet hy (Or.inr hi)]
  set P := {y : D.Surface | y ∉ (⋃ i, circleSet (M.curve i)) ∪ E}
  have hwzP : range D.w ∪ ↑z ⊆ P := fun y hy h => h.elim (hoffw hy) (hband hy)
  have hwP : range M.w ⊆ P := fun y hy => hwzP (Or.inl hy)
  have hdense : Eᶜ ⊆ closure P := fun y hy => mem_closure_iff.2 fun O hO hyO => by
    obtain ⟨w, hw, hw'⟩ := M.dense_compl_curves.inter_open_nonempty _
      (hO.inter hEc.isOpen_compl) ⟨y, hyO, hy⟩
    exact ⟨w, hw.1, fun h => h.elim hw' hw.2⟩
  have hP3 : ∀ y ∈ P, y ∉ circleSet (M.curve 0) ∪ circleSet (M.curve 1) ∪ circleSet (M.curve 2) :=
    fun y hy h => hy (Or.inl (by rcases h with (h | h) | h <;> exact mem_iUnion.2 ⟨_, h⟩))
  have hPK : ∀ y ∈ P, ∀ k, y ∉ Kr k := fun y hy k h => hy (Or.inr (mem_iUnion.2 ⟨k, h⟩))
  have hx : x.1 = SymmetricProductSpace.mk fun k => Ψ k (-I) := by rw [funext hΨx, hrx]
  have hu : u.1 = SymmetricProductSpace.mk fun k => Ψ k I := by rw [funext hΨv, hru]
  have hy : θ.1 = SymmetricProductSpace.mk fun k => Ψ k (-1) := by
    rw [funext hΨy]
    exact (SymmetricProductSpace.mk_eq_mk_iff (topPoint G (-b, 0) (b, 0))
      fun k => topPoint G (-b, 0) (b, 0) (σ k)).2 ⟨σ, rfl⟩
  obtain ⟨u₀, hu₀, -, -, hmult, -⟩ := exists_translateTriangle (M.isCurveFamily_curve 0)
    (M.isCurveFamily_curve 1) (M.isCurveFamily_curve 2) σ hreg hdisj hother hx hy hu hdense hP3
    hPK
  have hP' : ∀ y, y ∉ ⋃ i, circleSet (M.curve i) → y ∉ E → y ∈ P :=
    fun y h h' hm => hm.elim h h'
  have hw₀ : IsWFreeTriangle M.w (Quot.mk _ ⟨u₀, hu₀⟩ :
      TriangleClass (torus (range ∘ M.curve 0)) (torus (range ∘ M.curve 1))
        (torus (range ∘ M.curve 2)) x.1 θ.1 u.1) := fun m n =>
    ⟨fun h => (existsUnique_isTriangleMultiplicity
      (fun k hk => M.w_notMem m 0 (mem_iUnion.2 ⟨k, hk⟩))
      (fun k hk => M.w_notMem m 1 (mem_iUnion.2 ⟨k, hk⟩))
      (fun k hk => M.w_notMem m 2 (mem_iUnion.2 ⟨k, hk⟩)) _).unique h
        (hmult _ (hwP ⟨m, rfl⟩)), fun h => h ▸ hmult _ (hwP ⟨m, rfl⟩)⟩
  refine ⟨P, hwzP, fun y hy => ⟨fun h => hP3 y hy (Or.inl (Or.inl h)),
    fun h => hP3 y hy (Or.inl (Or.inr h)), fun h => hP3 y hy (Or.inr h)⟩,
    fun {Jab Jbc Jac K} hfam => ?_, fun J hJ hlim L hL hLlim => ?_⟩
  · exact rigidTriangles_eq_of_waves (M := M) (v := (-b, 0)) (v' := (b, 0)) (E := E)
      (x := x) (y := θ) (u := u) hG hv
      (by simp only [abs_neg, abs_zero, add_zero, sub_zero, habs]; linarith) hne rfl rfl
      Subset.rfl (isCircleWitness_of_isRigid hRX) (disjoint_left.2 fun y hy => hband (Or.inr hy))
      (exists_between_waves_of_margin hG hv hv' hne (M.isCurveFamily_curve 0) hε hEs) hw₀
      (fun y h h' => hmult y (hP' y h h')) Δ hwP (fun y hy h => hy (Or.inl h))
      (disjoint_left.2 fun y hy h => hy (Or.inr h)) hfam
  · exact eventually_ncard_regionTriangle Δ (i := 0) (j := 1) (l := 2) (by decide) (by decide)
      (by decide) (p := 4) (by norm_num) (by norm_num) hadm σ hreg hdisj (key hv) (key hv') hx hy hu
      hwP hdense hP3 hPK hJ hlim hL hLlim

/-- **The counts of small fingers.** -/
theorem hasFingerCounts : HasFingerCounts := by
  intro D z hR G a i₀ u₀ q ρ hG W
  have ha : a ≠ 0 := fun h => by simpa [h] using W.birth
  have : ConnectedSpace D.Surface := D.isOfType.connectedSpace
  have hα : IsCircleSystem (∅ : Set D.Surface) fun i => D.lower i ∘ Circle.exp :=
    isCircleSystem_comp_exp D.lower_isSmoothEmbedding D.lower_disjoint fun i => disjoint_empty _
  obtain ⟨δ, hδ, ε, hε, hc⟩ :=
    W.exists_fingerRegions hG (PointedDiagram.isCurveFamily_lower D) hα
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hc, self_mem_nhdsWithin,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (3 * |a|) by positivity)]
    with c hc hc₀ hc₁ hX hY hxX hxY hRX hRY T hT
  have h3a : 3 * |c * a| < 1 := by
    rw [abs_mul, abs_of_pos hc₀]
    have := (lt_div_iff₀ (by positivity)).1 hc₁.2
    linarith
  have hca := mul_ne_zero (ne_of_gt hc₀) ha
  have hmem : ∀ {r : Fin D.d → D.Surface} {X : Fin D.d → Circle → D.Surface}
      {x : SymmetricProductSpace D.Surface D.d}, x ∈ torus (range ∘ X) →
      SymmetricProductSpace.mk r = x → ∀ k, ∃ i, r k ∈ range (X i) := fun hx h k =>
    mem_iUnion.1 (mem_iUnion_of_mk_mem (h ▸ hx) k)
  refine fun hXY h3 Δ => hasNearTriangleCounts_waves hG hca h3a rfl rfl hRX hRY Δ hε
    fun x u ⟨r, hr, hrx, hru⟩ => ⟨r, T ∘ r, hrx, hru, fun k => ?_⟩
  obtain ⟨i, hi⟩ := hmem x.2.2 hrx k
  exact ⟨i, hi, (hc rfl rfl hT k i (r k) ⟨hr k, hi⟩).2.1⟩

end FarFloer.Signs

end
