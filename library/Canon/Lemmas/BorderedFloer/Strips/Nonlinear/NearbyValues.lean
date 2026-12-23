/-
The readings of nearby maps converge uniformly.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.CurveValues
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.NearbyEast
import Canon.Lemmas.BorderedFloer.Strips.Source.LevelLifts

/-!
# Uniform convergence of readings

Maps of the source that converge to the curve have, in the flat charts of a model, readings
converging uniformly.  Where they are late curves moved by injective open maps of a part of the
source to the deformed sources, their readings at east infinity are near each puncture holomorphic
functions of the coordinate, real on the edge and tending to zero uniformly; maps with such
readings at all these punctures have readings tending to zero uniformly in the charts there.

## Main definitions

* `BorderedFloer.Strips.CurveModel.HasEastReadings`: holomorphic readings tending to zero.

## Main results

* `BorderedFloer.Strips.CurveModel.eventually_flat_values`: flat charts.
* `BorderedFloer.Strips.CurveModel.exists_east_values`: near a puncture at east infinity.
* `BorderedFloer.Strips.CurveModel.eventually_east_values`: charts at east infinity.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer FloerAnalysis StripCover BorderedRiemannSurface

noncomputable section

namespace BorderedFloer.Strips

/-- What holds eventually near each point of a compact set holds eventually on the set. -/
theorem eventually_forall_of_local {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {Q : ℕ → X → Prop} (h : ∀ r ∈ K, ∀ᶠ a in atTop ×ˢ 𝓝 r, Q a.1 a.2) :
    ∀ᶠ n in atTop, ∀ p ∈ K, Q n p := by
  refine hK.induction_on (p := fun A => ∀ᶠ n in atTop, ∀ p ∈ A, p ∈ K → Q n p) ?_ ?_ ?_ ?_
    |>.mono fun n hn p hp => hn p hp hp
  · exact Eventually.of_forall fun n p hp => hp.elim
  · exact fun A B hAB hB => hB.mono fun n hn p hp => hn p (hAB hp)
  · exact fun A B hA hB => (hA.and hB).mono fun n hn p hp => hp.elim (hn.1 p) (hn.2 p)
  intro r hr
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 (h r hr)
  exact ⟨{p | pb p}, nhdsWithin_le_nhds hpb, hpa.mono fun n hn p hp _ => hab hn hp⟩

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {Js : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}

namespace CurveModel

variable (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ)

/-- The readings of the maps near the puncture `q` in the chart `i` are holomorphic functions of
the coordinate, real on the edge and tending to zero uniformly. -/
def HasEastReadings (f : ℕ → X → H.Surface) (i : Fin M.cover.size) (q : X) : Prop :=
  ∃ r > (0 : ℝ), ∃ d : ℕ → ℂ → ℂ, TendstoUniformlyOn d 0 atTop (closedBall 0 r) ∧
    ∀ᶠ n in atTop, DifferentiableOn ℂ (d n) (ball 0 r) ∧
      (∀ z ∈ ball (0 : ℂ) r, z.im = 0 → (d n z).im = 0) ∧
      ∀ p ∈ (M.cover.chart i).source, ‖levelCoord v (v q) p‖ < r →
        f n p ∈ H.endChart.source ∧ (p ≠ q →
          M.cover.fibreReading M.system M.centre i p (f n p) =
            scalarEquiv.symm (d n (levelCoord v (v q) p)))

/-- In a flat chart a reading has the length of the difference. -/
theorem norm_fibreReading {i : Fin M.cover.size} (hi : Disjoint (M.cover.nbhd i) E) (p : X)
    (z : H.Surface) : ‖M.cover.fibreReading M.system M.centre i p z‖ =
      ‖flatDifference M.system (M.cover.readingChart i) (M.centre p) z‖ := by
  rw [SourceCover.fibreReading, norm_scalarEquiv_symm, SourceCover.readingFactor, if_pos hi,
    norm_mul, norm_inv, norm_frame, inv_one, one_mul]

/-- In a flat chart two readings differ by the length of the difference of the differences. -/
theorem norm_fibreReading_sub {i : Fin M.cover.size} (hi : Disjoint (M.cover.nbhd i) E) (p : X)
    (z z' : H.Surface) : ‖M.cover.fibreReading M.system M.centre i p z -
        M.cover.fibreReading M.system M.centre i p z'‖ =
      ‖flatDifference M.system (M.cover.readingChart i) (M.centre p) z -
        flatDifference M.system (M.cover.readingChart i) (M.centre p) z'‖ := by
  rw [SourceCover.fibreReading, SourceCover.fibreReading, ← map_sub, ← mul_sub,
    norm_scalarEquiv_symm, SourceCover.readingFactor, if_pos hi, norm_mul, norm_inv, norm_frame,
    inv_one, one_mul]

/-- **Flat charts**: readings of maps converging to the curve converge uniformly. -/
theorem eventually_flat_values [CompactSpace X] (hu : Continuous u) {f : ℕ → X → H.Surface}
    (hlim : ∀ r, Tendsto (fun a : ℕ × X => f a.1 a.2) (atTop ×ˢ 𝓝 r) (𝓝 (u r))) {δ η₀ : ℝ}
    (hη₀ : 0 < η₀) {i : Fin M.cover.size} (hi : Disjoint (M.cover.nbhd i) E)
    (hclose : ∀ p ∈ closure (M.cover.nbhd i),
      let c := M.cover.readingChart i
      u p ∈ c.source ∧ (M.centre p, u p) ∈ M.system.domain ∧ ∀ z : ℂ, ‖z - c (u p)‖ < η₀ →
        z ∈ c.target ∧ (M.centre p, c.symm z) ∈ M.system.domain ∧
          ‖flatDifference M.system c (M.centre p) (c.symm z)‖ < δ ∧
          M.expMap i (c (M.centre p))
            (flatDifference M.system c (M.centre p) (c.symm z)) = z)
    {m : ℝ} (hm : 0 < m) :
    ∀ᶠ n in atTop, ∀ p ∈ M.cover.nbhd i,
      let c := M.cover.readingChart i
      f n p ∈ c.source ∧ (M.centre p, f n p) ∈ M.system.domain ∧
        M.expMap i (c (M.centre p)) (flatDifference M.system c (M.centre p) (f n p)) = c (f n p) ∧
        ‖M.cover.fibreReading M.system M.centre i p (f n p)‖ < δ ∧
        ‖M.cover.fibreReading M.system M.centre i p (f n p) -
          M.cover.fibreReading M.system M.centre i p (u p)‖ ≤ m := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  have : T2Space H.Surface := RiemannSurface.toT2Space
  set c := M.cover.readingChart i with hc
  set G : X × H.Surface → ℂ := fun a => flatDifference M.system c (M.centre a.1) a.2
  obtain ⟨Kc, hKc, hKcs, hKcm⟩ := M.centre_compact i
  have hev : ∀ᶠ n in atTop, ∀ p ∈ closure (M.cover.nbhd i),
      f n p ∈ c.source ∧ ‖c (f n p) - c (u p)‖ < η₀ ∧ ‖G (p, f n p) - G (p, u p)‖ < m := by
    refine eventually_forall_of_local isClosed_closure.isCompact fun r hr => ?_
    obtain ⟨hus, hdom, -⟩ := hclose r hr
    have hcs : M.centre r ∈ c.source := hKcs ((hKc.isClosed.closure_subset_iff.2
      hKcm.image_subset) (image_closure_subset_closure_image M.isCentre.continuous
        (mem_image_of_mem _ hr)))
    have hG : ContinuousAt G (r, u r) := by
      have hd : ContinuousAt (fun w => flatDifference M.system c w.1 w.2) (M.centre r, u r) :=
        (M.system.contMDiffOn_flatDifference
          (M.cover.isFlatChart_readingChart hi).smooth).continuousOn.continuousAt
          ((M.system.isOpen_domain.inter (c.open_source.prod isOpen_univ)).mem_nhds
            ⟨hdom, hcs, mem_univ _⟩)
      exact ContinuousAt.comp (g := fun w : H.Surface × H.Surface =>
        flatDifference M.system c w.1 w.2) (f := fun a : X × H.Surface => (M.centre a.1, a.2))
        (x := (r, u r)) hd
        (((M.isCentre.continuous.continuousAt).comp' continuousAt_fst).prodMk continuousAt_snd)
    have h2 : Tendsto (fun a : ℕ × X => a.2) (atTop ×ˢ 𝓝 r) (𝓝 r) := tendsto_snd
    have h3 : Tendsto (fun a : ℕ × X => u a.2) (atTop ×ˢ 𝓝 r) (𝓝 (u r)) :=
      (hu.tendsto r).comp h2
    have hA : Tendsto (fun a : ℕ × X => ‖c (f a.1 a.2) - c (u a.2)‖) (atTop ×ˢ 𝓝 r) (𝓝 0) := by
      have := (((c.continuousAt hus).tendsto.comp (hlim r)).sub
        ((c.continuousAt hus).tendsto.comp h3)).norm
      simpa using this
    have hB : Tendsto (fun a : ℕ × X => ‖G (a.2, f a.1 a.2) - G (a.2, u a.2)‖) (atTop ×ˢ 𝓝 r)
        (𝓝 0) := by
      have := ((hG.tendsto.comp (h2.prodMk_nhds (hlim r))).sub
        (hG.tendsto.comp (h2.prodMk_nhds h3))).norm
      simpa using this
    filter_upwards [(hlim r).eventually (c.open_source.mem_nhds hus),
      hA.eventually (eventually_lt_nhds hη₀), hB.eventually (eventually_lt_nhds hm)]
      with a h1 h2 h3 using ⟨h1, h2, h3⟩
  filter_upwards [hev] with n hn p hp
  obtain ⟨hs, hlt, hm'⟩ := hn p (subset_closure hp)
  obtain ⟨-, hd, hδ, hexp⟩ := (hclose p (subset_closure hp)).2.2 _ hlt
  rw [c.left_inv hs] at hd hδ hexp
  exact ⟨hs, hd, hexp, (M.norm_fibreReading hi p _).trans_lt hδ,
    (M.norm_fibreReading_sub hi p _ _).trans_le hm'.le⟩

variable {Jn : ℕ → H.StructureFamily} {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)] {Pmn Ppn En : ∀ n, Set (Xn n)}
  {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ} {xn yn : ℕ → H.Generator}
  {ρn : ℕ → List (Finset (Fin (4 * k) × Fin (4 * k)))} {b : ℕ → M.data.Parameter}
  {Φ : ∀ n, X → Xn n}
  (h : IsSimpleCurve H Js x y ρs Pm Pp E u v) (hV : V ∈ 𝓝 H.puncture)
  (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
  (hsep : Pairwise fun l l' => Disjoint (closedBall (M.data.centre l) (M.data.bump l).rOut)
    (closedBall (M.data.centre l') (M.data.bump l').rOut))
  (hE : ∀ q ∈ E, ∃ l, M.data.centre l = v q)
  (hJn : ∀ n, (Jn n : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
  (hn : ∀ n, IsSimpleCurve H (Jn n) (xn n) (yn n) (ρn n) (Pmn n) (Ppn n) (En n) (un n) (vn n))
  {O : Set X} (hO : IsOpen O)
  (hΦ : ∀ᶠ n in atTop, ContinuousOn (Φ n) O ∧ InjOn (Φ n) O ∧
    (∀ A ⊆ O, IsOpen A → IsOpen (Φ n '' A)) ∧
    ∀ r ∈ O, (Φ n r ∈ Pmn n ↔ r ∈ Pm) ∧ (Φ n r ∈ Ppn n ↔ r ∈ Pp) ∧ (Φ n r ∈ En n ↔ r ∈ E) ∧
      (r ∉ Pm ∪ Pp → vn n (Φ n r) = M.data.deform (b n) r))
  (hlim : ∀ r ∈ O, Tendsto (fun a : ℕ × X => un a.1 (Φ a.1 a.2)) (atTop ×ˢ 𝓝 r) (𝓝 (u r)))
include h hV hJ hsep hE hJn hn hO hΦ hlim

/-- **Near a puncture at east infinity** the readings of late curves are holomorphic functions of
the coordinate, real on the edge and tending to zero uniformly. -/
theorem exists_east_values [CompactSpace X] [BorderedRiemannSurface X] {i : Fin M.cover.size}
    {q : X} (hq : q ∈ E) (hqO : q ∈ O) (hqi : q ∈ M.cover.nbhd i) {f : ℕ → X → H.Surface}
    (hf : ∀ᶠ n in atTop, ∀ r ∈ O, f n r = un n (Φ n r)) : M.HasEastReadings f i q := by
  set c := M.cover.chart i with hc_def
  have hv := h.isStripMap
  have hb : q ∈ (𝓡∂ 2).boundary X := h.punctures.2.1 (.inr hq)
  have hcv : EqOn c.toFun v c.source := M.cover.coord_eq i ⟨q, hqi, hb⟩
  have hne : (M.cover.nbhd i ∩ E).Nonempty := ⟨q, hqi, hq⟩
  have hi : ¬ Disjoint (M.cover.nbhd i) E := not_disjoint_iff_nonempty_inter.2 hne
  have hqs : q ∈ c.source := (M.cover.source_eq i).symm.subset
    ⟨hqi, fun hP => disjoint_left.1 h.punctures.2.2.2 hP hq⟩
  obtain ⟨t, hvq⟩ : ∃ t : ℝ, v q = 1 + t * Complex.I := by
    obtain ⟨t', lab, -, -, hlab⟩ := h.chords
    exact ⟨_, (hlab ⟨q, hq⟩).1⟩
  obtain ⟨l, hl⟩ := hE q hq
  have hpt : ∀ ζ, East.eastPoint t ζ = v q + Complex.I * ζ := fun ζ => by rw [hvq, East.eastPoint]
  obtain ⟨W, hW, hWO⟩ := continuousOn_iff'.1 c.continuousOn_invFun O hO
  have hqW : v q ∈ W := (hWO.subset ⟨show c.invFun (v q) ∈ O by
    rw [← hcv hqs, c.left_inv' hqs]; exact hqO, hcv hqs ▸ c.map_source' hqs⟩).1
  obtain ⟨R₀, hR₀, hball⟩ := Metric.isOpen_iff.1 (c.open_region.inter hW) (v q)
    ⟨hcv hqs ▸ (c.mem_region hqs).1, hqW⟩
  set R := min (min R₀ 1) (M.data.bump l).rIn
  have hR : 0 < R := lt_min (lt_min hR₀ one_pos) (M.data.bump l).rIn_pos
  have hR1 : R ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  set Dsc : Set ℂ := ball (0 : ℂ) R ∩ {ζ | 0 ≤ ζ.im}
  have hreg : ∀ ζ ∈ Dsc, East.eastPoint t ζ ∈ c.region ∩ W := fun ζ hζ => hball (by
    rw [hpt, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, one_mul]
    exact (mem_ball_zero_iff.1 hζ.1).trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hmem : ∀ ζ ∈ Dsc, East.eastPoint t ζ ∈ c.target := fun ζ hζ =>
    c.target_eq.symm.subset ⟨(hreg ζ hζ).1,
      East.eastPoint_mem_strip t ((mem_ball_zero_iff.1 hζ.1).le.trans hR1) hζ.2⟩
  set σ : ℂ → X := fun ζ => c.invFun (East.eastPoint t ζ)
  have hσs : ∀ ζ ∈ Dsc, σ ζ ∈ c.source ∧ v (σ ζ) = East.eastPoint t ζ := fun ζ hζ => by
    have hs := c.map_target' (hmem ζ hζ)
    exact ⟨hs, by rw [← hcv hs, c.right_inv' (hmem ζ hζ)]⟩
  have hinv : ∀ p ∈ c.source, ∀ ζ, v p = East.eastPoint t ζ → σ ζ = p := fun p hp ζ hpζ => by
    show c.invFun _ = p
    rw [← hpζ, ← hcv hp, c.left_inv' hp]
  have hσO : ∀ ζ ∈ Dsc, σ ζ ∈ O := fun ζ hζ =>
    (hWO.symm.subset ⟨(hreg ζ hζ).2, hmem ζ hζ⟩).1
  have hsheet : East.IsSheet Pm Pp v t R σ :=
    ⟨c.continuousOn_invFun.comp (East.continuous_eastPoint t).continuousOn hmem,
      fun ζ hζ => ⟨disjoint_left.1 (M.cover.disjoint_source i) (hσs ζ hζ).1, (hσs ζ hζ).2⟩,
      fun ζ hζ => eventually_of_mem (c.open_source.mem_nhds (hσs ζ hζ).1)
        fun p hp ζ' _ hpζ => hinv p hp ζ' hpζ⟩
  have h0 : (0 : ℂ) ∈ Dsc := ⟨mem_ball_self hR, le_refl (0 : ℝ)⟩
  have hσ0 : σ 0 = q := hinv q hqs 0 (by rw [hpt, mul_zero, add_zero])
  have hσE : ∀ s : ℝ, |s| < R → (σ s ∈ E ↔ s = 0) := fun s hs => by
    have hsD : (s : ℂ) ∈ Dsc := ⟨by simpa using hs, show (0 : ℝ) ≤ (s : ℂ).im by simp⟩
    refine ⟨fun hsE => ?_, fun hs0 => by rw [hs0, Complex.ofReal_zero, hσ0]; exact hq⟩
    have he : σ s = q := M.cover.puncture_single i ⟨.inr hsE, M.cover.mem_nbhd (hσs _ hsD).1⟩
      ⟨.inr hq, hqi⟩
    have := East.eastPoint_injective t ((hσs _ hsD).2.symm.trans
      ((congrArg v (he.trans hσ0.symm)).trans (hσs 0 h0).2))
    exact_mod_cast this
  -- the deformed projection near the puncture
  have hshift : ∀ n, ∀ p, dist (v p) (v q) ≤ (M.data.bump l).rIn →
      M.data.deform (b n) p = v p + Complex.I * ((b n).2 l : ℂ) := fun n p hp => by
    rw [← hl] at hp
    have hnot : ∀ j, p ∉ (M.data.disc j).source := fun j hj =>
      ((M.data.separated j p hj l).trans hp).not_gt (M.data.bump l).rIn_lt_rOut
    rw [M.data.deform_of_notMem_core (b n) fun j hj => hnot j (M.data.core_subset j hj)]
    refine heightShift_of_dist_le _ _ hp fun l' hl' => ?_
    by_contra hlt
    exact disjoint_left.1 (hsep hl') (mem_closedBall.2 (not_le.1 hlt).le)
      (mem_closedBall.2 (hp.trans (M.data.bump l).rIn_lt_rOut.le))
  have hdist : ∀ ζ, dist (East.eastPoint t ζ) (v q) = ‖ζ‖ := fun ζ => by
    rw [hpt, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, one_mul]
  have hval : ∀ n, ∀ p ζ, v p = East.eastPoint t ζ → ‖ζ‖ ≤ (M.data.bump l).rIn →
      M.data.deform (b n) p = East.eastPoint (t + (b n).2 l) ζ := fun n p ζ hp hζ => by
    rw [hshift n p (by rw [hp, hdist]; exact hζ), hp, East.eastPoint, East.eastPoint]
    push_cast
    ring
  have hσn : ∀ᶠ n in atTop, East.IsSheet (Pmn n) (Ppn n) (vn n) (t + (b n).2 l) R
      (Φ n ∘ σ) := by
    filter_upwards [hΦ] with n hn'
    obtain ⟨hcn, -, hopen, hiff⟩ := hn'
    refine ⟨hcn.comp hsheet.continuousOn hσO, fun ζ hζ => ?_, fun ζ hζ => ?_⟩
    · obtain ⟨hm', hp', -, hdef⟩ := hiff _ (hσO ζ hζ)
      refine ⟨fun hP => (hsheet.lifts ζ hζ).1 (hP.imp hm'.1 hp'.1), ?_⟩
      rw [Function.comp_apply, hdef (hsheet.lifts ζ hζ).1]
      exact hval n _ ζ (hσs ζ hζ).2 ((mem_ball_zero_iff.1 hζ.1).le.trans (min_le_right _ _))
    have hN : ∀ᶠ p in 𝓝 (σ ζ), p ∈ c.source ∧ dist (v p) (v q) < (M.data.bump l).rIn := by
      refine Filter.Eventually.and (p := fun p => p ∈ c.source)
        (c.open_source.mem_nhds (hσs ζ hζ).1) ?_
      have hcont : ContinuousAt v (σ ζ) := hv.continuousOn.continuousAt
        (hv.finite.isClosed.isOpen_compl.mem_nhds (hsheet.lifts ζ hζ).1)
      refine (hcont.dist continuousAt_const).eventually_lt continuousAt_const ?_
      rw [(hσs ζ hζ).2, hdist]
      exact (mem_ball_zero_iff.1 hζ.1).trans_le (min_le_right _ _)
    obtain ⟨A, hAsub, hAo, hσA⟩ :=
      _root_.mem_nhds_iff.1 (hN.and (hO.eventually_mem (hσO ζ hζ)))
    refine mem_of_superset ((hopen A (fun p hp => (hAsub hp).2) hAo).mem_nhds
      (mem_image_of_mem _ hσA)) ?_
    rintro _ ⟨p, hpA, rfl⟩ ζ' hζ' hpζ
    obtain ⟨hp, hpO⟩ := hAsub hpA
    rw [(hiff p hpO).2.2.2 (disjoint_left.1 (M.cover.disjoint_source i) hp.1),
      hshift n p hp.2.le] at hpζ
    refine congrArg (Φ n) (hinv p hp.1 ζ' (add_right_cancel (b := Complex.I * ((b n).2 l : ℂ)) ?_))
    rw [hpζ, East.eastPoint, East.eastPoint]
    push_cast
    ring
  have hEn : ∀ᶠ n in atTop, ∀ s : ℝ, |s| < R → ((Φ n ∘ σ) s ∈ En n ↔ s = 0) := by
    filter_upwards [hΦ] with n ⟨_, _, _, hiff⟩ s hs
    exact (hiff _ (hσO _ ⟨by simpa using hs, show (0 : ℝ) ≤ (s : ℂ).im by simp⟩)).2.2.1.trans
      (hσE s hs)
  obtain ⟨r, hr, hrR, d, hd, hform⟩ := East.exists_quotient_log h hV hJ hR hR1 hsheet
    (hσ0 ▸ hq) hJn hn hσn hEn fun ζ hζ =>
      (hlim (σ ζ) (hσO ζ hζ)).comp
        (tendsto_fst.prodMk ((hsheet.continuousOn ζ hζ).tendsto.comp tendsto_snd))
  refine ⟨r, hr, d, hd, ?_⟩
  filter_upwards [hform, Metric.tendstoUniformlyOn_iff.1 hd Real.pi Real.pi_pos, hf]
    with n ⟨h1, h2, h3⟩ hπ hfn
  refine ⟨h1, h2, fun p hp hz => ?_⟩
  set z := levelCoord v (v q) p with hz_def
  have hpz : v p = East.eastPoint t z := by
    rw [hpt, hz_def, levelCoord, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
    ring
  have hzi : 0 ≤ z.im := by
    have h4 := (h.strip p (disjoint_left.1 (M.cover.disjoint_source i) hp)).2
    rw [hpz, East.eastPoint_re] at h4
    linarith
  have hσz : σ z = p := hinv p hp z hpz
  obtain ⟨hus, huns, hexp⟩ := h3 z ⟨mem_ball_zero_iff.2 hz, hzi⟩
  rw [Function.comp_apply, hσz] at huns hexp
  rw [hσz] at hus
  rw [hfn p (hσz ▸ hσO z ⟨mem_ball_zero_iff.2 (hz.trans_le hrR), hzi⟩)]
  refine ⟨huns, fun hpq => ?_⟩
  have hpE : p ∉ E := fun hpE =>
    hpq (M.cover.puncture_single i ⟨.inr hpE, M.cover.mem_nbhd hp⟩ ⟨.inr hq, hqi⟩)
  have hz0 : z ≠ 0 := fun e => hpq (by rw [← hσz, e, hσ0])
  have hc0 : M.centre p = u p := M.isCentre.eqOn_east i hne (M.cover.mem_nbhd hp)
  have hbig : ‖d n z‖ < Real.pi := by simpa using hπ z (mem_closedBall_zero_iff.2 hz.le)
  have him := abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt hbig)
  rw [M.east_spec.2.2.2.2 i hi p (M.cover.mem_nbhd hp) (M.centre_ne_puncture hpE), hc0, hexp hz0,
    mul_div_cancel_left₀ _
      (FlatSystem.endChart_ne_zero hus fun e => hpE ((h.eq_puncture_iff p).1 e)),
    Complex.log_exp him.1 him.2.le]

omit hV hJ hsep hE hJn hn hO hΦ hlim in
/-- **Charts at east infinity**: maps converging to the curve with holomorphic readings at its
punctures have readings tending to zero uniformly. -/
theorem eventually_east_values [CompactSpace X] [BorderedRiemannSurface X] {f : ℕ → X → H.Surface}
    (hlim : ∀ r, Tendsto (fun a : ℕ × X => f a.1 a.2) (atTop ×ˢ 𝓝 r) (𝓝 (u r)))
    (hd : ∀ j, ∀ q ∈ E, q ∈ M.cover.nbhd j → M.HasEastReadings f j q) {i : Fin M.cover.size}
    (hi : ¬ Disjoint (M.cover.nbhd i) E) {m : ℝ} (hm : 0 < m) :
    ∀ᶠ n in atTop, ∀ p ∈ M.cover.nbhd i, p ∉ E →
      f n p ∈ H.endChart.source ∧
        ‖M.cover.fibreReading M.system M.centre i p (f n p)‖ ≤ m := by
  obtain ⟨q₀, hq₀i, hq₀E⟩ := not_disjoint_iff.1 hi
  have hne : (M.cover.nbhd i ∩ E).Nonempty := ⟨q₀, hq₀i, hq₀E⟩
  have hsize : 0 < M.size :=
    (norm_nonneg _).trans_lt (M.cover.image_east i hne hq₀i).2
  have hsize1 : M.size < 1 :=
    (le_mul_of_one_le_right hsize.le (Real.one_le_exp M.radius_pos.le)).trans_lt M.east_spec.2.2.1
  have hsrc : ∀ r ∈ closure (M.cover.nbhd i), u r ∈ H.endChart.source := fun r hr => by
    have : T2Space H.Surface := RiemannSurface.toT2Space
    have hsub : closedBall (0 : ℂ) M.size ⊆ H.endChart.target := by
      rw [H.endChart_spec.2.2.1]
      exact closedBall_subset_ball hsize1
    have hK := (isCompact_closedBall (0 : ℂ) M.size).image_of_continuousOn
      (H.endChart.continuousOn_symm.mono hsub)
    obtain ⟨z, hz, hzr⟩ := (hK.isClosed.closure_subset_iff.2 (image_subset_iff.2 fun p hp =>
      ⟨_, mem_closedBall_zero_iff.2 (M.cover.image_east i hne hp).2.le,
        H.endChart.left_inv (M.cover.image_east i hne hp).1⟩))
      (image_closure_subset_closure_image h.continuous.1 (mem_image_of_mem u hr))
    exact hzr ▸ H.endChart.map_target (hsub hz)
  have hev := eventually_forall_of_local (K := closure (M.cover.nbhd i))
    (Q := fun n p => p ∈ M.cover.nbhd i → p ∉ E → f n p ∈ H.endChart.source ∧
      ‖M.cover.fibreReading M.system M.centre i p (f n p)‖ ≤ m)
    isClosed_closure.isCompact fun r hr => ?_
  · exact hev.mono fun n hn p hp hpE => hn p (subset_closure hp) hp hpE
  have heq : ∀ j, ¬ Disjoint (M.cover.nbhd j) E → ∀ p ∈ M.cover.nbhd i, p ∈ M.cover.nbhd j →
      p ∉ E → ∀ z, M.cover.fibreReading M.system M.centre i p z =
        M.cover.fibreReading M.system M.centre j p z := fun j hj p hp hpj hpE z => by
    rw [M.east_spec.2.2.2.2 i hi p hp (M.centre_ne_puncture hpE),
      M.east_spec.2.2.2.2 j hj p hpj (M.centre_ne_puncture hpE)]
  by_cases hrE : r ∈ E
  · obtain ⟨j, hrj⟩ := mem_iUnion.1 (M.cover.covers.symm.subset (mem_univ r))
    have hj : ¬ Disjoint (M.cover.nbhd j) E := not_disjoint_iff.2 ⟨r, hrj, hrE⟩
    have hrs : r ∈ (M.cover.chart j).source := (M.cover.source_eq j).symm.subset
      ⟨hrj, fun hP => disjoint_left.1 h.punctures.2.2.2 hP hrE⟩
    obtain ⟨ρ, hρ, d, hd, hform⟩ := hd j r hrE hrj
    have hW : ∀ᶠ p in 𝓝 r, p ∈ (M.cover.chart j).source ∧ ‖levelCoord v (v r) p‖ < ρ := by
      refine Filter.Eventually.and (p := fun p => p ∈ (M.cover.chart j).source)
        ((M.cover.chart j).open_source.mem_nhds hrs) ?_
      have hcont : ContinuousAt (levelCoord v (v r)) r :=
        continuousAt_const.mul ((h.isStripMap.continuousOn.continuousAt
          (h.isStripMap.finite.isClosed.isOpen_compl.mem_nhds
            fun hP => disjoint_left.1 h.punctures.2.2.2 hP hrE)).sub continuousAt_const)
      refine hcont.norm.eventually_lt continuousAt_const ?_
      simpa [levelCoord] using hρ
    filter_upwards [((hform.and (Metric.tendstoUniformlyOn_iff.1 hd m hm)).prod_mk hW)]
      with a ⟨⟨⟨_, _, h3⟩, h4⟩, hp, hz⟩ hpi hpE
    obtain ⟨hs, hread⟩ := h3 a.2 hp hz
    refine ⟨hs, ?_⟩
    rw [heq j hj a.2 hpi (M.cover.mem_nbhd hp) hpE, hread fun e => hpE (e ▸ hrE),
      norm_scalarEquiv_symm]
    exact le_of_lt (by simpa using h4 _ (mem_closedBall_zero_iff.2 hz.le))
  · have hus := hsrc r hr
    have h0 : H.endChart (u r) ≠ 0 :=
      FlatSystem.endChart_ne_zero hus fun e => hrE ((h.eq_puncture_iff r).1 e)
    have hlog : Tendsto (fun a : ℕ × X =>
        ‖Complex.log (H.endChart (f a.1 a.2) / H.endChart (u a.2))‖)
        (atTop ×ˢ 𝓝 r) (𝓝 0) := by
      have hq := ((H.endChart.continuousAt hus).tendsto.comp (hlim r)).div
        ((H.endChart.continuousAt hus).tendsto.comp
          ((h.continuous.1.tendsto r).comp (tendsto_snd (f := (atTop : Filter ℕ))))) h0
      rw [div_self h0] at hq
      have := ((continuousAt_clog Complex.one_mem_slitPlane).tendsto.comp hq).norm
      simpa using this
    filter_upwards [(hlim r).eventually (H.endChart.open_source.mem_nhds hus),
      hlog.eventually (eventually_le_nhds hm)] with a h1 h2 hpi hpE
    refine ⟨h1, ?_⟩
    rw [M.east_spec.2.2.2.2 i hi a.2 hpi (M.centre_ne_puncture hpE), norm_scalarEquiv_symm,
      M.isCentre.eqOn_east i hne hpi]
    exact h2

end CurveModel

end BorderedFloer.Strips
