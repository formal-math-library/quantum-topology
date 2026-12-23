/-
Late curves in the discs of a split level.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.EndModelsSeparation
import Canon.Lemmas.BorderedFloer.Strips.East.LimitSheets
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.NearbyValues
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Late curves in the discs of a split level

Nothing is deformed in the discs of a split level by a parameter that does not move the level, so
late curves on the deformed sources are sheets over them.  If their punctures at east infinity are
the split ones and the chords of the lower ones are in the lower set, the exponents of their forms
on these sheets are those of the split, since the initial arcs of different sheets differ, and the
holomorphic parts tend to that of the merged curve.

## Main definitions

* `BorderedFloer.Strips.East.LevelSplit.discPoint`: the point of a disc with a coordinate.

## Main results

* `BorderedFloer.Strips.East.LevelSplit.deform_eq_of_mem_disc`: nothing is deformed in a disc.
* `BorderedFloer.Strips.East.LevelSplit.exists_late_form`: the form of late curves in a disc.
-/

open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Filter Metric HeegaardFloer StripCover FloerAnalysis SectorPuncture
open StableMappingClass.Moduli BorderedRiemannSurface

noncomputable section

namespace BorderedFloer.Strips.East

/-- A function holomorphic on a disc about the origin and real on its axis commutes with
conjugation. -/
theorem conj_eq_of_real {f : ℂ → ℂ} {R : ℝ} (hf : DifferentiableOn ℂ f (ball 0 R))
    (hreal : ∀ z ∈ ball (0 : ℂ) R, z.im = 0 → (f z).im = 0) :
    ∀ z ∈ ball (0 : ℂ) R, f (conj z) = conj (f z) := fun z hz => by
  set g : ℂ → ℂ := fun w => conj (f (conj w))
  have hmem : ∀ w ∈ ball (0 : ℂ) R, conj w ∈ ball (0 : ℂ) R := fun w hw => by simpa using hw
  have hg : DifferentiableOn ℂ g (ball 0 R) := fun w hw => by
    have h := (hf.differentiableAt (isOpen_ball.mem_nhds (hmem w hw))).conj_conj
    rw [Complex.conj_conj] at h
    exact h.differentiableWithinAt
  have hR : 0 < R := (norm_nonneg z).trans_lt (mem_ball_zero_iff.1 hz)
  have hto : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2
      ⟨?_, eventually_mem_nhdsWithin.mono fun s hs => by simpa using hs⟩
    exact (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left nhdsWithin_le_nhds
  have heq : ∀ᶠ s : ℝ in 𝓝[≠] (0 : ℝ), g s = f s := by
    filter_upwards [(hto.mono_right nhdsWithin_le_nhds).eventually (ball_mem_nhds (0 : ℂ) hR)]
      with s hs
    simp only [g, Complex.conj_ofReal]
    exact Complex.conj_eq_iff_im.2 (hreal _ hs (Complex.ofReal_im s))
  have h := (hg.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
    (hf.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected (mem_ball_self hR)
    (hto.frequently heq.frequently) hz
  have h' := congrArg conj h
  simp only [g, Complex.conj_conj] at h'
  exact h'

namespace LevelSplit

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ} (S : LevelSplit M t₀)

/-- The point of the disc at `q` with the coordinate `z`. -/
def discPoint (q : X) (z : ℂ) : X :=
  chartPoint (M.cover.chart (S.chart q)) (Complex.equivRealProdCLM (eastPoint t₀ z))

variable {q : X} (hq : q ∈ S.level)
include hq

/-- The point with a coordinate is in the disc, over the point of the strip. -/
theorem discPoint_spec {z : ℂ} (hz : z ∈ ball (0 : ℂ) S.radius ∩ {z : ℂ | 0 ≤ z.im}) :
    S.discPoint q z ∈ S.disc q ∧ S.coord q (S.discPoint q z) = z ∧
      v (S.discPoint q z) = eastPoint t₀ z ∧
      (M.cover.chart (S.chart q)).toFun (S.discPoint q z) = eastPoint t₀ z := by
  have hd := S.isMergeDisc hq
  set x := Complex.equivRealProdCLM (eastPoint t₀ z) with hx
  have he : edgeCoord t₀ x = z := edgeCoord_eastPoint t₀ z
  have hxm : x ∈ mergeRegion t₀ S.radius := by
    refine ⟨?_, by rw [he]; exact mem_ball_zero_iff.1 hz.1⟩
    have h : 0 ≤ z.im := hz.2
    simp [hx, Complex.equivRealProdCLM_apply, h]
  have hmem := M.chartPoint_mem ⟨mem_strip_of_mem_mergeRegion hd.radius.2 hxm, (hd.part x hxm).1⟩
  have hC : (M.cover.chart (S.chart q)).toFun (S.discPoint q z) = eastPoint t₀ z := by
    rw [discPoint, hmem.2]
    exact Complex.equivRealProdCLM.symm_apply_apply _
  refine ⟨(S.disc_eq_image hq).symm.subset ⟨x, hxm, rfl⟩, by rw [coord, hC]; exact he, ?_, hC⟩
  rw [discPoint, (hd.part x hxm).2]
  exact Complex.equivRealProdCLM.symm_apply_apply _

/-- A point of the disc is the one with its coordinate. -/
theorem coord_spec {p : X} (hp : p ∈ S.disc q) :
    S.coord q p ∈ ball (0 : ℂ) S.radius ∩ {z : ℂ | 0 ≤ z.im} ∧
      v p = eastPoint t₀ (S.coord q p) ∧ S.discPoint q (S.coord q p) = p := by
  set x := Complex.equivRealProdCLM ((M.cover.chart (S.chart q)).toFun p) with hx
  have hv := ((S.isMergeDisc hq).part x hp.2).2
  rw [hx, M.chartPoint_coord hp.1, ← hx, toC_eq_eastPoint t₀ x] at hv
  refine ⟨⟨mem_ball_zero_iff.2 hp.2.2, edgeCoord_im_nonneg hp.2.1⟩, hv, ?_⟩
  rw [discPoint, coord, ← hx, ← toC_eq_eastPoint, ContinuousLinearEquiv.apply_symm_apply, hx,
    M.chartPoint_coord hp.1]

/-- The disc is a sheet. -/
theorem isSheet_discPoint : IsSheet Pm Pp v t₀ S.radius (S.discPoint q) := by
  have hd := S.isMergeDisc hq
  set C := M.cover.chart (S.chart q)
  refine ⟨?_, fun z hz => ⟨disjoint_left.1 (M.cover.disjoint_source _) (S.discPoint_spec hq hz).1.1,
    (S.discPoint_spec hq hz).2.2.1⟩, fun z hz => ?_⟩
  · refine C.continuousOn_invFun.comp
      (Complex.equivRealProdCLM.symm.continuous.comp <| Complex.equivRealProdCLM.continuous.comp
        (continuous_eastPoint t₀)).continuousOn fun z hz => ?_
    obtain ⟨hzd, -, -, hC⟩ := S.discPoint_spec hq hz
    show Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM (eastPoint t₀ z)) ∈ C.target
    rw [ContinuousLinearEquiv.symm_apply_apply, ← hC]
    exact C.map_source' hzd.1
  · filter_upwards [(S.isOpen_disc q).mem_nhds (S.discPoint_spec hq hz).1] with p hp z' _ hv
    obtain ⟨-, hvp, hinv⟩ := S.coord_spec hq hp
    rw [eastPoint_injective t₀ (hv.symm.trans hvp), hinv]

/-- The centre of the disc is the puncture. -/
theorem discPoint_zero : S.discPoint q 0 = q := by
  have hd := S.isMergeDisc hq
  have he : edgeCoord t₀ (Complex.equivRealProdCLM (eastPoint t₀ 0)) = 0 := edgeCoord_eastPoint t₀ 0
  exact (hd.east _ ⟨by simp [Complex.equivRealProdCLM_apply],
    by rw [he, norm_zero]; exact hd.radius.1⟩).2 he

/-- A point is a puncture of the split maps exactly at the offsets with exponents. -/
theorem discPoint_mem_splitEast_iff {δ : Fin 2 → ℝ} (hδ : ‖δ‖ < S.innerRadius) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) S.radius ∩ {z : ℂ | 0 ≤ z.im}) :
    S.discPoint q z ∈ S.splitEast δ ↔ ∃ j, S.exps q j ≠ 0 ∧ z = δ j := by
  obtain ⟨hzd, hc, -, -⟩ := S.discPoint_spec hq hz
  rw [S.mem_splitEast_iff hδ hq hzd, S.value_eq_zero_iff hδ]
  simp only [coord] at hc
  rw [hc]

/-- The holomorphic function of a disc commutes with conjugation. -/
theorem holo_conj : ∀ z ∈ ball (0 : ℂ) S.radius, S.holo q (conj z) = conj (S.holo q z) :=
  conj_eq_of_real (S.isMergeDisc hq).holomorphic.1 (S.isMergeDisc hq).holomorphic.2

variable [BorderedRiemannSurface X] {Js : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}

/-- **Nothing is deformed in a disc** by a parameter that does not move the level. -/
theorem deform_eq_of_mem_disc (h : IsSimpleCurve H Js x y ρs Pm Pp E u v)
    (hsep : Pairwise fun l l' => Disjoint (closedBall (M.data.centre l) (M.data.bump l).rOut)
      (closedBall (M.data.centre l') (M.data.bump l').rOut))
    {l₀ : κ} (hl₀ : M.data.centre l₀ = 1 + t₀ * Complex.I) {b : M.data.Parameter}
    (hb : b ∈ M.params) (hb₀ : b.2 l₀ = 0) {p : X} (hp : p ∈ S.disc q) :
    M.data.deform b p = v p := by
  have : T2Space X := BorderedRiemannSurface.toT2Space
  have hd := S.isMergeDisc hq
  set D : Set ℂ := ball (0 : ℂ) S.radius ∩ {z | 0 ≤ z.im}
  set F := chartModel M.data M.disc M.scale (S.chart q) b
  set G : ℂ → ℂ := fun z => F (eastPoint t₀ z) - eastPoint t₀ z
  suffices hG : ∀ z ∈ D, G z = 0 by
    obtain ⟨hz, hv, hinv⟩ := S.coord_spec hq hp
    obtain ⟨-, -, -, hC⟩ := S.discPoint_spec hq hz
    rw [hv, ← sub_eq_zero, ← hG _ hz, ← M.model_coord b hp.1]
    rw [hinv] at hC
    rw [hC]
  have hGc : Continuous G := ((M.contDiff_chartModel _ b).continuous.comp
    (continuous_eastPoint t₀)).sub (continuous_eastPoint t₀)
  have hvq : v q = M.data.centre l₀ := hq.2.trans hl₀.symm
  have hnear : ∀ᶠ r in 𝓝 q, M.data.deform b r = v r := by
    have hqb : q ∈ (𝓡∂ 2).boundary X := h.punctures.2.1 (.inr hq.1)
    have hcore : q ∈ (⋃ i, M.data.core i)ᶜ := fun hh => let ⟨i, hi⟩ := mem_iUnion.1 hh
      M.data.inside i q (M.data.core_subset i hi) hqb
    have hcont : ContinuousAt v q := h.isStripMap.continuousOn.continuousAt
      (h.isStripMap.finite.isClosed.isOpen_compl.mem_nhds
        fun hh => disjoint_left.1 h.punctures.2.2.2 hh hq.1)
    filter_upwards [M.data.isClosed_iUnion_core.isOpen_compl.mem_nhds hcore,
      (hcont.dist (continuousAt_const (y := M.data.centre l₀))).eventually_lt continuousAt_const
        (show dist (v q) (M.data.centre l₀) < (M.data.bump l₀).rIn by
          rw [hvq, dist_self]; exact (M.data.bump l₀).rIn_pos)] with r hr hdist
    rw [M.data.deform_of_notMem_core b fun i hi => hr (mem_iUnion.2 ⟨i, hi⟩),
      heightShift_of_dist_le _ _ hdist.le fun l' hl' => ?_, hb₀]
    · simp
    · by_contra hlt
      exact disjoint_left.1 (hsep hl') (mem_closedBall.2 (not_le.1 hlt).le)
        (mem_closedBall.2 (hdist.le.trans (M.data.bump l₀).rIn_lt_rOut.le))
  have h0D : (0 : ℂ) ∈ D := ⟨mem_ball_self hd.radius.1, le_refl (0 : ℝ)⟩
  have hzero : ∀ᶠ z in 𝓝[D] 0, G z = 0 := by
    have hto : Tendsto (S.discPoint q) (𝓝[D] 0) (𝓝 q) := by
      have := ((S.isSheet_discPoint hq).continuousOn 0 h0D).tendsto
      rwa [S.discPoint_zero hq] at this
    filter_upwards [hto.eventually hnear, self_mem_nhdsWithin] with z hz hzD
    obtain ⟨hzd, -, hv, hC⟩ := S.discPoint_spec hq hzD
    simp only [G, F]
    rw [← hC, M.model_coord b hzd.1, hz, hv, hC, sub_self]
  set U : Set ℂ := ball (0 : ℂ) S.radius ∩ {z | 0 < z.im}
  have hU : IsOpen U := isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
  have hUD : U ⊆ D := inter_subset_inter_right _ fun z (hz : (0 : ℝ) < z.im) => hz.le
  have hGd : DifferentiableOn ℂ G U := fun z hz => by
    have hx : Complex.equivRealProdCLM (eastPoint t₀ z) ∈ mergeRegion t₀ S.radius :=
      ⟨by simp [Complex.equivRealProdCLM_apply, (show (0 : ℝ) < z.im from hz.2).le],
        by rw [edgeCoord_eastPoint]; exact mem_ball_zero_iff.1 hz.1⟩
    have h0 := hd.undeformed _ hx b hb
    rw [show Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM (eastPoint t₀ z)) =
      eastPoint t₀ z from Complex.equivRealProdCLM.symm_apply_apply _] at h0
    have hF : DifferentiableAt ℂ F (eastPoint t₀ z) := by
      refine differentiableAt_complex_iff_differentiableAt_real.2
        ⟨(M.contDiff_chartModel _ b).differentiable (by simp) _, ?_⟩
      have h1 := fderiv_pulledStructure (Or.inr h0) 1
      rw [pulledStructure_of_wirtingerBar_eq_zero h0, mul_one] at h1
      rw [smul_eq_mul]
      exact h1
    have he : DifferentiableAt ℂ (eastPoint t₀) z := by
      unfold eastPoint
      fun_prop
    exact ((hF.comp z he).sub he).differentiableWithinAt
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.1 hzero
  set c : ℝ := min ε S.radius / 2
  have hc : 0 < c := half_pos (lt_min hε hd.radius.1)
  have hcn : ‖(c : ℂ) * Complex.I‖ = c := by simp [abs_of_pos hc]
  have hcε : c < ε ∧ c < S.radius :=
    ⟨(half_lt_self (lt_min hε hd.radius.1)).trans_le (min_le_left _ _),
      (half_lt_self (lt_min hε hd.radius.1)).trans_le (min_le_right _ _)⟩
  have hcU : (c : ℂ) * Complex.I ∈ U :=
    ⟨mem_ball_zero_iff.2 (by rw [hcn]; exact hcε.2),
      show (0 : ℝ) < ((c : ℂ) * Complex.I).im by simpa using hc⟩
  have hzU : EqOn G 0 U := (hGd.analyticOnNhd hU).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected hcU <| by
      filter_upwards [hU.mem_nhds hcU, isOpen_ball.mem_nhds (show (c : ℂ) * Complex.I ∈ ball 0 ε
        from mem_ball_zero_iff.2 (by rw [hcn]; exact hcε.1))] with z hz hzε
      exact hεs ⟨hzε, hUD hz⟩
  intro z hz
  have hto : Tendsto (fun s : ℝ => z + (s : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 z) :=
    ((by fun_prop : Continuous fun s : ℝ => z + (s : ℂ) * Complex.I).tendsto' 0 z
      (by simp)).mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique ((hGc.tendsto z).comp hto) (tendsto_nhds_of_eventually_eq ?_)
  filter_upwards [hto.eventually (isOpen_ball.mem_nhds hz.1), self_mem_nhdsWithin] with s hs hs0
  refine hzU ⟨hs, ?_⟩
  have h1 : 0 ≤ z.im := hz.2
  have h2 : (0 : ℝ) < s := hs0
  show 0 < (z + (s : ℂ) * Complex.I).im
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]
  linarith

variable {ρ σ : Finset (Fin (4 * k) × Fin (4 * k))} {pt md tp : X → Fin (4 * k)}
  {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)] {Pmn Ppn En : ∀ n, Set (Xn n)}
  {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ} {xn yn : ℕ → H.Generator}
  {ρn : ℕ → List (Finset (Fin (4 * k) × Fin (4 * k)))} {b : ℕ → M.data.Parameter} {d : ℕ → ℝ}
  {Φ : ∀ n, X → Xn n}

open scoped Classical in
/-- **The form of late curves in a disc.**  They are the exponential of the angle and a function
holomorphic on the disc and real on its axis times the powers at the offsets, and these functions
tend uniformly to that of the disc. -/
theorem exists_late_form (hS : S.IsSplitAlong ρ σ pt md tp)
    (h : IsSimpleCurve H Js x y ρs Pm Pp E u v)
    (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hsep : Pairwise fun l l' => Disjoint (closedBall (M.data.centre l) (M.data.bump l).rOut)
      (closedBall (M.data.centre l') (M.data.bump l').rOut))
    {l₀ : κ} (hl₀ : M.data.centre l₀ = 1 + t₀ * Complex.I)
    (hn : ∀ n, IsSimpleCurve H Js (xn n) (yn n) (ρn n) (Pmn n) (Ppn n) (En n) (un n) (vn n))
    (hlow : ∀ᶠ n in atTop, ∀ q ∈ En n, vn n q = 1 + t₀ * Complex.I →
      ∀ c, H.HasChord (un n) q c → c ∈ ρ)
    (hb : Tendsto b atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 0))
    (hsrc : ∀ᶠ n in atTop, (b n).2 l₀ = 0 ∧ 0 < d n ∧ IsHomeomorph (Φ n) ∧ Φ n '' Pm = Pmn n ∧
      Φ n '' Pp = Ppn n ∧ Φ n '' S.splitEast ![0, d n] = En n ∧
      (∀ r, Φ n r ∈ (𝓡∂ 2).boundary (Xn n) ↔ r ∈ (𝓡∂ 2).boundary X) ∧
      ∀ r ∉ Pm ∪ Pp, vn n (Φ n r) = M.data.deform (b n) r)
    (hlim : ∀ r, Tendsto (fun a : ℕ × X => un a.1 (Φ a.1 a.2)) (atTop ×ˢ 𝓝 r) (𝓝 (u r)))
    {r : ℝ} (hr : 0 < r) (hrR : r < S.radius) :
    ∃ g : ℕ → ℂ → ℂ, TendstoUniformlyOn g (S.holo q) atTop (closedBall 0 r) ∧
      ∀ᶠ n in atTop, DifferentiableOn ℂ (g n) (ball 0 r) ∧
        (∀ z ∈ ball (0 : ℂ) r, z.im = 0 → (g n z).im = 0) ∧
        ∀ z ∈ ball (0 : ℂ) r ∩ {z : ℂ | 0 ≤ z.im},
          un n (Φ n (S.discPoint q z)) ∈ H.endChart.source ∧
          H.endChart (un n (Φ n (S.discPoint q z))) =
            Complex.exp ((S.angle q : ℂ) * Complex.I + g n z) *
              mergedPower (S.exps q) ![0, d n] z := by
  have hdisc := S.isMergeDisc hq
  have hsheet := S.isSheet_discPoint hq
  set R := (r + S.radius) / 2
  have hrR' : r < R := by simp only [R]; linarith
  have hRS : R < S.radius := by simp only [R]; linarith
  have hR1 : R ≤ 1 := hRS.le.trans hdisc.radius.2
  have hDR : ball (0 : ℂ) R ∩ {z : ℂ | 0 ≤ z.im} ⊆ ball (0 : ℂ) S.radius ∩ {z | 0 ≤ z.im} :=
    inter_subset_inter_left _ (ball_subset_ball hRS.le)
  have hKD : closedBall (0 : ℂ) R ∩ {z : ℂ | 0 ≤ z.im} ⊆
      ball (0 : ℂ) S.radius ∩ {z | 0 ≤ z.im} :=
    inter_subset_inter_left _ (closedBall_subset_ball hRS)
  have heast : ¬ Disjoint (M.cover.nbhd (S.chart q)) E :=
    not_disjoint_iff.2 ⟨q, hdisc.puncture.2.1, hq.1⟩
  set δn : ℕ → Fin 2 → ℝ := fun n => ![0, d n]
  have hδ : Tendsto δn atTop (𝓝 0) := tendsto_pi_nhds.2 fun j => by
    fin_cases j
    · exact tendsto_const_nhds
    · exact hd
  -- late values in the chart at the puncture
  set W : Set H.Surface :=
    H.endChart.source ∩ H.endChart ⁻¹' ball 0 (M.size * Real.exp M.radius)
  have hWo : IsOpen W := H.endChart.continuousOn.isOpen_inter_preimage H.endChart.open_source
    isOpen_ball
  have hcentre : ∀ z ∈ ball (0 : ℂ) S.radius ∩ {z : ℂ | 0 ≤ z.im},
      u (S.discPoint q z) ∈ W ∧ H.endChart (u (S.discPoint q z)) =
        Complex.exp ((S.angle q : ℂ) * Complex.I + S.holo q z) *
          upperPower (∑ j, S.exps q j) z := fun z hz => by
    obtain ⟨hzd, hc, -, -⟩ := S.discPoint_spec hq hz
    have hn := M.cover.mem_nbhd hzd.1
    obtain ⟨hs, hlt⟩ := M.norm_endChart_centre heast hn
    rw [M.isCentre.eqOn_east _ (not_disjoint_iff_nonempty_inter.1 heast) hn] at hs hlt
    refine ⟨⟨hs, mem_ball_zero_iff.2 (hlt.trans_le (le_mul_of_one_le_right
      ((norm_nonneg _).trans hlt.le) (Real.one_le_exp M.radius_pos.le)))⟩, ?_⟩
    have := hdisc.value _ hzd.2
    rw [M.chartPoint_coord hzd.1, M.isCentre.eqOn_east _
      (not_disjoint_iff_nonempty_inter.1 heast) hn] at this
    rw [coord] at hc
    rw [this, hc]
  have hnear : ∀ᶠ n in atTop, ∀ z ∈ closedBall (0 : ℂ) R ∩ {z : ℂ | 0 ≤ z.im},
      un n (Φ n (S.discPoint q z)) ∈ V ∩ H.endChart.source := by
    have hK : IsCompact (S.discPoint q '' (closedBall (0 : ℂ) R ∩ {z : ℂ | 0 ≤ z.im})) :=
      ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
        ).image_of_continuousOn (hsheet.continuousOn.mono hKD)
    refine (eventually_forall_of_local hK (Q := fun n p => un n (Φ n p) ∈ W) ?_).mono
      fun n hn z hz => ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact (hlim _).eventually (hWo.mem_nhds (hcentre z (hKD hz)).1)
    · obtain ⟨hs, hlt⟩ := hn _ (mem_image_of_mem _ hz)
      exact ⟨M.east_spec.2.2.2.1 _ hs (mem_ball_zero_iff.1 hlt), hs⟩
  -- chords
  let c : ℕ → ℝ → Fin (4 * k) × Fin (4 * k) := fun n s =>
    if h : ∃ e, H.HasChord (un n) (Φ n (S.discPoint q s)) e then h.choose else (pt q, tp q)
  let κf : (Fin 2 → Fin (4 * k) × Fin (4 * k)) → Fin 2 → ℝ := fun C j =>
    if S.exps q j = 0 then 0 else exponent H (C j)
  set C : ℕ → Fin 2 → Fin (4 * k) × Fin (4 * k) := fun n j => c n (δn n j)
  have hform : ∀ᶠ n in atTop, ∃ (θ : ℝ) (g : ℂ → ℂ),
      DifferentiableOn ℂ g (ball 0 R) ∧ (∀ z ∈ ball (0 : ℂ) R, g (conj z) = conj (g z)) ∧
      (∀ z ∈ ball (0 : ℂ) R ∩ {z : ℂ | 0 ≤ z.im}, (∀ j, S.exps q j ≠ 0 → z ≠ δn n j) →
        H.endChart (un n (Φ n (S.discPoint q z))) = Complex.exp ((θ : ℂ) * Complex.I +
          (∑ j, (κf (C n) j : ℂ) * upperLog (z - δn n j)) + g z)) ∧
      (∀ j, S.exps q j ≠ 0 → Complex.exp ((H.angle (C n j).2 : ℂ) * Complex.I) = Complex.exp
        (((θ + π * ∑ i, if δn n j < δn n i then κf (C n) i else 0 : ℝ) : ℂ) * Complex.I)) ∧
      (S.exps q 0 ≠ 0 → C n 0 ∈ ρ) ∧
      ∀ z ∈ ball (0 : ℂ) R ∩ {z : ℂ | 0 ≤ z.im}, (∃ j, S.exps q j ≠ 0 ∧ z = δn n j) →
        H.endChart (un n (Φ n (S.discPoint q z))) = 0 := by
    filter_upwards [hsrc, hnear, hlow,
      hδ.eventually (ball_mem_nhds (0 : Fin 2 → ℝ) (lt_min S.innerRadius_spec.1 (hr.trans hrR'))),
      hb.eventually (M.isOpen_params.2.2.1.mem_nhds M.isOpen_params.2.2.2)]
      with n ⟨hb0, hd0, hΦ, hPm, hPp, hEn, _, hvn⟩ hnearn hlown hδn hbn
    have hδi : ‖δn n‖ < S.innerRadius := (mem_ball_zero_iff.1 hδn).trans_le (min_le_left _ _)
    have hδR : ∀ j, |δn n j| < R := fun j => ((norm_le_pi_norm (δn n) j).trans_lt
      (mem_ball_zero_iff.1 hδn)).trans_le (min_le_right _ _)
    have hvd : ∀ p ∈ S.disc q, vn n (Φ n p) = v p := fun p hp => by
      rw [hvn p (disjoint_left.1 (M.cover.disjoint_source _) hp.1),
        S.deform_eq_of_mem_disc hq h hsep hl₀ hbn hb0 hp]
    have hsn : IsSheet (Pmn n) (Ppn n) (vn n) t₀ R (Φ n ∘ S.discPoint q) := by
      refine ⟨hΦ.continuous.comp_continuousOn (hsheet.continuousOn.mono hDR), fun z hz => ?_,
        fun z hz => ?_⟩
      · obtain ⟨hzd, -, hv, -⟩ := S.discPoint_spec hq (hDR hz)
        refine ⟨?_, (hvd _ hzd).trans hv⟩
        rw [← hPm, ← hPp, ← image_union]
        exact fun hh => (hsheet.lifts z (hDR hz)).1 (hΦ.injective.mem_set_image.1 hh)
      · refine mem_of_superset ((hΦ.isOpenMap _ (S.isOpen_disc q)).mem_nhds
          (mem_image_of_mem _ (S.discPoint_spec hq (hDR hz)).1)) ?_
        rintro _ ⟨p, hp, rfl⟩ z' _ hv
        obtain ⟨-, hvp, hinv⟩ := S.coord_spec hq hp
        rw [hvd p hp, hvp] at hv
        show Φ n (S.discPoint q z') = Φ n p
        rw [← eastPoint_injective t₀ hv, hinv]
    have hE : ∀ z ∈ ball (0 : ℂ) R ∩ {z : ℂ | 0 ≤ z.im},
        Φ n (S.discPoint q z) ∈ En n ↔ ∃ j, S.exps q j ≠ 0 ∧ z = δn n j := fun z hz => by
      rw [← hEn, hΦ.injective.mem_set_image]
      exact S.discPoint_mem_splitEast_iff hq hδi (hDR hz)
    have hreal : ∀ s : ℝ, |s| < R → (s : ℂ) ∈ ball (0 : ℂ) R ∩ {z : ℂ | 0 ≤ z.im} := fun s hs =>
      ⟨by simpa using hs, show (0 : ℝ) ≤ (s : ℂ).im by simp⟩
    have hcn : ∀ s : ℝ, |s| < R → Φ n (S.discPoint q s) ∈ En n →
        H.HasChord (un n) (Φ n (S.discPoint q s)) (c n s) := fun s _ hs => by
      obtain ⟨t, lab, -, -, hlab⟩ := (hn n).chords
      have hex : ∃ e, H.HasChord (un n) (Φ n (S.discPoint q s)) e := ⟨_, (hlab ⟨_, hs⟩).2⟩
      simp only [c, dif_pos hex]
      exact hex.choose_spec
    obtain ⟨Q, θ, g, hQ, hgd, hgs, hge, hgc⟩ := hsn.exists_log (hn n).toIsCurveData hR1
      (fun s hs a ha w => (hJ.2 s hs).2 a ha w)
      (fun z hz => hnearn z ⟨ball_subset_closedBall hz.1, hz.2⟩) hcn
    have hQmem : ∀ s : ℝ, s ∈ Q ↔ ∃ j, S.exps q j ≠ 0 ∧ s = δn n j := fun s => by
      rw [hQ]
      refine ⟨fun ⟨hs, hsE⟩ => ?_, ?_⟩
      · obtain ⟨j, hj, e⟩ := (hE _ (hreal s hs)).1 hsE
        exact ⟨j, hj, Complex.ofReal_injective e⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨hδR j, (hE _ (hreal _ (hδR j))).2 ⟨j, hj, rfl⟩⟩
    have hinj : Function.Injective (δn n) := by
      intro i j e
      fin_cases i <;> fin_cases j <;> simp [δn, hd0.ne, hd0.ne'] at e ⊢
    have hQim : Q = (Finset.univ.filter fun j => S.exps q j ≠ 0).image (δn n) := Finset.ext fun s =>
      by simp [hQmem, eq_comm]
    have hsum : ∀ (A : Type) [AddCommMonoid A] (F : ℝ → A),
        ∑ s ∈ Q, F s = ∑ j, if S.exps q j = 0 then 0 else F (δn n j) := fun A _ F => by
      rw [hQim, Finset.sum_image hinj.injOn, Finset.sum_filter]
      exact Finset.sum_congr rfl fun j _ => by rw [ite_not]
    refine ⟨θ, g, hgd, hgs, fun z hz hne => ?_, fun j hj => ?_, fun h0 => ?_, fun z hz hex => ?_⟩
    · have hne' : ∀ s ∈ Q, z ≠ (s : ℂ) := fun s hs => by
        obtain ⟨j, hj, rfl⟩ := (hQmem s).1 hs
        exact hne j hj
      refine (hge z hz hne').trans ?_
      rw [hsum ℂ]
      congr 3
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : S.exps q j = 0 <;> simp [κf, C, hj]
    · obtain ⟨-, -, he⟩ := hgc _ ((hQmem _).2 ⟨j, hj, rfl⟩)
      have hfilter : (∑ s ∈ Q.filter (δn n j < ·), exponent H (c n s)) =
          ∑ i, if δn n j < δn n i then κf (C n) i else 0 := by
        rw [Finset.sum_filter, hsum ℝ]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : S.exps q i = 0 <;> simp [κf, C, hi]
      exact he.trans (by rw [hfilter])
    · have h0' : (0 : ℝ) = δn n 0 := rfl
      have h00 : |(0 : ℝ)| < R := by rw [abs_zero]; linarith
      have hmem : Φ n (S.discPoint q ((0 : ℝ) : ℂ)) ∈ En n :=
        (hE _ (hreal 0 h00)).2 ⟨0, h0, by rw [← h0']⟩
      refine hlown _ hmem ?_ _ ?_
      · have hv := (hsn.lifts _ (hreal 0 h00)).2
        simp only [Function.comp_apply] at hv
        rw [hv]
        simp [eastPoint]
      · show H.HasChord (un n) _ (c n (δn n 0))
        rw [← h0']
        exact hcn 0 h00 hmem
    · rw [((hn n).eq_puncture_iff _).2 ((hE z hz).2 hex), H.endChart_spec.2.1]
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hform
  choose! θ g hgd hgs hge hgc hgρ hg0 using hn₀
  have hgev : ∀ᶠ n in atTop, DifferentiableOn ℂ (g n) (ball 0 R) ∧
      ∀ z ∈ ball (0 : ℂ) R, g n (conj z) = conj (g n z) :=
    eventually_atTop.2 ⟨n₀, fun n hn' => ⟨hgd n hn', hgs n hn'⟩⟩
  -- the limit on the semicircle
  have hhol : DifferentiableOn ℂ (S.holo q) (ball 0 R) :=
    hdisc.holomorphic.1.mono (ball_subset_ball hRS.le)
  have hhc : ∀ z ∈ ball (0 : ℂ) R, S.holo q (conj z) = conj (S.holo q z) := fun z hz =>
    S.holo_conj hq z (ball_subset_ball hRS.le hz)
  set K : Set ℂ := sphere (0 : ℂ) r ∩ {z | 0 ≤ z.im}
  have hKball : K ⊆ ball (0 : ℂ) R ∩ {z : ℂ | 0 ≤ z.im} := fun z hz =>
    ⟨mem_ball_zero_iff.2 (by rw [mem_sphere_zero_iff_norm.1 hz.1]; exact hrR'), hz.2⟩
  have hK0 : ∀ z ∈ K, z ≠ 0 := fun z hz =>
    norm_pos_iff.1 (by rw [mem_sphere_zero_iff_norm.1 hz.1]; exact hr)
  have hconv : TendstoUniformlyOn (fun n z => H.endChart (un n (Φ n (S.discPoint q z))))
      (fun z => Complex.exp ((S.angle q : ℂ) * Complex.I +
        ((∑ j, S.exps q j : ℝ) : ℂ) * upperLog z + S.holo q z)) atTop K := by
    refine tendstoUniformlyOn_of_joint (isCompact_isPreconnected_semicircle hr.le).1
      ((continuousOn_const.add (continuousOn_const.mul fun z hz =>
        (differentiableAt_upperLog hz.2 (hK0 z hz)).continuousAt.continuousWithinAt)).add
          (hhol.continuousOn.mono fun z hz => (hKball hz).1)).cexp fun z hz => ?_
    obtain ⟨hW', hval⟩ := hcentre z (hDR (hKball hz))
    have hto : Tendsto (fun a : ℕ × ℂ => (a.1, S.discPoint q a.2)) (atTop ×ˢ 𝓝[K] z)
        (atTop ×ˢ 𝓝 (S.discPoint q z)) :=
      tendsto_fst.prodMk (((hsheet.continuousOn z (hDR (hKball hz))).tendsto.mono_left
        (nhdsWithin_mono _ fun w hw => hDR (hKball hw))).comp tendsto_snd)
    have := (H.endChart.continuousAt hW'.1).tendsto.comp ((hlim _).comp hto)
    rw [hval, upperPower_of_ne _ (hK0 z hz), ← Complex.exp_add, add_right_comm] at this
    exact this
  have hlate : ∀ᶠ n in atTop, n₀ ≤ n ∧ ‖δn n‖ < r ∧ 0 < d n := by
    filter_upwards [eventually_ge_atTop n₀, hδ.norm.eventually (gt_mem_nhds (by simpa using hr)),
      hsrc] with n h1 h2 h3 using ⟨h1, h2, h3.2.1⟩
  have hlimC : ∀ (l : Filter ℕ) [l.NeBot], l ≤ atTop → ∀ C₀, (∀ᶠ n in l, C n = C₀) →
      ∑ j, κf C₀ j = ∑ j, S.exps q j ∧
      Tendsto (fun n => Complex.exp ((θ n : ℂ) * Complex.I)) l
        (𝓝 (Complex.exp ((S.angle q : ℂ) * Complex.I))) ∧
      TendstoUniformlyOn g (S.holo q) l K := by
    intro l _ hl C₀ hC
    have hconv' : TendstoUniformlyOn
        (fun n z => Complex.exp ((θ n : ℂ) * Complex.I +
          (∑ j, (κf C₀ j : ℂ) * upperLog (z - δn n j)) + g n z))
        (fun z => Complex.exp ((S.angle q : ℂ) * Complex.I +
          ((∑ j, S.exps q j : ℝ) : ℂ) * upperLog z + S.holo q z)) l K := by
      refine TendstoUniformlyOn.congr (fun s hs => (hconv s hs).filter_mono hl) ?_
      filter_upwards [hlate.filter_mono hl, hC] with n ⟨hn', hδr, _⟩ hCn z hz
      rw [← hCn]
      refine hge n hn' z (hKball hz) fun j _ e => ?_
      have := (norm_le_pi_norm (δn n) j).trans_lt hδr
      rw [← Complex.norm_real, ← e, mem_sphere_zero_iff_norm.1 hz.1] at this
      exact this.false
    obtain ⟨hsum, m, hθ, hg⟩ := limit_exponent hr hrR'
      (fun j => ((tendsto_pi_nhds.1 hδ j).mono_left hl)) (hgev.filter_mono hl) hhol hhc hconv'
    refine ⟨hsum, ?_, hg⟩
    refine (((Complex.continuous_exp.tendsto _).comp
      (((Complex.continuous_ofReal.tendsto _).comp hθ).mul_const Complex.I))).congr fun n => ?_
    simp only [Function.comp_apply]
    push_cast
    rw [sub_mul, Complex.exp_sub, mul_assoc, Complex.exp_int_mul_two_pi_mul_I, div_one]
  -- late indices fall into finitely many kinds
  have hpart : ∀ P : ℕ → Prop, (∀ (l : Filter ℕ) [l.NeBot], l ≤ atTop → ∀ C₀,
      (∀ᶠ n in l, C n = C₀) → ∀ᶠ n in l, P n) → ∀ᶠ n in atTop, P n := fun P hP => by
    refine (eventually_all.2 fun C₀ => ?_).mono fun n (hn' : ∀ C₀, C n = C₀ → P n) => hn' _ rfl
    by_cases hfreq : ∃ᶠ n in atTop, C n = C₀
    · have : (atTop ⊓ 𝓟 {n | C n = C₀}).NeBot := frequently_mem_iff_neBot.1 hfreq
      exact eventually_inf_principal.1
        (hP (atTop ⊓ 𝓟 {n | C n = C₀}) inf_le_left C₀ (mem_inf_of_right (mem_principal_self _)))
    · exact (not_frequently.1 hfreq).mono fun n hn' e => absurd e hn'
  -- the exponents and the angle are those of the split
  have hκ : ∀ᶠ n in atTop, κf (C n) = S.exps q := hpart _ fun l _ hl C₀ hC => by
    suffices hfix : κf C₀ = S.exps q from hC.mono fun n hn' => hn' ▸ hfix
    obtain ⟨hsum, hθ, -⟩ := hlimC l hl C₀ hC
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at hsum
    by_cases h0 : S.exps q 0 = 0
    · have hk0 : κf C₀ 0 = 0 := by simp [κf, h0]
      funext j
      fin_cases j
      · simpa [h0] using hk0
      · show κf C₀ 1 = S.exps q 1
        linarith
    by_cases h1 : S.exps q 1 = 0
    · have hk1 : κf C₀ 1 = 0 := by simp [κf, h1]
      funext j
      fin_cases j
      · show κf C₀ 0 = S.exps q 0
        linarith
      · simpa [h1] using hk1
    -- both levels have a chord; the lower one ends where the upper one begins
    obtain ⟨n, hCn, hn', -, hd0⟩ := (hC.and (hlate.filter_mono hl)).exists
    have hρ : C₀ 0 ∈ ρ := hCn ▸ hgρ n hn' h0
    have hang : ∀ m, n₀ ≤ m → 0 < d m → C m = C₀ →
        Complex.exp ((H.angle (C₀ 1).2 : ℂ) * Complex.I) = Complex.exp ((θ m : ℂ) * Complex.I) :=
      fun m hm hdm hCm => by
      simpa [δn, Fin.sum_univ_two, hCm, hdm.le.not_gt] using hgc m hm 1 h1
    have hrange : ∀ a, H.angle a ∈ Ioc (-(2 * π)) 0 := fun a =>
      ⟨(H.angle_spec.2 a).1, (H.angle_spec.2 a).2.le⟩
    have htop : H.angle (C₀ 1).2 = H.angle (tp q) := by
      refine EastInfinity.eq_angle_of_exp_eq (hrange _) (tendsto_nhds_unique
        (tendsto_const_nhds.congr' ?_) (by rw [← (hS.angles q hq).1]; exact hθ))
      filter_upwards [hC, hlate.filter_mono hl] with m hm ⟨hm', _, hdm⟩
      exact hang m hm' hdm hm
    have hk : ∀ j, π * κf C₀ j = H.angle (C₀ j).1 - H.angle (C₀ j).2 := fun j => by
      fin_cases j <;> simp [κf, h0, h1, exponent, mul_div_cancel₀ _ Real.pi_pos.ne']
    have hmid : H.angle (C₀ 0).2 = H.angle (C₀ 1).1 := by
      have e0 : Complex.exp ((H.angle (C₀ 0).2 : ℂ) * Complex.I) =
          Complex.exp (((θ n + π * κf C₀ 1 : ℝ) : ℂ) * Complex.I) := by
        simpa [δn, Fin.sum_univ_two, hCn, hd0] using hgc n hn' 0 h0
      refine EastInfinity.eq_angle_of_exp_eq (hrange _) (e0.trans ?_)
      rw [hk 1, Complex.ofReal_add, add_mul, Complex.exp_add, ← hang n hn' hd0 hCn,
        ← Complex.exp_add]
      congr 1
      push_cast
      ring
    obtain ⟨ha, hb1, hb0⟩ := hS.angles q hq
    obtain ⟨q', hq', -, hq'e⟩ := (hS.lower _).1 hρ
    have hp : (C₀ 0).1 = pt q := by
      refine H.angle_spec.1.injective ?_
      have e := congrArg (π * ·) hsum
      simp only [mul_add, hk 0, hk 1] at e
      linarith
    have hqq : q' = q := hS.apart.1 hq' hq (congrArg Z.matching (by rw [← hq'e] at hp; exact hp))
    have hm : (C₀ 0).2 = md q := by rw [← hq'e, hqq]
    funext j
    refine mul_left_cancel₀ Real.pi_pos.ne' ?_
    rw [hk j]
    fin_cases j
    · show H.angle (C₀ 0).1 - H.angle (C₀ 0).2 = π * S.exps q 0
      rw [hp, hm, hb0]
    · show H.angle (C₀ 1).1 - H.angle (C₀ 1).2 = π * S.exps q 1
      rw [← hmid, hm, htop, hb1]
  have hθ : ∀ᶠ n in atTop,
      Complex.exp ((θ n : ℂ) * Complex.I) = Complex.exp ((S.angle q : ℂ) * Complex.I) :=
    hpart _ fun l _ hl C₀ hC => by
      obtain ⟨-, hθl, -⟩ := hlimC l hl C₀ hC
      obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdisc.exponent_pos.ne'
      set a := fun n => Complex.exp ((θ n : ℂ) * Complex.I)
      obtain ⟨a₀, ha₀⟩ : ∃ a₀, ∀ᶠ n in l, a n = a₀ := by
        refine ⟨Complex.exp (((H.angle (C₀ j).2 -
          π * (if j = 0 then κf C₀ 1 else 0) : ℝ) : ℂ) * Complex.I), ?_⟩
        filter_upwards [hC, hlate.filter_mono hl] with m hm ⟨hm', _, hdm⟩
        have e := hgc m hm' j hj
        rw [hm, Fin.sum_univ_two] at e
        rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, e, Complex.ofReal_add, add_mul,
          Complex.exp_add]
        fin_cases j <;> simp [δn, hdm, hdm.le.not_gt, a]
      have hlim₀ : a₀ = Complex.exp ((S.angle q : ℂ) * Complex.I) :=
        tendsto_nhds_unique (tendsto_const_nhds.congr' (ha₀.mono fun n hn' => hn'.symm)) hθl
      exact ha₀.mono fun n hn' => hn'.trans hlim₀
  -- the holomorphic parts
  have hgK : TendstoUniformlyOn g (S.holo q) atTop K := fun s hs =>
    hpart _ fun l _ hl C₀ hC => (hlimC l hl C₀ hC).2.2 s hs
  refine ⟨g, tendstoUniformlyOn_regular_part hr hrR' hgev hhol hhc hgK, ?_⟩
  filter_upwards [hgev, hκ, hθ, hlate, hnear] with n ⟨h1, h2⟩ hκn hθn ⟨hn', _, _⟩ hnearn
  have hsub : ball (0 : ℂ) r ⊆ ball 0 R := ball_subset_ball hrR'.le
  refine ⟨h1.mono hsub, fun z hz hzi => ?_, fun z hz =>
    ⟨(hnearn z ⟨ball_subset_closedBall (hsub hz.1), hz.2⟩).2, ?_⟩⟩
  · have e := h2 z (hsub hz)
    rw [Complex.conj_eq_iff_im.2 hzi] at e
    exact Complex.conj_eq_iff_im.1 e.symm
  · by_cases hex : ∃ j, S.exps q j ≠ 0 ∧ z = δn n j
    · rw [hg0 n hn' z ⟨hsub hz.1, hz.2⟩ hex,
        (mergedPower_eq_zero_iff (κ := S.exps q) (δ := δn n)).2 hex, mul_zero]
    · push Not at hex
      rw [hge n hn' z ⟨hsub hz.1, hz.2⟩ hex, hκn, mergedPower_eq_exp_sum hex, Complex.exp_add,
        Complex.exp_add, hθn, Complex.exp_add]
      ring

end LevelSplit

end BorderedFloer.Strips.East
