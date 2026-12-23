/-
A criterion for a curve to be simple.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.BranchModel
import Canon.Lemmas.BorderedFloer.Strips.Compactness.LimitEdge
import Canon.Lemmas.BorderedFloer.CurveBootstrap.CurveRemovable
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.PerturbedAvoids
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.PerturbedReference
import Canon.Lemmas.RiemannSurface.Similarity.Coincidence
import Canon.Lemmas.RiemannSurface.StripCoverOfDisc

/-!
# Double points are finite

Two solutions of the equation of a curve along one parameter agree near a point or nowhere in a
punctured neighbourhood.  So if two sheets of a curve agree near one value they agree up to the
edge at one, where monotonicity separates them; and the double points of a curve whose structure is
split at the puncture cannot accumulate, neither inside, also at branch points, nor at the
boundary, the ends or the punctures at east infinity.  So a cover of the disc with a continuous
map to the surface is a simple curve as soon as it has the boundary behaviour, misses the middle of
the ray of the basepoint and its sheets solve the equation off finitely many values.

## Main results

* `CauchyTransform.IsSurfaceCurveOn.eqOn_of_frequently_eq`: unique continuation of coincidences.
* `BorderedFloer.Strips.IsCurveData.finite_doublePoints`: finitely many double points.
* `BorderedFloer.Strips.isSimpleCurve_of_discMap`: the criterion.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric

noncomputable section

namespace CauchyTransform

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] [T2Space S]
  {J : ℝ → ∀ a : S, TangentSpace 𝓘(ℝ, ℂ) a →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) a}
  {U₁ U₂ : ℂ → S} {W : ℂ → ℂ} {s : Set ℂ}

namespace IsSurfaceCurveOn

/-- Two curves along one parameter agree near a point or nowhere else near it. -/
theorem eventuallyEq_or_eventually_ne (h₁ : IsSurfaceCurveOn J U₁ W s)
    (h₂ : IsSurfaceCurveOn J U₂ W s) {z₀ : ℂ} (hz : z₀ ∈ s) :
    U₁ =ᶠ[𝓝 z₀] U₂ ∨ ∀ᶠ z in 𝓝[≠] z₀, U₁ z ≠ U₂ z := by
  have hc₁ := h₁.smooth.continuousOn.continuousAt (h₁.isOpen.mem_nhds hz)
  have hc₂ := h₂.smooth.continuousOn.continuousAt (h₁.isOpen.mem_nhds hz)
  by_cases h0 : U₁ z₀ = U₂ z₀
  swap
  · exact .inr (((hc₁.prodMk hc₂).eventually_mem (isClosed_diagonal.isOpen_compl.mem_nhds
      (show (U₁ z₀, U₂ z₀) ∈ (diagonal S)ᶜ from h0))).filter_mono nhdsWithin_le_nhds)
  set φ := chartAt ℂ (U₁ z₀)
  have hf := isCurveAt_chart h₁ hz
  have hg := isCurveAt_chart h₂ hz
  rw [← h0] at hg
  rcases eventually_eq_zero_or_exists_pow_difference hf hg (congrArg φ h0.symm) with
    heq | ⟨m, q, -, hq, hqc, hqm⟩
  · refine .inl ?_
    filter_upwards [heq, hc₁.eventually_mem (φ.open_source.mem_nhds (mem_chart_source ℂ _)),
      hc₂.eventually_mem (φ.open_source.mem_nhds (h0 ▸ mem_chart_source ℂ _))] with z hz h1 h2
    exact (φ.injOn h2 h1 hz).symm
  · refine .inr ?_
    filter_upwards [nhdsWithin_le_nhds hqm, nhdsWithin_le_nhds
      (hqc.self_of_nhds.eventually_ne hq), self_mem_nhdsWithin] with z hm hqz hne he
    refine mul_ne_zero (pow_ne_zero m (sub_ne_zero.2 hne)) hqz (hm.symm.trans ?_)
    simp only [Function.comp_apply, he, sub_self, map_zero]

/-- **Unique continuation**: on a preconnected domain curves along one parameter that agree at
points accumulating at one of its points agree everywhere. -/
theorem eqOn_of_frequently_eq (h₁ : IsSurfaceCurveOn J U₁ W s) (h₂ : IsSurfaceCurveOn J U₂ W s)
    (hs : IsPreconnected s) {z₁ : ℂ} (hz₁ : z₁ ∈ s) (h : ∃ᶠ z in 𝓝[≠] z₁, U₁ z = U₂ z) :
    EqOn U₁ U₂ s := by
  set O := {z | ∀ᶠ y in 𝓝 z, U₁ y = U₂ y}
  have hsub : s ⊆ O := hs.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds
    ⟨z₁, hz₁, (h₁.eventuallyEq_or_eventually_ne h₂ hz₁).resolve_right fun hne => h hne⟩ ?_
  · exact fun z hz => (hsub hz).self_of_nhds
  rintro z ⟨hzc, hz⟩
  rcases h₁.eventuallyEq_or_eventually_ne h₂ hz with he | hne
  · exact he
  · obtain ⟨y, hy, hyO⟩ := mem_closure_iff_nhds.1 hzc _ (eventually_nhdsWithin_iff.1 hne)
    by_contra hzO
    exact hy (fun e => hzO (mem_singleton_iff.1 e ▸ hyO)) hyO.self_of_nhds

end IsSurfaceCurveOn

end CauchyTransform

namespace BorderedFloer.Strips

open HeegaardFloer CauchyTransform DiscBranchedCover BorderedRiemannSurface

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {V : Set H.Surface}

namespace IsCurveData

variable (h : IsCurveData H J x y ρs Pm Pp E u v)
include h

/-- Two points over one point of a line that are no punctures and have one surface value are
equal. -/
theorem eq_of_mem_boundary {a b : X} (ha : a ∈ (𝓡∂ 2).boundary X) (haN : a ∉ Pm ∪ Pp ∪ E)
    (hbN : b ∉ Pm ∪ Pp ∪ E) (hv : v b = v a) (hu : u b = u a) : a = b := by
  have haP : a ∉ Pm ∪ Pp := fun e => haN (.inl e)
  have hbP : b ∉ Pm ∪ Pp := fun e => hbN (.inl e)
  rcases h.boundary a ⟨ha, haN⟩ with ⟨hre, hα⟩ | ⟨hre, hβ⟩
  · have hva : v a = 1 + (v a).im * Complex.I := Complex.ext (by simp [hre]) (by simp)
    obtain ⟨c, hc⟩ := (alphaPiece_spec H).2.1 _ hα fun e => haN (.inr ((h.eq_puncture_iff a).1 e))
    rcases c with i | i
    · exact ((h.monotone (v a).im).2.1 i).unique ⟨haP, hva, hc⟩
        ⟨hbP, hv.trans hva, hu.symm ▸ hc⟩
    · exact (h.monotone (v a).im).2.2 i ⟨haN, hva, hc⟩ ⟨hbN, hv.trans hva, hu.symm ▸ hc⟩
  · have hva : v a = (v a).im * Complex.I := Complex.ext (by simp [hre]) (by simp)
    obtain ⟨j, hj⟩ := mem_iUnion.1 hβ
    exact ((h.monotone (v a).im).1 j).unique ⟨haP, hva, hj⟩ ⟨hbP, hv.trans hva, hu.symm ▸ hj⟩

variable (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
include hJ

/-- **Sheets do not coincide**: off finitely many values, different points over one value have,
nearby and over nearby other values, different surface values. -/
theorem exists_finite_separated :
    ∃ B : Set ℂ, B.Finite ∧ ∀ c : ℂ, c.re ∈ Ioo (0 : ℝ) 1 → c ∉ B → ∀ a b : X, a ∉ Pm ∪ Pp →
      b ∉ Pm ∪ Pp → a ≠ b → v a = c → v b = c →
      ∀ᶠ p : X × X in 𝓝 (a, b), v p.1 = v p.2 → v p.1 ≠ c → u p.1 ≠ u p.2 := by
  classical
  have := h.source.1
  have := h.source.2
  have : T2Space H.Surface := RiemannSurface.toT2Space
  obtain ⟨hf, hnc, hcount, hcirc⟩ := h.exists_fibre_count
  obtain ⟨B₁, hB₁, hcard⟩ := h.branchedCover.2
  obtain ⟨B₂, hB₂, hsys⟩ := h.isStripMap.exists_sheets
  set B := (B₁ ∪ B₂) ∩ {z : ℂ | z.re ∈ Ioo (0 : ℝ) 1} with hB
  have hBfin : B.Finite := (hB₁.union hB₂).subset inter_subset_left
  refine ⟨B, hBfin, fun c hc hcB a b haP hbP hab hva hvb => ?_⟩
  -- a height at the edge to which a straight path misses the exceptional values
  obtain ⟨T, hT⟩ := ((h.punctures.1.subset subset_union_right).image (fun q => (v q).im) |>.union
    (hBfin.image fun z => c.im + (z.im - c.im) * ((1 - c.re) / (z.re - c.re)))).infinite_compl
    |>.nonempty
  rw [mem_compl_iff, mem_union, not_or] at hT
  set e : ℂ := 1 + T * Complex.I
  have here : e.re = 1 := by simp [e]
  have hseg : ∀ z ∈ segment ℝ c e, ∃ s ∈ Icc (0 : ℝ) 1, z.re = (1 - s) * c.re + s ∧
      z.im = (1 - s) * c.im + s * T := fun z hz => by
    obtain ⟨s₁, s, hs₁, hs, hsum, rfl⟩ := hz
    obtain rfl : s₁ = 1 - s := by linarith
    exact ⟨s, ⟨hs, by linarith⟩, by simp [e], by simp [e]⟩
  have hdisj : Disjoint (segment ℝ c e) B := disjoint_left.2 fun z hz hzB => by
    obtain ⟨s, hs, h1, h2⟩ := hseg z hz
    rcases eq_or_ne s 0 with rfl | hs0
    · refine hcB (?_ : c ∈ B)
      rwa [show c = z from Complex.ext (by simpa using h1.symm) (by simpa using h2.symm)]
    · refine hT.2 ⟨z, hzB, ?_⟩
      have h3 : z.re - c.re = s * (1 - c.re) := by linarith
      have h4 : (1 : ℝ) - c.re ≠ 0 := (sub_pos.2 hc.2).ne'
      dsimp only
      rw [h3, h2]
      field_simp
      ring
  obtain ⟨δ, hδ, hδd⟩ := hdisj.exists_thickenings
    (by rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)) hBfin.isClosed
  set K := thickening δ (segment ℝ c e)
  have hKB : ∀ z ∈ K, z ∉ B := fun z hz hzB =>
    disjoint_left.1 hδd hz (self_subset_thickening hδ _ hzB)
  have hKc : Convex ℝ K := (convex_segment c e).thickening δ
  set D : Set ℂ := K ∩ {z | z.re ∈ Icc (0 : ℝ) 1}
  set O : Set ℂ := K ∩ {z | z.re ∈ Ioo (0 : ℝ) 1}
  have hO : IsOpen O := isOpen_thickening.inter (isOpen_Ioo.preimage Complex.continuous_re)
  have hOc : Convex ℝ O := hKc.inter ((convex_Ioo 0 1).linear_preimage Complex.reLm)
  have hOD : O ⊆ D := inter_subset_inter_right _ fun z hz => Ioo_subset_Icc_self hz
  have hcO : c ∈ O := ⟨self_subset_thickening hδ _ (left_mem_segment ℝ c e), hc⟩
  have heD : e ∈ D := ⟨self_subset_thickening hδ _ (right_mem_segment ℝ c e), by simp [here]⟩
  have hDc : Convex ℝ D := hKc.inter ((convex_Icc 0 1).linear_preimage Complex.reLm)
  have hgc : ContinuousOn StripCover.toDisc D := fun z hz => by
    have : ContinuousAt StripCover.toDisc z := by
      refine ContinuousAt.div ?_ ?_ (StripCover.exp_add_I_ne_zero hz.2) <;> fun_prop
    exact this.continuousWithinAt
  obtain ⟨d, hd⟩ := hf.exists_degree hnc
  obtain rfl : d = H.genus := by
    rw [← (hd 1 (by simp)).2 fun q hq => hcirc q (by rw [hq, norm_one]),
      hcount 1 (by simp) fun q hq => hcirc q (by rw [hq, norm_one])]
  obtain ⟨S, hSc, hSv, hSi, hSall⟩ := hf.exists_sections hnc (fun w hw => (hd w hw).1) hDc
    ⟨e, heD⟩ hgc (fun z hz => StripCover.norm_toDisc_le hz.2) fun z hz => by
    by_cases hline : z.re = 0 ∨ z.re = 1
    · exact hcount _ (StripCover.norm_toDisc_le hz.2) fun q hq =>
        hcirc q (by rw [hq, StripCover.norm_toDisc_of_line hline])
    · rw [h.isStripMap.completion_fibre hz.2]
      have hzo : z.re ∈ Ioo (0 : ℝ) 1 := ⟨hz.2.1.lt_of_ne fun e' => hline (.inl e'.symm),
        hz.2.2.lt_of_ne fun e' => hline (.inr e')⟩
      exact hcard z hzo fun hz' => hKB z hz.1 ⟨.inl hz', hzo⟩
  have hlift : ∀ i, ∀ z ∈ D, S i z ∉ Pm ∪ Pp ∧ v (S i z) = z := fun i z hz =>
    (h.isStripMap.completion_fibre hz.2).subset (hSv i z hz)
  have hall : ∀ z ∈ D, ∀ q, q ∉ Pm ∪ Pp → v q = z → ∃ i, S i z = q := fun z hz q hq hqv =>
    hSall z hz q ((h.isStripMap.completion_fibre hz.2).symm.subset ⟨hq, hqv⟩)
  -- each section is, near every point, a sheet
  have hcurve : ∀ i, IsSurfaceCurveOn J (u ∘ S i) id O := fun i => by
    have hloc : ∀ z ∈ O, ∃ r > 0, ∃ g, IsSurfaceCurveOn J g id (ball z r) ∧ u ∘ S i =ᶠ[𝓝 z] g := by
      intro z hz
      obtain ⟨r, hr, ch, φ, hs⟩ := hsys z hz.2 fun hz' => hKB z hz.1 ⟨.inr hz', hz.2⟩
      obtain ⟨W, hWo, hWd, hWm⟩ := hs.separated
      obtain ⟨j, hj⟩ := hs.fibre z (mem_ball_self hr) _ (hlift i z (hOD hz)).1
        (hlift i z (hOD hz)).2
      refine ⟨r, hr, _, h.isSurfaceCurveOn_sheet hJ hs j, ?_⟩
      filter_upwards [(((hSc i).mono hOD).continuousAt (hO.mem_nhds hz)).eventually_mem
        ((hWo j).mem_nhds (hj ▸ hWm j z (mem_ball_self hr))), hO.mem_nhds hz,
        ball_mem_nhds z hr] with z' hW hz' hzb
      obtain ⟨j', hj'⟩ := hs.fibre z' hzb _ (hlift i z' (hOD hz')).1 (hlift i z' (hOD hz')).2
      obtain rfl : j' = j := by
        by_contra hne
        exact disjoint_left.1 (hWd hne) (hWm j' z' hzb) (hj' ▸ hW)
      exact congrArg u hj'
    refine ⟨hJ.1, fun s hs p w hw => (hJ.2 s hs).1 p w hw, hO, fun z hz => ?_, differentiableOn_id,
      fun z hz => hz.2, fun z hz => ?_⟩ <;> obtain ⟨r, hr, g, hg, heq⟩ := hloc z hz
    · exact (((hg.smooth z (mem_ball_self hr)).contMDiffAt (ball_mem_nhds z hr))
        |>.congr_of_eventuallyEq heq).contMDiffWithinAt
    · have h1 := hg.equation z (mem_ball_self hr)
      rw [← heq.mfderiv_eq, ← heq.eq_of_nhds] at h1
      exact h1
  obtain ⟨i, hi⟩ := hall c (hOD hcO) a haP hva
  obtain ⟨j, hj⟩ := hall c (hOD hcO) b hbP hvb
  have hij : i ≠ j := fun e' => hab (hi.symm.trans (e' ▸ hj))
  have hne : ∀ᶠ z in 𝓝[≠] c, u (S i z) ≠ u (S j z) := by
    by_contra hfr
    have heq := (hcurve i).eqOn_of_frequently_eq (hcurve j) hOc.isPreconnected hcO
      ((not_eventually.1 hfr).mono fun z hz => not_not.1 hz)
    have hcl : e ∈ closure O := by
      refine mem_closure_of_tendsto (f := fun s : ℝ => (1 - s) • c + s • e) (b := 𝓝[<] 1) ?_ ?_
      · have : Continuous fun s : ℝ => (1 - s) • c + s • e := by fun_prop
        simpa using (this.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
      · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with s hs
        refine ⟨self_subset_thickening hδ _
          ⟨1 - s, s, by linarith [hs.2], hs.1.le, by ring, rfl⟩, ?_, ?_⟩ <;>
          simp [here] <;> nlinarith [hs.1, hs.2, hc.1, hc.2]
    have hsub : insert e O ⊆ D := insert_subset heD hOD
    have hu : u (S i e) = u (S j e) := heq.of_subset_closure
      ((h.continuous.1.comp_continuousOn (hSc i)).mono hsub)
      ((h.continuous.1.comp_continuousOn (hSc j)).mono hsub) (subset_insert e O)
      (insert_subset hcl subset_closure) (mem_insert e O)
    have hN : ∀ l, S l e ∉ Pm ∪ Pp ∪ E := fun l h' => h'.elim (hlift l e heD).1 fun hE =>
      hT.1 ⟨_, hE, by simp [(hlift l e heD).2, e]⟩
    have hb : S i e ∈ (𝓡∂ 2).boundary X := by
      by_contra hb
      have := (h.isStripMap.re_mem_Ioo hb).2
      rw [(hlift i e heD).2, here] at this
      exact lt_irrefl _ this
    exact hij (hSi e heD (h.eq_of_mem_boundary hb (hN i) (hN j)
      ((hlift j e heD).2.trans (hlift i e heD).2.symm) hu.symm))
  obtain ⟨W, hW, hWd⟩ := (finite_range fun l => S l c).t2_separation
  have hnear : ∀ᶠ z in 𝓝 c, z ∈ O ∧ ∀ l, S l z ∈ W (S l c) :=
    (hO.eventually_mem hcO).and <| eventually_all.2 fun l =>
      (((hSc l).mono hOD).continuousAt (hO.mem_nhds hcO)).eventually_mem
        ((hW _).2.mem_nhds (hW _).1)
  obtain ⟨N, hN, hNo, hcN⟩ := _root_.eventually_nhds_iff.1
    (hnear.and (eventually_nhdsWithin_iff.1 hne))
  have hPo : IsOpen (Pm ∪ Pp)ᶜ := (h.punctures.1.subset subset_union_left).isClosed.isOpen_compl
  have hev : ∀ {q}, q ∉ Pm ∪ Pp → v q = c →
      ∀ᶠ p in 𝓝 q, p ∉ Pm ∪ Pp ∧ v p ∈ N ∧ p ∈ W q := fun {q} hq hqv =>
    (hPo.eventually_mem hq).and (((h.continuous.2.continuousAt (hPo.mem_nhds hq)).eventually_mem
      (hNo.mem_nhds (hqv ▸ hcN))).and ((hW q).2.eventually_mem (hW q).1))
  rw [nhds_prod_eq]
  filter_upwards [(hev haP hva).prod_mk (hev hbP hvb)]
  rintro p ⟨⟨hp₁, hpN, hpa⟩, hp₂, -, hpb⟩ hv hvc
  obtain ⟨⟨hzO, hzW⟩, hzne⟩ := hN _ hpN
  have hid : ∀ {q l₀}, q ∉ Pm ∪ Pp → v q = v p.1 → q ∈ W (S l₀ c) → S l₀ (v p.1) = q := by
    intro q l₀ hq hqv hqW
    obtain ⟨l, hl⟩ := hall _ (hOD hzO) q hq hqv
    obtain rfl : l = l₀ := by
      by_contra hll
      exact disjoint_left.1 (hWd (mem_range_self l) (mem_range_self l₀) fun e' =>
        hll (hSi c (hOD hcO) e')) (hzW l) (hl ▸ hqW)
    exact hl
  have := hzne hvc
  rwa [hid (l₀ := i) hp₁ rfl (by rwa [hi]), hid (l₀ := j) hp₂ hv.symm (by rwa [hj])] at this

/-- Inside, double points do not accumulate. -/
theorem eventually_ne_of_interior {a b : X} (ha : a ∉ (𝓡∂ 2).boundary X)
    (hb : b ∉ (𝓡∂ 2).boundary X) (hv : v b = v a) :
    ∀ᶠ p : X × X in 𝓝[≠] (a, b), p.1 ≠ p.2 → v p.1 = v p.2 → u p.1 ≠ u p.2 := by
  classical
  have := h.source.1
  have := h.source.2
  have : T2Space H.Surface := RiemannSurface.toT2Space
  set w₀ := v a
  obtain ⟨B, hB, hsep⟩ := h.exists_finite_separated hJ
  obtain ⟨n₁, Φ₁, hn₁, hsrc₁, hΦ₁, -, hval₁, hhol₁, -⟩ := h.isStripMap.exists_disc ha univ_mem
  obtain ⟨n₂, Φ₂, hn₂, hsrc₂, hΦ₂, -, hval₂, hhol₂, -⟩ := h.isStripMap.exists_disc hb univ_mem
  rw [hv] at hval₂
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 (inter_mem
    (Φ₁.open_target.mem_nhds (hΦ₁ ▸ Φ₁.map_source hsrc₁))
    (Φ₂.open_target.mem_nhds (hΦ₂ ▸ Φ₂.map_source hsrc₂)))
  set ρ := min r 1
  have hρ : 0 < ρ := lt_min hr one_pos
  have hpow : ∀ {t : ℂ} {n : ℕ}, 0 < n → t ∈ ball (0 : ℂ) ρ → t ^ n ∈ ball (0 : ℂ) r := by
    intro t n hn ht
    rw [mem_ball_zero_iff] at ht ⊢
    rw [norm_pow]
    exact ((pow_le_of_le_one (norm_nonneg t) (ht.le.trans (min_le_right _ _)) hn.ne').trans_lt
      ht).trans_le (min_le_left _ _)
  have hc₁ := Adjunction.isSurfaceCurveOn_disc h hJ
    (hrs.trans inter_subset_left) hval₁ hhol₁
  have hc₂ := Adjunction.isSurfaceCurveOn_disc h hJ
    (hrs.trans inter_subset_right) hval₂ hhol₂
  have hkey : ∀ ξ : ℂ, ξ ^ n₁ = 1 → ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      Φ₁.symm (ξ * t ^ n₂) ≠ Φ₂.symm (t ^ n₁) → u (Φ₁.symm (ξ * t ^ n₂)) ≠
        u (Φ₂.symm (t ^ n₁)) := by
    intro ξ hξ
    set W : ℂ → ℂ := fun t => w₀ + t ^ (n₁ * n₂)
    have hξn := Complex.norm_eq_one_of_pow_eq_one hξ hn₁.ne'
    have hm₁ : MapsTo (fun t : ℂ => ξ * t ^ n₂) (ball 0 ρ) (ball 0 r) := fun t ht => by
      rw [mem_ball_zero_iff, norm_mul, hξn, one_mul, ← mem_ball_zero_iff]
      exact hpow hn₂ ht
    have hm₂ : MapsTo (fun t : ℂ => t ^ n₁) (ball 0 ρ) (ball 0 r) := fun t ht => hpow hn₁ ht
    have hA := hc₁.comp_holomorphic isOpen_ball (t := ball 0 ρ) (by fun_prop) hm₁
    have hA' := hc₂.comp_holomorphic isOpen_ball (t := ball 0 ρ) (by fun_prop) hm₂
    rw [show ((fun z => w₀ + z ^ n₁) ∘ fun t : ℂ => ξ * t ^ n₂) = W from funext fun t => by
      simp [W, mul_pow, hξ, ← pow_mul, mul_comm n₁]] at hA
    rw [show ((fun z => w₀ + z ^ n₂) ∘ fun t : ℂ => t ^ n₁) = W from funext fun t => by
      simp [W, ← pow_mul]] at hA'
    refine (hA.eventuallyEq_or_eventually_ne hA' (mem_ball_self hρ)).elim (fun heq => ?_)
      fun hne => hne.mono fun t ht _ => ht
    have hN : n₁ * n₂ ≠ 0 := (Nat.mul_pos hn₁ hn₂).ne'
    have hW0 : W 0 = w₀ := by simp [W, hN]
    have hgood : ∀ᶠ t in 𝓝[≠] (0 : ℂ), W t ∉ B := by
      have h1 : ∀ᶠ t in 𝓝 (0 : ℂ), W t ∈ (B \ {w₀})ᶜ :=
        (show Continuous W by fun_prop).continuousAt.eventually_mem
          ((hB.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds
            (by rw [hW0]; exact fun h' => h'.2 rfl))
      filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with t ht h0 hb'
      exact ht ⟨hb', fun e' => h0 (pow_eq_zero_iff hN |>.1 (by
        simpa [W] using mem_singleton_iff.1 e'))⟩
    filter_upwards [nhdsWithin_le_nhds (eventually_eventually_nhds.2 heq), hgood,
      nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hρ), self_mem_nhdsWithin]
      with t hteq hWt htρ ht0 hne
    have hp₁ := Φ₁.map_target (hrs (hm₁ htρ)).1
    have hp₂ := Φ₂.map_target (hrs (hm₂ htρ)).2
    have hv₁ : ∀ {t}, t ∈ ball (0 : ℂ) ρ → v (Φ₁.symm (ξ * t ^ n₂)) = W t := fun {t} ht => by
      rw [(hval₁ _ (Φ₁.map_target (hrs (hm₁ ht)).1)).2, Φ₁.right_inv (hrs (hm₁ ht)).1]
      simp [W, w₀, mul_pow, hξ, ← pow_mul, mul_comm n₁]
    have hv₂ : ∀ {t}, t ∈ ball (0 : ℂ) ρ → v (Φ₂.symm (t ^ n₁)) = W t := fun {t} ht => by
      rw [(hval₂ _ (Φ₂.map_target (hrs (hm₂ ht)).2)).2, Φ₂.right_inv (hrs (hm₂ ht)).2]
      simp [W, ← pow_mul]
    have hP : ∀ {q}, q ∉ (𝓡∂ 2).boundary X → q ∉ Pm ∪ Pp := fun hq h' =>
      hq (h.punctures.2.1 (.inl h'))
    have hev := hsep (W t) (hA.strip t htρ) hWt _ _ (hP (hval₁ _ hp₁).1) (hP (hval₂ _ hp₂).1) hne
      (hv₁ htρ) (hv₂ htρ)
    have hcont : ContinuousAt (fun s : ℂ => (Φ₁.symm (ξ * s ^ n₂), Φ₂.symm (s ^ n₁))) t :=
      ((Φ₁.continuousAt_symm (hrs (hm₁ htρ)).1).comp
        (f := fun s : ℂ => ξ * s ^ n₂) (by fun_prop)).prodMk
        ((Φ₂.continuousAt_symm (hrs (hm₂ htρ)).2).comp (f := fun s : ℂ => s ^ n₁) (by fun_prop))
    have hWne : ∀ᶠ s in 𝓝[≠] t, W s ≠ W t :=
      ((hasDerivAt_pow (n₁ * n₂) t).const_add w₀).eventually_ne
        (mul_ne_zero (Nat.cast_ne_zero.2 hN) (pow_ne_zero _ ht0))
    obtain ⟨s, ⟨⟨hs1, hs2⟩, hsW⟩, hsρ⟩ := ((((hcont.eventually hev).and hteq).filter_mono
      (nhdsWithin_le_nhds (s := {t}ᶜ))).and hWne).and
        ((isOpen_ball.eventually_mem htρ).filter_mono nhdsWithin_le_nhds) |>.exists
    exact (hs1 ((hv₁ hsρ).trans (hv₂ hsρ).symm) (by rwa [hv₁ hsρ]) hs2).elim
  have hroots : ({ξ : ℂ | ξ ^ n₁ = 1}).Finite :=
    (Polynomial.nthRoots n₁ (1 : ℂ)).toFinset.finite_toSet.subset fun ξ hξ => by
      simpa [Polynomial.mem_nthRoots hn₁] using hξ
  obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff_ball.1
    (hroots.eventually_all.2 fun ξ hξ => eventually_nhdsWithin_iff.1 (hkey ξ hξ))
  have hsm : ∀ᶠ p : X × X in 𝓝 (a, b),
      p.1 ∈ Φ₁.source ∧ p.2 ∈ Φ₂.source ∧ ‖Φ₂ p.2‖ < ε ^ n₁ := by
    rw [nhds_prod_eq]
    have h2 : ∀ᶠ q in 𝓝 b, q ∈ Φ₂.source ∧ ‖Φ₂ q‖ < ε ^ n₁ :=
      (Φ₂.open_source.eventually_mem hsrc₂).and ((Φ₂.continuousAt hsrc₂).norm.eventually_lt
        continuousAt_const (by rw [hΦ₂, norm_zero]; positivity))
    exact ((Φ₁.open_source.eventually_mem hsrc₁).prod_mk h2).mono fun p hp => ⟨hp.1, hp.2⟩
  filter_upwards [nhdsWithin_le_nhds hsm, self_mem_nhdsWithin] with p ⟨hp₁, hp₂, hpε⟩ hpc hne hveq
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (Φ₂ p.2) hn₁
  have hz : Φ₁ p.1 ^ n₁ = (t ^ n₂) ^ n₁ := by
    rw [← pow_mul, mul_comm, pow_mul, ht]
    exact add_left_cancel ((hval₁ _ hp₁).2.symm.trans (hveq.trans (hval₂ _ hp₂).2))
  have ht0 : t ≠ 0 := fun e' => by
    rw [e', zero_pow hn₁.ne'] at ht
    rw [e', zero_pow hn₂.ne', zero_pow hn₁.ne', pow_eq_zero_iff hn₁.ne', ← hΦ₁] at hz
    exact hpc (Prod.ext (Φ₁.injOn hp₁ hsrc₁ hz) (Φ₂.injOn hp₂ hsrc₂ (ht.symm.trans hΦ₂.symm)))
  set ξ := Φ₁ p.1 / t ^ n₂
  have hξ : ξ ^ n₁ = 1 := by
    rw [div_pow, hz, div_self (pow_ne_zero _ (pow_ne_zero _ ht0))]
  have h1 : Φ₁.symm (ξ * t ^ n₂) = p.1 := by
    rw [div_mul_cancel₀ _ (pow_ne_zero _ ht0), Φ₁.left_inv hp₁]
  have h2 : Φ₂.symm (t ^ n₁) = p.2 := by rw [ht, Φ₂.left_inv hp₂]
  have htε : t ∈ ball (0 : ℂ) ε := by
    rw [mem_ball_zero_iff]
    exact lt_of_pow_lt_pow_left₀ n₁ hε.le (by rwa [← norm_pow, ht])
  have := hεs t htε ξ hξ ht0
  rw [h1, h2] at this
  exact this hne

/-- **The double points are finite in number.** -/
theorem finite_doublePoints (hV : V ∈ 𝓝 H.puncture) :
    {q : X × X | q.1 ≠ q.2 ∧ q.1 ∉ Pm ∪ Pp ∪ E ∧ q.2 ∉ Pm ∪ Pp ∪ E ∧
      u q.1 = u q.2 ∧ v q.1 = v q.2}.Finite := by
  have := h.source.1
  have := h.source.2
  have : T2Space H.Surface := RiemannSurface.toT2Space
  obtain ⟨hf, hnc, -, -⟩ := h.exists_fibre_count
  set f := StripCover.completion v Pm Pp
  set S := {q : X × X | q.1 ≠ q.2 ∧ q.1 ∉ Pm ∪ Pp ∪ E ∧ q.2 ∉ Pm ∪ Pp ∪ E ∧
    u q.1 = u q.2 ∧ v q.1 = v q.2}
  have hfS : ∀ q ∈ S, f q.1 = f q.2 := fun q hq => by
    simp only [f]
    rw [StripCover.IsStripMap.completion_of_notMem fun e => hq.2.1 (.inl e),
      StripCover.IsStripMap.completion_of_notMem fun e => hq.2.2.1 (.inl e), hq.2.2.2.2]
  by_contra hinf
  obtain ⟨⟨a, b⟩, hab⟩ := Set.Infinite.exists_accPt_principal (show S.Infinite from hinf)
  rw [accPt_iff_frequently] at hab
  replace hab : ∃ᶠ q in 𝓝[≠] (a, b), q ∈ S := frequently_nhdsWithin_iff.2
    (hab.mono fun q hq => ⟨hq.2, hq.1⟩)
  have hcl : (a, b) ∈ {q : X × X | f q.1 = f q.2} ∩ {q | u q.1 = u q.2} :=
    ((isClosed_eq (hf.continuous.comp continuous_fst) (hf.continuous.comp continuous_snd)).inter
      (isClosed_eq (h.continuous.1.comp continuous_fst) (h.continuous.1.comp continuous_snd))
      ).mem_of_frequently_of_tendsto
        (hab.mono fun q hq => ⟨hfS q hq, hq.2.2.2.1⟩) nhdsWithin_le_nhds
  obtain ⟨hfab : f a = f b, huab : u a = u b⟩ := hcl
  refine hab ?_
  by_cases hb₁ : a ∈ (𝓡∂ 2).boundary X
  · by_cases heq : a = b
    · subst heq
      obtain ⟨U, hU, hinj⟩ := hf.isSimplePoint_of_mem_boundary hnc hb₁
      filter_upwards [nhdsWithin_le_nhds (show U ×ˢ U ∈ 𝓝 ((a, a) : X × X) from
        prod_mem_nhds hU hU)] with q hq hqS
      exact hqS.1 (hinj hq.1 hq.2 (hfS q hqS))
    have hPm : a ∉ Pm := fun ha => heq (h.asymptotic.1.1 ha
      (h.isStripMap.completion_eq_one_iff.1
        (hfab.symm.trans (h.isStripMap.completion_eq_one_iff.2 ha))) huab)
    have hPp : a ∉ Pp := fun ha => heq (h.asymptotic.2.1 ha
      (h.isStripMap.completion_eq_neg_one_iff.1
        (hfab.symm.trans (h.isStripMap.completion_eq_neg_one_iff.2 ha))) huab)
    have haP : a ∉ Pm ∪ Pp := fun e => e.elim hPm hPp
    have hbP : b ∉ Pm ∪ Pp := fun e => e.elim
      (fun hb => hPm (h.isStripMap.completion_eq_one_iff.1
        (hfab.trans (h.isStripMap.completion_eq_one_iff.2 hb))))
      fun hb => hPp (h.isStripMap.completion_eq_neg_one_iff.1
        (hfab.trans (h.isStripMap.completion_eq_neg_one_iff.2 hb)))
    have hfab' := hfab
    simp only [f, StripCover.IsStripMap.completion_of_notMem haP,
      StripCover.IsStripMap.completion_of_notMem hbP] at hfab'
    have hvab := StripCover.toDisc_inj (h.strip a haP) (h.strip b hbP) hfab'
    by_cases haE : a ∈ E
    · have hbE : b ∈ E := (h.eq_puncture_iff b).1 (huab ▸ (h.eq_puncture_iff a).2 haE)
      obtain ⟨c, hc, hev⟩ := exists_apart h hV (fun s hs p hp w => (hJ.2 s hs).2 p hp w)
        haE hbE heq hvab
      filter_upwards [nhdsWithin_le_nhds hev] with q hq hqS
      have := hq (fun e => hqS.2.1 (.inr e)) (fun e => hqS.2.2.1 (.inr e)) hqS.2.2.2.2 0
        (by simpa using hc)
      rw [Complex.exp_zero, mul_one] at this
      exact this (congrArg H.endChart hqS.2.2.2.1.symm)
    · exact absurd (h.eq_of_mem_boundary hb₁ (fun e => e.elim haP haE) (fun e => e.elim hbP
        fun hb => haE ((h.eq_puncture_iff a).1 (huab.trans ((h.eq_puncture_iff b).2 hb))))
        hvab.symm huab.symm) heq
  · have hb₂ : b ∉ (𝓡∂ 2).boundary X := fun hb => hb₁ (hf.mem_boundary_of_norm_eq_one hnc
      (by rw [hfab]; exact hf.norm_boundary b hb))
    have hP : ∀ {q}, q ∉ (𝓡∂ 2).boundary X → q ∉ Pm ∪ Pp := fun hq e =>
      hq (h.punctures.2.1 (.inl e))
    have hfab' := hfab
    simp only [f, StripCover.IsStripMap.completion_of_notMem (hP hb₁),
      StripCover.IsStripMap.completion_of_notMem (hP hb₂)] at hfab'
    have hvab := StripCover.toDisc_inj (h.strip a (hP hb₁)) (h.strip b (hP hb₂)) hfab'
    filter_upwards [h.eventually_ne_of_interior hJ hb₁ hb₂ hvab.symm] with q hq hqS
    exact hq hqS.1 hqS.2.2.2.2 hqS.2.2.2.1

end IsCurveData

section DiscMap

variable [CompactSpace X] [BorderedRiemannSurface X] {f : X → ℂ}

omit [CompactSpace X] in
/-- A continuous map that solves the equation on every section of the projection off finitely many
values solves it in every chart: the other points are removable. -/
theorem isSurfaceCurveOn_param_of_sections (hv : StripCover.IsStripMap v Pm Pp) (hu : Continuous u)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) {B : Set ℂ}
    (hB : B.Finite)
    (hsec : ∀ D : Set ℂ, IsOpen D → (∀ z ∈ D, z.re ∈ Ioo (0 : ℝ) 1 ∧ z ∉ B) → ∀ s : ℂ → X,
      ContinuousOn s D → (∀ z ∈ D, s z ∉ Pm ∪ Pp ∧ v (s z) = z) →
        IsSurfaceCurveOn J (u ∘ s) id D)
    {e : OpenPartialHomeomorph X (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) X) :
    IsSurfaceCurveOn J (u ∘ param e) (v ∘ param e)
      {z | 0 < z.im ∧ EuclideanHalfSpace.ofComplex z ∈ e.target} := by
  set s := {z : ℂ | 0 < z.im ∧ EuclideanHalfSpace.ofComplex z ∈ e.target}
  set U := u ∘ param e
  set W := v ∘ param e
  have hso : IsOpen s :=
    (isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_preimage_target e)
  have hW : DifferentiableOn ℂ W s := hv.holomorphic e he
  have hnb : ∀ z ∈ s, param e z ∉ (𝓡∂ 2).boundary X := fun z hz hb => hz.1.ne' (by
    rw [← coord_param e (⟨hz.1.le, hz.2⟩ : z ∈ half e)]
    exact (coord_im_eq_zero_iff he (param_mem_source e ⟨hz.1.le, hz.2⟩)).2 hb)
  have hre : ∀ z ∈ s, (W z).re ∈ Ioo (0 : ℝ) 1 := fun z hz => hv.re_mem_Ioo (hnb z hz)
  have hP : ∀ z ∈ s, param e z ∉ Pm ∪ Pp := fun z hz h' => hnb z hz (hv.subset_boundary h')
  have hUc : ContinuousOn U s :=
    hu.comp_continuousOn ((continuousOn_param e).mono fun z hz => hz.2)
  -- the regular points off the exceptional values
  set good := {z ∈ s | W z ∉ B ∧ deriv W z ≠ 0}
  have hgood : ∀ z ∈ good, ∃ t, IsOpen t ∧ z ∈ t ∧ IsSurfaceCurveOn J U W t := by
    rintro z ⟨hz, hzB, hd⟩
    have hst := (hW.analyticAt (hso.mem_nhds hz)).hasStrictDerivAt.hasStrictFDerivAt_equiv hd
    set T := hst.toOpenPartialHomeomorph W
    have hT : (T : ℂ → ℂ) = W := hst.toOpenPartialHomeomorph_coe
    set t := T.source ∩ (s ∩ W ⁻¹' Bᶜ)
    have hto : IsOpen t := T.open_source.inter
      (hW.continuousOn.isOpen_inter_preimage hso hB.isClosed.isOpen_compl)
    have hzt : z ∈ t := ⟨hst.mem_toOpenPartialHomeomorph_source, hz, hzB⟩
    have hsymm : ∀ a ∈ W '' t, T.symm a ∈ t ∧ W (T.symm a) = a := by
      rintro _ ⟨b, hb, rfl⟩
      rw [← hT, T.left_inv hb.1]
      exact ⟨hb, rfl⟩
    have hDo : IsOpen (W '' t) := by
      rw [← hT]
      exact T.isOpen_image_of_subset_source hto inter_subset_left
    have hc := hsec (W '' t) hDo
      (fun a ha => by
        obtain ⟨b, hb, rfl⟩ := ha
        exact ⟨hre b hb.2.1, hb.2.2⟩)
      (param e ∘ T.symm)
      ((continuousOn_param e).comp (T.continuousOn_symm.mono fun a ha => by
        obtain ⟨b, hb, rfl⟩ := ha
        exact hT ▸ T.map_source hb.1) fun a ha => (hsymm a ha).1.2.1.2)
      fun a ha => ⟨hP _ (hsymm a ha).1.2.1, (hsymm a ha).2⟩
    have hcomp := hc.comp_holomorphic hto (hW.mono fun a ha => ha.2.1) fun a ha =>
      mem_image_of_mem W ha
    have heq : ∀ a ∈ t, ((u ∘ param e ∘ T.symm) ∘ W) a = U a := fun a ha => by
      simp only [U, Function.comp_apply, ← hT, T.left_inv ha.1]
    refine ⟨t, hto, hzt, hcomp.path, hcomp.positive, hto,
      hcomp.smooth.congr fun a ha => (heq a ha).symm, hW.mono fun a ha => ha.2.1,
      fun a ha => hre a ha.2.1, fun a ha => ?_⟩
    have hev : U =ᶠ[𝓝 a] (u ∘ param e ∘ T.symm) ∘ W :=
      eventually_of_mem (hto.mem_nhds ha) fun b hb => (heq b hb).symm
    rw [hev.mfderiv_eq, hev.eq_of_nhds]
    exact hcomp.equation a ha
  -- they surround every point
  have hpunct : ∀ z ∈ s, ∀ᶠ a in 𝓝[≠] z, a ∈ good := by
    intro z hz
    have han := hW.analyticAt (hso.mem_nhds hz)
    have hnconst : ¬ ∀ᶠ a in 𝓝 z, W a = W z := fun hcon => by
      have hzh : z ∈ half e := ⟨hz.1.le, hz.2⟩
      have hqs := param_mem_source e hzh
      refine hv.isNowhereConstant (param e z) ?_
      have hc := (continuousOn_coord e).continuousAt (e.open_source.mem_nhds hqs)
      rw [ContinuousAt, coord_param e hzh] at hc
      filter_upwards [hc.eventually hcon, e.open_source.mem_nhds hqs,
        hv.finite.isClosed.isOpen_compl.mem_nhds (hP z hz)] with r hr hrs hrP
      rw [StripCover.IsStripMap.completion_of_notMem hrP,
        StripCover.IsStripMap.completion_of_notMem (hP z hz)]
      simp only [W, Function.comp_apply] at hr
      rw [param_coord e hrs] at hr
      rw [hr]
    have hne : ∀ b : ℂ, ∀ᶠ a in 𝓝[≠] z, W a ≠ b := fun b =>
      ((han.eventually_eq_or_eventually_ne analyticAt_const).resolve_left fun hb =>
        hnconst (hb.mono fun a ha => ha.trans hb.self_of_nhds.symm))
    have hder : ∀ᶠ a in 𝓝[≠] z, deriv W a ≠ 0 := by
      refine (han.deriv.eventually_eq_zero_or_eventually_ne_zero).resolve_left fun h0 =>
        hnconst ?_
      obtain ⟨δ, hδ, hδ0⟩ := Metric.eventually_nhds_iff.1 (h0.and (hso.eventually_mem hz))
      refine Metric.eventually_nhds_iff_ball.2 ⟨δ, hδ, fun a ha => ?_⟩
      have h2 := (convex_ball z δ).norm_image_sub_le_of_norm_deriv_le (f := W) (C := 0)
        (fun b hb => hW.differentiableAt (hso.mem_nhds (hδ0 (mem_ball.1 hb)).2))
        (fun b hb => by rw [(hδ0 (mem_ball.1 hb)).1, norm_zero]) (mem_ball_self hδ) ha
      exact sub_eq_zero.1 (norm_le_zero_iff.1 (h2.trans_eq (zero_mul _)))
    filter_upwards [hB.eventually_all.2 fun b _ => hne b, hder,
      nhdsWithin_le_nhds (hso.mem_nhds hz)] with a haB had has
    exact ⟨has, fun hb => haB _ hb rfl, had⟩
  have hsm : ∀ z ∈ s, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ U z ∧
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z Complex.I =
        J (W z).re (U z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z (1 : ℂ)) := fun z hz => by
    obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1
      (inter_mem (hso.mem_nhds hz) (eventually_nhdsWithin_iff.1 (hpunct z hz)))
    have hreg : ∀ a ∈ ball z r, a ≠ z → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ U a ∧
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U a Complex.I =
          J (W a).re (U a) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U a (1 : ℂ)) := fun a ha hne => by
      obtain ⟨t, hto, hat, hc⟩ := hgood a ((hrs ha).2 hne)
      exact ⟨(hc.smooth a hat).contMDiffAt (hto.mem_nhds hat), hc.equation a hat⟩
    refine CurveBootstrap.contMDiffAt_of_continuousAt hJ.1 (fun t ht a w => ?_) hr
      (hW.mono fun a ha => (hrs ha).1) (fun a ha => Ioo_subset_Icc_self (hre _ (hrs ha).1))
      (hUc.continuousAt (hso.mem_nhds hz)) (fun a ha hne => (hreg a ha hne).1)
      fun a ha hne => (hreg a ha hne).2
    exact area_nonneg hJ ht a w
  exact ⟨hJ.1, fun t ht a w hw => (hJ.2 t ht).1 a w hw, hso,
    fun z hz => (hsm z hz).1.contMDiffWithinAt, hW, hre, fun z hz => (hsm z hz).2⟩

/-- **A criterion for simple curves.**  A cover `f` of the disc by a compact surface, read over the
strip, and a continuous map to the surface with the boundary behaviour of a curve that misses the
middle of the ray of the basepoint and solves the equation on the sheets off finitely many values
form a simple curve. -/
theorem isSimpleCurve_of_discMap (hf : IsDiscMap f) (hnc : IsNowhereConstant f)
    (hv : ∀ q, v q = stripInv (-Complex.I * f q)) (hPm : ∀ q, q ∈ Pm ↔ f q = 1)
    (hPp : ∀ q, q ∈ Pp ↔ f q = -1) (hu : Continuous u)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hV : V ∈ 𝓝 H.puncture)
    (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
      ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))
    (hpunct : ∀ q, u q = H.puncture ↔ q ∈ E)
    (hasymp : (InjOn u Pm ∧ u '' Pm = x.1) ∧ InjOn u Pp ∧ u '' Pp = y.1)
    (hmono : ∀ t : ℝ,
      (∀ j, ∃! q, q ∉ Pm ∪ Pp ∧ v q = t * Complex.I ∧ u q ∈ range (H.beta j)) ∧
      (∀ i, ∃! q, q ∉ Pm ∪ Pp ∧ v q = 1 + t * Complex.I ∧ u q ∈ range (H.alpha i)) ∧
      ∀ i, {q | q ∉ Pm ∪ Pp ∪ E ∧ v q = 1 + t * Complex.I ∧
        u q ∈ range (H.arc i)}.Subsingleton)
    (hchords : ∃ (t : Fin ρs.length → ℝ) (lab : E → Fin ρs.length × (Fin (4 * k) × Fin (4 * k))),
      StrictMono t ∧ BijOn lab univ {l | l.2 ∈ ρs[(l.1 : ℕ)]} ∧
        ∀ q : E, v q = 1 + t (lab q).1 * Complex.I ∧ H.HasChord u q (lab q).2)
    (hmiss : ∀ q, u q ≠ H.endChart.symm ((1 / 2 : ℝ) : ℂ)) {B : Set ℂ} (hB : B.Finite)
    (hsec : ∀ D : Set ℂ, IsOpen D → (∀ z ∈ D, z.re ∈ Ioo (0 : ℝ) 1 ∧ z ∉ B) → ∀ s : ℂ → X,
      ContinuousOn s D → (∀ z ∈ D, s z ∉ Pm ∪ Pp ∧ v (s z) = z) →
        IsSurfaceCurveOn J (u ∘ s) id D) :
    IsSimpleCurve H J x y ρs Pm Pp E u v := by
  have hS := hf.isStripMap_stripInv hnc hv hPm hPp
  have hbeta : ∀ q ∈ Pm ∪ Pp, u q ∈ H.betaSet := by
    rintro q (hq | hq)
    · exact (x.2.1 (hasymp.1.2 ▸ mem_image_of_mem u hq)).2
    · exact (y.2.1 (hasymp.2.2 ▸ mem_image_of_mem u hq)).2
  have hPE : Disjoint (Pm ∪ Pp) E := disjoint_left.2 fun q hq hE => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hbeta q hq)
    exact disjoint_left.1 (H.circle_spec.1 j).2 hj ((hpunct q).2 hE ▸ H.endChart_spec.1)
  obtain ⟨t, lab, ht, hlab, hch⟩ := hchords
  have hEfin : E.Finite := by
    have : Finite E := Finite.of_injective lab fun a b e =>
      hlab.injOn (mem_univ _) (mem_univ _) e
    exact toFinite E
  have hEbd : E ⊆ (𝓡∂ 2).boundary X := fun q hq => by
    by_contra hb
    have := (hS.re_mem_Ioo hb).2
    rw [(hch ⟨q, hq⟩).1] at this
    simp at this
  have hcurve := fun e (he : e ∈ atlas (EuclideanHalfSpace 2) X) =>
    isSurfaceCurveOn_param_of_sections hS hu hJ hB hsec he
  obtain ⟨d, hd, -, -, -, B₀, hB₀, hdeg⟩ := hS.exists_degree
  have hg : d = H.genus := by
    rw [← hd, ← hasymp.1.1.ncard_image, hasymp.1.2, CurveProjection.ncard_generator]
  have hcurves : ∀ q ∈ (𝓡∂ 2).boundary X, u q ∈ H.alphaSet ∪ H.betaSet := fun q hq => by
    by_cases hP : q ∈ Pm ∪ Pp
    · exact .inr (hbeta q hP)
    by_cases hE : q ∈ E
    · exact .inl (.inl (.inl ((hpunct q).2 hE)))
    rcases hbd q ⟨hq, fun h' => h'.elim hP hE⟩ with h' | h'
    exacts [.inl h'.2, .inr h'.2]
  have hdata : IsCurveData H J x y ρs Pm Pp E u v :=
    { source := ⟨inferInstance, inferInstance⟩
      punctures := ⟨hS.finite.union hEfin, union_subset hS.subset_boundary hEbd, hS.disjoint, hPE⟩
      continuous := ⟨hu, hS.continuousOn⟩
      holomorphic := fun e he => ⟨(hcurve e he).smooth, hS.holomorphic e he, (hcurve e he).equation⟩
      strip := hS.strip
      boundary := hbd
      eq_puncture_iff := hpunct
      tendsto := ⟨hS.tendsto_bot, hS.tendsto_top⟩
      asymptotic := hasymp
      branchedCover := ⟨hS.meets, B₀, hB₀, fun w hw hwB =>
        (hdeg w (Ioo_subset_Icc_self hw) hwB).trans hg⟩
      monotone := hmono
      avoids := notMem_baseRegion_of_open hu (fun p hp => range_mem_nhds_of_notMem hu
        hcurve hcurves (fun q => (hS.meets q).imp fun r hr =>
          ⟨hr.1, hS.subset_boundary (.inl hr.2)⟩) hp) hmiss
      chords := ⟨t, lab, ht, hlab, hch⟩ }
  exact { toIsCurveData := hdata, simple := hdata.finite_doublePoints hJ hV }

end DiscMap

end BorderedFloer.Strips

end
