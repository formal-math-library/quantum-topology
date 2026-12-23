/-
The crossings of two families of circles in the coordinates of their defining functions.
-/
import Canon.Lemmas.Analysis.MorseLemma
import Canon.Lemmas.FloerAnalysis.IND.EulerMeasureSum
import Canon.Lemmas.FloerAnalysis.IND.RegionDefining

/-!
# Crossings in defining coordinates

Two families of circles that cross have finitely many common points.  At each of them the two
defining functions are coordinates on the surface, and in these coordinates the families are the
two axes.  So every common point is a crossing, and the corners of a region can be counted at the
middles of the quarters of any small discs in these coordinates.

## Main results

* `FloerAnalysis.RegionIndex.exists_crossingCharts`: the coordinates at all crossings.
-/

noncomputable section

namespace FloerAnalysis

namespace RegionIndex

open Set Filter Metric Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open scoped Manifold ContDiff Topology ComplexConjugate

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- A vector orthogonal to the normals of two independent vectors is zero. -/
theorem eq_zero_of_orthogonal {g h u v z : ℂ} (hg : g ≠ 0) (hh : h ≠ 0)
    (huv : (conj u * v).im ≠ 0) (hgu : (conj g * u).re = 0) (hhv : (conj h * v).re = 0)
    (hgz : (conj g * z).re = 0) (hhz : (conj h * z).re = 0) : z = 0 := by
  have hcross : ∀ {g u : ℂ}, g ≠ 0 → (conj g * u).re = 0 → (conj g * z).re = 0 →
      u.re * z.im - u.im * z.re = 0 := by
    intro g u hg hu hz
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at hu hz
    have h1 : g.re * (u.re * z.im - u.im * z.re) = 0 := by linear_combination z.im * hu - u.im * hz
    have h2 : g.im * (u.re * z.im - u.im * z.re) = 0 := by linear_combination u.re * hz - z.re * hu
    rcases mul_eq_zero.1 h1 with hr | hr
    · rcases mul_eq_zero.1 h2 with hi | hi
      · exact absurd (Complex.ext hr hi) hg
      · exact hi
    · exact hr
  have e₁ := hcross hg hgu hgz
  have e₂ := hcross hh hhv hhz
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at huv
  have h1 : z.re * (u.re * v.im + -u.im * v.re) = 0 := by
    linear_combination v.re * e₁ - u.re * e₂
  have h2 : z.im * (u.re * v.im + -u.im * v.re) = 0 := by
    linear_combination v.im * e₁ - u.im * e₂
  exact Complex.ext ((mul_eq_zero.1 h1).resolve_right huv) ((mul_eq_zero.1 h2).resolve_right huv)

variable [RiemannSurface S]

/-- Two functions with independent gradients at a point are coordinates near it. -/
theorem exists_coordinates {f g : S → ℝ} {V : Set S} {p : S} (hV : IsOpen V) (hp : p ∈ V)
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ f V) (hg : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ g V)
    (hind : ∀ z : ℂ, (conj (chartGradient f p) * z).re = 0 →
      (conj (chartGradient g p) * z).re = 0 → z = 0) :
    ∃ w : OpenPartialHomeomorph S ℂ, w ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S ∧ p ∈ w.source ∧
      w.source ⊆ V ∧ ∀ x ∈ w.source, w x = (f x : ℂ) + Complex.I * g x := by
  set φ := chartAt ℂ p with hφ
  have hps := mem_chart_source ℂ p
  set U := φ.target ∩ φ.symm ⁻¹' V with hU
  have hUo : IsOpen U := φ.isOpen_inter_preimage_symm hV
  have hpU : φ p ∈ U := ⟨φ.map_source hps, by rwa [mem_preimage, φ.left_inv hps]⟩
  have hfc := contDiffOn_comp_symm (n := ⊤) hf (chartAt_mem p)
  have hgc := contDiffOn_comp_symm (n := ⊤) hg (chartAt_mem p)
  set Φ : ℂ → ℂ := fun z => ((f ∘ φ.symm) z : ℂ) + Complex.I * ((g ∘ φ.symm) z : ℂ) with hΦ
  have hΦc : ContDiffOn ℝ ∞ Φ U :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hfc).add
      (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn hgc))
  have hdiff : ∀ {k : ℂ → ℝ}, ContDiffOn ℝ ∞ k U → HasFDerivAt k (fderiv ℝ k (φ p)) (φ p) :=
    fun hk => ((hk.differentiableOn (by simp)).differentiableAt (hUo.mem_nhds hpU)).hasFDerivAt
  set Lf := fderiv ℝ (f ∘ φ.symm) (φ p) with hLf
  set Lg := fderiv ℝ (g ∘ φ.symm) (φ p) with hLg
  set L : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Lf + Complex.I • Complex.ofRealCLM.comp Lg with hL
  have hd : HasFDerivAt Φ L (φ p) :=
    (Complex.ofRealCLM.hasFDerivAt.comp (φ p) (hdiff hfc)).add
      ((Complex.ofRealCLM.hasFDerivAt.comp (φ p) (hdiff hgc)).const_mul Complex.I)
  have hinj : Injective (L : ℂ →ₗ[ℝ] ℂ) := by
    refine (injective_iff_map_eq_zero _).2 fun z hz => hind z ?_ ?_
    · have h := congrArg Complex.re hz
      simp [hL] at h
      rwa [chartGradient, ← apply_eq_re, ← hφ, ← hLf]
    · have h := congrArg Complex.im hz
      simp [hL] at h
      rwa [chartGradient, ← apply_eq_re, ← hφ, ← hLg]
  set e := (LinearEquiv.ofInjectiveEndo (L : ℂ →ₗ[ℝ] ℂ) hinj).toContinuousLinearEquiv with he
  have heL : (e : ℂ →L[ℝ] ℂ) = L := ContinuousLinearMap.ext fun z => rfl
  obtain ⟨ψ, hψp, hψU, hψ, hψc, hψs⟩ :=
    MorseLemma.exists_openPartialHomeomorph hUo hpU hΦc (e := e) (heL ▸ hd)
  refine ⟨φ.trans ψ, ?_, ⟨hps, hψp⟩, fun x hx => ?_, fun x hx => ?_⟩
  · refine (φ.trans ψ).mem_maximalAtlas_of_contMDiffOn ?_ ?_
    · exact ContMDiffOn.comp (g := ψ) hψc.contMDiffOn
        ((contMDiffOn_chart (x := p)).mono fun x hx => hx.1) fun x hx => hx.2
    · exact ContMDiffOn.comp (g := φ.symm) (contMDiffOn_chart_symm (x := p))
        (hψs.contMDiffOn.mono fun z hz => hz.1) fun z hz => hz.2
  · have h := (hψU (show φ x ∈ ψ.source from hx.2)).2
    rwa [mem_preimage, φ.left_inv hx.1] at h
  · show ψ (φ x) = _
    rw [hψ, hΦ]
    simp only [comp_apply, φ.left_inv hx.1]

omit [ChartedSpace ℂ S] [RiemannSurface S] in
/-- A small disc in coordinates with two sets as the axes, scaled, is a crossing chart whose
middles of quarters are the middles in the small disc. -/
theorem exists_crossingChart_of_axes {A B : Set S} {w : OpenPartialHomeomorph S ℂ} {p : S}
    {ρ : ℝ} (hρ : 0 < ρ) (hps : p ∈ w.source) (h0 : w p = 0) (hball : ball 0 ρ ⊆ w.target)
    (hax : ∀ x ∈ w.source, (x ∈ A ↔ (w x).im = 0) ∧ (x ∈ B ↔ (w x).re = 0)) :
    ∃ c, IsCrossingChart univ A B p c ∧ ∀ j : ZMod 4,
      quadrantPoint c j = w.symm ((ρ : ℂ) * ((1 + Complex.I) / 2 * Complex.I ^ j.val)) := by
  set H : OpenPartialHomeomorph ℂ ℂ :=
    (Homeomorph.smulOfNeZero ρ hρ.ne').symm.toOpenPartialHomeomorph.restrOpen (ball 0 ρ)
      isOpen_ball with hH
  set Ψ := w.trans H with hΨ
  have happ : ∀ x, Ψ x = ρ⁻¹ • w x := fun x => rfl
  have ht : Ψ.target = ball 0 1 := by
    ext z
    have hz : ρ • z ∈ ball (0 : ℂ) ρ ↔ z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hρ.le]
      exact mul_lt_iff_lt_one_right hρ
    simp only [hΨ, hH, OpenPartialHomeomorph.trans_toPartialEquiv, PartialEquiv.trans_target,
      mem_inter_iff, mem_preimage]
    exact ⟨fun h => hz.1 h.1.2, fun h => ⟨⟨trivial, hz.2 h⟩, hball (hz.2 h)⟩⟩
  refine ⟨CornerChart.onUniv Ψ,
    CornerChart.isCrossingChart_onUniv ht ⟨hps, trivial, by simpa [h0] using hρ⟩
      (by simp [happ, h0]) fun x hx => ?_, fun j => ?_⟩
  · rw [happ, (hax x hx.1).1, (hax x hx.1).2]
    simp [hρ.ne']
  · show Ψ.symm _ = _
    rw [← Complex.real_smul]
    rfl

variable {a b : Fin d → Circle → S} {Ua Ub : Set S} {Ta Tb : S → ℝ}

open scoped Classical in
/-- **The crossings.**  The common points of two crossing families are finitely many, they are
the crossings, and at each of them the pair of the defining functions is a chart with the two
families as axes; the corners of every region are counted at the middles of the quarters of small
discs in these charts. -/
theorem exists_crossingCharts [CompactSpace S] (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hab : Crosses a b) (hUa : IsOpen Ua) (hUb : IsOpen Ub)
    (hsa : (⋃ k, range (a k)) ⊆ Ua) (hsb : (⋃ k, range (b k)) ⊆ Ub)
    (hTa : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ Ta Ua) (hTb : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ Tb Ub)
    (hza : ∀ x ∈ Ua, Ta x = 0 ↔ x ∈ ⋃ k, range (a k))
    (hzb : ∀ x ∈ Ub, Tb x = 0 ↔ x ∈ ⋃ k, range (b k))
    (hga : ∀ x ∈ Ua, chartGradient Ta x ≠ 0) (hgb : ∀ x ∈ Ub, chartGradient Tb x ≠ 0)
    (hva : ∀ k s, (conj (chartGradient Ta (a k s)) * velocity (a k) s).re = 0)
    (hvb : ∀ k s, (conj (chartGradient Tb (b k s)) * velocity (b k) s).re = 0) :
    ∃ (X : Finset S) (w : S → OpenPartialHomeomorph S ℂ) (r : S → ℝ),
      (∀ x, x ∈ X ↔ x ∈ (⋃ k, range (a k)) ∧ x ∈ ⋃ k, range (b k)) ∧
      (∀ x, x ∈ X ↔ IsCrossing (range ∘ a) (range ∘ b) x) ∧
      (∀ p ∈ X, w p ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S ∧ p ∈ (w p).source ∧ w p p = 0 ∧
        (w p).source ⊆ Ua ∩ Ub ∧ (∀ x ∈ (w p).source, w p x = (Tb x : ℂ) + Complex.I * Ta x) ∧
        0 < r p ∧ closedBall 0 (r p) ⊆ (w p).target) ∧
      (X : Set S).PairwiseDisjoint (fun p => (w p).source) ∧
      ∀ R ∈ regions (range ∘ a) (range ∘ b), ∀ ρ : ℝ, 0 < ρ → (∀ p ∈ X, ρ < r p) →
        cornerCount (range ∘ a) (range ∘ b) R =
          ((X ×ˢ (Finset.univ : Finset (ZMod 4))).filter fun e =>
            (w e.1).symm ((ρ : ℂ) * ((1 + Complex.I) / 2 * Complex.I ^ e.2.val)) ∈ R).card := by
  set K := (⋃ k, range (a k)) ∩ ⋃ k, range (b k) with hK
  have hKc : IsCompact K :=
    ((isCompact_iUnion fun k => isCompact_range (ha.continuous k))).inter_right
      ((isCompact_iUnion fun k => isCompact_range (hb.continuous k)).isClosed)
  -- coordinates at a common point, inside a given neighbourhood
  have hloc : ∀ p ∈ K, ∀ V : Set S, IsOpen V → p ∈ V →
      ∃ w : OpenPartialHomeomorph S ℂ, w ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S ∧ p ∈ w.source ∧
        w.source ⊆ Ua ∩ Ub ∩ V ∧ (∀ x ∈ w.source, w x = (Tb x : ℂ) + Complex.I * Ta x) ∧
        w p = 0 ∧ ∀ x ∈ w.source, x ∈ K → x = p := by
    intro p hp V hV hpV
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hp.1
    obtain ⟨j, t, ht⟩ := mem_iUnion.1 hp.2
    obtain ⟨w, hw, hpw, hwV, hwe⟩ := exists_coordinates (f := Tb) (g := Ta)
      ((hUa.inter hUb).inter hV) ⟨⟨hsa hp.1, hsb hp.2⟩, hpV⟩
      (hTb.mono fun x hx => hx.1.2) (hTa.mono fun x hx => hx.1.1) fun z hzb' hza' =>
        eq_zero_of_orthogonal (hga _ (hsa hp.1)) (hgb _ (hsb hp.2)) (hab i j s t ht.symm)
          (hva i s) (by have h := hvb j t; rwa [ht] at h) hza' hzb'
    have hzero : ∀ x ∈ w.source, x ∈ K → w x = 0 := fun x hx hxK => by
      rw [hwe x hx, (hza x (hwV hx).1.1).2 hxK.1, (hzb x (hwV hx).1.2).2 hxK.2]
      simp
    exact ⟨w, hw, hpw, hwV, hwe, hzero _ hpw hp, fun x hx hxK =>
      w.injOn hx hpw ((hzero x hx hxK).trans (hzero _ hpw hp).symm)⟩
  have hfin : K.Finite := by
    choose w₀ _ hw₀ _ _ _ hone using fun p hp => hloc p hp univ isOpen_univ (mem_univ p)
    obtain ⟨t, hsub⟩ := hKc.elim_nhds_subcover' (fun p hp => (w₀ p hp).source)
      fun p hp => (w₀ p hp).open_source.mem_nhds (hw₀ p hp)
    refine (t.finite_toSet.image Subtype.val).subset fun x hx => ?_
    obtain ⟨p, hpt, hxp⟩ := mem_iUnion₂.1 (hsub hx)
    exact ⟨p, hpt, (hone p.1 p.2 x hxp hx).symm⟩
  obtain ⟨O, hO, hOdisj⟩ := hfin.t2_separation
  have hdata : ∀ p : S, ∃ (w : OpenPartialHomeomorph S ℂ) (r : ℝ), p ∈ K →
      w ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S ∧ p ∈ w.source ∧ w.source ⊆ Ua ∩ Ub ∩ O p ∧
      (∀ x ∈ w.source, w x = (Tb x : ℂ) + Complex.I * Ta x) ∧ w p = 0 ∧
      0 < r ∧ closedBall 0 r ⊆ w.target := by
    intro p
    by_cases hp : p ∈ K
    · obtain ⟨w, hw, hpw, hwV, hwe, hw0, -⟩ := hloc p hp (O p) (hO p).2 (hO p).1
      obtain ⟨r, hr, hrt⟩ := nhds_basis_closedBall.mem_iff.1
        (w.open_target.mem_nhds (hw0 ▸ w.map_source hpw))
      exact ⟨w, r, fun _ => ⟨hw, hpw, hwV, hwe, hw0, hr, hrt⟩⟩
    · exact ⟨chartAt ℂ p, 0, fun h => absurd h hp⟩
  choose w r hw using hdata
  -- the crossing charts of small discs
  have hchart : ∀ p ∈ K, ∀ ρ : ℝ, 0 < ρ → ρ ≤ r p →
      ∃ c, IsCrossingChart univ (curveUnion (range ∘ a)) (curveUnion (range ∘ b)) p c ∧
        ∀ j : ZMod 4, quadrantPoint c j =
          (w p).symm ((ρ : ℂ) * ((1 + Complex.I) / 2 * Complex.I ^ j.val)) := by
    intro p hp ρ hρ hρr
    obtain ⟨-, hpw, hwV, hwe, hw0, -, hrt⟩ := hw p hp
    refine exists_crossingChart_of_axes hρ hpw hw0
      ((ball_subset_closedBall.trans (closedBall_subset_closedBall hρr)).trans hrt) fun x hx => ?_
    rw [hwe x hx]
    simp only [curveUnion, comp_apply]
    rw [← hza x (hwV hx).1.1, ← hzb x (hwV hx).1.2]
    simp
  have hcross : ∀ x, x ∈ K ↔ IsCrossing (range ∘ a) (range ∘ b) x := by
    refine fun x => ⟨fun hx => ?_, ?_⟩
    · obtain ⟨c, hc, -⟩ := hchart x hx (r x) (hw x hx).2.2.2.2.2.1 le_rfl
      exact ⟨c, hc⟩
    · rintro ⟨c, hc⟩
      have h := hc.2.2 0 (mem_ball_self one_pos)
      rw [hc.2.1] at h
      exact ⟨h.1.2 rfl, h.2.2 rfl⟩
  refine ⟨hfin.toFinset, w, r, fun x => hfin.mem_toFinset, fun x => hfin.mem_toFinset.trans
    (hcross x), fun p hp => ?_, ?_, fun R hR ρ hρ hρr => ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hw p (hfin.mem_toFinset.1 hp)
    exact ⟨h1, h2, h5, fun x hx => (h3 hx).1, h4, h6, h7⟩
  · rw [hfin.coe_toFinset]
    exact fun p hp q hq hpq => (hOdisj hp hq hpq).mono (fun x hx => ((hw p hp).2.2.1 hx).2)
      fun x hx => ((hw q hq).2.2.1 hx).2
  · have hmemX : ∀ p : {p : S // IsCrossing (range ∘ a) (range ∘ b) p}, p.1 ∈ K :=
      fun p => (hcross _).2 p.2
    choose c hc hcq using fun p : {p : S // IsCrossing (range ∘ a) (range ∘ b) p} =>
      hchart p.1 (hmemX p) ρ hρ (hρr _ (hfin.mem_toFinset.2 (hmemX p))).le
    rw [IND.cornerCount_eq_ncard hR c hc,
      ← ncard_image_of_injective (f := fun e : {p : S // IsCrossing (range ∘ a) (range ∘ b) p} ×
        ZMod 4 => (e.1.1, e.2)) _ (Subtype.val_injective.prodMap injective_id),
      ← ncard_coe_finset]
    congr 1
    ext ⟨x, j⟩
    simp only [Finset.coe_filter, mem_ofPred_eq, Finset.mem_product, Finset.mem_univ, and_true,
      hfin.mem_toFinset, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨p, k⟩, hpk, rfl, rfl⟩
      exact ⟨hmemX p, by rwa [← hcq p k]⟩
    · rintro ⟨hx, hxR⟩
      exact ⟨(⟨x, (hcross x).1 hx⟩, j), by rwa [hcq], rfl, rfl⟩

end RegionIndex

end FloerAnalysis

end
