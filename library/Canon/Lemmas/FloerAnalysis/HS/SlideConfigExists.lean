/-
The base and the first family of the quadruple of a handleslide exist.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Transport.Diagram
import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Canon.Lemmas.FloerAnalysis.HS.SlideCrossings
import Canon.Lemmas.FloerAnalysis.HS.SlideLower
import Canon.Lemmas.FloerAnalysis.HS.SlideModelAdmissible
import Canon.Lemmas.FloerAnalysis.HS.SlideModelBuild
import Canon.Lemmas.FloerAnalysis.ISO.BandModelExists
import Canon.Lemmas.FloerAnalysis.ISO.PairDomains
import Canon.Lemmas.FloerAnalysis.ISO.TransverseLift
import Canon.Lemmas.FloerAnalysis.MOV.Transport

/-!
# The configuration of a handleslide

A slide of upper circles read on the surface after the slide has a base whose cores are isotopic
to the circles before it, and the cores and the slid family can be the circles of a diagram.
Lower circles with tips outside the skeleton, in general position to the cores and the slid
family, make with them and every small translate of the cores an admissible quadruple.

## Main results

* `FloerAnalysis.HS.exists_slideBase_of_slide`: the base of a slide.
* `FloerAnalysis.HS.SlideBase.exists_firstFamily`: the first family and the quadruples.
-/

noncomputable section

open Set Function Filter Topology Manifold3
open FloerAnalysis.Isotopy HeegaardFloer
open scoped Manifold ContDiff

namespace FloerAnalysis.HS

/-- Disjoint circles off a set are isotopic to any circles with the same set of point sets. -/
theorem isSmoothCircleIsotopy_of_range_eq {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {A : Set S} {n m : ℕ} {γ : Fin n → Circle → S} {δ : Fin m → Circle → S}
    (hemb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ i))
    (hA : ∀ i, Disjoint (range (γ i)) A)
    (hd : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)))
    (hr : range (range ∘ δ) = range (range ∘ γ)) : IsSmoothCircleIsotopy A γ δ :=
  ⟨fun i p => γ i p.2, fun i => (hemb i).contMDiff.comp contMDiff_snd, rfl, hr.symm,
    fun _ _ => ⟨fun i => ⟨hemb i, hA i⟩, hd⟩⟩

namespace SlideBase

variable {D : PointedDiagram} {K : Set D.Surface} (B : SlideBase D K)

/-- The point sets of the graphs of a small wave are disjoint. -/
theorem disjoint_bandCurve {v : ℝ × ℝ} (hv : |v.1| + |v.2| < 1) :
    Pairwise fun l m => Disjoint (range (bandCurve B.band v l)) (range (bandCurve B.band v m)) :=
  fun l m hlm => by
    have hs := B.isBandFamily.isCircleSystem_waveGraph hv
    simp only [bandCurve, Manifold.range_circleDescent (hs.periodic _)]
    exact hs.disjoint hlm

/-- The graphs of a small wave avoid the set of the base. -/
theorem disjoint_bandCurve_avoid {v : ℝ × ℝ} (hv : |v.1| + |v.2| < 1) (l : Fin D.d) :
    Disjoint (range (bandCurve B.band v l)) K := by
  rw [B.isBandFamily.range_bandCurve, disjoint_left]
  rintro _ ⟨θ, rfl⟩
  exact (B.isBandFamily.isCircleSystem_waveGraph hv).notMem l θ

/-- The small translates can be the circles of a diagram with the cores. -/
theorem isDiagramFamily_translateCurve (hK : IsClosed K) (hw : range D.w ⊆ K)
    (hcore : IsDiagramFamily D B.coreCurve) {η : ℝ} (hη : |η| < 1) :
    IsDiagramFamily D (B.translateCurve η) :=
  hcore.move hK hw (B.isSmoothCircleIsotopy_translateCurve hη)
    (B.isSmoothEmbedding_translateCurve hη) (B.disjoint_bandCurve (by simpa using hη))

/-- The skeleton avoids the set of the base. -/
theorem disjoint_skeleton_avoid : Disjoint B.skeleton K := by
  refine disjoint_union_left.2 ⟨B.disjoint_avoid.mono_left (image_mono B.pants_subset_window),
    disjoint_iUnion_left.2 fun l => disjoint_left.2 ?_⟩
  rintro _ ⟨⟨θ, t⟩, ⟨-, ht⟩, rfl⟩
  exact B.isBandFamily_shell.notMem l (θ, t)
    ((abs_le.2 ⟨ht.1, ht.2⟩).trans_lt (by norm_num))

/-- **The first family.**  For a base whose cores and slid family can be circles of diagrams, the
lower circles move off the marks and any finite set to circles that cross both and have tips
outside the skeleton; with every small translate they make an admissible quadruple. -/
theorem exists_firstFamily (hK : K.Finite) (hw : range D.w ⊆ K)
    (hcore : IsDiagramFamily D B.coreCurve) (hslid : IsDiagramFamily D B.slidFamily)
    (hlow : Disjoint K (circleSet D.lower)) {X : Set D.Surface} (hX : X.Finite) :
    ∃ (a : Fin D.d → Circle → D.Surface) (Q : Set D.Surface), IsDiagramFamily D a ∧
      IsSmoothCircleIsotopy K D.lower a ∧ CurveFamily.Crosses a B.coreCurve ∧
      CurveFamily.Crosses a B.slidFamily ∧ Disjoint X (circleSet a) ∧
      (∀ k θ, Real.cos θ = 0 → B.band k (θ, 0) ∉ circleSet a) ∧
      Disjoint (circleSet B.coreCurve ∩ circleSet B.slidFamily) (circleSet a) ∧
      Disjoint K (circleSet a) ∧ IsAdmissibleDiagram univ a B.coreCurve (range D.w) ∧
      Q.Finite ∧ Disjoint Q B.skeleton ∧
      ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioc 0 (1 / 16) ∧
        ∃ (hc : ∀ i, IsDiagramFamily D (B.families a η i))
          (hx : ∀ i j, i ≠ j → CurveFamily.Crosses (B.families a η i) (B.families a η j))
          (h3 : ∀ i j l, i ≠ j → j ≠ l → i ≠ l → ∀ m m' m'',
            range (B.families a η i m) ∩ range (B.families a η j m') ∩
              range (B.families a η l m'') = ∅),
          HasTips (familiesQuadruple D (B.families a η) hc hx h3) Q ∧
          Disjoint Q (⋃ i, ⋃ c, range (B.families a η i c)) ∧
          (familiesQuadruple D (B.families a η) hc hx h3).IsAdmissible := by
  classical
  have hKc : IsClosed K := hK.isClosed
  have hfam : ∀ {c : Fin D.d → Circle → D.Surface}, IsDiagramFamily D c →
      CurveFamily.IsCurveFamily c := fun h =>
    Diag.isCurveFamily_of_isSmoothEmbedding h.isSmoothEmbedding h.disjoint
  -- the points to be avoided
  have hhalf : |(1 / 2 : ℝ)| < 1 := by norm_num
  set Z := circleSet B.coreCurve ∩ circleSet (B.translateCurve (1 / 2)) with hZdef
  have hZ : Z.Finite := finite_curves_inter (hfam hcore)
    (hfam (B.isDiagramFamily_translateCurve hKc hw hcore hhalf))
    (B.crosses_core_translate hhalf (by norm_num))
  have hcs : CurveFamily.Crosses B.coreCurve B.slidFamily :=
    crosses_swap (B.coreCurve_eq_translateCurve ▸ B.crosses_slid_translate (η := 0) (by norm_num))
  set Y := circleSet B.coreCurve ∩ circleSet B.slidFamily with hYdef
  have hY : Y.Finite := finite_curves_inter (hfam hcore) (hfam hslid) hcs
  -- the first family
  obtain ⟨a, Q, ha, hiso, hcr, hXa, hQ, hQC, F, hF, hQF, htips⟩ := exists_tipped_lower D hK hw
    hlow B.isClosed_skeleton ((B.disjoint_skeleton_avoid.mono_right hw).symm)
    (c := Sum.elim B.coreCurve B.slidFamily) (fun j => by
      rcases j with j | j
      · exact (hcore.isSmoothEmbedding j).contMDiff
      · exact (hslid.isSmoothEmbedding j).contMDiff) ((hX.union hZ).union hY)
  have hac : CurveFamily.Crosses a B.coreCurve := fun i j => hcr i (.inl j)
  have has : CurveFamily.Crosses a B.slidFamily := fun i j => hcr i (.inr j)
  have hKa : Disjoint K (circleSet a) := disjoint_of_isotopy hiso
  rw [disjoint_union_left, disjoint_union_left] at hXa
  obtain ⟨⟨hXa, hZa⟩, hYa⟩ := hXa
  have hzero : ∀ k θ, Real.cos θ = 0 → B.band k (θ, 0) ∉ circleSet a := fun k θ hθ =>
    disjoint_left.1 hZa
      ⟨mem_iUnion.2 ⟨k, by rw [B.range_coreCurve, ← B.range_band_core]; exact ⟨θ, rfl⟩⟩,
        mem_iUnion.2 ⟨k, by
          rw [translateCurve, B.isBandFamily.range_bandCurve]
          exact ⟨θ, by simp [wave, hθ]⟩⟩⟩
  -- small waves are transverse to the first family
  have hsysa : IsCircleSystem (∅ : Set D.Surface) fun i => a i ∘ Circle.exp :=
    isCircleSystem_comp_exp ha.isSmoothEmbedding ha.disjoint fun i => disjoint_empty _
  have hT0 : IsTransverse (fun i => a i ∘ Circle.exp) (waveGraph B.band 0) :=
    (isTransverse_comp_exp ha.isSmoothEmbedding hcore.isSmoothEmbedding hac).of_range_eq
      (isCircleSystem_comp_exp hcore.isSmoothEmbedding hcore.disjoint (K := ∅)
        fun i => disjoint_empty _)
      (B.isBandFamily.isCircleSystem_waveGraph (by simp)) fun i => ⟨i, by
        rw [Circle.exp_surjective.range_comp, B.range_coreCurve, ← B.range_band_core]
        exact congrArg range (funext fun θ => by simp [waveGraph, wave])⟩
  have hw0 : waveGraph B.band 0 = fun i t => B.band i (t, 0) := by
    funext i t
    simp [waveGraph, wave]
  have htend : Tendsto (fun η : ℝ => ((0 : ℝ), η)) (𝓝 0) (𝓝 0) :=
    (Continuous.prodMk_right (0 : ℝ)).tendsto' 0 0 rfl
  have hev₁ : ∀ᶠ η in 𝓝 (0 : ℝ),
      IsTransverse (fun i => a i ∘ Circle.exp) (waveGraph B.band (0, η)) := by
    refine htend.eventually (p := fun u => IsTransverse (fun i => a i ∘ Circle.exp)
      (waveGraph B.band u)) (eventually_all.2 fun j => eventually_all.2 fun i => ?_)
    refine (B.isBandFamily.isBand i).eventually_transverse_wave (hsysa.contMDiff j)
      (hsysa.periodic j) fun σ θ h => ?_
    have := hT0 j i σ θ (by rw [hw0]; exact h)
    rwa [hw0] at this
  -- the translates miss the points of the first and the slid family
  set A := circleSet a ∩ circleSet B.slidFamily with hAdef
  have hA : IsClosed A :=
    (isClosed_iUnion_of_finite fun i =>
      (isCompact_range (ha.isSmoothEmbedding i).contMDiff.continuous).isClosed).inter
    (isClosed_iUnion_of_finite fun i =>
      (isCompact_range (hslid.isSmoothEmbedding i).contMDiff.continuous).isClosed)
  have hev₂ : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ l, ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      B.band l (θ, wave (0, η) θ) ∉ A := by
    refine eventually_all.2 fun l => isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun η θ => B.band l (θ, wave (0, η) θ) ∉ A) fun θ _ => ?_
    have hcont : Continuous fun q : ℝ × ℝ => B.band l (q.2, wave (0, q.1) q.2) :=
      (B.isBandFamily.isBand l).contMDiff.continuous.comp (continuous_snd.prodMk
        (continuous_wave.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)))
    refine (hA.isOpen_compl.preimage hcont).mem_nhds ?_
    show B.band l (θ, wave (0, 0) θ) ∉ A
    rintro ⟨hxa, hxs⟩
    rw [show wave (0, 0) θ = 0 by simp [wave]] at hxa hxs
    exact disjoint_left.1 hYa
      ⟨mem_iUnion.2 ⟨l, by rw [B.range_coreCurve, ← B.range_band_core]; exact ⟨θ, rfl⟩⟩, hxs⟩ hxa
  -- the quadruple
  have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioc 0 (1 / 16) ∧
      ∃ (hc : ∀ i, IsDiagramFamily D (B.families a η i))
        (hx : ∀ i j, i ≠ j → CurveFamily.Crosses (B.families a η i) (B.families a η j))
        (h3 : ∀ i j l, i ≠ j → j ≠ l → i ≠ l → ∀ m m' m'',
          range (B.families a η i m) ∩ range (B.families a η j m') ∩
            range (B.families a η l m'') = ∅),
        HasTips (familiesQuadruple D (B.families a η) hc hx h3) Q ∧
        Disjoint Q (⋃ i, ⋃ c, range (B.families a η i c)) ∧
        (familiesQuadruple D (B.families a η) hc hx h3).IsAdmissible := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 16 by norm_num),
      hev₁.filter_mono nhdsWithin_le_nhds, hev₂.filter_mono nhdsWithin_le_nhds]
      with η hη hT hA'
    have hη16 : η ∈ Ioc 0 (1 / 16) := ⟨hη.1, hη.2.le⟩
    have hη1 : |η| < 1 := by rw [abs_of_pos hη.1]; linarith [hη.2]
    have hv : |((0 : ℝ), η).1| + |((0 : ℝ), η).2| < 1 := by simpa using hη1
    have hat : CurveFamily.Crosses a (B.translateCurve η) := fun j i s t hst => by
      have := hT.velocity_circleDescent hsysa (B.isBandFamily.isCircleSystem_waveGraph hv) j i s t
      rw [Manifold.circleDescent_comp_exp] at this
      exact this hst
    have hst : CurveFamily.Crosses B.slidFamily (B.translateCurve η) :=
      B.crosses_slid_translate ⟨hη.1.le, hη.2⟩
    have hct := B.crosses_core_translate hη1 hη.1.ne'
    have hc : ∀ i, IsDiagramFamily D (B.families a η i) := fun i => by
      fin_cases i
      exacts [ha, hcore, hslid, B.isDiagramFamily_translateCurve hKc hw hcore hη1]
    have hx : ∀ i j, i ≠ j → CurveFamily.Crosses (B.families a η i) (B.families a η j) := by
      intro i j hij
      fin_cases i <;> fin_cases j
      all_goals first
        | exact absurd rfl hij
        | exact hac
        | exact has
        | exact hat
        | exact hcs
        | exact hct
        | exact hst
        | exact crosses_swap hac
        | exact crosses_swap has
        | exact crosses_swap hat
        | exact crosses_swap hcs
        | exact crosses_swap hct
        | exact crosses_swap hst
    have t012 : ∀ x, x ∈ circleSet a → x ∈ circleSet B.coreCurve →
        x ∉ circleSet B.slidFamily := fun x h h' h'' =>
      disjoint_left.1 hYa ⟨h', h''⟩ h
    have t013 : ∀ x, x ∈ circleSet a → x ∈ circleSet B.coreCurve →
        x ∉ circleSet (B.translateCurve η) := by
      intro x h h' h''
      obtain ⟨l, hl⟩ := mem_iUnion.1 h'
      obtain ⟨l', hl'⟩ := mem_iUnion.1 h''
      rw [coreCurve, B.isBandFamily.range_bandCurve] at hl
      rw [translateCurve, B.isBandFamily.range_bandCurve] at hl'
      obtain ⟨s, rfl⟩ := hl
      obtain ⟨t, ht⟩ := hl'
      obtain ⟨-, -, he⟩ := B.isBandFamily.exists_eq_of_mem hv (by simp)
        (show waveGraph B.band (0, η) l' t = waveGraph B.band 0 l s from ht)
      simp only [sub_zero, wave, zero_mul, zero_add, mul_eq_zero, hη.1.ne', false_or] at he
      exact hzero l s he (by simpa [wave] using h)
    have t023 : ∀ x, x ∈ circleSet a → x ∈ circleSet B.slidFamily →
        x ∉ circleSet (B.translateCurve η) := by
      intro x h h' h''
      obtain ⟨l, hl⟩ := mem_iUnion.1 h''
      rw [translateCurve, B.isBandFamily.range_bandCurve] at hl
      obtain ⟨t, rfl⟩ := hl
      obtain ⟨t', ht', he⟩ := (show Periodic (fun s => B.band l (s, wave (0, η) s)) (2 * Real.pi)
        from fun s => by
          simp only [periodic_wave _ s, (B.isBandFamily.isBand l).periodic]).exists_mem_Ico₀
          Real.two_pi_pos t
      exact hA' l t' (Ico_subset_Icc_self ht') (he ▸ ⟨h, h'⟩)
    have t123 : ∀ x, x ∈ circleSet B.coreCurve → x ∈ circleSet B.slidFamily →
        x ∉ circleSet (B.translateCurve η) := by
      intro x h h' h''
      obtain ⟨l, hl⟩ := mem_iUnion.1 h
      obtain ⟨l', hl'⟩ := mem_iUnion.1 h''
      obtain ⟨m, hm⟩ := mem_iUnion.1 h'
      exact B.notMem_slid_of_mem_core_translate hη1 hη.1.ne' hl hl' m hm
    have h3 : ∀ i j l, i ≠ j → j ≠ l → i ≠ l → ∀ m m' m'',
        range (B.families a η i m) ∩ range (B.families a η j m') ∩
          range (B.families a η l m'') = ∅ := by
      intro i j l hij hjl hil m m' m''
      refine eq_empty_of_forall_notMem fun x ⟨⟨h1, h2⟩, h4⟩ => ?_
      have g1 : x ∈ circleSet (B.families a η i) := mem_iUnion.2 ⟨m, h1⟩
      have g2 : x ∈ circleSet (B.families a η j) := mem_iUnion.2 ⟨m', h2⟩
      have g4 : x ∈ circleSet (B.families a η l) := mem_iUnion.2 ⟨m'', h4⟩
      clear h1 h2 h4
      fin_cases i <;> fin_cases j <;> fin_cases l
      all_goals first
        | exact absurd rfl hij
        | exact absurd rfl hjl
        | exact absurd rfl hil
        | exact t012 x (by assumption) (by assumption) (by assumption)
        | exact t013 x (by assumption) (by assumption) (by assumption)
        | exact t023 x (by assumption) (by assumption) (by assumption)
        | exact t123 x (by assumption) (by assumption) (by assumption)
    have hsk : ∀ i : Fin 4, i ≠ 0 → ∀ c, range (B.families a η i c) ⊆ B.skeleton := by
      intro i hi c
      fin_cases i
      · exact absurd rfl hi
      · exact B.range_bandCurve_subset_skeleton (by simp) c
      · exact B.range_slidFamily_subset_skeleton c
      · refine B.range_bandCurve_subset_skeleton ?_ c
        simp only [abs_zero, zero_add, abs_of_pos hη.1]
        linarith [hη.2]
    have hQall : Disjoint Q (⋃ i, ⋃ c, range (B.families a η i c)) := by
      refine disjoint_iUnion_right.2 fun i => ?_
      rcases eq_or_ne i 0 with rfl | hi
      · exact (hF ▸ hQF : Disjoint Q (circleSet a))
      · exact hQC.mono_right (iUnion_subset (hsk i hi))
    have htips' : HasTips (familiesQuadruple D (B.families a η) hc hx h3) Q := by
      refine ⟨F, hF, hQF, fun i e he => ?_⟩
      obtain ⟨m, y, hy, γ, hγ, hγi, hγl⟩ := htips i e he
      exact ⟨m, y, hy, γ, fun t l hl c hm => hγ t (hsk l hl c hm), hγi, hγl⟩
    exact ⟨hη16, hc, hx, h3, htips', hQall,
      (B.slideModel hη16 hw hc hx h3).isAdmissible htips' hQall⟩
  obtain ⟨η, -, hc, hx, h3, -, -, hadm⟩ := hev.exists
  exact ⟨a, Q, ha, hiso, hac, has, hXa, hzero, hYa, hKa, hadm.pair (i := 0) (j := 1) (by decide),
    hQ, hQC, hev⟩

end SlideBase

variable {D D' : PointedDiagram} {z : Finset D.Surface} {z' : Finset D'.Surface}

/-- **The base of a slide.**  A slide of upper circles read on the surface after it has a base
whose cores are isotopic to the circles before it, and cores and slid family can be circles of
diagrams. -/
theorem exists_slideBase_of_slide (e : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D'.Surface)
    (hz : ∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∪ range (D.upper i))
    (hw : e '' range D.w = range D'.w) (hez : e '' (z : Set D.Surface) = (z' : Set D'.Surface))
    (hu : IsSmoothHandleslide (range D'.w ∪ (z' : Set D'.Surface)) (fun i => e ∘ D.upper i)
      D'.upper) :
    ∃ B : SlideBase D' (range D'.w ∪ (z' : Set D'.Surface)),
      IsSmoothCircleIsotopy (range D'.w ∪ (z' : Set D'.Surface)) (fun i => e ∘ D.upper i)
        B.coreCurve ∧
      IsDiagramFamily D' B.coreCurve ∧ IsDiagramFamily D' B.slidFamily := by
  set K := range D'.w ∪ (z' : Set D'.Surface) with hKdef
  have hKc : IsClosed K := ((finite_range D'.w).union z'.finite_toSet).isClosed
  obtain ⟨σ, i, j, hij, hsame, U, P, hU, hsub, hinj, hP, hd, hPK, hPb, hset⟩ := hu
  set b : Fin D'.d → Circle → D'.Surface := fun l => e ∘ D.upper (σ.symm l) with hbdef
  have hbu : range (range ∘ b) = range (fun l => range (e ∘ D.upper l)) :=
    σ.symm.surjective.range_comp fun l => range (e ∘ D.upper l)
  have hb : ∀ l, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b l) := fun l =>
    (D.upper_isSmoothEmbedding _).diffeomorph_comp (Transport.realMap e)
  have hbd : Pairwise fun l m => Disjoint (range (b l)) (range (b m)) := fun l m hlm => by
    simp only [hbdef, range_comp]
    exact disjoint_image_of_injective e.injective (D.upper_disjoint (σ.symm.injective.ne hlm))
  have hoff : ∀ l, Disjoint (range (D.upper l)) (range D.w ∪ (z : Set D.Surface)) := fun l =>
    disjoint_left.2 fun x hx hx' => by
      rcases hx' with ⟨k, rfl⟩ | hx'
      · exact D.w_notMem k (Or.inr (mem_iUnion.2 ⟨l, hx⟩))
      · exact hz x hx' l (Or.inr hx)
  have hbK : ∀ l, Disjoint (range (b l)) K := fun l => by
    rw [hKdef, ← hw, ← hez, ← image_union, hbdef, range_comp]
    exact disjoint_image_of_injective e.injective (hoff _)
  -- the circles before the slide are circles of a diagram on the surface after it
  have hwinj : Function.Injective D'.w := fun k k' hk => by
    have hp : D'.w k ∈ (circleSet D'.upper)ᶜ := fun h => D'.w_notMem k (Or.inr h)
    have hm : D'.w k ∈ connectedComponentIn (circleSet D'.upper)ᶜ (D'.w k) :=
      mem_connectedComponentIn hp
    have hm' : D'.w k' ∈ connectedComponentIn (circleSet D'.upper)ᶜ (D'.w k) := by
      rw [← hk]
      exact hm
    exact (D'.upper_component (D'.w k) hp).unique hm hm'
  have hbset : e '' (circleSet D.upper)ᶜ = (circleSet b)ᶜ := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      intro hx
      obtain ⟨l, u, hlu⟩ := mem_iUnion.1 hx
      exact hy (mem_iUnion.2 ⟨σ.symm l, u, e.injective hlu⟩)
    · intro hx
      refine ⟨e.symm x, fun hy => ?_, e.apply_symm_apply x⟩
      obtain ⟨l, u, hlu⟩ := mem_iUnion.1 hy
      exact hx (mem_iUnion.2 ⟨σ l, u, show b (σ l) u = x by simp [hbdef, hlu]⟩)
  have hbfam : IsDiagramFamily D' b := by
    refine ⟨hb, hbd, fun k h => ?_, fun p hp => ?_⟩
    · obtain ⟨l, hl⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (hbK l) hl (by rw [hKdef]; exact Or.inl (mem_range_self k))
    · obtain ⟨q, hq, rfl⟩ : p ∈ e '' (circleSet D.upper)ᶜ := by
        rw [hbset]
        exact hp
      obtain ⟨k, hk, hk1⟩ := D.upper_component q hq
      have himg : e '' connectedComponentIn (circleSet D.upper)ᶜ q =
          connectedComponentIn (circleSet b)ᶜ (e q) := by
        rw [← hbset]
        exact e.toHomeomorph.image_connectedComponentIn hq
      obtain ⟨k', hk'⟩ : e (D.w k) ∈ range D'.w := by
        rw [← hw]
        exact mem_image_of_mem e (mem_range_self k)
      refine ⟨k', ?_, fun m hm => ?_⟩
      · show D'.w k' ∈ connectedComponentIn (circleSet b)ᶜ (e q)
        rw [hk', ← himg]
        exact mem_image_of_mem e hk
      · obtain ⟨y, hy, hym⟩ : D'.w m ∈ e '' connectedComponentIn (circleSet D.upper)ᶜ q := by
          rw [himg]
          exact hm
        obtain ⟨_, ⟨n, rfl⟩, hn⟩ : D'.w m ∈ e '' range D.w := by
          rw [hw]
          exact mem_range_self m
        have hyn : y = D.w n := e.injective (hym.trans hn.symm)
        have hy' : D.w n ∈ connectedComponentIn (circleSet D.upper)ᶜ q := by
          rw [← hyn]
          exact hy
        have hnk : n = k := hk1 n hy'
        exact hwinj (by rw [hk', ← hn, hnk])
  -- the base
  obtain ⟨B, hB⟩ := exists_slideBase hKc hb hbd hbK ⟨Equiv.refl _, σ i, σ j, σ.injective.ne hij,
    fun l hl => by
      simpa [hbdef] using hsame (σ.symm l) fun h => hl (by rw [← h, Equiv.apply_symm_apply]),
    U, P, hU, hsub, hinj, hP, hd, hPK,
    fun l hl hl' => hPb (σ.symm l) (fun h => hl (by rw [← h, Equiv.apply_symm_apply]))
      fun h => hl' (by rw [← h, Equiv.apply_symm_apply]),
    by simpa [hbdef] using hset⟩
  have hcore : range (range ∘ B.coreCurve) = range (range ∘ b) := by
    rw [← hB]
    exact congrArg range (funext B.range_coreCurve)
  have h0 : |((0 : ℝ × ℝ)).1| + |((0 : ℝ × ℝ)).2| < 1 := by simp
  have hemb : ∀ l, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (B.coreCurve l) :=
    (B.isBandFamily.isCircleSystem_waveGraph h0).isSmoothEmbedding_circleDescent
  have hiso : IsSmoothCircleIsotopy K b B.coreCurve :=
    isSmoothCircleIsotopy_of_range_eq hb hbK hbd hcore
  refine ⟨B, isSmoothCircleIsotopy_of_range_eq_left hiso hbu.symm hbd fun l m hlm => ?_,
    hbfam.move hKc subset_union_left hiso hemb (B.disjoint_bandCurve h0),
    (isDiagramFamily_upper D').move hKc subset_union_left B.isSmoothCircleIsotopy_slidFamily
      (fun l => ((B.movingFamily_spec 1).1 l).1) (B.movingFamily_spec 1).2⟩
  simp only [range_comp]
  exact disjoint_image_of_injective e.injective (D.upper_disjoint hlm)

/-- The marks of a slide are off the lower circles after it. -/
theorem disjoint_avoid_lower (e : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D'.Surface)
    (hz : ∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∪ range (D.upper i))
    (hez : e '' (z : Set D.Surface) = (z' : Set D'.Surface))
    (hl : range (fun i => range (e ∘ D.lower i)) = range (range ∘ D'.lower)) :
    Disjoint (range D'.w ∪ (z' : Set D'.Surface)) (circleSet D'.lower) := by
  refine disjoint_left.2 fun x hx hx' => ?_
  rcases hx with ⟨k, rfl⟩ | hx
  · exact D'.w_notMem k (Or.inl hx')
  · obtain ⟨y, hy, rfl⟩ := hez.symm ▸ hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx'
    obtain ⟨l, hle⟩ := hl.symm ▸ mem_range_self (f := range ∘ D'.lower) i
    rw [← show range (e ∘ D.lower l) = range (D'.lower i) from hle, range_comp,
      mem_image] at hi
    obtain ⟨y', hy', he⟩ := hi
    exact hz y hy l (Or.inl (e.injective he ▸ hy'))

/-- An isotopy from the lower circles after a slide is one from those before it. -/
theorem isSmoothCircleIsotopy_lower_of_slide (e : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D'.Surface)
    (hl : range (fun i => range (e ∘ D.lower i)) = range (range ∘ D'.lower))
    {K : Set D'.Surface} {a : Fin D'.d → Circle → D'.Surface}
    (h : IsSmoothCircleIsotopy K D'.lower a) :
    IsSmoothCircleIsotopy K (fun i => e ∘ D.lower i) a :=
  isSmoothCircleIsotopy_of_range_eq_left h hl D'.lower_disjoint fun i j hij => by
    simp only [range_comp]
    exact disjoint_image_of_injective e.injective (D.lower_disjoint hij)

end FloerAnalysis.HS
