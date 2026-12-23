/-
Coefficients of families over rectangles of nearby heights in chart families along rectangles.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleCornerPaths

/-!
# Coefficients in a chart family along a rectangle

A smooth family of families over rectangles, read at the height `h` through the translation in
the band, is a smooth field on the strip without the punctures of heights `0` and `h`, with the
translation as one more parameter.  Deep in each of the four ends it is the field of the vertex
over `deepAbscissa`, so it factors through a compact rectangle.  The band adds a term of order
zero that is supported in a compact part of the strip.

## Main results

* `FloerAnalysis.Punctured.IsPuncturedCoeff.exists_congr_of_compact`: a change on a compact set.
* `FloerAnalysis.IsRectangleChart.exists_isPuncturedCoeff`: the coefficients of a smooth family
  of families, for tori along which its structures are straightened.
* `FloerAnalysis.MultiAnalyticData.hasRectangleCoefficients`: the property for a multi-diagram.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric Filter HeegaardFloer HeegaardFloer.PathCoefficients

noncomputable section

namespace FloerAnalysis

/-! ### Changes on compact sets -/

/-- Coefficients stay coefficients when the term of order zero changes smoothly on a compact set
of points of the punctured strip. -/
theorem Punctured.IsPuncturedCoeff.exists_congr_of_compact {d : ℕ} {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {C : Finset ℝ} {U : Set P} {ρ R : ℝ}
    {a : TR.LeadCoeff d P} {b b' : TR.ZeroCoeff d P}
    (h : Punctured.IsPuncturedCoeff C U ρ R a b) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKS : K ⊆ Punctured.puncturedStrip C)
    (hb : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × P × (Fin d → ℂ) => b' q.1 q.2)
      (Punctured.puncturedStrip C ×ˢ U ×ˢ ball 0 ρ))
    (heq : ∀ x ∈ Punctured.puncturedStrip C, x ∉ K → EqOn (b' x) (b x) (U ×ˢ ball 0 ρ)) :
    ∃ R', Punctured.IsPuncturedCoeff C U ρ R' a b' := by
  have hbound : ∀ {f f' : ℝ × ℝ → P × (Fin d → ℂ) → Fin d → ℂ},
      Punctured.HasFibreBounds C U ρ f →
      ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × P × (Fin d → ℂ) => f' q.1 q.2)
        (Punctured.puncturedStrip C ×ˢ U ×ˢ ball 0 ρ) →
      (∀ x ∈ Punctured.puncturedStrip C, x ∉ K → EqOn (f' x) (f x) (U ×ˢ ball 0 ρ)) →
      Punctured.HasFibreBounds C U ρ f' := by
    intro f f' hf hf' he K' hKU hK' r hr n
    obtain ⟨B₁, hB₁⟩ := hf K' hKU hK' r hr n
    obtain ⟨B₂, hB₂⟩ := Punctured.exists_fibre_bound_of_compact (g := f') (f := f') (A := K) hK
      h.isOpen (mapsTo_id K) (fun m => (continuousOn_iteratedFDeriv_section
        (Punctured.uniqueDiffOn_puncturedStrip C) (h.isOpen.prod isOpen_ball) hf' m).mono
          (prod_mono hKS subset_rfl)) (fun x _ z _ => rfl) hKU hK' hr n
    refine ⟨max B₁ B₂, fun x hx z hz => ?_⟩
    by_cases hxK : x ∈ K
    · exact (hB₂ x hxK z hz).trans (le_max_right _ _)
    · have hmem : z ∈ U ×ˢ ball (0 : Fin d → ℂ) ρ :=
        ⟨hKU hz.1, closedBall_subset_ball hr hz.2⟩
      have hev : f' x =ᶠ[𝓝 z] f x :=
        eventually_of_mem ((h.isOpen.prod isOpen_ball).mem_nhds hmem) (he x hx hxK)
      rw [(hev.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds]
      exact (hB₁ x hx z hz).trans (le_max_left _ _)
  obtain ⟨M, hM⟩ := (hK.image (continuous_abs.comp continuous_snd)).bddAbove
  obtain ⟨m, hm, hmK⟩ : ∃ m > 0, ∀ x ∈ K, ∀ c ∈ C,
      m ≤ cornerSize c (Complex.equivRealProdCLM.symm x) := by
    have hc : ∀ c : C, ∃ m > 0, ∀ x ∈ K, m ≤ cornerSize c (Complex.equivRealProdCLM.symm x) :=
      fun c => hK.exists_forall_le' (contDiff_cornerSize _).continuous.continuousOn fun x hx =>
        (Complex.normSq_nonneg _).lt_of_ne' ((hKS hx).2 c c.2)
    choose m hm hmK using hc
    rcases C.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · have : Nonempty C := hne.to_subtype
      obtain ⟨c₀, hc₀⟩ := Finite.exists_min m
      exact ⟨m c₀, hm c₀, fun x hx c hc => (hc₀ ⟨c, hc⟩).trans (hmK ⟨c, hc⟩ x hx)⟩
  set R' := max (max R (M + 1)) (1 - Real.log m / (2 * Real.pi)) with hR'
  refine ⟨R', ⟨h.isOpen, h.radius_pos, h.contDiffOn_lead, hb, h.bounded_lead, ?_, ?_, ?_, ?_,
    h.sq_lead, h.totallyReal⟩⟩
  · exact hbound h.bounded_main (((contDiff_mainCut (contDiff_profile _ _) C).comp
      contDiff_fst).contDiffOn.smul hb) fun x hx hxK z hz =>
        congrArg (mainCut Punctured.hole C x • ·) (heq x hx hxK hz)
  · exact fun c hc => hbound (h.bounded_corner c hc) (((contDiff_punctureCut (contDiff_profile _ _)
      c).comp contDiff_fst).contDiffOn.smul
        (Punctured.contDiffOn_cornerZero h.contDiffOn_lead hb c)) fun x hx hxK z hz => by
          simp only [Punctured.cornerZero, heq x hx hxK hz]
  · intro x hx hle q hq
    have hnot : x ∉ K := fun hxK => by
      have hxM : |x.2| ≤ M := hM ⟨x, hxK, rfl⟩
      linarith [(le_max_right R (M + 1)).trans (le_max_left (max R (M + 1))
        (1 - Real.log m / (2 * Real.pi)))]
    rw [heq x hx hnot ⟨hq, mem_ball_self h.radius_pos⟩]
    exact h.end_zero x hx (((le_max_left _ _).trans (le_max_left _ _)).trans hle) q hq
  · intro c hc x hx hle q hq
    have hnot : x ∉ K := fun hxK => by
      have h1 := (hmK x hxK c hc).trans hle
      rw [← Real.exp_log hm, Real.exp_le_exp] at h1
      have h2 : 2 * Real.pi * (1 - Real.log m / (2 * Real.pi)) ≤ 2 * Real.pi * R' :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
      rw [mul_sub, mul_one, mul_div_cancel₀ _ (by positivity)] at h2
      linarith [Real.pi_pos]
    rw [heq x hx hnot ⟨hq, mem_ball_self h.radius_pos⟩]
    refine h.corner_zero c hc x hx (hle.trans (Real.exp_le_exp.2 ?_)) q hq
    nlinarith [Real.pi_pos, (le_max_left R (M + 1)).trans (le_max_left (max R (M + 1))
      (1 - Real.log m / (2 * Real.pi)))]

/-! ### The coefficients -/

/-- Composing the zero map on both sides gives zero. -/
theorem clm_comp_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (L M : E →L[ℝ] E) :
    L.comp ((0 : E →L[ℝ] E).comp M) = 0 := by simp


variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {Ta Tb Tc Td : Set (SymmetricProductSpace S d)} {h : ℝ}
  {x y z v : SymmetricProductSpace S d} {V₁ : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {σ : Fin 4 → ℝ → ℝ} {m : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
  {J : EuclideanSpace ℝ (Fin m) → RectangleFields S d}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace S d)} {ρ R : ℝ}

/-- The field that a family is, read through the translation in the band, is smooth. -/
theorem IsSmoothRectangleFamilies.contDiffOn_bandField
    (hJ : IsSmoothRectangleFamilies V₁ g P σ U J) (hh : 0 < h)
    (x₀ : SymmetricProductSpace S d) :
    ContDiffOn ℝ ∞
      (fun q : (EuclideanSpace ℝ (Fin m) × ℝ) × ((ℝ × ℝ) × (Fin d → ℂ)) =>
        coefficients (fun _ => J q.1.1 (rectanglePoint h q.1.2 q.2.1)) x₀ (0, q.2.2))
      ((U ×ˢ Ioo (-bandRadius h) (bandRadius h)) ×ˢ
        (rectangleStrip h ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)) := by
  set A := (U ×ˢ Ioo (-bandRadius h) (bandRadius h)) ×ˢ
    (rectangleStrip h ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)
  have hδ : ContDiff ℝ ∞ fun q : (EuclideanSpace ℝ (Fin m) × ℝ) × ((ℝ × ℝ) × (Fin d → ℂ)) =>
      q.1.2 :=
    contDiff_snd.comp contDiff_fst
  have hpt : ContDiffOn ℝ ∞
      (fun q : (EuclideanSpace ℝ (Fin m) × ℝ) × ((ℝ × ℝ) × (Fin d → ℂ)) =>
          rectanglePoint h q.1.2 q.2.1) A :=
    (contDiffOn_const.add hδ.contDiffOn).prodMk (contDiffOn_trianglePoint.comp
      ((contDiff_bandPoint h).comp (hδ.prodMk (contDiff_fst.comp contDiff_snd))).contDiffOn
      fun q hq => ⟨hq.2.1.1.1, mem_univ _⟩)
  have hin : ContDiffOn ℝ ∞ (fun q : (EuclideanSpace ℝ (Fin m) × ℝ) × ((ℝ × ℝ) × (Fin d → ℂ)) =>
      (q.1.1, (rectanglePoint h q.1.2 q.2.1, q.2.2))) A :=
    (contDiff_fst.comp contDiff_fst).contDiffOn.prodMk
      (hpt.prodMk (contDiff_snd.comp contDiff_snd).contDiffOn)
  have h2 := (hJ.2.1 x₀).comp hin fun q hq =>
    ⟨hq.1.1, rectanglePoint_mem hh (abs_lt.2 ⟨hq.1.2.1, hq.1.2.2⟩) hq.2.1, hq.2.2⟩
  simp only [Function.comp_def] at h2
  exact h2

/-- The band term is smooth and supported where the weight of the band is not constant. -/
theorem IsRectangleChart.contDiffOn_bandTerm
    (H : IsRectangleChart Ta Tb Tc Td h x y z v Φ Ψ V W ρ R) :
    ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × (EuclideanSpace ℝ (Fin m) × ℝ) × (Fin d → ℂ) =>
        (q.2.1.2 * deriv (rectangleBandWeight h) q.1.2) • GLUB.chartB Φ (fun _ _ => 0) (q.1, q.2.2))
      (rectangleStrip h ×ˢ (U ×ˢ Ioo (-bandRadius h) (bandRadius h)) ×ˢ ball 0 ρ) := by
  have hp : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × (EuclideanSpace ℝ (Fin m) × ℝ) × (Fin d → ℂ) =>
      (q.1, q.2.2))
      (rectangleStrip h ×ˢ (U ×ˢ Ioo (-bandRadius h) (bandRadius h)) ×ˢ ball 0 ρ) :=
    (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)).contDiffOn
  obtain ⟨-, hB0⟩ := contDiffOn_chartA_chartB_family H.isOpen_source H.contMDiffOn H.isInvertible
    hp (fun q hq => H.subset_source ⟨hq.1, hq.2.2⟩) (fun _ _ => 0) fun x₀ =>
      (contDiffOn_const (c := (0 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)))).congr fun b _ =>
        clm_comp_zero _ _
  refine ContDiffOn.smul (f := fun q : (ℝ × ℝ) × (EuclideanSpace ℝ (Fin m) × ℝ) × (Fin d → ℂ) =>
    q.2.1.2 * deriv (rectangleBandWeight h) q.1.2) ?_ hB0
  exact (contDiff_snd.comp (contDiff_fst.comp contDiff_snd)).contDiffOn.mul
    ((contDiff_bandWeight.iterate_deriv 1).comp (contDiff_snd.comp contDiff_fst)).contDiffOn

/-- **The coefficients of a smooth family of families.**  In a chart family along a rectangle of
height `h ≥ 1/5` a smooth family of families over rectangles, straightened along the four tori,
gives coefficients of the equation of the nearby heights. -/
theorem IsRectangleChart.exists_isPuncturedCoeff
    (H : IsRectangleChart Ta Tb Tc Td h x y z v Φ Ψ V W ρ R) (hh : 1 / 5 ≤ h) (hU : IsOpen U)
    (hJ : IsSmoothRectangleFamilies V₁ g P σ U J)
    (hstr : ∀ Tk ∈ ({Ta, Tb, Tc, Td} : Set (Set (SymmetricProductSpace S d))), ∀ c ∈ U,
      ∀ p ∈ rectangleDomain, ∀ q ∈ Tk,
        ∃ G, TorusChart.IsStraightening (fun _ => J c p) q Tk (TorusChart.coordIm d) G) :
    ∃ R', Punctured.IsPuncturedCoeff ({0, h} : Finset ℝ)
      (U ×ˢ Ioo (-bandRadius h) (bandRadius h)) ρ R' (rectangleLead h Φ J)
      (rectangleZero h Φ J) := by
  have h0 := H.height_pos
  set U' := U ×ˢ Ioo (-bandRadius h) (bandRadius h)
  have hU' : IsOpen U' := hU.prod isOpen_Ioo
  have hS := rectangleStrip_eq h
  rcases U.eq_empty_or_nonempty with rfl | hne
  · have hemp : U' = ∅ := empty_prod
    refine ⟨0, hU', H.radius_pos, ?_, ?_, ?_, ?_, fun _ _ => ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [hemp, Punctured.HasFibreBounds, subset_empty_iff, contDiffOn_empty]
  obtain ⟨c₀, hc₀⟩ := id hne
  obtain ⟨M, hRM, h1M, -, hτb, G, hG, hval⟩ := hJ.exists_endPaths hne h0 R
  set ε₀ := Real.exp (-(π * M))
  set Z : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc 0 ε₀
  have hZd : IsCompact Z ∧ UniqueDiffOn ℝ Z := ⟨isCompact_Icc.prod isCompact_Icc,
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (Real.exp_pos _))⟩
  have hexp : ∀ t, t ≤ -M → Real.exp (π * t) ∈ Icc 0 ε₀ := fun t ht =>
    ⟨(Real.exp_pos _).le, Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])⟩
  -- the field of a vertex over the abscissa deep in its end
  set F : Fin 4 → ℝ × ℝ → (EuclideanSpace ℝ (Fin m) × ℝ) → ∀ q : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q :=
    fun k e u => G k (deepAbscissa (endNumbers σ h u.2 k) e.1 e.2) with hFdef
  have hF : ∀ k x₀, ContDiffOn ℝ ∞
      (fun q : ((ℝ × ℝ) × (EuclideanSpace ℝ (Fin m) × ℝ)) × (Fin d → ℂ) =>
      coefficients (fun _ => F k q.1.1 q.1.2) x₀ (0, q.2))
      ((Z ×ˢ U') ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target) := by
    intro k x₀
    set A := (Z ×ˢ U') ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target
    have hb : ∀ q ∈ A, |endNumbers σ h q.1.2.2 k - 1| * q.1.1.2 ≤ 1 := fun q hq =>
      (mul_le_mul_of_nonneg_left hq.1.1.2.2 (abs_nonneg _)).trans
        (hτb k _ (abs_lt.2 ⟨hq.1.2.2.1, hq.1.2.2.2⟩))
    have hα : ContDiffOn ℝ ∞ (fun q : ((ℝ × ℝ) × (EuclideanSpace ℝ (Fin m) × ℝ)) × (Fin d → ℂ) =>
        deepAbscissa (endNumbers σ h q.1.2.2 k) q.1.1.1 q.1.1.2) A := by
      intro q hq
      have hδ : ContDiff ℝ ∞ fun q : ((ℝ × ℝ) × (EuclideanSpace ℝ (Fin m) × ℝ)) × (Fin d → ℂ) =>
          q.1.2.2 :=
        contDiff_snd.comp (contDiff_snd.comp contDiff_fst)
      have he : ContDiff ℝ ∞ fun q : ((ℝ × ℝ) × (EuclideanSpace ℝ (Fin m) × ℝ)) × (Fin d → ℂ) =>
          q.1.1 :=
        contDiff_fst.comp contDiff_fst
      have harg : ContDiffWithinAt ℝ ∞
          (fun q : ((ℝ × ℝ) × (EuclideanSpace ℝ (Fin m) × ℝ)) × (Fin d → ℂ) =>
          (endNumbers σ h q.1.2.2 k, q.1.1.1, q.1.1.2)) A q :=
        (((contDiffOn_endNumbers (hJ.1 c₀ hc₀).shift_smooth h0 k).comp hδ.contDiffOn
          fun a ha => ha.1.2.2) q hq).prodMk
          ((contDiff_fst.comp he).contDiffWithinAt.prodMk (contDiff_snd.comp he).contDiffWithinAt)
      exact (contDiffAt_deepAbscissa (q := (endNumbers σ h q.1.2.2 k, q.1.1.1, q.1.1.2))
        (by simpa [abs_of_nonneg hq.1.1.2.1] using hb q hq)).comp_contDiffWithinAt q harg
    have h2 := (hG k x₀).comp (hα.prodMk contDiff_snd.contDiffOn)
      fun q hq => ⟨deepAbscissa_mem hq.1.1.1 hq.1.1.2.1 (hb q hq), hq.2⟩
    simp only [Function.comp_def] at h2
    exact h2
  -- the static coefficients
  obtain ⟨R₁, hR₁⟩ := Punctured.exists_isPuncturedCoeff_of_static
    (C := ({0, h} : Finset ℝ)) (P := (EuclideanSpace ℝ (Fin m) × ℝ)) (Y := ℝ × ℝ) (x := x) (v := v)
    (y := fun c => if c = 0 then y else z) (ρ := ρ) (R := R) (T := M) (U := U')
    (J := fun u p => J u.1 (rectanglePoint h u.2 p))
    (Ze := fun _ => Z) (Ge := fun e => F (if e then 3 else 0))
    (θe := fun e p => (p.1, Real.exp (π * if e then -p.2 else p.2)))
    (Zc := fun _ => Z) (G := fun c => F (if c = 0 then 1 else 2))
    (θ := fun c p => ((holoMap (cornerMap c) p).1, Real.exp (π * (holoMap (cornerMap c) p).2)))
    (isSpaced_pair hh) H.isOpen_source H.radius_pos H.time_nonneg (hS ▸ H.subset_source)
    H.contMDiffOn H.isInvertible H.static_pos H.static_neg (hS ▸ H.static_puncture) H.zero_pos
    H.zero_neg (fun c hc p hp hlt => by
      rw [← hS] at hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · rw [if_pos rfl]; exact H.zero_origin p hp hlt
      · rw [if_neg h0.ne']; exact H.zero_height p hp hlt)
    hU' (hS ▸ hJ.contDiffOn_bandField h0)
    (fun u hu p hp q w => ((hJ.1 u.1 hu.1).nearlySymmetric _ (rectanglePoint_mem h0
      (abs_lt.2 ⟨hu.2.1, hu.2.2⟩) (hS ▸ hp))).1.1 0 ⟨le_rfl, zero_le_one⟩ q w)
    (fun _ => hZd) (fun e p hp hlt => by
      rw [← hS] at hp
      rcases e <;> simp only [if_true, Bool.false_eq_true, if_false] at hlt ⊢
      · exact ⟨⟨hp.1.1, hexp _ (by linarith)⟩, fun u hu =>
          (hval u.1 hu.1 u.2 (abs_lt.2 ⟨hu.2.1, hu.2.2⟩) p hp).1 (by linarith)⟩
      · refine ⟨⟨hp.1.1, hexp _ (by linarith)⟩, fun u hu => ?_⟩
        rw [mul_neg]
        exact (hval u.1 hu.1 u.2 (abs_lt.2 ⟨hu.2.1, hu.2.2⟩) p hp).2.1 hlt)
    (fun e => hF _) (fun _ _ => hZd) (fun c hc p hp hlt => by
      have hs : (holoMap (cornerMap c) p).1 ∈ Icc (0 : ℝ) 1 := by
        rw [holoMap_cornerMap_eq]
        exact cornerCoord_fst_mem (Punctured.add_vertical_mem_triangleStrip hc hp)
      refine ⟨⟨hs, hexp _ hlt.le⟩, fun u hu => ?_⟩
      rw [← hS] at hp
      obtain ⟨-, -, h₁, h₂⟩ := hval u.1 hu.1 u.2 (abs_lt.2 ⟨hu.2.1, hu.2.2⟩) p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · rw [← cornerCoordAt_eq, cornerCoordAt_zero] at hlt ⊢
        simp only [if_pos, hFdef]
        exact h₁ hlt
      · rw [← cornerCoordAt_eq] at hlt ⊢
        simp only [if_neg h0.ne', hFdef]
        exact h₂ hlt)
    (fun c _ => hF _) (fun p hp he => by
      rw [← hS] at hp
      obtain ⟨s, t⟩ := p
      have hst : ∀ Tk ∈ ({Ta, Tb, Tc, Td} : Set (Set (SymmetricProductSpace S d))), ∀ u ∈ U',
          ∀ q ∈ Tk, ∃ G, TorusChart.IsStraightening
            (fun _ => J u.1 (rectanglePoint h u.2 (s, t))) q Tk (TorusChart.coordIm d) G :=
        fun Tk hTk u hu q hq => hstr Tk hTk u.1 hu.1 _
          (rectanglePoint_mem h0 (abs_lt.2 ⟨hu.2.1, hu.2.2⟩) hp) q hq
      rcases he with he | he <;> obtain rfl : s = _ := he
      · obtain ⟨hne0, hneh⟩ := (mem_rectangleStrip.1 hp).2 rfl
        rcases lt_or_gt_of_ne hne0 with ht | ht
        · exact ⟨Tb, H.edge_lower t ht, hst Tb (by simp)⟩
        · rcases lt_or_gt_of_ne hneh with ht' | ht'
          · exact ⟨Tc, H.edge_middle t ht ht', hst Tc (by simp)⟩
          · exact ⟨Td, H.edge_upper t ht', hst Td (by simp)⟩
      · exact ⟨Ta, H.edge_one t, hst Ta (by simp)⟩)
  -- the band term
  set Zb : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ (Icc (h / 4) (h / 2) ∪ Icc (2 * h) (3 * h))
  refine hR₁.exists_congr_of_compact (b' := rectangleZero h Φ J) (K := Zb)
    (isCompact_Icc.prod (isCompact_Icc.union isCompact_Icc)) (fun p hp => ?_)
    (hR₁.contDiffOn_zero.add (hS ▸ H.contDiffOn_bandTerm)) fun p hp hn w _ => ?_
  · rw [← hS]
    refine mem_rectangleStrip.2 ⟨hp.1, fun _ => ?_⟩
    rcases hp.2 with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> constructor <;> intro e <;> linarith
  · rw [← hS] at hp
    have hd : deriv (rectangleBandWeight h) p.2 = 0 := by
      refine deriv_bandWeight_eq_zero h0 ?_
      by_contra hcon
      simp only [not_or, not_lt, mem_Ioo, not_and] at hcon
      refine hn ⟨hp.1.1, ?_⟩
      by_cases h2 : p.2 ≤ h / 2
      · exact Or.inl ⟨hcon.1, h2⟩
      · exact Or.inr ⟨hcon.2.2 (not_le.1 h2), hcon.2.1⟩
    simp only [rectangleZero, hd, mul_zero, zero_smul, add_zero]

/-- **Chart families along the rectangles of a multi-diagram give coefficients** for smooth
families of families over rectangles. -/
theorem MultiAnalyticData.hasRectangleCoefficients {N : ℕ} {D : MultiDiagram N}
    (Δ : MultiAnalyticData D) {i j l o : Fin N} (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o)
    (P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (σ : Fin 4 → ℝ → ℝ) :
    HasRectangleCoefficients (D.curve i) (D.curve j) (D.curve l) (D.curve o) Δ.nearDiagonal
      Δ.metric P σ := by
  intro x y z v h hh Φ Ψ V₀ W₀ ρ R H m U J hU hJ
  refine H.exists_isPuncturedCoeff hh hU hJ fun Tk hTk c hc p hp q hq => ?_
  have hP := (hJ.1 c hc).nearlySymmetric p hp
  rcases hTk with rfl | rfl | rfl | rfl
  · exact Δ.exists_straightening hij hjl hP (Or.inl rfl) hq
  · exact Δ.exists_straightening hij hjl hP (Or.inr (Or.inl rfl)) hq
  · exact Δ.exists_straightening hij hjl hP (Or.inr (Or.inr rfl)) hq
  · exact Δ.exists_straightening hjl hlo hP (Or.inr (Or.inr rfl)) hq

end FloerAnalysis
