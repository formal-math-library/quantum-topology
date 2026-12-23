/-
Finitely many directions give the curves of discs all values over a compact set.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.Proofs.CurveValue
import Canon.Lemmas.FloerAnalysis.GenericCurves.Proofs.Directions

/-!
# Finitely many directions for the values of curves

The solutions of the linearised equation of a disc without constant strands, with variations of the
parameter, take all values at each point of the strip.  Over a compact set of points finitely many
directions of the parameter are enough.

## Main results

* `FloerAnalysis.GenericCurves.IsMovingFamily.exists_finset_eventually_values`: near one point.
* `FloerAnalysis.GenericCurves.IsMovingFamily.exists_finset_values`: over a compact set.
-/

open Set Metric MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients Filter
open Complex.HadamardThreeLines FloerAnalysis.TR FarFloer SymmetricProductSpace
open scoped Manifold ContDiff ENNReal Topology

namespace FloerAnalysis.GenericCurves

variable {D : Based.BasedDiagram} {A : Based.AnalyticData D} {n : ℕ}
  {a b : Fin n → Circle → D.Surface} {φ : OpenPartialHomeomorph D.Surface ℂ}
  {w : crossings a b × ℤˣ × ℕ → ℝ} {Λ : ℂ → Parameters a b →L[ℝ] ℂ}
  {U : Set (Parameters a b)}
  {Θ : Parameters a b → SymmetricProductSpace D.Surface D.d
    ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯ SymmetricProductSpace D.Surface D.d}
  {G : Parameters a b → A.PathsOf} {c : Parameters a b}
  {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}

/-- The derivatives of the coordinates of a moved point in two charts differ by a linear map. -/
theorem IsMovingFamily.exists_fderiv_movedChart_eq (H : IsMovingFamily A φ Λ U Θ G)
    {x y : SymmetricProductSpace D.Surface D.d}
    (h : IsDiscChart (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x y Φ Ψ V W ρ R) (hc : c ∈ U)
    {ζ : ℂ} {v : Fin D.d → ℂ} (hV : ((ζ.re, ζ.im), v) ∈ V)
    {s₀ s₁ : SymmetricProductSpace D.Surface D.d}
    (h₀ : Θ c (Φ ((ζ.re, ζ.im), v)) ∈ (chartAt (Fin D.d → ℂ) s₀).source)
    (h₁ : Θ c (Φ ((ζ.re, ζ.im), v)) ∈ (chartAt (Fin D.d → ℂ) s₁).source) :
    ∃ C : (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ),
      fderiv ℝ (movedChart Θ Φ (chartAt (Fin D.d → ℂ) s₀) (c + ·)) (ζ, 0, v) =
        C.comp (fderiv ℝ (movedChart Θ Φ (chartAt (Fin D.d → ℂ) s₁) (c + ·)) (ζ, 0, v)) := by
  set κ₀ := chartAt (Fin D.d → ℂ) s₀
  set κ₁ := chartAt (Fin D.d → ℂ) s₁
  obtain ⟨hO, hsm⟩ := H.contDiffOn_movedChart h s₁ (τ := (c + ·)) (by fun_prop)
  have hmem : (ζ, (0 : Parameters a b), v) ∈ {z : ℂ × Parameters a b × (Fin D.d → ℂ) |
      (((z.1.re, z.1.im), z.2.2) ∈ V ∧ c + z.2.1 ∈ U) ∧
      Θ (c + z.2.1) (Φ ((z.1.re, z.1.im), z.2.2)) ∈ (chartAt (Fin D.d → ℂ) s₁).source} :=
    ⟨⟨hV, by simpa using hc⟩, by simpa using h₁⟩
  have h1 := ((hsm.contDiffAt (hO.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt
  have he : movedChart Θ Φ κ₁ (c + ·) (ζ, 0, v) = κ₁ (Θ c (Φ ((ζ.re, ζ.im), v))) := by
    simp only [movedChart, add_zero]
  have h2 : ContDiffAt ℝ ∞ (fun e => κ₀ (κ₁.symm e)) (movedChart Θ Φ κ₁ (c + ·) (ζ, 0, v)) := by
    rw [he]
    refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp _ ?_ (contMDiffOn_chart_symm.contMDiffAt
      (κ₁.open_target.mem_nhds (κ₁.map_source h₁))))
    rw [κ₁.left_inv h₁]
    exact contMDiffOn_chart.contMDiffAt (κ₀.open_source.mem_nhds h₀)
  refine ⟨_, (((h2.differentiableAt (by simp)).hasFDerivAt.comp _ h1).congr_of_eventuallyEq
    ?_).fderiv⟩
  filter_upwards [hO.mem_nhds hmem] with z hz
  exact (congrArg κ₀ (κ₁.left_inv hz.2)).symm

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {x y : D.Generator}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} {ξ : StripSections D.d p}

open Classical in
/-- **Near a point** of the strip the solutions in finitely many directions take all values. -/
theorem IsMovingFamily.exists_finset_eventually_values (H : IsMovingFamily A φ Λ U Θ G)
    (hΛ : IsMotionSum a b φ w Λ) (hφ : IsFlat a b φ) (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b) (hDa : ∀ i, D.lower i ∈ range a)
    (hDb : ∀ i, D.upper i ∈ range b) (hp : 2 < p) (hp' : p ≠ ⊤) (hc : c ∈ U)
    (hfin : {i | c i ≠ 0}.Finite) (hu : Based.TR.IsDisc A (G c) x y u)
    (hstrand : ∀ e ∈ points x.1, ∃ q ∈ strip, e ∉ points (stripForm u q))
    (h : IsDiscChart (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x.1 y.1 Φ Ψ V W ρ R)
    (hξ : IsSectionOf Φ ρ ξ u) {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ verticalStrip 0 1) :
    ∃ Ys : Finset (crossings a b × ℤˣ × ℕ), ∀ᶠ ζ in 𝓝 ζ₀, ∀ S : Submodule ℝ (Parameters a b),
      (∀ i ∈ Ys, lp.single 2 i 1 ∈ S) → ∀ v : Fin D.d → ℂ, ∃ e ∈ S, ∃ η : StripSections D.d p,
        fderiv ℝ (stripMap (chartLead Φ fun s : ℝ => (G (c + s • e)).1)
          (chartZero Φ fun s : ℝ => (G (c + s • e)).1)) (0, ξ) (1, η) = 0 ∧
        fderiv ℝ (movedChart Θ Φ (chartAt (Fin D.d → ℂ) (Θ c (stripForm u (ζ.re, ζ.im))))
          (c + ·)) (ζ, 0, CR.rep ξ (ζ.re, ζ.im)) (0, e, CR.rep η (ζ.re, ζ.im)) = v := by
  obtain ⟨K, hline, -⟩ := exists_parameterDerivative hp hp' h H.isOpen H.contDiffOn_coefficients hc
    hξ.1
  let B := Module.finBasis ℝ (Fin D.d → ℂ)
  choose e he η h0 hη using fun j => H.exists_variation_movedChart hΛ hφ ha hb hDa hDb hp hp' hc
    hfin hu hstrand h hξ (ζ₀ := ζ₀) ⟨hζ₀, mem_univ _⟩ (B j)
  simp only [Finsupp.mem_span_range_iff_exists_finsupp] at he
  choose k hk using he
  set s₀ := Θ c (stripForm u (ζ₀.re, ζ₀.im)) with hs₀
  -- the sections are continuous on the strip
  have hev : ∀ η : StripSections D.d p, ∀ ζ ∈ verticalStrip 0 1,
      stripEval hp hp' η (ζ.re, ζ.im) = CR.rep η (ζ.re, ζ.im) := fun η ζ hζ => by
    rw [stripEval_apply, stripClamp_of_mem ⟨⟨hζ.1.le, hζ.2.le⟩, mem_univ _⟩]
  have hval : ∀ ζ ∈ verticalStrip 0 1, Φ ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)) =
      stripForm u (ζ.re, ζ.im) := fun ζ hζ => (hξ.2 _ ⟨⟨hζ.1.le, hζ.2.le⟩, trivial⟩).symm
  have hV : ∀ ζ ∈ verticalStrip 0 1, ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)) ∈ V := fun ζ hζ =>
    h.rep_mem_source hξ ⟨⟨hζ.1.le, hζ.2.le⟩, trivial⟩
  obtain ⟨hO, hsm⟩ := H.contDiffOn_movedChart h s₀ (τ := (c + ·)) (by fun_prop)
  have hmem : (ζ₀, (0 : Parameters a b), stripEval hp hp' ξ (ζ₀.re, ζ₀.im)) ∈
      {z : ℂ × Parameters a b × (Fin D.d → ℂ) |
        (((z.1.re, z.1.im), z.2.2) ∈ V ∧ c + z.2.1 ∈ U) ∧
        Θ (c + z.2.1) (Φ ((z.1.re, z.1.im), z.2.2)) ∈ (chartAt (Fin D.d → ℂ) s₀).source} := by
    rw [hev _ _ hζ₀]
    refine ⟨⟨hV _ hζ₀, by simpa using hc⟩, ?_⟩
    simpa [hval _ hζ₀] using hs₀ ▸ mem_chart_source (Fin D.d → ℂ) s₀
  -- near the point the values of these solutions are independent in the chart at this point
  have hcont : ContinuousAt (fun ζ : ℂ => fun j => fderiv ℝ (movedChart Θ Φ
      (chartAt (Fin D.d → ℂ) s₀) (c + ·)) (ζ, 0, stripEval hp hp' ξ (ζ.re, ζ.im))
        (0, e j, stripEval hp hp' (η j) (ζ.re, ζ.im))) ζ₀ := by
    refine continuousAt_pi.2 fun j => ContinuousAt.clm_apply ?_ (by fun_prop)
    exact ((hsm.continuousOn_fderiv_of_isOpen hO (by simp)).continuousAt
      (hO.mem_nhds hmem)).comp (f := fun ζ : ℂ =>
        (ζ, (0 : Parameters a b), stripEval hp hp' ξ (ζ.re, ζ.im))) (by fun_prop)
  have hind : LinearIndependent ℝ fun j => fderiv ℝ (movedChart Θ Φ
      (chartAt (Fin D.d → ℂ) s₀) (c + ·)) (ζ₀, 0, stripEval hp hp' ξ (ζ₀.re, ζ₀.im))
        (0, e j, stripEval hp hp' (η j) (ζ₀.re, ζ₀.im)) := by
    simp only [hev _ _ hζ₀, hη]
    exact B.linearIndependent
  refine ⟨Finset.univ.biUnion fun j => (k j).support, ?_⟩
  filter_upwards [hcont.eventually (isOpen_setOfPred_linearIndependent.mem_nhds hind),
    (isOpen_Ioo.preimage Complex.continuous_re).mem_nhds hζ₀,
    ((H.continuousAt_curve hc u hζ₀).comp (f := fun ζ : ℂ => (c, u, ζ)) (by fun_prop)).eventually
      ((chartAt (Fin D.d → ℂ) s₀).open_source.mem_nhds (mem_chart_source _ s₀))]
    with ζ hζi hζ hζs S hS v
  have he : ∀ j, e j ∈ S := fun j => hk j ▸ Submodule.sum_mem _ fun a ha =>
    S.smul_mem _ (hS a (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, ha⟩))
  obtain ⟨C, hC⟩ := H.exists_fderiv_movedChart_eq h hc (hV ζ hζ) (s₀ := s₀)
    (s₁ := Θ c (stripForm u (ζ.re, ζ.im))) (by rw [hval ζ hζ]; exact hζs)
    (by rw [hval ζ hζ]; exact mem_chart_source _ _)
  simp only [hev _ _ hζ, hC] at hζi
  have hspan := (LinearIndependent.of_comp C.toLinearMap hζi).span_eq_top_of_card_eq_finrank'
    (by simp)
  obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
    (hspan ▸ Submodule.mem_top (x := v))
  refine ⟨∑ j, r j • e j, Submodule.sum_mem _ fun j _ => S.smul_mem _ (he j), ∑ j, r j • η j,
    ?_, ?_⟩
  · rw [hline, map_sum, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul, map_smul, ← smul_add, ← hline, h0, smul_zero]
  · have h1 : ((0 : ℂ), ∑ j, r j • e j, CR.rep (∑ j, r j • η j) (ζ.re, ζ.im)) =
        ∑ j, r j • ((0 : ℂ), e j, CR.rep (η j) (ζ.re, ζ.im)) := by
      simp only [← hev _ _ hζ, map_sum, map_smul]
      simp [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
    rw [h1, map_sum]
    exact Finset.sum_congr rfl fun j _ => map_smul _ _ _

open Classical in
/-- **Finitely many directions** for all points of a compact set. -/
theorem IsMovingFamily.exists_finset_values (H : IsMovingFamily A φ Λ U Θ G)
    (hΛ : IsMotionSum a b φ w Λ) (hφ : IsFlat a b φ) (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b) (hDa : ∀ i, D.lower i ∈ range a)
    (hDb : ∀ i, D.upper i ∈ range b) (hp : 2 < p) (hp' : p ≠ ⊤) (hc : c ∈ U)
    (hfin : {i | c i ≠ 0}.Finite) (hu : Based.TR.IsDisc A (G c) x y u)
    (hstrand : ∀ e ∈ points x.1, ∃ q ∈ strip, e ∉ points (stripForm u q))
    (h : IsDiscChart (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x.1 y.1 Φ Ψ V W ρ R)
    (hξ : IsSectionOf Φ ρ ξ u) {K : Set ℂ} (hK : IsCompact K) (hKs : K ⊆ verticalStrip 0 1) :
    ∃ Ys : Finset (crossings a b × ℤˣ × ℕ), ∀ {m : ℕ}
      (L : EuclideanSpace ℝ (Fin m) →L[ℝ] Parameters a b),
      (∀ i ∈ Ys, (lp.single 2 i 1 : Parameters a b) ∈ L.range) → ∀ ζ ∈ K, ∀ v : Fin D.d → ℂ,
        ∃ t η, fderiv ℝ (stripMap (chartLead Φ fun t => (G (c + L t)).1)
            (chartZero Φ fun t => (G (c + L t)).1)) (0, ξ) (t, η) = 0 ∧
          fderiv ℝ (movedChart Θ Φ (chartAt (Fin D.d → ℂ) (Θ c (stripForm u (ζ.re, ζ.im))))
            (c + ·)) (ζ, 0, CR.rep ξ (ζ.re, ζ.im)) (0, L t, CR.rep η (ζ.re, ζ.im)) = v := by
  obtain ⟨T, hline, hT⟩ := exists_parameterDerivative hp hp' h H.isOpen H.contDiffOn_coefficients hc
    hξ.1
  obtain ⟨Ys, hYs⟩ := hK.induction_on (p := fun K' => ∃ Ys : Finset (crossings a b × ℤˣ × ℕ),
    ∀ ζ ∈ K', ∀ S : Submodule ℝ (Parameters a b), (∀ i ∈ Ys, lp.single 2 i 1 ∈ S) →
      ∀ v : Fin D.d → ℂ, ∃ e ∈ S, ∃ η : StripSections D.d p,
        fderiv ℝ (stripMap (chartLead Φ fun s : ℝ => (G (c + s • e)).1)
          (chartZero Φ fun s : ℝ => (G (c + s • e)).1)) (0, ξ) (1, η) = 0 ∧
        fderiv ℝ (movedChart Θ Φ (chartAt (Fin D.d → ℂ) (Θ c (stripForm u (ζ.re, ζ.im))))
          (c + ·)) (ζ, 0, CR.rep ξ (ζ.re, ζ.im)) (0, e, CR.rep η (ζ.re, ζ.im)) = v)
    ⟨∅, fun ζ hζ => absurd hζ (notMem_empty ζ)⟩
    (fun K₁ K₂ hsub ⟨Ys, hYs⟩ => ⟨Ys, fun ζ hζ => hYs ζ (hsub hζ)⟩)
    (fun K₁ K₂ ⟨Ys, hYs⟩ ⟨Ys', hYs'⟩ => ⟨Ys ∪ Ys', fun ζ hζ S hS => hζ.elim
      (fun hζ => hYs ζ hζ S fun i hi => hS i (Finset.mem_union_left _ hi))
      fun hζ => hYs' ζ hζ S fun i hi => hS i (Finset.mem_union_right _ hi)⟩)
    fun ζ₀ hζ₀ => by
      obtain ⟨Ys, hYs⟩ := H.exists_finset_eventually_values hΛ hφ ha hb hDa hDb hp hp' hc hfin hu
        hstrand h hξ (hKs hζ₀)
      exact ⟨_, mem_nhdsWithin_of_mem_nhds hYs, Ys, fun ζ hζ => hζ⟩
  refine ⟨Ys, fun L hL ζ hζ v => ?_⟩
  obtain ⟨_, ⟨t, rfl⟩, η, h0, hη⟩ := hYs ζ hζ L.range hL v
  exact ⟨t, η, (hT L t η).trans ((hline _ η).symm.trans h0), hη⟩

end FloerAnalysis.GenericCurves
