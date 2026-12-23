/-
The coordinates of the curves of discs in a chart of the symmetric product.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.CircleValue
import Canon.Lemmas.FloerAnalysis.GenericCurves.MovedCurve
import Canon.Lemmas.FloerAnalysis.GenericCurves.Proofs.Values

/-!
# Coordinates of the curves of discs

Discs near a given one are sections of a chart family.  The circles of the diagram are moved with a
parameter; the moved discs are holomorphic curves in the symmetric product, with coordinates in one
of its charts.

## Main definitions

* `FloerAnalysis.GenericCurves.movedChart`: the coordinates of the moved points.

## Main results

* `FloerAnalysis.GenericCurves.IsMovingFamily.exists_variation_movedChart`: variations of the disc
  and the parameter have all values in these coordinates.
* `FloerAnalysis.GenericCurves.IsMovingFamily.circleValue_movedChart`: the coordinates of the curve
  are given by Cauchy's integral.
-/

open Set Metric MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients Filter
open Complex.HadamardThreeLines FloerAnalysis.TR FarFloer SymmetricProductSpace
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace FloerAnalysis.GenericCurves

variable {D : Based.BasedDiagram} {A : Based.AnalyticData D} {n : ℕ}
  {a b : Fin n → Circle → D.Surface} {φ : OpenPartialHomeomorph D.Surface ℂ}
  {w : crossings a b × ℤˣ × ℕ → ℝ} {Λ : ℂ → Parameters a b →L[ℝ] ℂ}
  {U : Set (Parameters a b)}
  {Θ : Parameters a b → SymmetricProductSpace D.Surface D.d
    ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯ SymmetricProductSpace D.Surface D.d}
  {G : Parameters a b → A.PathsOf}

/-- The coordinate `κ` of a point of the chart family, moved by the parameter `τ t`. -/
def movedChart {Q : Type*} (Θ : Parameters a b → SymmetricProductSpace D.Surface D.d
      ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯ SymmetricProductSpace D.Surface D.d)
    (Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d)
    (κ : SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ) (τ : Q → Parameters a b)
    (z : ℂ × Q × (Fin D.d → ℂ)) : Fin D.d → ℂ :=
  κ (Θ (τ z.2.1) (Φ ((z.1.re, z.1.im), z.2.2)))

section Chart

variable {x y : SymmetricProductSpace D.Surface D.d} {c : Parameters a b}
  {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}

/-- The moved points of the chart family are smooth in the parameter. -/
theorem IsMovingFamily.contMDiffOn_moved (H : IsMovingFamily A φ Λ U Θ G)
    (h : IsDiscChart (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x y Φ Ψ V W ρ R) {Q : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {τ : Q → Parameters a b} (hτ : ContDiff ℝ ∞ τ) :
    let O := {z : ℂ × Q × (Fin D.d → ℂ) | ((z.1.re, z.1.im), z.2.2) ∈ V ∧ τ z.2.1 ∈ U}
    IsOpen O ∧ ContMDiffOn 𝓘(ℝ, ℂ × Q × (Fin D.d → ℂ)) 𝓘(ℝ, Fin D.d → ℂ) ∞
      (fun z : ℂ × Q × (Fin D.d → ℂ) => Θ (τ z.2.1) (Φ ((z.1.re, z.1.im), z.2.2))) O := by
  intro O
  have h1 : ContDiff ℝ ∞ fun z : ℂ × Q × (Fin D.d → ℂ) => ((z.1.re, z.1.im), z.2.2) :=
    (Complex.equivRealProdCLM.contDiff.comp contDiff_fst).prodMk (contDiff_snd.comp contDiff_snd)
  have h2 : ContDiff ℝ ∞ fun z : ℂ × Q × (Fin D.d → ℂ) => τ z.2.1 :=
    hτ.comp (contDiff_fst.comp contDiff_snd)
  have h3 : ContMDiffOn 𝓘(ℝ, ℂ × Q × (Fin D.d → ℂ)) 𝓘(ℝ, Fin D.d → ℂ) ∞
      (fun z : ℂ × Q × (Fin D.d → ℂ) => Φ ((z.1.re, z.1.im), z.2.2)) O :=
    h.contMDiffOn.comp h1.contMDiff.contMDiffOn fun z hz => hz.1
  exact ⟨(h.isOpen_source.preimage h1.continuous).inter (H.isOpen.preimage h2.continuous),
    H.contMDiffOn.comp (h2.contMDiff.contMDiffOn.prodMk h3) fun z hz => ⟨hz.2, mem_univ _⟩⟩

/-- So are their coordinates. -/
theorem IsMovingFamily.contDiffOn_movedChart (H : IsMovingFamily A φ Λ U Θ G)
    (h : IsDiscChart (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x y Φ Ψ V W ρ R)
    (s₀ : SymmetricProductSpace D.Surface D.d) {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {τ : Q → Parameters a b} (hτ : ContDiff ℝ ∞ τ) :
    let O := {z : ℂ × Q × (Fin D.d → ℂ) | (((z.1.re, z.1.im), z.2.2) ∈ V ∧ τ z.2.1 ∈ U) ∧
      Θ (τ z.2.1) (Φ ((z.1.re, z.1.im), z.2.2)) ∈ (chartAt (Fin D.d → ℂ) s₀).source}
    IsOpen O ∧ ContDiffOn ℝ ∞ (movedChart Θ Φ (chartAt (Fin D.d → ℂ) s₀) τ) O := by
  intro O
  obtain ⟨h1, h2⟩ := H.contMDiffOn_moved h hτ
  exact ⟨h2.continuousOn.isOpen_inter_preimage h1 (chartAt (Fin D.d → ℂ) s₀).open_source,
    contMDiffOn_iff_contDiffOn.1 (contMDiffOn_chart.comp (h2.mono fun z hz => hz.1)
      fun z hz => hz.2)⟩

end Chart

open Classical in
/-- **Variations take all values** in a chart of the symmetric product. -/
theorem IsMovingFamily.exists_variation_movedChart (H : IsMovingFamily A φ Λ U Θ G)
    (hΛ : IsMotionSum a b φ w Λ) (hφ : IsFlat a b φ) (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b) (hDa : ∀ i, D.lower i ∈ range a)
    (hDb : ∀ i, D.upper i ∈ range b) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    {c : Parameters a b} (hc : c ∈ U) (hfin : {i | c i ≠ 0}.Finite) {x y : D.Generator}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : Based.TR.IsDisc A (G c) x y u)
    (hstrand : ∀ e ∈ points x.1, ∃ q ∈ strip, e ∉ points (stripForm u q))
    {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
    {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}
    (h : IsDiscChart (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x.1 y.1 Φ Ψ V W ρ R)
    {ξ : StripSections D.d p} (hξ : IsSectionOf Φ ρ ξ u) {ζ₀ : ℂ}
    (hζ₀ : (ζ₀.re, ζ₀.im) ∈ openStrip) (v : Fin D.d → ℂ) :
    ∃ e ∈ Submodule.span ℝ (range fun i => (lp.single 2 i 1 : Parameters a b)),
      ∃ η : StripSections D.d p,
        fderiv ℝ (stripMap (chartLead Φ fun s : ℝ => (G (c + s • e)).1)
          (chartZero Φ fun s : ℝ => (G (c + s • e)).1)) (0, ξ) (1, η) = 0 ∧
        fderiv ℝ (movedChart Θ Φ (chartAt (Fin D.d → ℂ) (Θ c (stripForm u (ζ₀.re, ζ₀.im))))
          (c + ·)) (ζ₀, 0, CR.rep ξ (ζ₀.re, ζ₀.im)) (0, e, CR.rep η (ζ₀.re, ζ₀.im)) = v := by
  set q₀ := (ζ₀.re, ζ₀.im)
  have hq₀ := openStrip_subset_strip hζ₀
  set s₀ := Θ c (stripForm u q₀) with hs₀
  have hs : stripForm u q₀ = Φ (q₀, CR.rep ξ q₀) := hξ.2 q₀ hq₀
  have hV : (q₀, CR.rep ξ q₀) ∈ V := h.rep_mem_source hξ hq₀
  obtain ⟨hO, hsm⟩ := H.contDiffOn_movedChart h s₀ (τ := (c + ·)) (by fun_prop)
  have hmem : (ζ₀, (0 : Parameters a b), CR.rep ξ q₀) ∈ {z : ℂ × Parameters a b × (Fin D.d → ℂ) |
      (((z.1.re, z.1.im), z.2.2) ∈ V ∧ c + z.2.1 ∈ U) ∧
      Θ (c + z.2.1) (Φ ((z.1.re, z.1.im), z.2.2)) ∈ (chartAt (Fin D.d → ℂ) s₀).source} := by
    refine ⟨⟨hV, by simpa using hc⟩, ?_⟩
    show Θ (c + 0) (Φ (q₀, CR.rep ξ q₀)) ∈ _
    rw [add_zero, ← hs]
    exact mem_chart_source _ _
  have hg := ((hsm.contDiffAt (hO.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt
  set g := movedChart Θ Φ (chartAt (Fin D.d → ℂ) s₀) (c + ·)
  have hW : (q₀, (Θ c).symm s₀) ∈ W := by
    rw [hs₀, (Θ c).symm_apply_apply, hs]
    exact (h.left_inv _ hV).1
  -- all values of the derivative in the section
  obtain ⟨v', hv'⟩ : ∃ v', fderiv ℝ g (ζ₀, 0, CR.rep ξ q₀) (0, 0, v') = v := by
    set κ := chartAt (Fin D.d → ℂ) s₀
    have h2 : κ.symm (κ s₀) = s₀ := κ.left_inv (mem_chart_source _ _)
    have h1 : ContMDiffAt 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, Fin D.d → ℂ) ∞ (fun e => (Θ c).symm (κ.symm e))
        (κ s₀) :=
      (Θ c).symm.contMDiff.contMDiffAt.comp _ (contMDiffOn_chart_symm.contMDiffAt
        (κ.open_target.mem_nhds (mem_chart_target _ _)))
    have h3 : ContDiffAt ℝ ∞ (fun e => Ψ (q₀, (Θ c).symm (κ.symm e))) (κ s₀) :=
      contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (κ s₀) (h.contMDiffOn_inverse.contMDiffAt
        (h.isOpen_target.mem_nhds (by rwa [h2]))) (contMDiffAt_const.prodMk h1))
    have h4 : Ψ (q₀, (Θ c).symm (κ.symm (κ s₀))) = CR.rep ξ q₀ := by
      rw [h2, hs₀, (Θ c).symm_apply_apply, hs]
      exact (h.left_inv _ hV).2
    have h5 : HasFDerivAt g (fderiv ℝ g (ζ₀, 0, CR.rep ξ q₀))
        (ζ₀, 0, Ψ (q₀, (Θ c).symm (κ.symm (κ s₀)))) := by rwa [h4]
    have h5 := h5.comp (κ s₀) ((hasFDerivAt_prodMk_right ζ₀ _).comp _
      ((hasFDerivAt_prodMk_right (0 : Parameters a b) _).comp _
        (h3.differentiableAt (by simp)).hasFDerivAt))
    have h6 : ∀ᶠ e in 𝓝 (κ s₀), g (ζ₀, 0, Ψ (q₀, (Θ c).symm (κ.symm e))) = e := by
      filter_upwards [κ.open_target.mem_nhds (mem_chart_target _ _),
        (continuousAt_const.prodMk h1.continuousAt).eventually
          (h.isOpen_target.mem_nhds (x := (q₀, (Θ c).symm (κ.symm (κ s₀)))) (by rwa [h2]))]
        with e he heW
      show κ (Θ (c + 0) (Φ (q₀, Ψ (q₀, (Θ c).symm (κ.symm e))))) = e
      rw [add_zero, (h.right_inv _ heW).2, (Θ c).apply_symm_apply, κ.right_inv he]
    exact ⟨_, DFunLike.congr_fun (h5.unique ((hasFDerivAt_id _).congr_of_eventuallyEq h6)) v⟩
  obtain ⟨e, he, η, h0, hη⟩ := H.exists_variation hΛ hφ ha hb hDa hDb hp hp' hc hfin hu hstrand h hξ
    hζ₀ v'
  refine ⟨e, he, η, h0, ?_⟩
  have h1 := H.hasDerivAt_movedCoordinate hc h hV e (CR.rep η q₀)
  rw [hη] at h1
  have h2 : HasDerivAt (fun r : ℝ => (ζ₀, r • e, CR.rep ξ q₀ + r • CR.rep η q₀))
      (0, e, CR.rep η q₀) 0 :=
    (hasDerivAt_const (0 : ℝ) ζ₀).prodMk ((by simpa using (hasDerivAt_id (0 : ℝ)).smul_const e :
      HasDerivAt (fun r : ℝ => r • e) e 0).prodMk
        (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (CR.rep η q₀)).const_add (CR.rep ξ q₀)))
  have h3 := hg.comp_hasDerivAt_of_eq (0 : ℝ) h2 (by simp)
  have h4 : movedCoordinate Θ Φ Ψ c (q₀, (0 : ℝ) • e, CR.rep ξ q₀ + (0 : ℝ) • CR.rep η q₀) =
      CR.rep ξ q₀ := by
    simp only [zero_smul, add_zero, movedCoordinate, (Θ c).symm_apply_apply]
    exact (h.left_inv _ hV).2
  have h5 := hg.comp_hasDerivAt_of_eq (0 : ℝ) ((hasDerivAt_const (0 : ℝ) ζ₀).prodMk
    ((hasDerivAt_const (0 : ℝ) (0 : Parameters a b)).prodMk h1)) (by rw [h4])
  obtain ⟨hO', hsm'⟩ := H.contMDiffOn_moved h (τ := (c + ·)) (by fun_prop)
  have h6 := ((hsm'.continuousOn.continuousAt (hO'.mem_nhds hmem.1)).comp_of_eq h2.continuousAt
    (by simp)).eventually_mem (((Θ c).symm.continuous.continuousAt.preimage_mem_nhds
      ((by fun_prop : Continuous (q₀, ·)).continuousAt.preimage_mem_nhds
        (h.isOpen_target.mem_nhds (by
          simpa only [Function.comp_apply, zero_smul, add_zero, hs, s₀] using hW)))))
  refine (h3.unique (h5.congr_of_eventuallyEq ?_)).trans hv'
  filter_upwards [h6] with r hr
  set s := Θ (c + r • e) (Φ (q₀, CR.rep ξ q₀ + r • CR.rep η q₀)) with hsr
  have h7 : Φ (q₀, Ψ (q₀, (Θ c).symm s)) = (Θ c).symm s := (h.right_inv _ hr).2
  show chartAt (Fin D.d → ℂ) s₀ s =
    chartAt (Fin D.d → ℂ) s₀ (Θ (c + 0) (Φ (q₀, Ψ (q₀, (Θ c).symm s))))
  rw [add_zero, h7, (Θ c).apply_symm_apply]

section Circle

variable {x y : SymmetricProductSpace D.Surface D.d}
  {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The coordinates of the curves of discs are given by Cauchy's integral. -/
theorem IsMovingFamily.circleValue_movedChart (H : IsMovingFamily A φ Λ U Θ G) {Q : Type}
    {τ : Q → Parameters a b} {t : Q} (ht : τ t ∈ U)
    {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hv : IsHolomorphicDisk 𝓘(ℝ, Fin D.d → ℂ) (G (τ t)).1 v) {ξ : StripSections D.d p}
    (hξ : ∀ q ∈ strip, stripForm v q = Φ (q, CR.rep ξ q)) {s₀ : SymmetricProductSpace D.Surface D.d}
    {ζ₀ : ℂ} {r : ℝ} (hr : closedBall ζ₀ r ⊆ verticalStrip 0 1)
    (hs : ∀ w ∈ closedBall ζ₀ r,
      Θ (τ t) (stripForm v (w.re, w.im)) ∈ (chartAt (Fin D.d → ℂ) s₀).source) {ζ : ℂ}
    (hζ : ζ ∈ ball ζ₀ r) :
    circleValue (movedChart Θ Φ (chartAt (Fin D.d → ℂ) s₀) τ) ζ₀ r (t, ξ, ζ) =
      chartAt (Fin D.d → ℂ) s₀ (Θ (τ t) (stripForm v (ζ.re, ζ.im))) := by
  have hstrip : ∀ w ∈ closedBall ζ₀ r, (w.re, w.im) ∈ strip := fun w hw =>
    ⟨⟨(hr hw).1.le, (hr hw).2.le⟩, mem_univ _⟩
  have he : ∀ w ∈ closedBall ζ₀ r, movedChart Θ Φ (chartAt (Fin D.d → ℂ) s₀) τ
      (w, t, CR.rep ξ (w.re, w.im)) =
        chartAt (Fin D.d → ℂ) s₀ (Θ (τ t) (stripForm v (w.re, w.im))) :=
    fun w hw => by rw [hξ _ (hstrip w hw)]; rfl
  have hd : DifferentiableOn ℂ (fun w : ℂ =>
      chartAt (Fin D.d → ℂ) s₀ (Θ (τ t) (stripForm v (w.re, w.im)))) (closedBall ζ₀ r) :=
    fun w hw => (mdifferentiableAt_iff_differentiableAt.1 ((mdifferentiableAt_atlas
      (I := 𝓘(ℂ, Fin D.d → ℂ)) (chart_mem_atlas (Fin D.d → ℂ) s₀) (hs w hw)).comp w
        ((H.contMDiffAt_curve ht hv (hr hw)).mdifferentiableAt (by simp)))).differentiableWithinAt
  refine (circleValue_eq ?_ hζ).trans (he ζ (ball_subset_closedBall hζ))
  exact (hd.congr he).diffContOnCl_ball subset_rfl

end Circle

end FloerAnalysis.GenericCurves
