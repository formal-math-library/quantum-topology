/-
The equation of discs together with coordinates of their curves.
-/
import Canon.Lemmas.FloerApplications.Based.GLUA.RegularKernel
import Canon.Lemmas.FloerAnalysis.GenericCurves.Proofs.CurveValue

/-!
# The equation of discs with coordinates of their curves

A function of the coordinates of the curve of a disc at a moving point, and of a further variable,
is added to the equation of the disc.

## Main definitions

* `FloerAnalysis.GenericCurves.curveMap`: the joint map.
* `FloerAnalysis.GenericCurves.curveDomain`: its domain.

## Main results

* `FloerAnalysis.GenericCurves.IsMovingFamily.contDiffOn_curveMap`: it is smooth.
* `FloerAnalysis.GenericCurves.IsMovingFamily.surjective_fderiv_curveMap`: it is onto where the
  variations of the disc take all values.
* `FloerAnalysis.GenericCurves.IsMovingFamily.finrank_le_one_add`: where it is onto without the
  parameters, the function has large rank along the curve of a disc of index one.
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

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {Q : Type} {M F : Type*}

/-- The equation of the discs with the parameters `τ t`, and a function `f` of the coordinates of
their curves at a point and of a further variable. -/
def curveMap (Θ : Parameters a b → SymmetricProductSpace D.Surface D.d
      ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯ SymmetricProductSpace D.Surface D.d)
    (G : Parameters a b → A.PathsOf)
    (Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d)
    (κ : SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ) (ζ₀ : ℂ) (r : ℝ)
    (f : (Fin D.d → ℂ) × M → F) (τ : Q → Parameters a b) (z : Q × StripSections D.d p × ℂ × M) :
    Lp (Fin D.d → ℂ) p (volume.restrict strip) × F :=
  (stripMap (chartLead Φ fun t => (G (τ t)).1) (chartZero Φ fun t => (G (τ t)).1) (z.1, z.2.1),
    f (circleValue (movedChart Θ Φ κ τ) ζ₀ r (z.1, z.2.1, z.2.2.1), z.2.2.2))

/-- The domain on which it is smooth: the coordinates of the section are in the chart family, its
moved values over the disc of radius `r` about `ζ₀` in the chart at `s₀`, and the coordinates of the
curve in `N`. -/
def curveDomain (Θ : Parameters a b → SymmetricProductSpace D.Surface D.d
      ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯ SymmetricProductSpace D.Surface D.d)
    (U : Set (Parameters a b)) (Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d)
    (V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))) (ρ : ℝ) (s₀ : SymmetricProductSpace D.Surface D.d) (ζ₀ : ℂ)
    (r : ℝ) (N : Set ((Fin D.d → ℂ) × M)) (τ : Q → Parameters a b) :
    Set (Q × StripSections D.d p × ℂ × M) :=
  {z | (z.1, z.2.1) ∈ stripDomain (τ ⁻¹' U) ρ ∧ (z.2.2.1 ∈ ball ζ₀ r ∧
    ∀ w ∈ closedBall ζ₀ r, (((w.re, w.im), CR.rep z.2.1 (w.re, w.im)) ∈ V ∧ τ z.1 ∈ U) ∧
      Θ (τ z.1) (Φ ((w.re, w.im), CR.rep z.2.1 (w.re, w.im))) ∈
        (chartAt (Fin D.d → ℂ) s₀).source) ∧
    (circleValue (movedChart Θ Φ (chartAt (Fin D.d → ℂ) s₀) τ) ζ₀ r (z.1, z.2.1, z.2.2.1),
      z.2.2.2) ∈ N}

variable {x y : D.Generator} {c : Parameters a b}
  {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}

/-- At the zeros of the equation Cauchy's integral is the coordinate of the curve. -/
theorem IsMovingFamily.circleValue_eq_of_zero (H : IsMovingFamily A φ Λ U Θ G) (hp : 2 < p)
    (hp' : p ≠ ⊤)
    (h : IsDiscChart (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x.1 y.1 Φ Ψ V W ρ R)
    {s₀ : SymmetricProductSpace D.Surface D.d} {ζ₀ : ℂ} {r : ℝ}
    (hr' : closedBall ζ₀ r ⊆ verticalStrip 0 1)
    {N : Set ((Fin D.d → ℂ) × M)} {τ : Q → Parameters a b}
    {z : Q × StripSections D.d p × ℂ × M} (hz : z ∈ curveDomain Θ U Φ V ρ s₀ ζ₀ r N τ)
    (h0 : stripMap (chartLead Φ fun t => (G (τ t)).1) (chartZero Φ fun t => (G (τ t)).1)
      (z.1, z.2.1) = 0) :
    circleValue (movedChart Θ Φ (chartAt (Fin D.d → ℂ) s₀) τ) ζ₀ r (z.1, z.2.1, z.2.2.1) =
      movedChart Θ Φ (chartAt (Fin D.d → ℂ) s₀) τ
        (z.2.2.1, z.1, CR.rep z.2.1 (z.2.2.1.re, z.2.2.1.im)) := by
  obtain ⟨v, -, hv, hvξ⟩ := exists_disc_of_stripMap_eq_zero (J := fun t => (G (τ t)).1) hp hp' h
    (G (τ z.1)).2.1 x.2 y.2 hz.1.2 h0
  have hstrip : ∀ w ∈ closedBall ζ₀ r, (w.re, w.im) ∈ strip := fun w hw =>
    ⟨⟨(hr' hw).1.le, (hr' hw).2.le⟩, trivial⟩
  have h1 := H.circleValue_movedChart hz.1.1 hv hvξ.2 hr' (s₀ := s₀)
    (fun w hw => by rw [hvξ.2 _ (hstrip w hw)]; exact (hz.2.1.2 w hw).2) hz.2.1.1
  rwa [hvξ.2 _ (hstrip _ (ball_subset_closedBall hz.2.1.1))] at h1

variable [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] [NormedAddCommGroup M]
  [NormedSpace ℝ M] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The joint map is smooth. -/
theorem IsMovingFamily.contDiffOn_curveMap (H : IsMovingFamily A φ Λ U Θ G) (hp : 2 < p)
    (hp' : p ≠ ⊤)
    (h : IsDiscChart (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x.1 y.1 Φ Ψ V W ρ R)
    (s₀ : SymmetricProductSpace D.Surface D.d) {ζ₀ : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hr' : closedBall ζ₀ r ⊆ verticalStrip 0 1)
    {f : (Fin D.d → ℂ) × M → F} {N : Set ((Fin D.d → ℂ) × M)} (hN : IsOpen N)
    (hf : ContDiffOn ℝ ∞ f N) (L : Q →L[ℝ] Parameters a b) :
    IsOpen (curveDomain (p := p) Θ U Φ V ρ s₀ ζ₀ r N fun t => c + L t) ∧ ContDiffOn ℝ ∞
      (curveMap Θ G Φ (chartAt (Fin D.d → ℂ) s₀) ζ₀ r f fun t => c + L t)
      (curveDomain (p := p) Θ U Φ V ρ s₀ ζ₀ r N fun t => c + L t) := by
  set O := curveDomain (p := p) Θ U Φ V ρ s₀ ζ₀ r N fun t => c + L t
  have hs := isStripCoeff_comp h H.isOpen H.contDiffOn_coefficients c L
  have h1 := contDiffOn_stripMap (p := p) hp hp' hs
  have h2 := isOpen_stripDomain (d := D.d) (p := p) hp hp' hs.isOpen ρ
  obtain ⟨h3, h4⟩ := H.contDiffOn_movedChart h s₀ (τ := fun t => c + L t) (by fun_prop)
  obtain ⟨h5, h6⟩ := contDiffOn_circleValue (p := p) hp hp' h3 h4 hr
    fun w hw => ⟨(hr' hw).1.le, (hr' hw).2.le⟩
  have hπ : ContDiff ℝ ∞ fun z : Q × StripSections D.d p × ℂ × M => (z.1, z.2.1, z.2.2.1) := by
    fun_prop
  have hπ' : ContDiff ℝ ∞ fun z : Q × StripSections D.d p × ℂ × M => (z.1, z.2.1) := by fun_prop
  have h7 := (h6.comp hπ.contDiffOn (mapsTo_preimage _ _)).prodMk
    (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffOn
  have h8 := (h2.preimage hπ'.continuous).inter
    (h7.continuousOn.isOpen_inter_preimage (h5.preimage hπ.continuous) hN)
  have h9 : ContDiffOn ℝ ∞ (fun z : Q × StripSections D.d p × ℂ × M => stripMap
      (chartLead Φ fun t => (G (c + L t)).1) (chartZero Φ fun t => (G (c + L t)).1)
      (z.1, z.2.1)) O :=
    h1.comp hπ'.contDiffOn fun z hz => hz.1
  exact ⟨h8, h9.prodMk (hf.comp (h7.mono fun z (hz : z ∈ O) => hz.2.1) fun z hz => hz.2.2)⟩

omit [FiniteDimensional ℝ Q] in
/-- The derivative of the coordinates of the curve at one point. -/
theorem IsMovingFamily.hasFDerivAt_movedChart (H : IsMovingFamily A φ Λ U Θ G) (hp : 2 < p)
    (hp' : p ≠ ⊤)
    (h : IsDiscChart (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x.1 y.1 Φ Ψ V W ρ R)
    {s₀ : SymmetricProductSpace D.Surface D.d} {ζ₀ : ℂ}
    (hζ₀ : ζ₀ ∈ verticalStrip 0 1) (L : Q →L[ℝ] Parameters a b)
    {ξ : StripSections D.d p} (hV : ((ζ₀.re, ζ₀.im), CR.rep ξ (ζ₀.re, ζ₀.im)) ∈ V) (hc : c ∈ U)
    (hs : Θ c (Φ ((ζ₀.re, ζ₀.im), CR.rep ξ (ζ₀.re, ζ₀.im))) ∈ (chartAt (Fin D.d → ℂ) s₀).source) :
    ∃ m : Q × StripSections D.d p →L[ℝ] (Fin D.d → ℂ),
      HasFDerivAt (fun z : Q × StripSections D.d p => movedChart Θ Φ (chartAt (Fin D.d → ℂ) s₀)
        (fun t => c + L t) (ζ₀, z.1, CR.rep z.2 (ζ₀.re, ζ₀.im))) m (0, ξ) ∧
      ∀ t η, m (t, η) = fderiv ℝ (movedChart Θ Φ (chartAt (Fin D.d → ℂ) s₀) (c + ·))
        (ζ₀, 0, CR.rep ξ (ζ₀.re, ζ₀.im)) (0, L t, CR.rep η (ζ₀.re, ζ₀.im)) := by
  set q₀ := (ζ₀.re, ζ₀.im)
  let ev : StripSections D.d p →L[ℝ] (Fin D.d → ℂ) :=
    (BoundedContinuousFunction.evalCLM ℝ q₀).comp (stripEval hp hp')
  have hev : ∀ η, ev η = CR.rep η q₀ := fun η => by
    show stripEval hp hp' η q₀ = _
    rw [stripEval_apply, stripClamp_of_mem ⟨⟨hζ₀.1.le, hζ₀.2.le⟩, mem_univ _⟩]
  simp only [← hev] at hV hs ⊢
  obtain ⟨hO, hsm⟩ := H.contDiffOn_movedChart h s₀ (τ := (c + ·)) (by fun_prop)
  have hm := ((hsm.contDiffAt (hO.mem_nhds (x := (ζ₀, L (0 : Q), ev ξ)) (by
    rw [map_zero]
    exact ⟨⟨hV, by simpa using hc⟩, by simpa using hs⟩))).differentiableAt (by simp)).hasFDerivAt
  have h1 := hm.comp ((0 : Q), ξ) ((hasFDerivAt_const ζ₀ _).prodMk
    ((L.hasFDerivAt.comp _ hasFDerivAt_fst).prodMk (ev.hasFDerivAt.comp _ hasFDerivAt_snd)))
  exact ⟨_, h1, fun t η => by rw [map_zero]; rfl⟩

/-- If the equation is onto and its solutions have all values at a point, then it is onto together
with any coordinates of the curve at this point. -/
theorem IsMovingFamily.surjective_fderiv_curveMap (H : IsMovingFamily A φ Λ U Θ G) (hp : 2 < p)
    (hp' : p ≠ ⊤)
    (h : IsDiscChart (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x.1 y.1 Φ Ψ V W ρ R)
    {s₀ : SymmetricProductSpace D.Surface D.d} {ζ₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hr' : closedBall ζ₀ r ⊆ verticalStrip 0 1)
    {f : (Fin D.d → ℂ) × M → F} {N : Set ((Fin D.d → ℂ) × M)} (hN : IsOpen N)
    (hf : ContDiffOn ℝ ∞ f N) {x₀ : M} (L : Q →L[ℝ] Parameters a b) {ξ : StripSections D.d p}
    (hmem : ((0 : Q), ξ, ζ₀, x₀) ∈ curveDomain Θ U Φ V ρ s₀ ζ₀ r N fun t => c + L t)
    (h0 : stripMap (chartLead Φ fun t => (G (c + L t)).1) (chartZero Φ fun t => (G (c + L t)).1)
      (0, ξ) = 0) (hfin : FiniteDimensional ℝ (linearisation Φ (G c).1 ξ).ker)
    {e₀ : Fin D.d → ℂ} (he₀ : e₀ = movedChart Θ Φ (chartAt (Fin D.d → ℂ) s₀) (c + ·)
      (ζ₀, 0, CR.rep ξ (ζ₀.re, ζ₀.im)))
    (hsurj : Function.Surjective (fderiv ℝ (fun e => f (e, x₀)) e₀))
    (hdir : ∀ l v, ∃ t η, fderiv ℝ (stripMap (chartLead Φ fun t => (G (c + L t)).1)
      (chartZero Φ fun t => (G (c + L t)).1)) (0, ξ) (t, η) = l ∧
        fderiv ℝ (movedChart Θ Φ (chartAt (Fin D.d → ℂ) s₀) (c + ·))
          (ζ₀, 0, CR.rep ξ (ζ₀.re, ζ₀.im)) (0, L t, CR.rep η (ζ₀.re, ζ₀.im)) = v) :
    Function.Surjective (fderiv ℝ (curveMap Θ G Φ (chartAt (Fin D.d → ℂ) s₀) ζ₀ r f
      fun t => c + L t) (0, ξ, ζ₀, x₀)) := by
  have := completeSpace_stripBoundarySpace (V := Fin D.d → ℂ) hp hp'
    (fun _ => CR.realSubspace D.d) (fun _ => CR.realSubspace D.d)
  obtain ⟨hO, hsm⟩ := H.contDiffOn_curveMap (c := c) hp hp' h s₀ hr.le hr' hN hf L
  have hJ := ((hsm.contDiffAt (hO.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt
  -- the part with a fixed point and a fixed further variable
  have hι : HasFDerivAt (fun z : Q × StripSections D.d p => (z.1, z.2, ζ₀, x₀))
      ((ContinuousLinearMap.fst ℝ Q _).prod ((ContinuousLinearMap.snd ℝ Q _).prod 0)) (0, ξ) :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk (hasFDerivAt_const _ _))
  have hJι := hJ.comp ((0 : Q), ξ) hι
  have hs := isStripCoeff_comp h H.isOpen H.contDiffOn_coefficients c L
  have hS := ((contDiffOn_stripMap (p := p) hp hp' hs).contDiffAt
    ((isOpen_stripDomain hp hp' hs.isOpen ρ).mem_nhds hmem.1)).of_le (m := 1) (by simp)
  have h1 := (fderiv_stripMap_comp hp hp' h H.isOpen H.contDiffOn_coefficients c L hmem.1).2
  rw [map_zero, add_zero] at h1
  rw [← h1] at hfin
  have := finiteDimensional_ker_of_comp_inr (fderiv ℝ (stripMap (p := p)
    (chartLead Φ fun t => (G (c + L t)).1) (chartZero Φ fun t => (G (c + L t)).1)) (0, ξ))
  have hζ₀ := hmem.2.1.2 ζ₀ (mem_closedBall_self hr.le)
  simp only [map_zero, add_zero] at hζ₀
  obtain ⟨m, hm, hm'⟩ := H.hasFDerivAt_movedChart hp hp' h (hr' (mem_closedBall_self hr.le)) L
    hζ₀.1.1 hζ₀.1.2 hζ₀.2
  have he : movedChart Θ Φ (chartAt (Fin D.d → ℂ) s₀) (fun t => c + L t)
      (ζ₀, (0 : Q), CR.rep ξ (ζ₀.re, ζ₀.im)) = e₀ := by
    rw [he₀]
    simp only [movedChart, map_zero]
  have hcv := H.circleValue_eq_of_zero hp hp' h hr' hmem h0
  have key := exists_fderiv_eq_of_eventually_eq hS h0 (.of_finiteDimensional _)
    hJι.snd.differentiableAt hm.differentiableAt (f := fun e => f (e, x₀)) ?_ ?_ (by rwa [he])
    fun l v => ?_
  · rintro ⟨l, g⟩
    obtain ⟨⟨t, η⟩, h2, h3⟩ := key l g
    refine ⟨(t, η, 0, 0), Prod.ext ?_ ?_⟩
    · exact (DFunLike.congr_fun hJι.fst.fderiv (t, η)).symm.trans h2
    · exact (DFunLike.congr_fun hJι.snd.fderiv (t, η)).symm.trans h3
  · have h2 := hmem.2.2
    rw [hcv] at h2
    exact DifferentiableAt.comp (f := fun e => (e, x₀)) _
      ((hf.contDiffAt (hN.mem_nhds h2)).differentiableAt (by simp)) (by fun_prop)
  · filter_upwards [hι.continuousAt.eventually (hO.mem_nhds hmem)] with z hz hz0
    exact congrArg (fun e => f (e, x₀)) (H.circleValue_eq_of_zero hp hp' h hr' hz hz0)
  · obtain ⟨t, η, h2, h3⟩ := hdir l v
    exact ⟨(t, η), h2, by rw [hm.fderiv, hm', h3]⟩

/-- The paths of a moving family depend continuously on the parameter. -/
theorem IsMovingFamily.continuousOn (H : IsMovingFamily A φ Λ U Θ G) : ContinuousOn G U :=
  Topology.IsInducing.subtypeVal.continuousOn_iff.2
    (continuousOn_smoothFamily H.isOpen H.contDiffOn_coefficients)

omit [FiniteDimensional ℝ Q] in
/-- The discs near `v` for small parameters have sections near that of `v`. -/
theorem IsMovingFamily.eventually_exists_section (H : IsMovingFamily A φ Λ U Θ G) (hp : 2 < p)
    (hp' : p ≠ ⊤)
    (h : IsDiscChart (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x.1 y.1 Φ Ψ V W ρ R)
    (hc : c ∈ U) {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hv : Based.TR.IsDisc A (G c) x y v) {ξ : StripSections D.d p} (hξ : IsSectionOf Φ ρ ξ v)
    (L : Q →L[ℝ] Parameters a b) {O : Set (StripSections D.d p)} (hO : O ∈ 𝓝 ξ) :
    ∀ᶠ z : Q × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) in 𝓝 (0, v),
      Based.TR.IsDisc A (G (c + L z.1)) x y z.2 → ∃ η ∈ O, IsSectionOf Φ ρ η z.2 := by
  have h1 : Tendsto (fun z : Q × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) =>
      (G (c + L z.1), z.2)) (𝓝 (0, v)) (𝓝 (G c, v)) := by
    refine Tendsto.prodMk_nhds ?_ continuousAt_snd
    refine (H.continuousOn.continuousAt (H.isOpen.mem_nhds hc)).tendsto.comp ?_
    exact Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [h1.eventually (Based.TR.eventually_exists_section_mem h hp hp'
    (A.hasDiscIndex hp hp') hv hξ (fun J u hu => Based.TR.hasSmoothDiscs A x y J u hu) hO)]
    with z hz hd
  obtain ⟨⟨η, hη⟩, hall⟩ := hz hd
  exact ⟨η, hall η hη, hη⟩

/-- The derivative of the first part is that of the equation. -/
theorem IsMovingFamily.fst_fderiv_curveMap (H : IsMovingFamily A φ Λ U Θ G) (hp : 2 < p)
    (hp' : p ≠ ⊤)
    (h : IsDiscChart (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x.1 y.1 Φ Ψ V W ρ R)
    {s₀ : SymmetricProductSpace D.Surface D.d} {ζ₀ : ℂ} {r : ℝ}
    {f : (Fin D.d → ℂ) × M → F} {N : Set ((Fin D.d → ℂ) × M)} (L : Q →L[ℝ] Parameters a b)
    {z : Q × StripSections D.d p × ℂ × M}
    (hz : z ∈ curveDomain Θ U Φ V ρ s₀ ζ₀ r N fun t => c + L t)
    (hd : DifferentiableAt ℝ (curveMap Θ G Φ (chartAt (Fin D.d → ℂ) s₀) ζ₀ r f fun t => c + L t) z)
    (η : StripSections D.d p) (w : ℂ × M) :
    (fderiv ℝ (curveMap Θ G Φ (chartAt (Fin D.d → ℂ) s₀) ζ₀ r f fun t => c + L t) z (0, η, w)).1 =
      linearisation Φ (G (c + L z.1)).1 z.2.1 η := by
  obtain ⟨hS, hS'⟩ := fderiv_stripMap_comp hp hp' h H.isOpen H.contDiffOn_coefficients c L hz.1
  let π : Q × StripSections D.d p × ℂ × M →L[ℝ] Q × StripSections D.d p :=
    (ContinuousLinearMap.id ℝ Q).prodMap (ContinuousLinearMap.fst ℝ _ _)
  have h1 := hS.hasFDerivAt.comp z π.hasFDerivAt
  exact (DFunLike.congr_fun (hd.hasFDerivAt.fst.unique h1) (0, η, w)).trans
    (DFunLike.congr_fun hS' η)

/-- Where the equation of a disc of index one is onto together with coordinates of its curve at a
moving point, these have large rank in the point and the further variable. -/
theorem IsMovingFamily.finrank_le_one_add (H : IsMovingFamily A φ Λ U Θ G) (hp : 2 < p)
    (hp' : p ≠ ⊤)
    (h : IsDiscChart (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x.1 y.1 Φ Ψ V W ρ R)
    {s₀ : SymmetricProductSpace D.Surface D.d} {ζ₀ : ℂ} {r : ℝ}
    (hr' : closedBall ζ₀ r ⊆ verticalStrip 0 1)
    [FiniteDimensional ℝ F] {f : (Fin D.d → ℂ) × M → F} {N : Set ((Fin D.d → ℂ) × M)}
    (L : Q →L[ℝ] Parameters a b) {z : Q × StripSections D.d p × ℂ × M}
    (hz : z ∈ curveDomain Θ U Φ V ρ s₀ ζ₀ r N fun t => c + L t)
    (hd : DifferentiableAt ℝ (curveMap Θ G Φ (chartAt (Fin D.d → ℂ) s₀) ζ₀ r f fun t => c + L t) z)
    (hs : Function.Surjective ((fderiv ℝ (curveMap Θ G Φ (chartAt (Fin D.d → ℂ) s₀) ζ₀ r f
      fun t => c + L t) z).comp (ContinuousLinearMap.inr ℝ Q (StripSections D.d p × ℂ × M))))
    {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hv : Based.TR.IsDisc A (G (c + L z.1)) x y v) (hξ : IsSectionOf Φ ρ z.2.1 v)
    (hμ : HasMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) x.1 y.1 v 1) :
    Module.finrank ℝ F ≤ 1 + Module.finrank ℝ (fderiv ℝ (fun w : ℂ × M =>
      f (chartAt (Fin D.d → ℂ) s₀ (Θ (c + L z.1) (stripForm v (w.1.re, w.1.im))), w.2))
        z.2.2).range := by
  have h1 := H.fst_fderiv_curveMap hp hp' h L hz hd
  have hd' := hd.hasFDerivAt
  generalize fderiv ℝ (curveMap Θ G Φ (chartAt (Fin D.d → ℂ) s₀) ζ₀ r f fun t => c + L t) z = DJ
    at h1 hd' hs
  set T := linearisation Φ (G (c + L z.1)).1 z.2.1
  obtain ⟨hk, hk1⟩ := Based.GLUA.finrank_ker_linearisation (n := 1) (A.hasDiscIndex hp hp')
    (⟨v, hv.1, rfl, by simpa using hμ⟩ : IsMaslovIndex _ _ (Quot.mk _ ⟨v, hv.1⟩) _)
    (Based.TR.mem_moduliSpace_iff_isDisc.2 ⟨hv, rfl⟩) h hξ fun l => by
      obtain ⟨⟨η, w⟩, hw⟩ := hs (l, 0)
      exact ⟨η, (h1 η w).symm.trans (congrArg Prod.fst hw)⟩
  rw [← hk1]
  have h0 := (hasFDerivAt_const (𝕜 := ℝ) z.1 z.2.2).prodMk (hasFDerivAt_prodMk_right z.2.1 z.2.2)
  have h2 := (hd'.comp z.2.2 h0).snd
  have h3 := h2.congr_of_eventuallyEq (f₁ := fun w : ℂ × M =>
    f (chartAt (Fin D.d → ℂ) s₀ (Θ (c + L z.1) (stripForm v (w.1.re, w.1.im))), w.2)) (by
      filter_upwards [continuousAt_fst.eventually (isOpen_ball.mem_nhds hz.2.1.1)] with w hw
      refine congrArg (fun e => f (e, w.2)) ?_
      refine (H.circleValue_movedChart (τ := fun t => c + L t) hz.1.1 hv.2 hξ.2 hr' (s₀ := s₀)
        (fun w hw => ?_) hw).symm
      rw [hξ.2 _ ⟨⟨(hr' hw).1.le, (hr' hw).2.le⟩, trivial⟩]
      exact (hz.2.1.2 w hw).2)
  rw [h3.fderiv]
  refine finrank_le_of_surjective (A := ((ContinuousLinearMap.snd ℝ _ F).comp (DJ.comp
    ((ContinuousLinearMap.inr ℝ Q _).comp (ContinuousLinearMap.inl ℝ _ (ℂ × M))))).toLinearMap)
      fun l g => ?_
  obtain ⟨⟨η, w⟩, hw⟩ := hs (l, g)
  refine ⟨η, w, (h1 η w).symm.trans (congrArg Prod.fst hw), ?_⟩
  refine Eq.trans ?_ (congrArg Prod.snd hw)
  have h4 : ((0 : Q), η, w) = (0, η, 0) + (0, 0, w) := by simp
  show (DJ (0, η, 0)).2 + (DJ (0, 0, w)).2 = (DJ (0, η, w)).2
  rw [h4, map_add]
  rfl

end FloerAnalysis.GenericCurves
