/-
Near a regular disc there are discs for nearby parameters whose curves are smooth.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.CleanEdges
import Canon.Lemmas.FloerAnalysis.GenericCurves.CleanFamily
import Canon.Lemmas.FloerAnalysis.GenericCurves.Proofs.FiniteDirections
import Canon.Lemmas.FloerAnalysis.GenericCurves.Proofs.NullRank
import Canon.Lemmas.FloerAnalysis.TR.ZeroFamily

/-!
# Clean discs near a regular disc

A regular disc without constant strands is a member of a smooth family of discs for nearby
parameters. The curves of almost all discs of the family are clean everywhere.

## Main results

* `FloerAnalysis.GenericCurves.IsMovingFamily.exists_disc_family`: the family of discs.
* `FloerAnalysis.GenericCurves.IsMovingFamily.frequently_isCleanAt`: there are clean discs nearby.
-/

open Set Metric MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients Filter
open Complex.HadamardThreeLines FloerAnalysis.TR FarFloer SymmetricProductSpace
open scoped Manifold ContDiff ENNReal Topology

namespace FloerAnalysis.GenericCurves

/-- If two functions are onto together, so is the second one on the kernel of the first one. -/
private theorem exists_fderiv_eq_zero {Q S W L F : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : Q × S → L} {g : Q × S × W → F} {q : Q} {s : S} {w : W} (hT : DifferentiableAt ℝ T (q, s))
    (hJ : DifferentiableAt ℝ (fun a : Q × S × W => (T (a.1, a.2.1), g a)) (q, s, w))
    (hs : Function.Surjective (fderiv ℝ (fun a : Q × S × W => (T (a.1, a.2.1), g a)) (q, s, w)))
    (v : F) : ∃ e k, fderiv ℝ T (q, s) e = 0 ∧
      fderiv ℝ (fun a : (Q × S) × W => g (a.1.1, a.1.2, a.2)) ((q, s), w) (e, k) = v := by
  obtain ⟨⟨t, η, k⟩, hw⟩ := hs (0, v)
  have h1 := hT.hasFDerivAt.comp (q, s, w) ((ContinuousLinearMap.id ℝ Q).prodMap
    (ContinuousLinearMap.fst ℝ S W)).hasFDerivAt
  have h2 := hJ.hasFDerivAt.snd.comp ((q, s), w) ((ContinuousLinearMap.fst ℝ Q S).comp
    (ContinuousLinearMap.fst ℝ _ W) |>.prod (((ContinuousLinearMap.snd ℝ Q S).comp
      (ContinuousLinearMap.fst ℝ _ W)).prod (ContinuousLinearMap.snd ℝ _ W))).hasFDerivAt
  refine ⟨(t, η), k, ?_, ?_⟩
  · exact (DFunLike.congr_fun (h1.unique hJ.hasFDerivAt.fst) (t, η, k)).trans (congrArg Prod.fst hw)
  · exact (DFunLike.congr_fun h2.fderiv ((t, η), k)).trans (congrArg Prod.snd hw)

/-- A family of zeros, as a map that converges to the given one. -/
private theorem exists_tendsto_zero {E L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] {O : Set E}
    (hO : IsOpen O) {T : E → L} (hT : ContDiffOn ℝ ∞ T O) {z : E} (hz : z ∈ O) (h0 : T z = 0)
    (hs : Function.Surjective (fderiv ℝ T z)) [FiniteDimensional ℝ (fderiv ℝ T z).ker] :
    ∃ (n : ℕ) (σ : EuclideanSpace ℝ (Fin n) → E), Tendsto σ (𝓝 0) (𝓝 z) ∧
      (∀ᶠ s in 𝓝 0, σ s ∈ O ∧ T (σ s) = 0) ∧
      ∀ {W F : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
        [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {N : Set (E × W)}
        {f : E × W → F} {w : W}, IsOpen N → ContDiffOn ℝ ∞ f N → (z, w) ∈ N →
        (∀ v, ∃ e k, fderiv ℝ T z e = 0 ∧ fderiv ℝ f (z, w) (e, k) = v) →
        ∀ᶠ o in (𝓝 0 ⊓ ae volume) ×ˢ 𝓝 w, f (σ o.1, o.2) = 0 →
          Function.Surjective (fderiv ℝ (fun w => f (σ o.1, w)) o.2) := by
  obtain ⟨B, σ, hB, hB0, hσ, -, hσ0, hσz, hgen⟩ := exists_zero_family hO hT hz h0 hs
  have hlim := (hσ.continuousAt (hB.mem_nhds hB0)).tendsto
  rw [hσ0] at hlim
  exact ⟨_, σ, hlim, mem_of_superset (hB.mem_nhds hB0) hσz, hgen⟩

variable {D : Based.BasedDiagram} {A : Based.AnalyticData D} {n : ℕ}
  {a b : Fin n → Circle → D.Surface} {φ : OpenPartialHomeomorph D.Surface ℂ}
  {w : crossings a b × ℤˣ × ℕ → ℝ} {Λ : ℂ → Parameters a b →L[ℝ] ℂ}
  {U : Set (Parameters a b)}
  {Θ : Parameters a b → SymmetricProductSpace D.Surface D.d
    ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯ SymmetricProductSpace D.Surface D.d}
  {G : Parameters a b → A.PathsOf} {x y : D.Generator} {c : Parameters a b}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Coordinates of the curves have regular zeros along a family of discs, if all functions of the
sections have, which are onto together with the equation. -/
theorem IsMovingFamily.eventually_surjective_coordinates (H : IsMovingFamily A φ Λ U Θ G)
    (hp : 2 < p) (hp' : p ≠ ⊤) (hc : c ∈ U) (hu : Based.TR.IsDisc A (G c) x y u)
    {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
    {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}
    (h : IsDiscChart (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x.1 y.1 Φ Ψ V W ρ R)
    {ξ : StripSections D.d p} (hξ : IsSectionOf Φ ρ ξ u)
    {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (L : Q →L[ℝ] Parameters a b) (hreg : Function.Surjective (linearisation Φ (G c).1 ξ))
    {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ verticalStrip 0 1)
    {s₀ : SymmetricProductSpace D.Surface D.d} (hs₀ : s₀ = Θ c (stripForm u (ζ₀.re, ζ₀.im)))
    (hdir : ∀ v, ∃ t η, fderiv ℝ (stripMap (chartLead Φ fun t => (G (c + L t)).1)
        (chartZero Φ fun t => (G (c + L t)).1)) (0, ξ) (t, η) = 0 ∧
      fderiv ℝ (movedChart Θ Φ (chartAt (Fin D.d → ℂ) s₀) (c + ·))
        (ζ₀, 0, CR.rep ξ (ζ₀.re, ζ₀.im)) (0, L t, CR.rep η (ζ₀.re, ζ₀.im)) = v)
    {M F : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (Fin D.d → ℂ) × M → F} {N : Set ((Fin D.d → ℂ) × M)} {x₀ : M} (hN : IsOpen N)
    (hf : ContDiffOn ℝ ∞ f N) (hx₀ : (chartAt (Fin D.d → ℂ) s₀ s₀, x₀) ∈ N)
    (hfs : Function.Surjective (fderiv ℝ (fun e => f (e, x₀)) (chartAt (Fin D.d → ℂ) s₀ s₀)))
    {X : Type*} {l : Filter X} {σ : X → Q × StripSections D.d p} (hσ : Tendsto σ l (𝓝 (0, ξ)))
    (hgen : ∀ {N : Set ((Q × StripSections D.d p) × ℂ × M)}
      {f : (Q × StripSections D.d p) × ℂ × M → F}, IsOpen N → ContDiffOn ℝ ∞ f N →
      ((0, ξ), ζ₀, x₀) ∈ N →
      (∀ v, ∃ e k, fderiv ℝ (stripMap (chartLead Φ fun t => (G (c + L t)).1)
        (chartZero Φ fun t => (G (c + L t)).1)) (0, ξ) e = 0 ∧
          fderiv ℝ f ((0, ξ), ζ₀, x₀) (e, k) = v) →
      ∀ᶠ o in l ×ˢ 𝓝 (ζ₀, x₀), f (σ o.1, o.2) = 0 →
        Function.Surjective (fderiv ℝ (fun w => f (σ o.1, w)) o.2))
    {v : X → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hv : ∀ᶠ s in l, IsHolomorphicDisk 𝓘(ℝ, Fin D.d → ℂ) (G (c + L (σ s).1)).1 (v s) ∧
      IsSectionOf Φ ρ (σ s).2 (v s)) :
    ∀ᶠ o in l ×ˢ 𝓝 (ζ₀, x₀), f (chartAt (Fin D.d → ℂ) s₀
        (Θ (c + L (σ o.1).1) (stripForm (v o.1) (o.2.1.re, o.2.1.im))), o.2.2) = 0 →
      Function.Surjective (fderiv ℝ (fun w : ℂ × M => f (chartAt (Fin D.d → ℂ) s₀
        (Θ (c + L (σ o.1).1) (stripForm (v o.1) (w.1.re, w.1.im))), w.2)) o.2) := by
  -- a disc about the point on which the curve stays in the chart
  have hcont := (H.contMDiffAt_curve hc hu.2 hζ₀).continuousAt
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem
    ((isOpen_Ioo.preimage Complex.continuous_re).mem_nhds hζ₀)
    (hcont.preimage_mem_nhds ((chartAt (Fin D.d → ℂ) s₀).open_source.mem_nhds
      (hs₀ ▸ mem_chart_source (Fin D.d → ℂ) s₀))))
  have hr' : closedBall ζ₀ r ⊆ verticalStrip 0 1 := fun w hw => (hsub hw).1
  obtain ⟨hO, hsm⟩ := H.contDiffOn_curveMap (c := c) hp hp' h s₀ hr.le hr' hN hf L
  obtain ⟨hmem, he₀⟩ := H.mem_curveDomain hc hu h hξ hr hr' hs₀ (fun w hw => (hsub hw).2) hx₀ L
  have hk := (A.hasDiscIndex hp hp' (G c) x y u hu Φ Ψ V W ρ R h ξ hξ).1.finite_ker
  have h0 := Based.TR.IsDisc.stripMap_eq_zero (F := fun t => G (c + L t)) h
    (by simpa using hu) hξ (c := 0)
  obtain ⟨hT, h1⟩ := fderiv_stripMap_comp hp hp' h H.isOpen H.contDiffOn_coefficients c L hmem.1
  rw [map_zero, add_zero] at h1
  have hsurj := H.surjective_fderiv_curveMap hp hp' h hr hr' hN hf L hmem h0 hk he₀ hfs
    fun l v => by
    obtain ⟨η₀, rfl⟩ := hreg l
    obtain ⟨t, η, h2, h3⟩ := hdir (v - fderiv ℝ (movedChart Θ Φ (chartAt (Fin D.d → ℂ) s₀) (c + ·))
      (ζ₀, 0, CR.rep ξ (ζ₀.re, ζ₀.im)) (0, 0, CR.rep η₀ (ζ₀.re, ζ₀.im)))
    refine ⟨t, η₀ + η, ?_, ?_⟩
    · rw [← zero_add t, ← Prod.mk_add_mk, map_add, h2, add_zero]
      exact DFunLike.congr_fun h1 η₀
    · have h4 : CR.rep (η₀ + η) (ζ₀.re, ζ₀.im) =
          CR.rep η₀ (ζ₀.re, ζ₀.im) + CR.rep η (ζ₀.re, ζ₀.im) := by
        have hev (η : StripSections D.d p) :
            stripEval hp hp' η (ζ₀.re, ζ₀.im) = CR.rep η (ζ₀.re, ζ₀.im) := by
          rw [stripEval_apply, stripClamp_of_mem ⟨⟨hζ₀.1.le, hζ₀.2.le⟩, mem_univ _⟩]
        rw [← hev, ← hev, ← hev, map_add, BoundedContinuousFunction.add_apply]
      rw [h4, ← zero_add (L t), ← zero_add (0 : ℂ), ← Prod.mk_add_mk, ← Prod.mk_add_mk, map_add, h3,
        add_sub_cancel]
  -- the function of the sections
  have hι : ContDiff ℝ ∞ fun a : (Q × StripSections D.d p) × ℂ × M => (a.1.1, a.1.2, a.2) := by
    fun_prop
  have key := hgen (hO.preimage hι.continuous) ((contDiff_snd.comp_contDiffOn hsm).comp
    hι.contDiffOn fun _ => id) hmem (exists_fderiv_eq_zero hT
      ((hsm.contDiffAt (hO.mem_nhds hmem)).differentiableAt (by simp)) hsurj)
  have h2 : ∀ᶠ o in l ×ˢ 𝓝 (ζ₀, x₀), ((σ o.1).1, (σ o.1).2, o.2) ∈
      curveDomain Θ U Φ V ρ s₀ ζ₀ r N fun t => c + L t := by
    have h3 : Tendsto (fun o : X × ℂ × M => ((σ o.1).1, (σ o.1).2, o.2)) (l ×ˢ 𝓝 (ζ₀, x₀))
        (𝓝 (0, ξ, ζ₀, x₀)) := (hι.continuous.tendsto ((0, ξ), ζ₀, x₀)).comp
      ((hσ.comp tendsto_fst).prodMk_nhds tendsto_snd)
    exact h3.eventually (hO.mem_nhds hmem)
  filter_upwards [key, h2, tendsto_fst.eventually hv] with o h3 h4 h5 h6
  have h7 (w : ℂ × M) (hw : w.1 ∈ ball ζ₀ r) : f (chartAt (Fin D.d → ℂ) s₀
      (Θ (c + L (σ o.1).1) (stripForm (v o.1) (w.1.re, w.1.im))), w.2) =
        (curveMap Θ G Φ (chartAt (Fin D.d → ℂ) s₀) ζ₀ r f (fun t => c + L t)
          ((σ o.1).1, (σ o.1).2, w)).2 := by
    refine congrArg (fun e => f (e, w.2)) (H.circleValue_movedChart (τ := fun t => c + L t)
      h4.1.1 h5.1 h5.2.2 hr' (s₀ := s₀) (fun a ha => ?_) hw).symm
    rw [h5.2.2 _ ⟨⟨(hr' ha).1.le, (hr' ha).2.le⟩, trivial⟩]
    exact (h4.2.1.2 a ha).2
  have h8 := (continuousAt_fst.eventually (isOpen_ball.mem_nhds h4.2.1.1)).mono h7
  rw [Filter.EventuallyEq.fderiv_eq h8]
  exact h3 ((h7 _ h4.2.1.1).symm.trans h6)

variable (H : IsMovingFamily A φ Λ U Θ G) (hΛ : IsMotionSum a b φ w Λ) (hφ : IsFlat a b φ)
  (ha : CurveFamily.IsCurveFamily a) (hb : CurveFamily.IsCurveFamily b)
  (hDa : ∀ i, D.lower i ∈ range a) (hDb : ∀ i, D.upper i ∈ range b) (hp : 2 < p) (hp' : p ≠ ⊤)
  (hc : c ∈ U) (hfin : {i | c i ≠ 0}.Finite) (hu : Based.TR.IsDisc A (G c) x y u)
  (hreg : IsRegularDisc p (G c).1 (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x.1 y.1 u)
  (hstrand : ∀ e ∈ points x.1, ∃ q ∈ strip, e ∉ points (stripForm u q))
include H hΛ hφ ha hb hDa hDb hp hp' hc hfin hu hreg hstrand

open Classical in
/-- **A family of discs** near a regular one, for nearby parameters.  Along almost all of them the
coordinates of the curves have regular zeros. -/
theorem IsMovingFamily.exists_disc_family {K : Set ℂ} (hK : IsCompact K)
    (hKs : K ⊆ verticalStrip 0 1) :
    ∃ (n : ℕ) (τ : EuclideanSpace ℝ (Fin n) → Parameters a b)
      (v : EuclideanSpace ℝ (Fin n) → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      Tendsto (fun s => (τ s, v s)) (𝓝 0) (𝓝 (c, u)) ∧
      (∀ᶠ s in 𝓝 0, Based.TR.IsDisc A (G (τ s)) x y (v s)) ∧
      ∀ ζ₀ ∈ K, ∀ s₀, s₀ = Θ c (stripForm u (ζ₀.re, ζ₀.im)) → ∀ {M F : Type}
        [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] [NormedAddCommGroup F]
        [NormedSpace ℝ F] [FiniteDimensional ℝ F] {f : (Fin D.d → ℂ) × M → F} {x₀ : M},
        (∀ᶠ a in 𝓝 (chartAt (Fin D.d → ℂ) s₀ s₀, x₀), ContDiffAt ℝ ∞ f a) → Function.Surjective
          (fderiv ℝ (fun e => f (e, x₀)) (chartAt (Fin D.d → ℂ) s₀ s₀)) →
        ∀ᶠ o in (𝓝 0 ⊓ ae volume) ×ˢ 𝓝 (ζ₀, x₀),
          f (chartAt (Fin D.d → ℂ) s₀ (Θ (τ o.1) (stripForm (v o.1) (o.2.1.re, o.2.1.im))),
            o.2.2) = 0 → Function.Surjective (fderiv ℝ (fun w : ℂ × M =>
              f (chartAt (Fin D.d → ℂ) s₀ (Θ (τ o.1) (stripForm (v o.1) (w.1.re, w.1.im))), w.2))
                o.2) := by
  have := completeSpace_stripBoundarySpace (V := Fin D.d → ℂ) hp hp'
    (fun _ => CR.realSubspace D.d) (fun _ => CR.realSubspace D.d)
  obtain ⟨Φ, Ψ, V, W, ρ, R, h, ξ, hξ, -, hsurj⟩ := hreg
  obtain ⟨Ys, hYs⟩ := H.exists_finset_values hΛ hφ ha hb hDa hDb hp hp' hc hfin hu hstrand h hξ hK
    hKs
  -- the directions
  obtain ⟨m, L, hL⟩ : ∃ (m : ℕ) (L : EuclideanSpace ℝ (Fin m) →L[ℝ] Parameters a b),
      ∀ i ∈ Ys, (lp.single 2 i 1 : Parameters a b) ∈ L.range :=
    ⟨Ys.card, ∑ i, (EuclideanSpace.proj i).smulRight (lp.single 2 (Ys.equivFin.symm i : _) 1),
      fun i hi => ⟨EuclideanSpace.single (Ys.equivFin ⟨i, hi⟩) 1, by simp⟩⟩
  -- the equation
  have hs := isStripCoeff_comp h H.isOpen H.contDiffOn_coefficients c L
  have hmem : ((0 : EuclideanSpace ℝ (Fin m)), ξ) ∈ stripDomain ((fun t => c + L t) ⁻¹' U) ρ :=
    ⟨by simpa using hc, hξ.1⟩
  have hk := (A.hasDiscIndex hp hp' (G c) x y u hu Φ Ψ V W ρ R h ξ hξ).1.finite_ker
  have h1 := (fderiv_stripMap_comp hp hp' h H.isOpen H.contDiffOn_coefficients c L hmem).2
  rw [map_zero, add_zero] at h1
  rw [← h1] at hk
  have := finiteDimensional_ker_of_comp_inr (fderiv ℝ (stripMap (p := p)
    (chartLead Φ fun t => (G (c + L t)).1) (chartZero Φ fun t => (G (c + L t)).1)) (0, ξ))
  obtain ⟨k, σ, hσ, hσz, hgen⟩ := exists_tendsto_zero
    (isOpen_stripDomain (d := D.d) (p := p) hp hp' hs.isOpen ρ)
    (contDiffOn_stripMap (p := p) hp hp' hs) hmem (Based.TR.IsDisc.stripMap_eq_zero
      (F := fun t => G (c + L t)) h (by simpa using hu) hξ) fun l => by
        obtain ⟨η, rfl⟩ := hsurj l
        exact ⟨(0, η), DFunLike.congr_fun h1 η⟩
  -- the discs
  have hv := hσz.mono fun s hs => exists_disc_of_stripMap_eq_zero (J := fun t => (G (c + L t)).1) hp
    hp' h (c := (σ s).1) (G (c + L (σ s).1)).2.1 x.2 y.2 hs.1.2 hs.2
  obtain ⟨v, hv⟩ := hv.choice
  refine ⟨k, fun s => c + L (σ s).1, v, Tendsto.prodMk_nhds ?_ fun O hO' => ?_, ?_, ?_⟩
  · simpa using (((L.continuous.comp continuous_fst).tendsto _).comp hσ).const_add c
  · rw [mem_map]
    filter_upwards [hv, ((continuous_snd.tendsto _).comp hσ).eventually
      (eventually_forall_disc_mem h hp hp' hu.1 hξ hO')] with s hs h2
    exact h2 (v s) hs.1 hs.2.2
  · exact hv.mono fun s hs => ⟨hs.1, hs.2.1⟩
  intro ζ₀ hζ₀ s₀ hs₀ M F _ _ _ _ _ _ f x₀ hf hfs
  obtain ⟨N, hf, hN, hx₀⟩ := _root_.eventually_nhds_iff.1 hf
  exact H.eventually_surjective_coordinates hp hp' hc hu h hξ L hsurj (hKs hζ₀) hs₀
    (hs₀ ▸ hYs L hL ζ₀ hζ₀) hN (fun a ha => (hf a ha).contDiffWithinAt) hx₀ hfs
    (hσ.mono_left inf_le_left) hgen (mem_inf_of_left (hv.mono fun s hs => hs.2))

/-- **Near a regular disc there are clean discs** for nearby parameters. -/
theorem IsMovingFamily.frequently_isCleanAt {z : D.Surface} (hz : z ∉ φ.source)
    (hz' : z ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper) :
    ∃ᶠ o in 𝓝 (c, u), Based.TR.IsDisc A (G o.1) x y o.2 ∧ ∀ ζ ∈ verticalStrip 0 1,
      IsCleanAt z (fun ζ => Θ o.1 (stripForm o.2 (ζ.re, ζ.im))) ζ := by
  obtain ⟨K, hKs, hK, hout⟩ := H.exists_isCompact_isCleanAt hΛ hφ ha hb hz hz' hc hu.1
  obtain ⟨n, τ, v, hlim, hv, hgen⟩ :=
    H.exists_disc_family hΛ hφ ha hb hDa hDb hp hp' hc hfin hu hreg hstrand hK hKs
  have hl : Tendsto (fun s => (τ s, v s)) (𝓝 0 ⊓ ae volume) (𝓝 (c, u)) :=
    hlim.mono_left inf_le_left
  have hv' := mem_inf_of_left (g := ae volume) hv
  have hne : (𝓝 (0 : EuclideanSpace ℝ (Fin n)) ⊓ ae volume).NeBot :=
    inf_neBot_iff.2 fun s hs t ht =>
      inter_comm t s ▸ (Measure.dense_of_ae ht).inter_nhds_nonempty hs
  -- the curves over the compact set
  have hin : ∀ᶠ s in 𝓝 0 ⊓ ae volume, ∀ ζ ∈ K,
      IsCleanAt z (fun ζ => Θ (τ s) (stripForm (v s) (ζ.re, ζ.im))) ζ := by
    have h1 : ∀ᶠ o in (𝓝 0 ⊓ ae volume) ×ˢ 𝓝ˢ (K ×ˢ univ),
        o.2.2 ∈ points (Θ (τ o.1) (stripForm (v o.1) (o.2.1.re, o.2.1.im))) →
          IsCleanPoint z (fun ζ => Θ (τ o.1) (stripForm (v o.1) (ζ.re, ζ.im))) o.2.1 o.2.2 := by
      refine (hK.prod isCompact_univ).mem_prod_nhdsSet_of_forall fun k hk => ?_
      have h2 := hl.comp (tendsto_fst (g := 𝓝 k.1))
      refine eventually_isCleanPoint_of_surjective
        (W := fun s ζ => Θ (τ s) (stripForm (v s) (ζ.re, ζ.im))) (ζ₀ := k.1)
        (s₀ := Θ c (stripForm u (k.1.re, k.1.im))) ?_ ?_ (hgen k.1 hk.1 _ rfl) z k.2
      · exact (H.continuousAt_curve hc u (hKs hk.1)).tendsto.comp
          (h2.fst_nhds.prodMk_nhds (h2.snd_nhds.prodMk_nhds tendsto_snd))
      · filter_upwards [tendsto_fst.eventually hv', h2.fst_nhds.eventually_mem
          (H.isOpen.mem_nhds hc), tendsto_snd.eventually_mem
            ((isOpen_Ioo.preimage Complex.continuous_re).mem_nhds (hKs hk.1))] with a h3 h4 h5
        exact (H.contMDiffAt_curve h4 h3.2 h5).mdifferentiableAt (by simp)
    filter_upwards [Eventually.curry h1] with s hs ζ hζ q hq
    exact hs.self_of_nhdsSet (ζ, q) ⟨hζ, mem_univ _⟩ hq
  refine hl.frequently (Eventually.frequently ?_)
  filter_upwards [hin, hl.eventually hout, hv'] with s h1 h2 h3
  refine ⟨h3, fun ζ hζ => ?_⟩
  by_cases hζK : ζ ∈ K
  · exact h1 ζ hζK
  · exact h2 h3 ζ ⟨hζ, hζK⟩

end FloerAnalysis.GenericCurves
