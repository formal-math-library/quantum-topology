/-
Null sets of parameters for coordinates of the curves of discs of index one.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.NullNear
import Canon.Lemmas.FloerAnalysis.GenericCurves.Proofs.CurveMap

/-!
# Null sets of parameters for coordinates of curves

Let a function of the coordinates of the curve of a disc at a moving point, and of a further
variable, be onto.  For almost all parameters its zeros at discs of index one have large rank in the
point and the further variable.

## Main definitions

* `FloerAnalysis.GenericCurves.lowRank`: the discs at which the function is zero and has small rank.

## Main results

* `FloerAnalysis.GenericCurves.IsMovingFamily.isNullNear_lowRank`: the others are null, in finitely
  many directions.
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

/-- The section of a disc is in the domain of the joint map, at a point near which its curve stays
in the chart. -/
theorem IsMovingFamily.mem_curveDomain (H : IsMovingFamily A φ Λ U Θ G) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {c : Parameters a b} (hc : c ∈ U) {x y : D.Generator}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : Based.TR.IsDisc A (G c) x y u)
    {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
    {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}
    (h : IsDiscChart (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x.1 y.1 Φ Ψ V W ρ R)
    {ξ : StripSections D.d p} (hξ : IsSectionOf Φ ρ ξ u) {ζ₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hr' : closedBall ζ₀ r ⊆ verticalStrip 0 1)
    {s₀ : SymmetricProductSpace D.Surface D.d} (hs₀ : s₀ = Θ c (stripForm u (ζ₀.re, ζ₀.im)))
    (hs : ∀ w ∈ closedBall ζ₀ r,
      Θ c (stripForm u (w.re, w.im)) ∈ (chartAt (Fin D.d → ℂ) s₀).source)
    {M : Type*} {N : Set ((Fin D.d → ℂ) × M)} {x₀ : M}
    (hx₀ : (chartAt (Fin D.d → ℂ) s₀ s₀, x₀) ∈ N)
    {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] (L : Q →L[ℝ] Parameters a b) :
    (0, ξ, ζ₀, x₀) ∈ curveDomain Θ U Φ V ρ s₀ ζ₀ r N (fun t => c + L t) ∧
      chartAt (Fin D.d → ℂ) s₀ s₀ = movedChart Θ Φ (chartAt (Fin D.d → ℂ) s₀) (c + ·)
        (ζ₀, 0, CR.rep ξ (ζ₀.re, ζ₀.im)) := by
  have hval : ∀ w ∈ closedBall ζ₀ r, Φ ((w.re, w.im), CR.rep ξ (w.re, w.im)) =
      stripForm u (w.re, w.im) := fun w hw =>
    (hξ.2 _ ⟨⟨(hr' hw).1.le, (hr' hw).2.le⟩, trivial⟩).symm
  have hcv := H.circleValue_movedChart (τ := fun t => c + L t) (t := 0) (by simpa using hc)
    (v := u) (by simpa using hu.2) hξ.2 hr' (s₀ := s₀) (by simpa using hs) (mem_ball_self hr)
  rw [map_zero, add_zero, ← hs₀] at hcv
  refine ⟨⟨⟨by simpa using hc, hξ.1⟩, ⟨mem_ball_self hr, fun w hw => ⟨⟨h.rep_mem_source hξ
    ⟨⟨(hr' hw).1.le, (hr' hw).2.le⟩, trivial⟩, by simpa using hc⟩, by
      simpa only [map_zero, add_zero, hval w hw] using hs w hw⟩⟩, by rwa [hcv]⟩, ?_⟩
  change _ = chartAt (Fin D.d → ℂ) s₀ (Θ (c + 0) (Φ ((ζ₀.re, ζ₀.im), CR.rep ξ (ζ₀.re, ζ₀.im))))
  rw [add_zero, hval ζ₀ (mem_closedBall_self hr.le), ← hs₀]

open Classical in
/-- Near a disc without constant strands finitely many directions make the equation onto together
with any coordinates of the curve at a point. -/
theorem IsMovingFamily.exists_finset_surjective_curveMap (H : IsMovingFamily A φ Λ U Θ G)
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
    {ξ : StripSections D.d p} (hξ : IsSectionOf Φ ρ ξ u) {ζ₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hr' : closedBall ζ₀ r ⊆ verticalStrip 0 1)
    {s₀ : SymmetricProductSpace D.Surface D.d} (hs₀ : s₀ = Θ c (stripForm u (ζ₀.re, ζ₀.im)))
    (hs : ∀ w ∈ closedBall ζ₀ r,
      Θ c (stripForm u (w.re, w.im)) ∈ (chartAt (Fin D.d → ℂ) s₀).source)
    {M F : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (Fin D.d → ℂ) × M → F} {N : Set ((Fin D.d → ℂ) × M)} (hN : IsOpen N)
    (hf : ContDiffOn ℝ ∞ f N) {x₀ : M} (hx₀ : (chartAt (Fin D.d → ℂ) s₀ s₀, x₀) ∈ N)
    (hsurj : Function.Surjective (fderiv ℝ (fun e => f (e, x₀)) (chartAt (Fin D.d → ℂ) s₀ s₀))) :
    ∃ Ys : Finset (crossings a b × ℤˣ × ℕ), ∀ {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
      [FiniteDimensional ℝ Q] (L : Q →L[ℝ] Parameters a b), (∀ i ∈ Ys, lp.single 2 i 1 ∈ L.range) →
        (0, ξ, ζ₀, x₀) ∈ curveDomain Θ U Φ V ρ s₀ ζ₀ r N (fun t => c + L t) ∧
          Function.Surjective (fderiv ℝ (curveMap Θ G Φ (chartAt (Fin D.d → ℂ) s₀) ζ₀ r f
            fun t => c + L t) (0, ξ, ζ₀, x₀)) := by
  have := completeSpace_stripBoundarySpace (V := Fin D.d → ℂ) hp hp'
    (fun _ => CR.realSubspace D.d) (fun _ => CR.realSubspace D.d)
  obtain ⟨K, hline, hK⟩ := exists_parameterDerivative hp hp' h H.isOpen H.contDiffOn_coefficients hc
    hξ.1
  set T := linearisation Φ (G c).1 ξ
  have hT : T.IsFredholm := (A.hasDiscIndex hp hp' (G c) x y u hu Φ Ψ V W ρ R h ξ hξ).1
  let E : (crossings a b × ℤˣ × ℕ) → Parameters a b := fun i => lp.single 2 i 1
  obtain ⟨m, i₁, hi₁⟩ := exists_finite_augmentation (R := T.range) hT.isClosed_range
    hT.finite_coker (fun i => K (E i)) fun l h1 h2 =>
      H.eq_zero_of_directions hΛ hφ ha hb hDa hDb hp hp' hc hfin hu h hξ (fun η => h1 _ ⟨η, rfl⟩)
        fun i => by rw [hline, map_zero, add_zero]; exact h2 i
  set q₀ := (ζ₀.re, ζ₀.im)
  have hζ₀ := hr' (mem_closedBall_self hr.le)
  let ev : StripSections D.d p →L[ℝ] (Fin D.d → ℂ) :=
    (BoundedContinuousFunction.evalCLM ℝ q₀).comp (stripEval hp hp')
  have hev : ∀ η, ev η = CR.rep η q₀ := fun η => by
    show stripEval hp hp' η q₀ = _
    rw [stripEval_apply, stripClamp_of_mem ⟨⟨hζ₀.1.le, hζ₀.2.le⟩, mem_univ _⟩]
  set DV := fderiv ℝ (movedChart Θ Φ (chartAt (Fin D.d → ℂ) s₀) (c + ·)) (ζ₀, 0, CR.rep ξ q₀)
    with hDV
  obtain ⟨Ys, hYs⟩ := exists_finset_of_directions (N := (DV.comp
      ((ContinuousLinearMap.inr ℝ ℂ _).comp
        ((ContinuousLinearMap.id ℝ _).prodMap ev))).toLinearMap) hi₁ fun v => by
    obtain ⟨e, he, η, h0, hη⟩ := H.exists_variation_movedChart hΛ hφ ha hb hDa hDb hp hp' hc hfin
      hu hstrand h hξ (ζ₀ := ζ₀) ⟨hζ₀, mem_univ _⟩ v
    refine ⟨e, he, η, (hline e η).symm.trans h0, ?_⟩
    rw [← hs₀] at hη
    rw [← hη]
    show DV (0, e, ev η) = _
    rw [hev]
  refine ⟨Ys, fun {Q} _ _ _ L hL => ?_⟩
  obtain ⟨hmem, he₀⟩ := H.mem_curveDomain hc hu h hξ hr hr' hs₀ hs hx₀ L
  refine ⟨hmem, H.surjective_fderiv_curveMap hp hp' h hr hr' hN hf L hmem
    (Based.TR.IsDisc.stripMap_eq_zero (F := fun t => G (c + L t)) h (by simpa using hu) hξ)
    hT.finite_ker he₀ hsurj fun l v => ?_⟩
  obtain ⟨_, ⟨t, rfl⟩, η, h1, h2⟩ := hYs L.range hL l v
  refine ⟨t, η, (hK L t η).trans h1, ?_⟩
  rw [← hev η]
  exact h2

variable {M F : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The discs of index one for the path `G c`, with a point and a further variable, at which the
function `f` of the coordinates of the curve is zero and has small rank. -/
def lowRank (Θ : Parameters a b → SymmetricProductSpace D.Surface D.d
      ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯ SymmetricProductSpace D.Surface D.d)
    (G : Parameters a b → A.PathsOf) (x y : D.Generator)
    (κ : SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ) (f : (Fin D.d → ℂ) × M → F)
    (c : Parameters a b) :
    Set (C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) × ℂ × M) :=
  {z | Based.TR.IsDisc A (G c) x y z.1 ∧
    HasMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) x.1 y.1 z.1 1 ∧
    f (κ (Θ c (stripForm z.1 (z.2.1.re, z.2.1.im))), z.2.2) = 0 ∧
    1 + Module.finrank ℝ (fderiv ℝ (fun w : ℂ × M =>
      f (κ (Θ c (stripForm z.1 (w.1.re, w.1.im))), w.2)) z.2).range < Module.finrank ℝ F}

section NullSet

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {x y : D.Generator} {c : Parameters a b}
  {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}

/-- More directions are as good as fewer. -/
theorem IsMovingFamily.surjective_fderiv_curveMap_of_comp (H : IsMovingFamily A φ Λ U Θ G)
    (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : IsDiscChart (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x.1 y.1 Φ Ψ V W ρ R)
    {s₀ : SymmetricProductSpace D.Surface D.d} {ζ₀ : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hr' : closedBall ζ₀ r ⊆ verticalStrip 0 1)
    {f : (Fin D.d → ℂ) × M → F} {N : Set ((Fin D.d → ℂ) × M)} (hN : IsOpen N)
    (hf : ContDiffOn ℝ ∞ f N) {m k : ℕ} (L : EuclideanSpace ℝ (Fin m) →L[ℝ] Parameters a b)
    (T : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin m)) {w : StripSections D.d p × ℂ × M}
    (hmem : (0, w) ∈ curveDomain Θ U Φ V ρ s₀ ζ₀ r N fun t => c + L (T t))
    (hs : Function.Surjective (fderiv ℝ (curveMap Θ G Φ (chartAt (Fin D.d → ℂ) s₀) ζ₀ r f
      fun t => c + L (T t)) (0, w))) :
    (0, w) ∈ curveDomain Θ U Φ V ρ s₀ ζ₀ r N (fun t => c + L t) ∧
      Function.Surjective (fderiv ℝ (curveMap Θ G Φ (chartAt (Fin D.d → ℂ) s₀) ζ₀ r f
        fun t => c + L t) (0, w)) := by
  have hm : (T 0, w) ∈ curveDomain Θ U Φ V ρ s₀ ζ₀ r N (fun t => c + L t) := hmem
  obtain ⟨hO, hsm⟩ := H.contDiffOn_curveMap (c := c) hp hp' h s₀ hr hr' hN hf L
  have hd := ((hsm.contDiffAt (hO.mem_nhds hm)).differentiableAt (by simp)).hasFDerivAt
  let π := T.prodMap (ContinuousLinearMap.id ℝ (StripSections D.d p × ℂ × M))
  have h1 := hd.comp ((0 : EuclideanSpace ℝ (Fin k)), w) π.hasFDerivAt
  have h2 := (congrArg (fun A : _ →L[ℝ] _ => Function.Surjective A) h1.fderiv).mp hs
  rw [map_zero] at h2 hm
  exact ⟨hm, .of_comp h2⟩

variable [FiniteDimensional ℝ M]

/-- At a disc the part of the derivative without the parameters has finite dimensional kernel. -/
theorem IsMovingFamily.finiteDimensional_ker_fderiv_curveMap (H : IsMovingFamily A φ Λ U Θ G)
    (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : IsDiscChart (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x.1 y.1 Φ Ψ V W ρ R)
    {s₀ : SymmetricProductSpace D.Surface D.d} {ζ₀ : ℂ} {r : ℝ} {f : (Fin D.d → ℂ) × M → F}
    {N : Set ((Fin D.d → ℂ) × M)} {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hv : Based.TR.IsDisc A (G c) x y v) {ξ : StripSections D.d p} (hξ : IsSectionOf Φ ρ ξ v)
    {m : ℕ} (L : EuclideanSpace ℝ (Fin m) →L[ℝ] Parameters a b) {w : ℂ × M}
    (hmem : (0, ξ, w) ∈ curveDomain Θ U Φ V ρ s₀ ζ₀ r N fun t => c + L t)
    (hd : DifferentiableAt ℝ (curveMap Θ G Φ (chartAt (Fin D.d → ℂ) s₀) ζ₀ r f
      fun t => c + L t) (0, ξ, w)) :
    FiniteDimensional ℝ ((fderiv ℝ (curveMap Θ G Φ (chartAt (Fin D.d → ℂ) s₀) ζ₀ r f
      fun t => c + L t) (0, ξ, w)).comp (ContinuousLinearMap.inr ℝ _ _)).ker := by
  have := (A.hasDiscIndex hp hp' (G c) x y v hv Φ Ψ V W ρ R h ξ hξ).1.finite_ker
  refine finiteDimensional_ker_of_fst (T := (linearisation Φ (G c).1 ξ).toLinearMap)
    fun η w' h0 => ?_
  have h1 := H.fst_fderiv_curveMap hp hp' h L hmem hd η w'
  rw [map_zero, add_zero] at h1
  exact h1.symm.trans (congrArg Prod.fst h0)

variable [FiniteDimensional ℝ F]

/-- The joint map is onto at nearby sections, points and further variables. -/
theorem IsMovingFamily.eventually_surjective_fderiv_curveMap (H : IsMovingFamily A φ Λ U Θ G)
    (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : IsDiscChart (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x.1 y.1 Φ Ψ V W ρ R)
    {s₀ : SymmetricProductSpace D.Surface D.d} {ζ₀ : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hr' : closedBall ζ₀ r ⊆ verticalStrip 0 1)
    {f : (Fin D.d → ℂ) × M → F} {N : Set ((Fin D.d → ℂ) × M)} (hN : IsOpen N)
    (hf : ContDiffOn ℝ ∞ f N) {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hv : Based.TR.IsDisc A (G c) x y v) {ξ : StripSections D.d p} (hξ : IsSectionOf Φ ρ ξ v)
    {m : ℕ} (L : EuclideanSpace ℝ (Fin m) →L[ℝ] Parameters a b) {w : ℂ × M}
    (hmem : (0, ξ, w) ∈ curveDomain Θ U Φ V ρ s₀ ζ₀ r N fun t => c + L t)
    (hs : Function.Surjective (fderiv ℝ (curveMap Θ G Φ (chartAt (Fin D.d → ℂ) s₀) ζ₀ r f
      fun t => c + L t) (0, ξ, w))) :
    ∀ᶠ z in 𝓝 (ξ, w), (0, z) ∈ curveDomain Θ U Φ V ρ s₀ ζ₀ r N (fun t => c + L t) ∧
      Function.Surjective (fderiv ℝ (curveMap Θ G Φ (chartAt (Fin D.d → ℂ) s₀) ζ₀ r f
        fun t => c + L t) (0, z)) := by
  have := completeSpace_stripBoundarySpace (V := Fin D.d → ℂ) hp hp'
    (fun _ => CR.realSubspace D.d) (fun _ => CR.realSubspace D.d)
  have := FiniteDimensional.complete ℝ M
  have := FiniteDimensional.complete ℝ F
  obtain ⟨hO, hsm⟩ := H.contDiffOn_curveMap (c := c) hp hp' h s₀ hr hr' hN hf L
  have := H.finiteDimensional_ker_fderiv_curveMap hp hp' h hv hξ L hmem
    ((hsm.contDiffAt (hO.mem_nhds hmem)).differentiableAt (by simp))
  exact eventually_surjective_fderiv hO hsm hmem hs

/-- Near a disc where the equation is onto together with coordinates of the curve, the parameters
are null for which at some disc of index one these are zero and have small rank. -/
theorem IsMovingFamily.exists_null_rank (H : IsMovingFamily A φ Λ U Θ G) (hp : 2 < p)
    (hp' : p ≠ ⊤)
    (h : IsDiscChart (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x.1 y.1 Φ Ψ V W ρ R)
    {s₀ : SymmetricProductSpace D.Surface D.d} {ζ₀ : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hr' : closedBall ζ₀ r ⊆ verticalStrip 0 1)
    {f : (Fin D.d → ℂ) × M → F} {N : Set ((Fin D.d → ℂ) × M)} (hN : IsOpen N)
    (hf : ContDiffOn ℝ ∞ f N) (hc : c ∈ U)
    {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hv : Based.TR.IsDisc A (G c) x y v) {ξ : StripSections D.d p} (hξ : IsSectionOf Φ ρ ξ v)
    {m : ℕ} (L : EuclideanSpace ℝ (Fin m) →L[ℝ] Parameters a b) {w : ℂ × M}
    (hmem : (0, ξ, w) ∈ curveDomain Θ U Φ V ρ s₀ ζ₀ r N fun t => c + L t)
    (hs : Function.Surjective (fderiv ℝ (curveMap Θ G Φ (chartAt (Fin D.d → ℂ) s₀) ζ₀ r f
      fun t => c + L t) (0, ξ, w))) :
    ∃ O ∈ 𝓝 (v, w), ∃ δ > 0, volume {t : EuclideanSpace ℝ (Fin m) | ‖t‖ < δ ∧
      (lowRank Θ G x y (chartAt (Fin D.d → ℂ) s₀) f (c + L t) ∩ O).Nonempty} = 0 := by
  have := completeSpace_stripBoundarySpace (V := Fin D.d → ℂ) hp hp'
    (fun _ => CR.realSubspace D.d) (fun _ => CR.realSubspace D.d)
  have := FiniteDimensional.complete ℝ M
  have := FiniteDimensional.complete ℝ F
  obtain ⟨hO, hsm⟩ := H.contDiffOn_curveMap (c := c) hp hp' h s₀ hr hr' hN hf L
  have hd : ∀ z ∈ curveDomain (p := p) Θ U Φ V ρ s₀ ζ₀ r N fun t => c + L t, DifferentiableAt ℝ
      (curveMap Θ G Φ (chartAt (Fin D.d → ℂ) s₀) ζ₀ r f fun t => c + L t) z := fun z hz =>
    (hsm.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
  have := H.finiteDimensional_ker_fderiv_curveMap hp hp' h hv hξ L hmem (hd _ hmem)
  obtain ⟨B, hB, hzB, hBD, hnull⟩ := exists_nhds_null_singular_parameters volume hO hsm hmem hs
  obtain ⟨O₁, hO₁, O', hO', hsub⟩ := mem_nhds_prod_iff.1 (hB.mem_nhds hzB)
  obtain ⟨O₂, hO₂, O₃, hO₃, hsub'⟩ := mem_nhds_prod_iff.1 hO'
  obtain ⟨O₄, hO₄, O₅, hO₅, hsec⟩ := mem_nhds_prod_iff.1
    (H.eventually_exists_section hp hp' h hc hv hξ L hO₂)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hO₁ hO₄)
  refine ⟨O₅ ×ˢ O₃, prod_mem_nhds hO₅ hO₃, δ, hδ, measure_mono_null ?_ hnull⟩
  rintro t ⟨ht, ⟨v', w'⟩, ⟨hd', hμ, h0, hlt⟩, hv', hw'⟩
  have ht' := hball (mem_ball_zero_iff.2 ht)
  obtain ⟨η, hη, hηv⟩ := hsec (mk_mem_prod ht'.2 hv') hd'
  have hz : (t, η, w') ∈ B := hsub ⟨ht'.1, hsub' ⟨hη, hw'⟩⟩
  refine ⟨(t, η, w'), ⟨hz, Prod.ext ?_ ?_, fun hs' => ?_⟩, rfl⟩
  · exact Based.TR.IsDisc.stripMap_eq_zero (F := fun t => G (c + L t)) h hd' hηv
  · refine (congrArg (fun e => f (e, w'.2)) ?_).trans h0
    refine H.circleValue_movedChart (τ := fun t => c + L t) (hBD hz).1.1 hd'.2 hηv.2 hr' (s₀ := s₀)
      (fun a ha => ?_) (hBD hz).2.1.1
    rw [hηv.2 _ ⟨⟨(hr' ha).1.le, (hr' ha).2.le⟩, trivial⟩]
    exact ((hBD hz).2.1.2 a ha).2
  · exact (H.finrank_le_one_add hp hp' h hr' L (hBD hz) (hd _ (hBD hz)) hs' hd' hηv hμ).not_gt hlt

end NullSet

open Classical in
/-- **Null sets of parameters.**  Near a disc without constant strands finitely many directions make
the parameters null for which coordinates of the curve of some disc of index one are zero and have
small rank. -/
theorem IsMovingFamily.isNullNear_lowRank (H : IsMovingFamily A φ Λ U Θ G)
    (hΛ : IsMotionSum a b φ w Λ) (hφ : IsFlat a b φ) (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b) (hDa : ∀ i, D.lower i ∈ range a)
    (hDb : ∀ i, D.upper i ∈ range b) {c : Parameters a b} (hc : c ∈ U) (hfin : {i | c i ≠ 0}.Finite)
    {x y : D.Generator} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : Based.TR.IsDisc A (G c) x y u)
    (hstrand : ∀ e ∈ points x.1, ∃ q ∈ strip, e ∉ points (stripForm u q)) {ζ₀ : ℂ}
    (hζ₀ : ζ₀ ∈ verticalStrip 0 1)
    {s₀ : SymmetricProductSpace D.Surface D.d} (hs₀ : s₀ = Θ c (stripForm u (ζ₀.re, ζ₀.im)))
    [FiniteDimensional ℝ M] [FiniteDimensional ℝ F]
    {f : (Fin D.d → ℂ) × M → F} {N : Set ((Fin D.d → ℂ) × M)} (hN : IsOpen N)
    (hf : ContDiffOn ℝ ∞ f N) {x₀ : M} (hx₀ : (chartAt (Fin D.d → ℂ) s₀ s₀, x₀) ∈ N)
    (hsurj : Function.Surjective (fderiv ℝ (fun e => f (e, x₀)) (chartAt (Fin D.d → ℂ) s₀ s₀))) :
    IsNullNear (fun i => (lp.single 2 i 1 : Parameters a b)) c {z | Based.TR.IsDisc A (G c) x y z.1}
      (lowRank Θ G x y (chartAt (Fin D.d → ℂ) s₀) f) (u, ζ₀, x₀) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨Φ, Ψ, V, W, ρ, R, h, ξ, hξ⟩ := Based.GLUA.hasDiscCharts A 3 (G c) x y u hu
  -- a disc about the point on which the curve stays in the chart
  have hcont := (H.contMDiffAt_curve hc hu.2 hζ₀).continuousAt
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem
    ((isOpen_Ioo.preimage Complex.continuous_re).mem_nhds hζ₀)
    (hcont.preimage_mem_nhds ((chartAt (Fin D.d → ℂ) s₀).open_source.mem_nhds
      (hs₀ ▸ mem_chart_source (Fin D.d → ℂ) s₀))))
  have hr' : closedBall ζ₀ r ⊆ verticalStrip 0 1 := fun w hw => (hsub hw).1
  obtain ⟨Ys, hYs⟩ := H.exists_finset_surjective_curveMap hΛ hφ ha hb hDa hDb hp hp' hc hfin hu
    hstrand h hξ hr hr' hs₀ (fun w hw => (hsub hw).2) hN hf hx₀ hsurj
  -- the directions alone
  let E₀ : Fin Ys.card → Parameters a b := fun i => lp.single 2 (Ys.equivFin.symm i : _) 1
  let L₀ : EuclideanSpace ℝ (Fin Ys.card) →L[ℝ] Parameters a b :=
    ∑ i, (EuclideanSpace.proj i).smulRight (E₀ i)
  have hL₀ : ∀ i, L₀ (EuclideanSpace.single i 1) = E₀ i := fun i => by
    simp [L₀]
  have hE₀ : ∀ i ∈ Ys, lp.single 2 i 1 ∈ L₀.range := fun i hi =>
    ⟨EuclideanSpace.single (Ys.equivFin ⟨i, hi⟩) 1, (hL₀ _).trans (by simp [E₀])⟩
  obtain ⟨hmem, hs⟩ := hYs L₀ hE₀
  obtain ⟨O₁, hO₁, O₂, hO₂, hsub₂⟩ := mem_nhds_prod_iff.1
    (H.eventually_surjective_fderiv_curveMap hp hp' h hr.le hr' hN hf hu hξ L₀ hmem hs)
  have hsec := H.eventually_exists_section hp hp' h hc hu hξ L₀ hO₁
  rw [nhds_prod_eq] at hsec
  refine ⟨Ys, _, prod_mem_nhds hsec.curry.self_of_nhds hO₂, fun {m} L hL z hz => ?_⟩
  obtain ⟨η, hη, hηz⟩ := hz.1.1 (by simpa using hz.2)
  obtain ⟨h1, h2⟩ := hsub₂ (mk_mem_prod hη hz.1.2)
  choose t ht using fun i : Fin Ys.card => hL _ (Ys.equivFin.symm i).2
  let T : EuclideanSpace ℝ (Fin Ys.card) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    ∑ i, (EuclideanSpace.proj i).smulRight (t i)
  have ht : ∀ i, L (t i) = E₀ i := ht
  have hT : (fun s => c + L₀ s) = fun s => c + L (T s) := funext fun s => by
    simp only [L₀, T, sum_apply, map_sum, ContinuousLinearMap.smulRight_apply,
      map_smul, ht]
  rw [hT] at h1 h2
  obtain ⟨h3, h4⟩ := H.surjective_fderiv_curveMap_of_comp hp hp' h hr.le hr' hN hf L T h1 h2
  exact H.exists_null_rank hp hp' h hr.le hr' hN hf hc hz.2 hηz L h3 h4

end FloerAnalysis.GenericCurves
