/-
The winding number of a complex function along the boundary of an embedded disc of a
3-manifold that crosses its zero set once.
-/
import Canon.RibbonGraph.Boundary
import Canon.RibbonGraph.SpaceOrientation
import Canon.Manifold.Orientation
import Canon.FundamentalGroup.FreeLoop
import Canon.Lemmas.FundamentalGroup.CircleIndex
import Canon.Lemmas.Manifold.LocalRightInverse
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.RibbonGraph.EmbeddedDisc
import Canon.Lemmas.RibbonGraph.SpaceDrawing

/-!
# Discs crossed once by the zero set of a complex function

Let `F` be a continuous complex function on a 3-manifold `M` without boundary whose zeros lie in
a set `S`, and let `β` embed a neighbourhood of the flat unit disc of space in `M` so that the
disc meets `S` at most at its centre.  The direction `F / |F|` is a map of the complement of `S`
to the circle, and the boundary of the disc is a closed curve in this complement.

* `CGP.winding_disc_of_ne_zero`: if `F` does not vanish at the centre, the direction of `F`
  does not wind along the boundary of the disc.
* `CGP.winding_disc_pos`, `CGP.winding_disc_neg`: if near the centre `F`, read in a chart `c`,
  is a function `Fh` of space which vanishes at the centre and is differentiable there, with a
  derivative `L` whose determinant on pairs of vectors is a positive (negative) multiple of the
  determinant with the direction `u` of the curve through the centre, which `L` then kills, and
  if the disc crosses the curve in the direction of `u`, then the direction of `F` winds once
  in the positive (negative) sense along the boundary of the disc.

Both signs come from `CGP.exists_hasFDerivAt_disc`, which reads `F` along the disc as a function
of the complex plane and computes the determinant of its derivative at the origin, through
`RibbonGraphB.det3_fderiv_pos_of_preservesAt_space`: a map of space that preserves orientation
at a point has there a derivative of positive determinant.
-/

open Set Metric
open scoped ContDiff Manifold Topology

noncomputable section

namespace RibbonGraphB

/-- A map of space that preserves the orientation of space at a point has there a derivative of
positive determinant. -/
theorem det3_fderiv_pos_of_preservesAt_space {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {q : ℝ × ℝ × ℝ}
    (h : spaceManifoldOrientation.PreservesAt spaceManifoldOrientation f q) :
    0 < det3 (fderiv ℝ f q (1, 0, 0)) (fderiv ℝ f q (0, 1, 0)) (fderiv ℝ f q (0, 0, 1)) := by
  rcases lt_trichotomy
    (det3 (fderiv ℝ f q (1, 0, 0)) (fderiv ℝ f q (0, 1, 0)) (fderiv ℝ f q (0, 0, 1))) 0 with
    hlt | heq | hgt
  · exact absurd h (not_preservesAt_space_of_det3_neg hlt)
  · exfalso
    obtain ⟨A, hA, -⟩ := h
    have hsurj : Function.Surjective (fderiv ℝ f q) := by
      intro v
      obtain ⟨x, hx⟩ := A.surjective v
      refine ⟨x, ?_⟩
      have h1 := hA x
      rw [mfderiv_eq_fderiv] at h1
      exact h1.symm.trans hx
    obtain ⟨x, hx⟩ := hsurj (1, 0, 0)
    obtain ⟨y, hy⟩ := hsurj (0, 1, 0)
    obtain ⟨z, hz⟩ := hsurj (0, 0, 1)
    have h2 := det3_map (fderiv ℝ f q) x y z
    rw [hx, hy, hz, heq] at h2
    simp [det3] at h2
  · exact hgt

end RibbonGraphB

namespace CGP

open RibbonGraphB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {o : Manifold.Orientation 𝓘(ℝ, E) M} {S : Set M} {F : M → ℂ}

/-- The direction `F / |F|` of a continuous complex function `F` whose zeros lie in `S`, on the
complement of `S`. -/
def direction (hF : Continuous F) (hS : ∀ m, F m = 0 → m ∈ S) : C(↥Sᶜ, Circle) :=
  Circle.unitVectorMap (fun x : ↥Sᶜ => F x) (hF.comp continuous_subtype_val)
    fun x h => x.2 (hS _ h)

variable (hF : Continuous F) (hS : ∀ m, F m = 0 → m ∈ S)
  {N : Set (ℝ × ℝ × ℝ)} {β : ℝ × ℝ × ℝ → M}

/-- The flat disc of space: the point `(Re w, Im w, 0)` of a complex number `w`. -/
def flatDisc : ℂ →L[ℝ] ℝ × ℝ × ℝ :=
  Complex.reCLM.prod (Complex.imCLM.prod 0)

/-- The flat disc takes a complex number `w` to the point `(Re w, Im w, 0)`. -/
@[simp]
theorem flatDisc_apply (w : ℂ) : flatDisc w = (w.re, w.im, 0) := rfl

omit [TopologicalSpace M] in
include hS in
/-- On a disc that meets `S` at most at its centre, a function whose zeros lie in `S` and which
does not vanish at the centre has no zero. -/
theorem ne_zero_of_mem_closedBall
    (hmeet : ∀ w ∈ closedBall (0 : ℂ) 1, β (w.re, w.im, 0) ∈ S → w = 0)
    (h0 : F (β 0) ≠ 0) {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1) :
    F (β (w.re, w.im, 0)) ≠ 0 := by
  intro h
  have hw0 : w = 0 := hmeet w hw (hS _ h)
  rw [hw0] at h
  exact h0 h

/-- **No zero, no winding.**  Along the boundary of a disc on which `F` does not vanish, the
direction of `F` does not wind. -/
theorem winding_disc_of_ne_zero
    (hdisc : ∀ w ∈ closedBall (0 : ℂ) 1, (w.re, w.im, 0) ∈ N)
    (hβ : ContinuousOn β N)
    (hmeet : ∀ w ∈ closedBall (0 : ℂ) 1, β (w.re, w.im, 0) ∈ S → w = 0)
    (h0 : F (β 0) ≠ 0)
    (μ : C(Circle, ↥Sᶜ)) (hμ : ∀ z : Circle, (μ z : M) = β ((z : ℂ).re, (z : ℂ).im, 0)) :
    Circle.fundamentalGroupEquiv _ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((FundamentalGroup.circleLoop μ).map (direction hF hS).continuous))) =
        Multiplicative.ofAdd 0 := by
  -- the point `r e^{2πis}` of the disc
  let w : unitInterval × unitInterval → ℂ := fun q =>
    ((q.1 : ℝ) : ℂ) * (Circle.exp (2 * Real.pi * q.2) : ℂ)
  have hw : Continuous w := by fun_prop
  have hw1 : ∀ q, w q ∈ closedBall (0 : ℂ) 1 := by
    intro q
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg q.1.2.1]
    exact q.1.2.2
  have hcont : Continuous fun q => F (β ((w q).re, (w q).im, 0)) := by
    refine hF.comp (hβ.comp_continuous ?_ fun q => hdisc _ (hw1 q))
    fun_prop
  have hne : ∀ q, F (β ((w q).re, (w q).im, 0)) ≠ 0 := fun q =>
    ne_zero_of_mem_closedBall hS hmeet h0 (hw1 q)
  let K : C(unitInterval × unitInterval, Circle) :=
    Circle.unitVectorMap (fun q => F (β ((w q).re, (w q).im, 0))) hcont hne
  have hKw : ∀ q q', w q = w q' → K q = K q' := fun q q' h =>
    Circle.unitVector_congr (by rw [h]) (hne q) (hne q')
  have hK : ∀ r, K (r, 0) = K (r, 1) := fun r => hKw _ _ (by simp [w])
  have key := Circle.fundamentalGroupEquiv_eq_of_freeHomotopy K hK (Path.refl (K (0, 0)))
    ((FundamentalGroup.circleLoop μ).map (direction hF hS).continuous)
    (fun s => hKw (0, 0) (0, s) (by simp [w]))
    (fun s => by
      have h1 : w (1, s) = (Circle.exp (2 * Real.pi * s) : ℂ) := by simp [w]
      have h2 : F (μ (Circle.exp (2 * Real.pi * s)) : M) =
          F (β ((w (1, s)).re, (w (1, s)).im, 0)) := by rw [h1, ← hμ]
      exact Circle.unitVector_congr h2 (h2 ▸ hne (1, s)) (hne (1, s)))
  rw [← key]
  exact map_one _

include hF hS in
/-- **The disc read in the complex plane.**  Let the disc `β` meet `S` at most at its centre
`β 0 = c p`, near which `F`, read in the chart `c`, is `Fh`, vanishing at `p` and differentiable
there with derivative `L`, where `det (L u₁, L u₂) = κ det (u₁, u₂, u)`; let `β` and `c`
preserve orientation at `0` and `p`, and let the differentials of `β` at `0` and of `c` at `p`
send `a` and `u` to the same vector.  Then `w ↦ F (β (Re w, Im w, 0))` extends from the closed
unit disc to a continuous function `h` of the complex plane which vanishes in the closed unit
disc only at the origin and is differentiable there, with a derivative of determinant
`κ a₃ D` for a positive number `D`, `a₃` being the third coordinate of `a`. -/
theorem exists_hasFDerivAt_disc (hN : IsOpen N)
    (hdisc : ∀ w ∈ closedBall (0 : ℂ) 1, (w.re, w.im, 0) ∈ N)
    (hβ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E) ∞ β N)
    (hβo : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt o β 0)
    (hmeet : ∀ w ∈ closedBall (0 : ℂ) 1, β (w.re, w.im, 0) ∈ S → w = 0)
    {c : ℝ × ℝ × ℝ → M} {p : ℝ × ℝ × ℝ} {Fh : ℝ × ℝ × ℝ → ℂ}
    (hc : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E) ∞ c p)
    (hco : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt o c p)
    (hFc : ∀ᶠ q in 𝓝 p, F (c q) = Fh q) (h0 : Fh p = 0)
    {L : ℝ × ℝ × ℝ →L[ℝ] ℂ} (hL : HasFDerivAt Fh L p) {u : ℝ × ℝ × ℝ} {κ : ℝ}
    (hdet : ∀ u₁ u₂, (L u₁).re * (L u₂).im - (L u₁).im * (L u₂).re = κ * det3 u₁ u₂ u)
    (h0β : β 0 = c p) {a : ℝ × ℝ × ℝ}
    (hτ : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E) β 0 a : E) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E) c p u) :
    ∃ (h : ℂ → ℂ) (A : ℂ →L[ℝ] ℂ) (D : ℝ), Continuous h ∧ h 0 = 0 ∧
      (∀ w, w ≠ 0 → ‖w‖ ≤ 1 → h w ≠ 0) ∧ HasFDerivAt h A 0 ∧
      (∀ w, ‖w‖ ≤ 1 → h w = F (β (w.re, w.im, 0))) ∧ 0 < D ∧
      (A 1).re * (A Complex.I).im - (A 1).im * (A Complex.I).re = κ * (a.2.2 * D) := by
  have h0N : (0 : ℝ × ℝ × ℝ) ∈ N := hdisc 0 (mem_closedBall_self zero_le_one)
  have hβ0 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E) ∞ β 0 := hβ.contMDiffAt (hN.mem_nhds h0N)
  -- a local right inverse `g` of the chart `c`
  have hbij : Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E) c p) := by
    obtain ⟨A, hA, -⟩ := hco
    have h1 : ⇑(mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E) c p) = ⇑A := funext fun v => (hA v).symm
    rw [h1]
    exact A.bijective
  obtain ⟨g, hg1, hg2, hg3⟩ :=
    Manifold.exists_contMDiffAt_rightInverse (n := ∞) (by simp) hc hbij
  -- the disc read in the chart
  set ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := g ∘ β with hψ
  have hψ0 : ψ 0 = p := by rw [hψ, Function.comp_apply, h0β, hg1]
  have hψs : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ ψ 0 := hg2.comp_of_eq hβ0 h0β
  have hψd : DifferentiableAt ℝ ψ 0 :=
    (contMDiffAt_iff_contDiffAt.1 hψs).differentiableAt (by simp)
  have hcψ : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ × ℝ), c (ψ q) = β q := by
    have h1 : Filter.Tendsto β (𝓝 0) (𝓝 (c p)) := h0β ▸ hβ0.continuousAt
    exact h1.eventually hg3
  have hFψ : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ × ℝ), F (β q) = Fh (ψ q) := by
    have h1 : Filter.Tendsto ψ (𝓝 0) (𝓝 p) := hψ0 ▸ hψd.continuousAt
    filter_upwards [hcψ, h1.eventually hFc] with q hq1 hq2
    rw [← hq1, hq2]
  -- the chart reading preserves the orientation of space and sends `a` to `u`
  have hψo : spaceManifoldOrientation.PreservesAt spaceManifoldOrientation ψ 0 := by
    have hco' : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt o c
        (ψ 0) := hψ0.symm ▸ hco
    refine Manifold.Orientation.PreservesAt.of_comp_left hco'
      (hβo.congr_of_eventuallyEq ?_) ?_ (hψs.mdifferentiableAt (by simp))
    · filter_upwards [hcψ] with q hq
      exact hq.symm
    · rw [hψ0]
      exact hc.mdifferentiableAt (by simp)
  have hD := det3_fderiv_pos_of_preservesAt_space hψo
  have hψa : fderiv ℝ ψ 0 a = u := by
    have hgd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ℝ × ℝ) g (c p) :=
      hg2.mdifferentiableAt (by simp)
    have hcd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E) c p := hc.mdifferentiableAt (by simp)
    have ec : ∀ x, x = p → ∀ w : ℝ × ℝ × ℝ,
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E) c x w : E) =
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E) c p w := by
      rintro x rfl w
      rfl
    have eg : ∀ y, y = c p → ∀ v : E,
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ℝ × ℝ) g y v : ℝ × ℝ × ℝ) =
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ℝ × ℝ) g (c p) v := by
      rintro y rfl v
      rfl
    -- the differential of `g` inverts that of `c`
    have hinv : ∀ v : E, (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E) c p
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ℝ × ℝ) g (c p) v) : E) = v := by
      intro v
      have h1 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c ∘ g) (c p) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) id (c p) :=
        Filter.EventuallyEq.mfderiv_eq hg3
      rw [mfderiv_id, mfderiv_comp (c p) (hg1.symm ▸ hcd) hgd] at h1
      exact (ec _ hg1 _).symm.trans (DFunLike.congr_fun h1 v)
    have h1 : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ψ 0 =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ℝ × ℝ) g (β 0)).comp
          (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E) β 0) :=
      mfderiv_comp 0 (h0β.symm ▸ hgd) (hβ0.mdifferentiableAt (by simp))
    rw [← mfderiv_eq_fderiv, h1]
    change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ℝ × ℝ) g (β 0)
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E) β 0 a) : ℝ × ℝ × ℝ) = u
    refine (eg _ h0β _).trans (Eq.trans ?_ (hbij.1 (hinv _)))
    exact congrArg (fun v : E => (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ℝ × ℝ) g (c p) v : ℝ × ℝ × ℝ)) hτ
  refine ⟨fun w => F (β (flatDisc (Sphere3.clampDisc w))),
    (L.comp (fderiv ℝ ψ 0)).comp flatDisc, _, ?_, ?_, ?_, ?_, ?_, hD, ?_⟩
  · exact hF.comp (hβ.continuousOn.comp_continuous
      (flatDisc.continuous.comp Sphere3.continuous_clampDisc)
      fun w => hdisc _ (mem_closedBall_zero_iff.2 (Sphere3.norm_clampDisc_le w)))
  · show F (β (flatDisc (Sphere3.clampDisc 0))) = 0
    rw [Sphere3.clampDisc_of_norm_le (by simp), map_zero, h0β, hFc.self_of_nhds, h0]
  · intro w hw hw1 h
    have h' : F (β (flatDisc (Sphere3.clampDisc w))) = 0 := h
    rw [Sphere3.clampDisc_of_norm_le hw1] at h'
    exact hw (hmeet w (mem_closedBall_zero_iff.2 hw1) (hS _ h'))
  · have h1 : HasFDerivAt (fun w : ℂ => Fh (ψ (flatDisc w)))
        ((L.comp (fderiv ℝ ψ 0)).comp flatDisc) 0 := by
      have hL' : HasFDerivAt Fh L (ψ (flatDisc 0)) := by
        rw [map_zero, hψ0]
        exact hL
      have hψ' : HasFDerivAt ψ (fderiv ℝ ψ 0) (flatDisc 0) := by
        rw [map_zero]
        exact hψd.hasFDerivAt
      exact (hL'.comp (flatDisc 0) hψ').comp 0 flatDisc.hasFDerivAt
    refine h1.congr_of_eventuallyEq ?_
    have h2 : ∀ᶠ w in 𝓝 (0 : ℂ), F (β (flatDisc w)) = Fh (ψ (flatDisc w)) := by
      have h3 : Filter.Tendsto flatDisc (𝓝 (0 : ℂ)) (𝓝 (0 : ℝ × ℝ × ℝ)) := by
        have h4 := flatDisc.continuous.continuousAt (x := (0 : ℂ))
        rwa [ContinuousAt, map_zero] at h4
      exact h3.eventually hFψ
    filter_upwards [h2, ball_mem_nhds (0 : ℂ) one_pos] with w hw hw1
    show F (β (flatDisc (Sphere3.clampDisc w))) = _
    rw [Sphere3.clampDisc_of_norm_le (mem_ball_zero_iff.1 hw1).le]
    exact hw
  · intro w hw
    show F (β (flatDisc (Sphere3.clampDisc w))) = _
    rw [Sphere3.clampDisc_of_norm_le hw]
    rfl
  · have h1 : flatDisc 1 = (1, 0, 0) := by simp
    have h2 : flatDisc Complex.I = (0, 1, 0) := by simp
    simp only [ContinuousLinearMap.comp_apply]
    have h3 : det3 (1, 0, 0) (0, 1, 0) a = a.2.2 := by simp [det3]
    rw [h1, h2, hdet, ← hψa, det3_map, h3, mul_comm a.2.2]

include hF hS in
/-- Along the boundary of the disc, the function `F` is a positive multiple of its direction. -/
theorem exists_pos_mul_direction (μ : C(Circle, ↥Sᶜ))
    (hμ : ∀ z : Circle, (μ z : M) = β ((z : ℂ).re, (z : ℂ).im, 0)) {h : ℂ → ℂ}
    (hh : ∀ w, ‖w‖ ≤ 1 → h w = F (β (w.re, w.im, 0))) (s : unitInterval) :
    ∃ c : ℝ, 0 < c ∧ h (Complex.exp (2 * Real.pi * s * Complex.I)) =
      c * (((FundamentalGroup.circleLoop μ).map (direction hF hS).continuous) s : ℂ) := by
  set z : Circle := Circle.exp (2 * Real.pi * s) with hz
  have hzc : Complex.exp (2 * Real.pi * s * Complex.I) = (z : ℂ) := by
    rw [hz, Circle.coe_exp]
    push_cast
    rfl
  have hne : F (μ z : M) ≠ 0 := fun h0 => (μ z).2 (hS _ h0)
  refine ⟨‖F (μ z : M)‖, norm_pos_iff.2 hne, ?_⟩
  rw [hzc, hh _ (Circle.norm_coe z).le, ← hμ]
  exact Circle.norm_mul_unitVector _ hne

/-- **A positive crossing winds once.**  Near the centre `β 0 = c p` of the disc the function
`F`, read in the chart `c`, is `Fh`, which vanishes at `p` and has there a derivative `L` with
`det (L u₁, L u₂) = κ det (u₁, u₂, u)` for a positive `κ`, so that `L` kills `u`; the disc
crosses the curve through `c p` in the direction of `u`. -/
theorem winding_disc_pos (hN : IsOpen N)
    (hdisc : ∀ w ∈ closedBall (0 : ℂ) 1, (w.re, w.im, 0) ∈ N)
    (hβ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E) ∞ β N)
    (hβo : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt o β 0)
    (hmeet : ∀ w ∈ closedBall (0 : ℂ) 1, β (w.re, w.im, 0) ∈ S → w = 0)
    {c : ℝ × ℝ × ℝ → M} {p : ℝ × ℝ × ℝ} {Fh : ℝ × ℝ × ℝ → ℂ}
    (hc : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E) ∞ c p)
    (hco : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt o c p)
    (hFc : ∀ᶠ q in 𝓝 p, F (c q) = Fh q) (h0 : Fh p = 0)
    {L : ℝ × ℝ × ℝ →L[ℝ] ℂ} (hL : HasFDerivAt Fh L p) {u : ℝ × ℝ × ℝ}
    {κ : ℝ} (hκ : 0 < κ)
    (hdet : ∀ u₁ u₂, (L u₁).re * (L u₂).im - (L u₁).im * (L u₂).re = κ * det3 u₁ u₂ u)
    (h0β : β 0 = c p) {a : ℝ × ℝ × ℝ} (ha : 0 < a.2.2)
    (hτ : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E) β 0 a : E) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E) c p u)
    (μ : C(Circle, ↥Sᶜ)) (hμ : ∀ z : Circle, (μ z : M) = β ((z : ℂ).re, (z : ℂ).im, 0)) :
    Circle.fundamentalGroupEquiv _ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((FundamentalGroup.circleLoop μ).map (direction hF hS).continuous))) =
        Multiplicative.ofAdd 1 := by
  obtain ⟨h, A, D, hhc, hh0, hne, hA, hh, hD, hdetA⟩ :=
    exists_hasFDerivAt_disc hF hS hN hdisc hβ hβo hmeet hc hco hFc h0 hL hdet h0β hτ
  refine Circle.winding_of_hasFDerivAt_pos hhc hh0 hne hA ?_ _
    (exists_pos_mul_direction hF hS μ hμ hh)
  rw [hdetA]
  exact mul_pos hκ (mul_pos ha hD)

/-- **A negative crossing winds once backwards.**  As `CGP.winding_disc_pos`, with a negative
`κ`. -/
theorem winding_disc_neg (hN : IsOpen N)
    (hdisc : ∀ w ∈ closedBall (0 : ℂ) 1, (w.re, w.im, 0) ∈ N)
    (hβ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E) ∞ β N)
    (hβo : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt o β 0)
    (hmeet : ∀ w ∈ closedBall (0 : ℂ) 1, β (w.re, w.im, 0) ∈ S → w = 0)
    {c : ℝ × ℝ × ℝ → M} {p : ℝ × ℝ × ℝ} {Fh : ℝ × ℝ × ℝ → ℂ}
    (hc : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E) ∞ c p)
    (hco : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt o c p)
    (hFc : ∀ᶠ q in 𝓝 p, F (c q) = Fh q) (h0 : Fh p = 0)
    {L : ℝ × ℝ × ℝ →L[ℝ] ℂ} (hL : HasFDerivAt Fh L p) {u : ℝ × ℝ × ℝ}
    {κ : ℝ} (hκ : κ < 0)
    (hdet : ∀ u₁ u₂, (L u₁).re * (L u₂).im - (L u₁).im * (L u₂).re = κ * det3 u₁ u₂ u)
    (h0β : β 0 = c p) {a : ℝ × ℝ × ℝ} (ha : 0 < a.2.2)
    (hτ : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E) β 0 a : E) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, E) c p u)
    (μ : C(Circle, ↥Sᶜ)) (hμ : ∀ z : Circle, (μ z : M) = β ((z : ℂ).re, (z : ℂ).im, 0)) :
    Circle.fundamentalGroupEquiv _ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((FundamentalGroup.circleLoop μ).map (direction hF hS).continuous))) =
        Multiplicative.ofAdd (-1) := by
  obtain ⟨h, A, D, hhc, hh0, hne, hA, hh, hD, hdetA⟩ :=
    exists_hasFDerivAt_disc hF hS hN hdisc hβ hβo hmeet hc hco hFc h0 hL hdet h0β hτ
  refine Circle.winding_of_hasFDerivAt_neg hhc hh0 hne hA ?_ _
    (exists_pos_mul_direction hF hS μ hμ hh)
  rw [hdetA]
  exact mul_neg_of_neg_of_pos hκ (mul_pos ha hD)

end CGP
