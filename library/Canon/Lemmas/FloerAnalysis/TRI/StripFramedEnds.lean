/-
The framed structures along a part of the strip in its ends.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedFrames
import Canon.Lemmas.FloerAnalysis.TRI.StripEndFields
import Canon.Lemmas.FloerAnalysis.TRI.ScaledFrame

/-!
# The ends of the framed structures along a part of the strip

For a family of nearly symmetric structures over a part of the strip, read at a section in a frame,
the scaled structures tend in the coordinate of an end with their derivatives to those of the path
of the end at the zero section, which are tamed also after turning by the speeds `φ` of the frame,
and the term of order zero tends to `i φ`.

## Main definitions

* `FloerAnalysis.stripStructure`, `FloerAnalysis.stripTerm`: the structures and the term.
* `FloerAnalysis.IsStripFrame`: a frame of a chart family along a section.

## Main results

* `FloerAnalysis.MultiAnalyticData.isTurnedEnd_strip`: the turned end.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter HeegaardFloer HeegaardFloer.PathCoefficients
open ContinuousLinearMap (inr inl)

noncomputable section

namespace FloerAnalysis

open Gauge GLUB IndexBridge

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

open Classical in
/-- The scaled structures of the family `J` at the section `f`, in the frame `Q`; `i` off `Dom`. -/
def stripStructure (Dom : Set (ℝ × ℝ)) (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X)
    (Q : (ℝ × ℝ) × (Fin d → ℂ) → RealLinearMaps d)
    (J : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (f : ℝ × ℝ → Fin d → ℂ) (q : ℝ × ℝ × ℝ) : RealLinearMaps d :=
  if q.2 ∈ Dom then scaledFrame Φ Q q.1 (J q.2) (q.2, f q.2) else mulI d

/-- On `Dom` it is the scaled structure. -/
theorem stripStructure_of_mem {Dom : Set (ℝ × ℝ)} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
    {Q : (ℝ × ℝ) × (Fin d → ℂ) → RealLinearMaps d}
    {J : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {f : ℝ × ℝ → Fin d → ℂ} {x : ℝ × ℝ} (hx : x ∈ Dom) (τ : ℝ) :
    stripStructure Dom Φ Q J f (τ, x) = scaledFrame Φ Q τ (J x) (x, f x) := by
  classical
  exact if_pos hx

/-- The term of order zero of the linearisation at the section `f` in the frame `Q`. -/
def stripTerm (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (Q : (ℝ × ℝ) × (Fin d → ℂ) → RealLinearMaps d)
    (J : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (f : ℝ × ℝ → Fin d → ℂ) : ℝ × ℝ → RealLinearMaps d :=
  frameTerm (fun x v => chartA Φ (fun _ => J x) (x, v))
    (fun x v => chartB Φ (fun _ => J x) (x, v)) f fun x => Q (x, f x)

/-- `Q` is a frame of the multiplication by `i` of the chart family `Φ` on the `r`-ball over `Dom`
that keeps real vectors on the edges, and `f` is a smooth section with values of norm at most
`r' < r`, real on the edges. -/
structure IsStripFrame (Dom : Set (ℝ × ℝ)) (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X)
    (Q : (ℝ × ℝ) × (Fin d → ℂ) → RealLinearMaps d) (f : ℝ × ℝ → Fin d → ℂ) (ρ r r' : ℝ) :
    Prop where
  radius_pos : 0 < r
  radius_lt : r < ρ
  value_lt : r' < r
  norm_le : ∀ x, ‖f x‖ ≤ r'
  smooth : ContDiffOn ℝ ∞ f Dom
  real : ∀ x ∈ Dom, x.1 = 0 ∨ x.1 = 1 → ∀ k, (f x k).im = 0
  frame_smooth : ContDiffOn ℝ ∞ Q (Dom ×ˢ closedBall 0 r)
  frame : ∀ z ∈ Dom ×ˢ closedBall (0 : Fin d → ℂ) r,
    IsUnit (Q z) ∧ Q z * mulI d = chartI Φ z * Q z
  frame_real : ∀ p ∈ Dom, p.1 = 0 ∨ p.1 = 1 → ∀ w ∈ closedBall (0 : Fin d → ℂ) r,
    (∀ k, (w k).im = 0) → ∀ u, (∀ k, (Q (p, w) u k).im = 0) ↔ ∀ k, (u k).im = 0

/-- The values of the section lie in the ball of the frame and in that of the chart. -/
theorem IsStripFrame.mem_ball {Dom : Set (ℝ × ℝ)} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
    {Q : (ℝ × ℝ) × (Fin d → ℂ) → RealLinearMaps d} {f : ℝ × ℝ → Fin d → ℂ} {ρ r r' : ℝ}
    (h : IsStripFrame Dom Φ Q f ρ r r') (x : ℝ × ℝ) :
    f x ∈ closedBall (0 : Fin d → ℂ) r ∧ f x ∈ ball (0 : Fin d → ℂ) ρ :=
  ⟨mem_closedBall_zero_iff.2 ((h.norm_le x).trans h.value_lt.le),
    mem_ball_zero_iff.2 (((h.norm_le x).trans h.value_lt.le).trans_lt h.radius_lt)⟩

/-- The zero section of a static chart family lies in its source. -/
theorem IsStaticChart.zero_mem {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
    {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {ρ : ℝ} {Dom : Set (ℝ × ℝ)} {U : Set ℝ}
    {W : ℝ × ℝ → ℝ × ℝ} (hc : IsStaticChart Φ V ρ Dom U W) {p : ℝ × ℝ} (hp : p ∈ Dom) :
    ((p, 0) : (ℝ × ℝ) × (Fin d → ℂ)) ∈ V :=
  hc.subset_source ⟨hp, mem_ball_self hc.radius_pos⟩

/-- Deep in an end the value with the flattened argument tends to that at the end point. -/
theorem tendsto_flat_endFilter {G : Type*} [TopologicalSpace G] {g : ℝ × ℝ → G} {τ s : ℝ}
    {l : Filter ℝ} (hg : ContinuousWithinAt g (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (τ, s)) :
    Tendsto (fun q : ℝ × ℝ × ℝ => g (q.1, q.2.1)) (endFilter τ s l) (𝓝 (g (τ, s))) := by
  refine hg.tendsto.comp ?_
  rw [nhdsWithin_prod_eq]
  exact tendsto_fst.prodMk (tendsto_fst.comp tendsto_snd)

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)
  {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Q : (ℝ × ℝ) × (Fin D.d → ℂ) → RealLinearMaps D.d} {f : ℝ × ℝ → Fin D.d → ℂ}
  {ρ r r' : ℝ} {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))} {Dom : Set (ℝ × ℝ)}
  {l : Filter ℝ} {U : Set ℝ} {W : ℝ × ℝ → ℝ × ℝ} {κ : ℝ × ℝ → ℂ} {θ : ℝ × ℝ → ℝ}
  (hc : IsStaticChart Φ V ρ Dom U W) (hQ : IsStripFrame Dom Φ Q f ρ r r')
  (hQT : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ U, ∀ t' ∈ U, ∀ w, Q (W (s, t), w) = Q (W (s, t'), w))
  (hedge : ∀ p ∈ Dom, p.1 = 0 ∨ p.1 = 1 → ∃ k : Fin N,
    ∀ u ∈ ball (0 : Fin D.d → ℂ) ρ, u ∈ realVectors D.d → Φ (p, u) ∈ torus (range ∘ D.curve k))
  {Je : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hJe : ∀ σ ∈ Icc (0 : ℝ) 1,
    IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric fun _ => Je σ)
  (hJec : ∀ x₀ : SymmetricProductSpace D.Surface D.d, ContDiffOn ℝ ∞
    (fun q : ℝ × (Fin D.d → ℂ) => coefficients (fun _ => Je q.1) x₀ (0, q.2))
    (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target))

include Δ hc hQ hJe hJec in
/-- **The field of scaled structures of an end**, in the parameter, the angle, the abscissa and the
value. -/
theorem contDiffOn_stripEndField {γ : ℝ → ℝ × ℝ} (hγ : ContDiffOn ℝ ∞ γ (Icc 0 1))
    (hγm : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ Dom) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ × (Fin D.d → ℂ) =>
        scaledFrame Φ Q q.1 (Je q.2.1) (γ q.2.2.1, q.2.2.2))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ closedBall 0 r) := by
  set Ω := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : Fin D.d → ℂ) r
  have hπ : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ × (Fin D.d → ℂ) => (γ q.2.2.1, q.2.2.2)) Ω :=
    (hγ.comp (f := fun q : ℝ × ℝ × ℝ × (Fin D.d → ℂ) => q.2.2.1)
      (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffOn
      fun q hq => hq.2.2.1).prodMk (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffOn
  have hmem : MapsTo (fun q : ℝ × ℝ × ℝ × (Fin D.d → ℂ) => (γ q.2.2.1, q.2.2.2)) Ω
      (Dom ×ˢ closedBall 0 r) := fun q hq => ⟨hγm _ hq.2.2.1, hq.2.2.2⟩
  have hV : MapsTo (fun q : ℝ × ℝ × ℝ × (Fin D.d → ℂ) => (γ q.2.2.1, q.2.2.2)) Ω V :=
    fun q hq => hc.subset_source ⟨(hmem hq).1, closedBall_subset_ball hQ.radius_lt (hmem hq).2⟩
  have hco : ∀ x₀, ContDiffOn ℝ ∞ (fun b : (ℝ × ℝ × ℝ × (Fin D.d → ℂ)) × (Fin D.d → ℂ) =>
      coefficients (fun _ => Je b.1.2.1) x₀ (0, b.2))
      (Ω ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target) := fun x₀ =>
    (hJec x₀).comp (f := fun b : (ℝ × ℝ × ℝ × (Fin D.d → ℂ)) × (Fin D.d → ℂ) => (b.1.2.1, b.2))
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).contDiffOn.prodMk contDiffOn_snd)
      fun q hq => ⟨hq.1.2.1, hq.2⟩
  have hQs : ContDiffOn ℝ ∞
      (fun q : ℝ × ℝ × ℝ × (Fin D.d → ℂ) => Q (γ q.2.2.1, q.2.2.2)) Ω :=
    hQ.frame_smooth.comp hπ hmem
  have hu : ∀ q ∈ Ω, IsUnit (Q (γ q.2.2.1, q.2.2.2)) := fun q hq => (hQ.frame _ (hmem hq)).1
  exact Δ.contDiffOn_scaledFrame hc.isOpen_source hc.contMDiffOn hc.isInvertible (Ω := Ω)
    (τ := fun q : ℝ × ℝ × ℝ × (Fin D.d → ℂ) => q.1) (js := fun q => Je q.2.1) hπ hV
    contDiffOn_fst (fun q hq => hq.1) (fun q hq => hJe _ hq.2.1) hco hQs hu

variable {J : ℝ × ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  (hJ : ∀ c ∈ Dom,
    IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric fun _ => J c)
  (hJc : ∀ x₀ : SymmetricProductSpace D.Surface D.d, ContDiffOn ℝ ∞
    (fun q : (ℝ × ℝ) × (Fin D.d → ℂ) => coefficients (fun _ => J q.1) x₀ (0, q.2))
    (Dom ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target))
  (he : IsStripEnd Dom J Je l U W κ θ) {t₀ : ℝ} (ht₀ : t₀ ∈ U)
  {q₀ : SymmetricProductSpace D.Surface D.d} {k₀ : Fin N} (hk₀ : q₀ ∈ torus (range ∘ D.curve k₀))
  (hq₀ : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ U, Φ (W w, 0) = q₀)
  {φ : Fin D.d → ℝ}
  (hbridge : ∀ s ∈ Icc (0 : ℝ) 1, ∃ Q' B : RealLinearMaps D.d,
    HasDerivWithinAt (fun a => Q (W (a, t₀), 0)) Q' (Icc 0 1) s ∧
    HasFDerivAt (fun w => Punctured.cornerFactor
      (chartA Φ (fun _ => J (W (s, t₀))) (W (s, t₀), w)) (κ (s, t₀))
      (chartB Φ (fun _ => J (W (s, t₀))) (W (s, t₀), w))) B 0 ∧
    ∀ u, Q' u + B (Q (W (s, t₀), 0) u) = Q (W (s, t₀), 0) fun k => (φ k * Complex.I) * u k)

include Δ hc hJ he ht₀ hq₀ hbridge in
/-- The frame followed by the fibre derivative has the logarithmic derivative `i φ` along the base
curve. -/
theorem hasDerivWithinAt_stripEndFrame {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun a => fibreDeriv Φ (W (a, t₀), 0) * Q (W (a, t₀), 0))
      ((fibreDeriv Φ (W (s, t₀), 0) * Q (W (s, t₀), 0)).comp
        (CR.diagTerm (fun k _ => φ k) (0, 0))) (Icc 0 1) s := by
  obtain ⟨-, -, hγm⟩ := he.contDiffOn_base ht₀
  obtain ⟨Q', B, hQ', hB, hQB⟩ := hbridge s hs
  have hstat : ∀ᶠ w in 𝓝 (0 : Fin D.d → ℂ),
      (fun t' => Φ (W (s, t'), w)) =ᶠ[𝓝 t₀] fun _ => Φ (W (s, t₀), w) := by
    filter_upwards [ball_mem_nhds (0 : Fin D.d → ℂ) hc.radius_pos] with w hw
    filter_upwards [he.isOpen.mem_nhds ht₀] with t' ht'
    exact (hc.static s hs t' ht' t₀ ht₀ w hw).1
  obtain ⟨D', hD', hB'⟩ := exists_end_derivative hc.isOpen_source hc.contMDiffOn hc.isInvertible hs
    (he.hasFDerivAt (s, t₀) ⟨hs, ht₀⟩).1 (fun a ha => hc.zero_mem (hγm a ha))
    (fun a ha => hq₀ (a, t₀) ⟨ha, ht₀⟩) hstat
  have hsq : ∀ q u, flatPath (fun _ => J (W (s, t₀))) (W (s, t₀)).1 q
      (flatPath (fun _ => J (W (s, t₀))) (W (s, t₀)).1 q u) = -u := fun q u =>
    (hJ _ (hγm s hs)).1.1 0 (left_mem_Icc.2 zero_le_one) q u
  have hBeq := hB.unique (hB' (fun _ => J (W (s, t₀))) (Or.inr hsq))
  refine (hD'.clm_comp hQ').congr_deriv (ContinuousLinearMap.ext fun u => ?_)
  have hinv := hc.isInvertible _ (hc.zero_mem (hγm s hs))
  simp only [add_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    CR.diagTerm_apply]
  rw [← hQB u, hBeq, map_add, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.ringInverse_eq_inverse, hinv.self_apply_inverse, add_comm]

include Δ hc hQ hQT hedge hJ hJe hJec hJc he ht₀ hk₀ hq₀ hbridge in
/-- **The turned end.** -/
theorem isTurnedEnd_strip
    (hf₀ : ∀ s ∈ Icc (0 : ℝ) 1,
      Tendsto (fun w => f (W w)) ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 0) ∧
        Tendsto (fderivWithin ℝ (fun w => f (W w)) strip) ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 0)) :
    Punctured.IsTurnedEnd l φ (fun q => stripStructure Dom Φ Q J f (q.1, W q.2))
      (fun w => Punctured.cornerFactor (stripStructure Dom Φ Q J f (1, W w)) (κ w) *
        stripTerm Φ Q J f (W w))
      fun a => scaledFrame Φ Q a.1 (Je a.2) (W (a.2, t₀), 0) := by
  obtain ⟨hγ, -, hγm⟩ := he.contDiffOn_base ht₀
  have hr0 : (0 : Fin D.d → ℂ) ∈ closedBall (0 : Fin D.d → ℂ) r :=
    mem_closedBall_self hQ.radius_pos.le
  have hinv : ∀ s ∈ Icc (0 : ℝ) 1, (fibreDeriv Φ (W (s, t₀), 0)).IsInvertible := fun s hs =>
    hc.isInvertible _ (hc.zero_mem (hγm s hs))
  have hfr : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (Q (W (s, t₀), 0)) ∧
      Q (W (s, t₀), 0) * mulI D.d = chartI Φ (W (s, t₀), 0) * Q (W (s, t₀), 0) := fun s hs =>
    hQ.frame _ ⟨hγm s hs, hr0⟩
  have hedge₀ : ∀ s : ℝ, s = 0 ∨ s = 1 →
      MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin D.d → ℂ)) 𝓘(ℝ, Fin D.d → ℂ) Φ (W (s, t₀), 0) ∧
      (∃ k : Fin N, ∀ u ∈ ball (0 : Fin D.d → ℂ) ρ, u ∈ realVectors D.d →
        Φ (W (s, t₀), u) ∈ torus (range ∘ D.curve k)) ∧
      ∀ u : Fin D.d → ℂ, (∀ k, (u k).im = 0) → ∀ k, (Q (W (s, t₀), 0) u k).im = 0 :=
    fun s hs => by
      have hs' : s ∈ Icc (0 : ℝ) 1 := by rcases hs with rfl | rfl <;> simp
      have he' := (he.point (s, t₀) ⟨hs', ht₀⟩).2 hs
      exact ⟨mdifferentiableAt_of_contMDiffOn hc.isOpen_source hc.contMDiffOn
          (hc.zero_mem (hγm s hs')), hedge _ (hγm s hs') he',
        fun u hu => (hQ.frame_real _ (hγm s hs') he' 0 hr0 (fun _ => Complex.zero_im) u).2 hu⟩
  set F : ℝ × ℝ × ℝ × (Fin D.d → ℂ) → RealLinearMaps D.d :=
    fun q => scaledFrame Φ Q q.1 (Je q.2.1) (W (q.2.2.1, t₀), q.2.2.2)
  set S := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : Fin D.d → ℂ) r
  have hF : ContDiffOn ℝ ∞ F S := Δ.contDiffOn_stripEndField hc hQ hJe hJec hγ hγm
  have hlim : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      Tendsto (fun q => stripStructure Dom Φ Q J f (q.1, W q.2)) (endFilter τ s l)
          (𝓝 (F (τ, s, s, 0))) ∧
        Tendsto (fderivWithin ℝ (fun q => stripStructure Dom Φ Q J f (q.1, W q.2))
          (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ)) (endFilter τ s l)
          (𝓝 (fderivWithin ℝ (fun q : ℝ × ℝ × ℝ => F (q.1, q.2.1, q.2.1, 0))
            (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) (τ, s, 0))) := by
    intro τ hτ s hs
    obtain ⟨hθ₀, hθ₁⟩ := he.tendsto s hs
    have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc zero_lt_one).prod
      ((uniqueDiffOn_Icc zero_lt_one).prod ((uniqueDiffOn_Icc zero_lt_one).prod
        (uniqueDiffOn_convex (convex_closedBall _ _)
          (by rw [interior_closedBall _ hQ.radius_pos.ne']
              exact ⟨0, mem_ball_self hQ.radius_pos⟩))))
    set δ : ℝ × ℝ → ℝ × (Fin D.d → ℂ) := fun w => (θ w - w.1, f (W w))
    have hsnd : Tendsto (fun q : ℝ × ℝ × ℝ => q.2) (endFilter τ s l)
        ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) := tendsto_snd
    have hfd : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ U,
        DifferentiableWithinAt ℝ (fun w => f (W w)) strip w := fun w hw =>
      (he.fderivWithin_comp_end hw
        (he.differentiableWithinAt_strip hQ.smooth (he.point w hw).1)).1
    have hδ₁ : Tendsto (fderivWithin ℝ δ strip) ((𝓝[Icc (0 : ℝ) 1] s) ×ˢ l) (𝓝 0) := by
      refine Tendsto.congr' ((he.eventually_mem s).mono fun w hw =>
        (DifferentiableWithinAt.fderivWithin_prodMk (he.differentiable w hw) (hfd w hw)
          (((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ) w ⟨hw.1, trivial⟩)).symm) ?_
      have h0 : (0 : ℝ × ℝ →L[ℝ] ℝ).prod (0 : ℝ × ℝ →L[ℝ] Fin D.d → ℂ) = 0 :=
        ContinuousLinearMap.ext fun _ => rfl
      simpa [h0] using tendsto_clm_prod hθ₁ (hf₀ s hs).2
    obtain ⟨h1, h2⟩ := Punctured.tendsto_comp_end
      (K := fun q : ℝ × ℝ × ℝ => stripStructure Dom Φ Q J f (q.1, W q.2)) (F := F)
      (Dom := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) (z := (τ, s, (0 : ℝ))) (δ := δ)
      uniqueDiffOn_domain (he.isOpen.preimage (continuous_snd.comp continuous_snd)) hS hF
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
          (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod 0)))
      0 ((0 : ℝ × (Fin D.d → ℂ) →L[ℝ] ℝ).prod ((ContinuousLinearMap.fst ℝ ℝ (Fin D.d → ℂ)).prod
        ((0 : ℝ × (Fin D.d → ℂ) →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ (Fin D.d → ℂ)))))
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) (fun q hq => ⟨hq.2.1, trivial⟩)
      (fun q hq => by simpa [S] using ⟨hq.1, hq.2.1, hQ.radius_pos.le⟩)
      (fun q hq => (he.differentiable q.2 ⟨hq.1.2.1, hq.2⟩).prodMk (hfd q.2 ⟨hq.1.2.1, hq.2⟩))
      (fun q hq => by
        have hw : q.2 ∈ Icc (0 : ℝ) 1 ×ˢ U := ⟨hq.1.2.1, hq.2⟩
        obtain ⟨hfam, hθm⟩ := he.family q.2 hw
        refine ⟨?_, by simpa [S, δ] using ⟨hq.1.1, hθm, hw.1,
          mem_closedBall_zero_iff.1 (hQ.mem_ball (W q.2)).1⟩⟩
        rw [stripStructure_of_mem (he.point q.2 hw).1, hfam]
        have hA : chartA Φ (Scaling.scaledPath (fun _ _ => q.1) fun _ => Je (θ q.2))
            (W q.2, f (W q.2)) = chartA Φ (Scaling.scaledPath (fun _ _ => q.1) fun _ => Je (θ q.2))
            (W (q.2.1, t₀), f (W q.2)) :=
          hc.chartA_static ht₀ hw (hQ.mem_ball _).2
            (Scaling.scaledPath (fun _ _ => q.1) (fun _ => Je (θ q.2)) 0)
        have hQw := hQT q.2.1 hw.1 q.2.2 hw.2 t₀ ht₀ (f (W q.2))
        simp only [F, δ, scaledFrame, hA, hQw]
        simp)
      ((Punctured.eventually_end he.mem).mono fun q hq => ⟨⟨hq.1, hq.2.1, trivial⟩, hq.2.2⟩)
      ⟨hτ, hs, trivial⟩
      (tendsto_flat_endFilter (g := fun a : ℝ × ℝ => (a.1, a.2, a.2, (0 : Fin D.d → ℂ)))
        (continuous_fst.prodMk (continuous_snd.prodMk
          (continuous_snd.prodMk continuous_const))).continuousWithinAt)
      ((hθ₀.prodMk_nhds (hf₀ s hs).1).comp hsnd) (hδ₁.comp hsnd)
    exact ⟨by simpa using h1, by simpa using h2⟩
  refine ⟨⟨fun τ hτ s hs _ w => ?_, fun s hs _ w => ?_, fun τ hτ s hs _ => ?_⟩, ?_,
    fun τ hτ => ?_, fun τ hτ s hs => (hlim τ hτ s hs).1, fun τ hτ s hs => (hlim τ hτ s hs).2,
    fun s hs => ?_⟩
  · exact Δ.scaledFrame_sq (hJe s hs) (hinv s hs) (hfr s hs).1 (hfr s hs).2 hτ w
  · show scaledFrame Φ Q 0 (Je s) (W (s, t₀), 0) w = _
    rw [scaledFrame_zero (hinv s hs) (hfr s hs).1 (hfr s hs).2]
    rfl
  · exact Δ.exists_scaledFrame_form (hJe s hs) (hinv s hs) (hfr s hs).1 (hfr s hs).2 hτ
      (P := s = 0 ∨ s = 1) (ρ := ρ)
      (fun he' => ⟨mem_ball_self hc.radius_pos, fun _ => Complex.zero_im, (hedge₀ s he').1,
        (hedge₀ s he').2.1⟩) fun he' => (hedge₀ s he').2.2
  · exact hF.comp (f := fun q : ℝ × ℝ × ℝ => (q.1, q.2.1, q.2.1, (0 : Fin D.d → ℂ)))
      (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
        ((contDiff_fst.comp contDiff_snd).prodMk contDiff_const))).contDiffOn
      fun q hq => ⟨hq.1, hq.2.1, hq.2.1, hr0⟩
  · exact Δ.isTurnedTame_scaledFrame (γ := fun a => W (a, t₀)) hJe hk₀
      (fun s hs => ⟨hinv s hs, (hfr s hs).1, (hfr s hs).2, hq₀ (s, t₀) ⟨hs, ht₀⟩⟩)
      hc.radius_pos hedge₀
      (fun s hs => Δ.hasDerivWithinAt_stripEndFrame hc hJ he ht₀ hq₀ hbridge hs) hτ
  · obtain ⟨Q', B, hQ', hB, hQB⟩ := hbridge s hs
    refine (he.tendsto_frameTerm hc ht₀ hQ.smooth (fun w => (hQ.mem_ball w).2)
      hQ.norm_le hQ.value_lt hQ.radius_pos hQ.frame_smooth (fun z hz => (hQ.frame z hz).1)
      hQT hJc hJec
      (fun c hcm q u => (hJ c hcm).1.1 0 (left_mem_Icc.2 zero_le_one) q u) hq₀ hs (hf₀ s hs).1
      (hf₀ s hs).2 hQ' hB hQB).congr' ((he.eventually_mem s).mono fun w hw => ?_)
    beta_reduce
    rw [stripStructure_of_mem (he.point w hw).1,
      Δ.scaledFrame_one (hJ _ ((he.point w hw).1))]
    rfl

end MultiAnalyticData

end FloerAnalysis
