/-
Kernel elements of the linearised equation at a disc, as vector fields along it.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.InteriorSmooth
import Canon.Lemmas.FloerAnalysis.GLUA.RegularTransport
import Canon.Lemmas.FloerAnalysis.GLUB.SectionOfZero
import Canon.Lemmas.FloerAnalysis.TR.DiagramSetting
import Canon.Lemmas.FloerAnalysis.TR.SectionConvergence

/-!
# Kernel fields along a disc

An element `δ` of the kernel of the linearisation at a disc, in a chart family along it, gives
the vector field `dΦ δ` along the disc.  It is smooth inside, where its image under a map to the
plane that intertwines the structure with `i` is holomorphic, it is tangent to the tori on the
edges and it tends to zero at the ends.

## Main definitions

* `FloerAnalysis.GLUA.IsKernelField`: these properties, without a chart.

## Main results

* `FloerAnalysis.GLUA.contDiffOn_rep_of_mem_ker`: kernel elements are classical solutions.
* `FloerAnalysis.GLUA.isKernelField_of_mem_ker`: they give kernel fields.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory ContinuousLinearMap HeegaardFloer

noncomputable section

namespace FloerAnalysis.GLUA

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The derivative at a point of a map of the manifold to a vector space, between the model
spaces. -/
def valueDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : X → E) (z : X) :
    (Fin d → ℂ) →L[ℝ] E :=
  mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) F z

variable {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {J : ℝ → ∀ z : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) z}

/-- The equation at a point of a family is the fibre derivative of its expression in the
family. -/
theorem flatDeriv_expression {q : (ℝ × ℝ) × (Fin d → ℂ)}
    (hinv : (GLUB.fibreDeriv Φ q).IsInvertible) (g k : Fin d → ℂ) :
    GLUB.flatDeriv Φ q ((1, 0), g) + GLUB.flatPath J q.1.1 (Φ q)
        (GLUB.flatDeriv Φ q ((0, 1), k)) =
      GLUB.fibreDeriv Φ q (g + GLUB.chartA Φ J q k + GLUB.chartB Φ J q) := by
  have hsplit : ∀ (w : ℝ × ℝ) (v : Fin d → ℂ), GLUB.flatDeriv Φ q (w, v) =
      GLUB.baseDeriv Φ q w + GLUB.fibreDeriv Φ q v := fun w v => by
    rw [show (w, v) = (w, (0 : Fin d → ℂ)) + (0, v) by simp, map_add]
    rfl
  simp only [map_add, GLUB.chartA, GLUB.chartB, ContinuousLinearMap.comp_apply,
    hinv.self_apply_inverse, hsplit]
  abel

/-- The derivative of a map of the manifold along a family. -/
theorem fderiv_comp_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : X → E}
    {q : (ℝ × ℝ) × (Fin d → ℂ)}
    (hF : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) F (Φ q))
    (hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ q) :
    fderiv ℝ (F ∘ Φ) q = (valueDeriv (d := d) F (Φ q)).comp (GLUB.flatDeriv Φ q) := by
  rw [← mfderiv_eq_fderiv]
  exact mfderiv_comp q hF hΦ

/-- The derivatives of the fibre derivative of a change applied to a second map are the derivative
of the action on jets. -/
theorem hasFDerivAt_transition_field {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {O : Set ((ℝ × ℝ) × (Fin d → ℂ))} {τ : (ℝ × ℝ) × (Fin d → ℂ) → E} (hO : IsOpen O)
    (hτ : ContDiffOn ℝ ∞ τ O) {f g : ℝ × ℝ → Fin d → ℂ} {x : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hm : (x, f x) ∈ O) :
    ∃ L : ℝ × ℝ →L[ℝ] E, HasFDerivAt (fun y => fderiv ℝ τ (y, f y) (0, g y)) L x ∧
      fderiv ℝ (transitionJet τ x) (f x, fderiv ℝ f x (1, 0), fderiv ℝ f x (0, 1))
        (g x, fderiv ℝ g x (1, 0), fderiv ℝ g x (0, 1)) =
          (fderiv ℝ τ (x, f x) (0, g x), L (1, 0), L (0, 1)) := by
  have hc : HasFDerivAt (fun y => (y, f y))
      ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prod (fderiv ℝ f x)) x :=
    (hasFDerivAt_id x).prodMk hf.hasFDerivAt
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ τ) O := hτ.fderiv_of_isOpen hO le_rfl
  have hD : HasFDerivAt (fderiv ℝ τ) (fderiv ℝ (fderiv ℝ τ) (x, f x)) (x, f x) :=
    ((hd.contDiffAt (hO.mem_nhds hm)).differentiableAt (by simp)).hasFDerivAt
  have hz : HasFDerivAt (fun y => ((0 : ℝ × ℝ), g y))
      ((0 : ℝ × ℝ →L[ℝ] ℝ × ℝ).prod (fderiv ℝ g x)) x :=
    (hasFDerivAt_const (0 : ℝ × ℝ) x).prodMk hg.hasFDerivAt
  refine ⟨_, (hD.comp x hc).clm_apply hz, ?_⟩
  have hsymm := (hτ.contDiffAt (hO.mem_nhds hm)).isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
  rw [(fderiv_transitionJet hO hτ hm).2]
  simp [hsymm.eq (0, g x), add_comm]

variable {Tα Tβ : Set X} {x y : X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}

/-- The properties of the vector field along `u` of an element of the kernel of the linearised
equation, told by its images under the derivatives of maps to the plane and the line. -/
structure IsKernelField (J : ℝ → ∀ z : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) z →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin d → ℂ) z)
    (Tα Tβ : Set X) (x y : X) (u : C(closedBall (0 : ℂ) 1, X)) (w : ℝ × ℝ → Fin d → ℂ) :
    Prop where
  /-- The images are continuous up to the edges. -/
  continuousOn : ∀ (N : Set X) (F : X → ℂ), IsOpen N →
    ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ F N →
    ContinuousOn (fun q => valueDeriv F (stripForm u q) (w q)) (strip ∩ stripForm u ⁻¹' N)
  /-- They tend to zero at the first end. -/
  tendsto_atBot : ∀ (N : Set X) (F : X → ℂ), IsOpen N →
    ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ F N → x ∈ N →
    Tendsto (fun q => valueDeriv F (stripForm u q) (w q)) (comap Prod.snd atBot ⊓ 𝓟 strip) (𝓝 0)
  /-- They tend to zero at the second end. -/
  tendsto_atTop : ∀ (N : Set X) (F : X → ℂ), IsOpen N →
    ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ F N → y ∈ N →
    Tendsto (fun q => valueDeriv F (stripForm u q) (w q)) (comap Prod.snd atTop ⊓ 𝓟 strip) (𝓝 0)
  /-- At `s = 0` it is tangent to the second torus. -/
  tangent_zero : ∀ (N : Set X) (g : X → ℝ), IsOpen N →
    ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℝ) ∞ g N → (∀ z ∈ N ∩ Tβ, g z = 0) →
    ∀ t : ℝ, stripForm u (0, t) ∈ N → valueDeriv g (stripForm u (0, t)) (w (0, t)) = 0
  /-- At `s = 1` it is tangent to the first torus. -/
  tangent_one : ∀ (N : Set X) (g : X → ℝ), IsOpen N →
    ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℝ) ∞ g N → (∀ z ∈ N ∩ Tα, g z = 0) →
    ∀ t : ℝ, stripForm u (1, t) ∈ N → valueDeriv g (stripForm u (1, t)) (w (1, t)) = 0
  /-- Where a map intertwines the structure with `i` its image is holomorphic. -/
  holomorphic : ∀ (N : Set X) (F : X → ℂ), IsOpen N →
    ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ F N → ∀ q ∈ interior strip, stripForm u q ∈ N →
    (∀ᶠ z in 𝓝 (stripForm u q), ∀ v : Fin d → ℂ,
      valueDeriv F z (GLUB.flatPath J q.1 z v) = Complex.I * valueDeriv F z v) →
    DifferentiableAt ℝ (fun q => valueDeriv F (stripForm u q) (w q)) q ∧
      fderiv ℝ (fun q => valueDeriv F (stripForm u q) (w q)) q (1, 0) +
        Complex.I * fderiv ℝ (fun q => valueDeriv F (stripForm u q) (w q)) q (0, 1) = 0

/-- A function that vanishes at the real vectors of a ball kills the real variations there. -/
theorem fderiv_eq_zero_of_real {ρ : ℝ} {q : ℝ × ℝ} {O : Set ((ℝ × ℝ) × (Fin d → ℂ))}
    (hO : IsOpen O) {g : (ℝ × ℝ) × (Fin d → ℂ) → ℝ} (hg : ContDiffOn ℝ ∞ g O)
    (hz : ∀ v ∈ ball (0 : Fin d → ℂ) ρ, v ∈ realVectors d → (q, v) ∈ O → g (q, v) = 0)
    {v w : Fin d → ℂ} (hm : (q, v) ∈ O) (hv : v ∈ ball 0 ρ) (hvr : v ∈ realVectors d)
    (hw : w ∈ realVectors d) : fderiv ℝ g (q, v) (0, w) = 0 := by
  set c : ℝ → (ℝ × ℝ) × (Fin d → ℂ) := fun r => (q, v + r • w)
  have hc : HasDerivAt c (0, w) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) q).prodMk
      (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v)
  have hc0 : c 0 = (q, v) := by simp [c]
  have hd : HasDerivAt (g ∘ c) (fderiv ℝ g (q, v) (0, w)) 0 :=
    ((hg.contDiffAt (hO.mem_nhds hm)).differentiableAt (by simp)).hasFDerivAt
      |>.comp_hasDerivAt_of_eq 0 hc hc0.symm
  refine hd.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
  have hcont : Tendsto c (𝓝 0) (𝓝 (q, v)) := hc0 ▸ hc.continuousAt.tendsto
  filter_upwards [hcont.eventually_mem (hO.mem_nhds hm),
    ((continuous_snd.tendsto (q, v)).comp hcont).eventually_mem (isOpen_ball.mem_nhds hv)]
    with r hr hrb
  exact hz _ hrb (fun k => by simp [hvr k, hw k]) hr

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {Jp : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- The derivative in the jet of the equation along a section that is smooth inside: a smooth
field of linear maps that is `δ_s + A δ_t` on the derivatives. -/
theorem exists_jetDeriv {R₁ : ℝ}
    (hab : TR.IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ R₁
      (TR.chartLead Φ fun _ => Jp) (TR.chartZero Φ fun _ => Jp))
    {ξ : TR.StripSections d p} (hball : ∀ q, CR.rep ξ q ∈ ball (0 : Fin d → ℂ) ρ)
    (hsm : ContDiffOn ℝ ∞ (CR.rep ξ) (interior strip)) :
    ∃ L : ℝ × ℝ → TR.Jet d →L[ℝ] (Fin d → ℂ), ContDiffOn ℝ ∞ L (interior strip) ∧
      (∀ q ∈ interior strip,
        fderiv ℝ (fun z => TR.jetExpr (TR.chartLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => Jp)
          (TR.chartZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => Jp) q (0, z))
          (CR.rep ξ q, fderiv ℝ (CR.rep ξ) q (1, 0), fderiv ℝ (CR.rep ξ) q (0, 1)) = L q) ∧
      ∀ q ∈ interior strip, ∀ u v w : Fin d → ℂ,
        L q (u, v, w) = v + GLUB.chartA Φ Jp (q, CR.rep ξ q) w + L q (u, 0, 0) := by
  set a := TR.chartLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => Jp
  set b := TR.chartZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => Jp
  set j : ℝ × ℝ → TR.Jet d := fun q =>
    (CR.rep ξ q, fderiv ℝ (CR.rep ξ) q (1, 0), fderiv ℝ (CR.rep ξ) q (0, 1))
  have hj : ContDiffOn ℝ ∞ j (interior strip) := by
    have hd := hsm.fderiv_of_isOpen (m := ∞) isOpen_interior le_rfl
    exact hsm.prodMk ((hd.clm_apply contDiffOn_const).prodMk (hd.clm_apply contDiffOn_const))
  -- the equation in value, derivative along `s` and along `t`
  set S : Set ((ℝ × ℝ) × TR.Jet d) := interior strip ×ˢ {z | z.1 ∈ ball 0 ρ}
  set E : (ℝ × ℝ) × TR.Jet d → Fin d → ℂ := fun w => TR.jetExpr a b w.1 (0, w.2)
  have hS : IsOpen S :=
    isOpen_interior.prod (isOpen_ball.preimage continuous_fst)
  have hE : ContDiffOn ℝ ∞ E S := by
    have hσ : ContDiffOn ℝ ∞ (fun w : (ℝ × ℝ) × TR.Jet d =>
        (w.1, (0 : EuclideanSpace ℝ (Fin 0)), w.2.1)) S :=
      (contDiff_fst.prodMk (contDiff_const.prodMk (contDiff_fst.comp contDiff_snd))).contDiffOn
    have hmaps : MapsTo (fun w : (ℝ × ℝ) × TR.Jet d =>
        (w.1, (0 : EuclideanSpace ℝ (Fin 0)), w.2.1)) S
        (strip ×ˢ (univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ ball 0 ρ) := fun w hw =>
      ⟨interior_subset hw.1, mem_univ _, hw.2⟩
    exact (((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffOn.add
      ((hab.contDiffOn_lead.comp hσ hmaps).clm_apply
        (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffOn)).add
      (hab.contDiffOn_zero.comp hσ hmaps))
  have hmS : ∀ q ∈ interior strip, (q, j q) ∈ S := fun q hq => ⟨hq, hball q⟩
  set L : ℝ × ℝ → TR.Jet d →L[ℝ] (Fin d → ℂ) := fun q =>
    (fderiv ℝ E (q, j q)).comp (inr ℝ (ℝ × ℝ) (TR.Jet d))
  have hL : ContDiffOn ℝ ∞ L (interior strip) :=
    ((hE.fderiv_of_isOpen hS le_rfl).comp (contDiffOn_id.prodMk hj) hmS).clm_comp contDiffOn_const
  have hLd : ∀ q ∈ interior strip,
      fderiv ℝ (fun z => TR.jetExpr a b q (0, z)) (j q) = L q := fun q hq =>
    ((((hE.contDiffAt (hS.mem_nhds (hmS q hq))).differentiableAt (by simp)).hasFDerivAt).comp
      (j q) (hasFDerivAt_prodMk_right q (j q))).fderiv
  have hLs : ∀ q ∈ interior strip, ∀ u v w : Fin d → ℂ,
      L q (u, v, w) = v + GLUB.chartA Φ Jp (q, CR.rep ξ q) w + L q (u, 0, 0) := by
    intro q hq u v w
    have h2 : HasFDerivAt (fun v : (Fin d → ℂ) × (Fin d → ℂ) =>
        TR.jetExpr a b q (0, (j q).1, v))
        ((fst ℝ (Fin d → ℂ) (Fin d → ℂ)) +
          (a q (0, (j q).1)).comp (snd ℝ (Fin d → ℂ) (Fin d → ℂ))) (j q).2 := by
      show HasFDerivAt (fun v : (Fin d → ℂ) × (Fin d → ℂ) => v.1 + a q (0, (j q).1) v.2 +
        b q (0, (j q).1)) _ _
      exact HasFDerivAt.add_const (b q (0, (j q).1))
        ((((fst ℝ (Fin d → ℂ) (Fin d → ℂ)) +
          (a q (0, (j q).1)).comp (snd ℝ (Fin d → ℂ) (Fin d → ℂ))).hasFDerivAt (x := (j q).2)))
    have h1 := (((hE.contDiffAt (hS.mem_nhds (hmS q hq))).differentiableAt (by simp)
      ).hasFDerivAt.comp (j q) (hasFDerivAt_prodMk_right q (j q))).comp (j q).2
      (hasFDerivAt_prodMk_right (j q).1 (j q).2)
    have h3 : L q (0, v, w) = v + GLUB.chartA Φ Jp (q, CR.rep ξ q) w :=
      congrArg (fun T : ((Fin d → ℂ) × (Fin d → ℂ)) →L[ℝ] (Fin d → ℂ) => T (v, w))
        (h1.unique h2)
    rw [← h3, ← map_add]
    simp
  exact ⟨L, hL, hLd, hLs⟩

/-- The element is a classical solution of the linearised equation. -/
theorem contDiffOn_rep_of_mem_ker [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) Jp)
    (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {R₁ : ℝ}
    (hab : TR.IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ R₁
      (TR.chartLead Φ fun _ => Jp) (TR.chartZero Φ fun _ => Jp))
    {ξ δ : TR.StripSections d p} (hξr : ∃ r < ρ, ∀ q, ‖CR.rep ξ q‖ ≤ r)
    (hsm : ContDiffOn ℝ ∞ (CR.rep ξ) (interior strip))
    (hδ : TR.linearisation Φ Jp ξ δ = 0) :
    ContDiffOn ℝ ∞ (CR.rep δ) (interior strip) ∧ ∀ q ∈ interior strip,
      fderiv ℝ (fun z => TR.jetExpr (TR.chartLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => Jp)
          (TR.chartZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => Jp) q (0, z))
        (CR.rep ξ q, fderiv ℝ (CR.rep ξ) q (1, 0), fderiv ℝ (CR.rep ξ) q (0, 1))
        (CR.rep δ q, fderiv ℝ (CR.rep δ) q (1, 0), fderiv ℝ (CR.rep δ) q (0, 1)) = 0 := by
  set a := TR.chartLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => Jp
  set b := TR.chartZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => Jp
  obtain ⟨r, hr, hle⟩ := hξr
  have hball : ∀ q, CR.rep ξ q ∈ ball (0 : Fin d → ℂ) ρ := fun q =>
    mem_ball_zero_iff.2 ((hle q).trans_lt hr)
  have hV : ∀ q ∈ interior strip, (q, CR.rep ξ q) ∈ V := fun q hq =>
    h.subset_source ⟨interior_subset hq, hball q⟩
  obtain ⟨L, hL, hLd, hLs⟩ := exists_jetDeriv hab hball hsm
  set A : (ℝ × ℝ) × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    fun w => GLUB.chartA Φ Jp (w.1, CR.rep ξ w.1)
  set B : (ℝ × ℝ) × (Fin d → ℂ) → (Fin d → ℂ) := fun w => -L w.1 (w.2, 0, 0)
  have hO : IsOpen (interior strip ×ˢ (univ : Set (Fin d → ℂ))) :=
    isOpen_interior.prod isOpen_univ
  have hA : ContDiffOn ℝ ∞ A (interior strip ×ˢ univ) :=
    (GLUB.contDiffOn_chartA_and_chartB h.isOpen_source h.contMDiffOn h.isInvertible hJ).1.comp
      (contDiffOn_fst.prodMk (hsm.comp contDiffOn_fst fun w hw => hw.1))
      fun w hw => ⟨hV w.1 hw.1, (interior_subset hw.1).1⟩
  have hB : ContDiffOn ℝ ∞ B (interior strip ×ˢ univ) :=
    ((hL.comp contDiffOn_fst fun w hw => hw.1).clm_apply
      (contDiffOn_snd.prodMk contDiffOn_const)).neg
  have hmem := Lp.memLp (CR.jet δ)
  have hμ : ∀ K ⊆ interior strip, (volume : Measure (ℝ × ℝ)).restrict K ≤ volume.restrict strip :=
    fun K hK => Measure.restrict_mono (hK.trans interior_subset) le_rfl
  have heq : ∀ᵐ q ∂volume.restrict (interior strip), (CR.jet δ q).2.1 +
      A (q, CR.rep δ q) (CR.jet δ q).2.2 = B (q, CR.rep δ q) := by
    rw [show (volume : Measure (ℝ × ℝ)).restrict (interior strip) = volume.restrict strip from
      LP.restrict_interior_strip]
    have hl : ((fderiv ℝ (TR.stripMap a b) (0, ξ)).comp
        (inr ℝ (EuclideanSpace ℝ (Fin 0)) (TR.StripSections d p))) δ = 0 := hδ
    have hl' := fderiv_stripMap_inr_ae hp hp' hab (mem_univ 0) ⟨r, hr, hle⟩ δ
    rw [hl] at hl'
    filter_upwards [hl', jet_ae_eq_fderiv hsm, CR.rep_ae_eq δ,
      Lp.coeFn_zero (Fin d → ℂ) p (volume.restrict strip)] with q h₁ h₂ h₃ h₄
    obtain ⟨hq, hv, hs, ht⟩ := h₂
    have hjet : CR.jet ξ q =
        (CR.rep ξ q, fderiv ℝ (CR.rep ξ) q (1, 0), fderiv ℝ (CR.rep ξ) q (0, 1)) :=
      Prod.ext hv (Prod.ext hs ht)
    rw [h₄, hjet, hLd q hq, show CR.jet δ q =
      ((CR.jet δ q).1, (CR.jet δ q).2.1, (CR.jet δ q).2.2) from rfl, hLs q hq, h₃] at h₁
    exact eq_neg_of_add_eq_zero_left h₁.symm
  have hrepw : ∀ {v : ℝ × ℝ} {g : ℝ × ℝ → Fin d → ℂ},
      HasWeakPartial strip v (fun q => (CR.jet δ q).1) g →
        HasWeakPartial (interior strip) v (CR.rep δ) g := fun h =>
    (h.congr (CR.rep_ae_eq δ) EventuallyEq.rfl).mono interior_subset
  obtain ⟨hδsm, hδeq⟩ := contDiffOn_of_weak_quasilinear hp hp' isOpen_interior hO hA hB
    (fun w hw v => GLUB.chartA_chartA (Φ := Φ) (q := (w.1, CR.rep ξ w.1)) hJ.1
      (interior_subset hw.1).1
      (h.isInvertible (w.1, CR.rep ξ w.1) (hV w.1 hw.1)) v)
    ((CR.continuousOn_rep δ).mono interior_subset) (fun q hq => ⟨hq, mem_univ _⟩)
    (fun K hK _ => (((fst ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
      (snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))).comp_memLp' hmem).mono_measure (hμ K hK))
    (fun K hK _ => (((snd ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
      (snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))).comp_memLp' hmem).mono_measure (hμ K hK))
    (hrepw δ.2.1.1) (hrepw δ.2.1.2) heq
  refine ⟨hδsm, fun q hq => ?_⟩
  rw [hLd q hq, hLs q hq]
  exact add_eq_zero_iff_eq_neg.2 (hδeq q hq)

/-- **The field of a kernel element.** -/
theorem isKernelField_of_mem_ker [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) Jp)
    (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {R₁ : ℝ}
    (hab : TR.IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ R₁
      (TR.chartLead Φ fun _ => Jp) (TR.chartZero Φ fun _ => Jp))
    {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) Jp u)
    {ξ δ : TR.StripSections d p} (hξ : TR.IsSectionOf Φ ρ ξ u)
    (hδ : TR.linearisation Φ Jp ξ δ = 0) :
    IsKernelField Jp Tα Tβ x y u
      fun q => GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep δ q) := by
  have hsm := contDiffOn_rep_of_isSectionOf h hu.1 hξ
  obtain ⟨hδsm, hδeq⟩ := contDiffOn_rep_of_mem_ker hp hp' hJ h hab hξ.1 hsm hδ
  obtain ⟨r, hr, hle⟩ := hξ.1
  have hball : ∀ q, CR.rep ξ q ∈ ball (0 : Fin d → ℂ) ρ := fun q =>
    mem_ball_zero_iff.2 ((hle q).trans_lt hr)
  have hV : ∀ q ∈ strip, (q, CR.rep ξ q) ∈ V := fun q hq => h.subset_source ⟨hq, hball q⟩
  have hΦd : ∀ w ∈ V, MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ w :=
    fun w hw => (h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds hw)).mdifferentiableAt
      (by simp)
  -- a map read in the chart family
  have key : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (N : Set X) (F : X → E),
      IsOpen N → ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ∞ F N →
      IsOpen (V ∩ Φ ⁻¹' N) ∧ ContDiffOn ℝ ∞ (F ∘ Φ) (V ∩ Φ ⁻¹' N) ∧
        ∀ w ∈ V ∩ Φ ⁻¹' N,
          fderiv ℝ (F ∘ Φ) w = (valueDeriv (d := d) F (Φ w)).comp (GLUB.flatDeriv Φ w) := by
    intro E _ _ N F hN hF
    refine ⟨h.contMDiffOn.continuousOn.isOpen_inter_preimage h.isOpen_source hN, ?_, fun w hw => ?_⟩
    · exact contMDiffOn_iff_contDiffOn.1
        (hF.comp (h.contMDiffOn.mono inter_subset_left) fun w hw => hw.2)
    · exact fderiv_comp_family ((hF.contMDiffAt (hN.mem_nhds hw.2)).mdifferentiableAt (by simp))
        (hΦd w hw.1)
  have hval : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (N : Set X) (F : X → E),
      IsOpen N → ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ∞ F N →
      ∀ q ∈ strip, stripForm u q ∈ N → (q, CR.rep ξ q) ∈ V ∩ Φ ⁻¹' N ∧
        valueDeriv F (stripForm u q) (GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep δ q)) =
          fderiv ℝ (F ∘ Φ) (q, CR.rep ξ q) (0, CR.rep δ q) := by
    intro E _ _ N F hN hF q hq hqN
    rw [hξ.2 q hq] at hqN ⊢
    refine ⟨⟨hV q hq, hqN⟩, ?_⟩
    rw [(key N F hN hF).2.2 _ ⟨hV q hq, hqN⟩]
    rfl
  have hend : ∀ η : TR.StripSections d p, ∀ ε > 0, ∃ T : ℝ, ∀ q ∈ strip, T ≤ |q.2| →
      ‖CR.rep η q‖ ≤ ε := fun η _ hε => TR.exists_norm_rep_le_of_large hp hp' η hε
  have htends : ∀ (N : Set X) (F : X → ℂ), IsOpen N →
      ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ F N → ∀ {z₀ : X} {I : Set ℝ} {T₀ : ℝ} {l : Filter ℝ},
      z₀ ∈ N → IsOpen I → T₀ ∈ I → I ∈ l → Tendsto (fun t => |t|) l atTop →
      (∀ s ∈ Icc (0 : ℝ) 1, Φ ((s, T₀), 0) = z₀) →
      (∀ w ∈ V, ∀ t, w.1.2 ∈ I → t ∈ I → ((w.1.1, t), w.2) ∈ V ∧ Φ w = Φ ((w.1.1, t), w.2)) →
      Tendsto (fun q => valueDeriv F (stripForm u q)
        (GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep δ q)))
        (comap Prod.snd l ⊓ 𝓟 strip) (𝓝 0) := by
    intro N F hN hF z₀ I T₀ l hz₀ hI hT₀ hIl hl hzero hstat
    obtain ⟨hO, hτ, -⟩ := key N F hN hF
    have hstat' : ∀ w ∈ V ∩ Φ ⁻¹' N, ∀ t, w.1.2 ∈ I → t ∈ I →
        ((w.1.1, t), w.2) ∈ V ∩ Φ ⁻¹' N ∧ (F ∘ Φ) ((w.1.1, t), w.2) = (F ∘ Φ) w := by
      intro w hw t hwt ht
      obtain ⟨h1, h2⟩ := hstat w hw.1 t hwt ht
      exact ⟨⟨h1, show Φ _ ∈ N from h2 ▸ hw.2⟩, congrArg F h2.symm⟩
    have hD : ContinuousOn (fderiv ℝ (F ∘ Φ)) (V ∩ Φ ⁻¹' N) :=
      hτ.continuousOn_fderiv_of_isOpen hO (by simp)
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hloc : ∀ s ∈ Icc (0 : ℝ) 1, ∀ᶠ z in 𝓝 (s, ((0 : Fin d → ℂ), (0 : Fin d → ℂ))),
        ((z.1, T₀), z.2.1) ∈ V ∩ Φ ⁻¹' N ∧
          ‖fderiv ℝ (F ∘ Φ) ((z.1, T₀), z.2.1) (0, z.2.2)‖ < ε := by
      intro s hs
      have hm : ((s, T₀), (0 : Fin d → ℂ)) ∈ V ∩ Φ ⁻¹' N :=
        ⟨h.subset_source ⟨⟨hs, mem_univ _⟩, mem_ball_self h.radius_pos⟩,
          show Φ _ ∈ N from (hzero s hs).symm ▸ hz₀⟩
      have hc : ContinuousAt
          (fun z : ℝ × (Fin d → ℂ) × (Fin d → ℂ) => ((z.1, T₀), z.2.1)) (s, 0, 0) := by fun_prop
      refine (hc.eventually_mem (hO.mem_nhds hm)).and ?_
      have hg : ContinuousAt (fun z : ℝ × (Fin d → ℂ) × (Fin d → ℂ) =>
          ‖fderiv ℝ (F ∘ Φ) ((z.1, T₀), z.2.1) (0, z.2.2)‖) (s, 0, 0) :=
        ((ContinuousAt.comp (g := fderiv ℝ (F ∘ Φ))
          (f := fun z : ℝ × (Fin d → ℂ) × (Fin d → ℂ) => ((z.1, T₀), z.2.1))
          (hD.continuousAt (hO.mem_nhds hm)) hc).clm_apply (by fun_prop)).norm
      exact hg.eventually (gt_mem_nhds (by
        show ‖fderiv ℝ (F ∘ Φ) ((s, T₀), 0) (0, 0)‖ < ε
        rw [show ((0 : ℝ × ℝ), (0 : Fin d → ℂ)) = 0 from rfl, map_zero, norm_zero]
        exact hε))
    have hall : ∀ᶠ z in 𝓝 ((0 : Fin d → ℂ), (0 : Fin d → ℂ)), ∀ s ∈ Icc (0 : ℝ) 1,
        ((s, T₀), z.1) ∈ V ∩ Φ ⁻¹' N ∧ ‖fderiv ℝ (F ∘ Φ) ((s, T₀), z.1) (0, z.2)‖ < ε := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
      exact ((continuous_snd.prodMk continuous_fst).tendsto ((0, 0), s)).eventually (hloc s hs)
    obtain ⟨η, hη, hball'⟩ := nhds_basis_closedBall.mem_iff.1 hall
    obtain ⟨T₁, hT₁⟩ := hend ξ η hη
    obtain ⟨T₂, hT₂⟩ := hend δ η hη
    filter_upwards [mem_inf_of_right (mem_principal_self strip),
      mem_inf_of_left (preimage_mem_comap hIl),
      mem_inf_of_left (preimage_mem_comap (hl.eventually_ge_atTop (max T₁ T₂)))]
      with q hq hqI hqT
    obtain ⟨s, t⟩ := q
    have hz : ((CR.rep ξ (s, t), CR.rep δ (s, t)) : (Fin d → ℂ) × (Fin d → ℂ)) ∈
        closedBall (0, 0) η := by
      rw [Metric.mem_closedBall, dist_eq_norm, Prod.mk_sub_mk, sub_zero, sub_zero]
      exact norm_prod_le_iff.2 ⟨hT₁ _ hq ((le_max_left _ _).trans hqT),
        hT₂ _ hq ((le_max_right _ _).trans hqT)⟩
    obtain ⟨hm, hlt⟩ := hball' hz s hq.1
    obtain ⟨hm', -⟩ := hstat' _ hm t hT₀ hqI
    have hqN : stripForm u (s, t) ∈ N := by rw [hξ.2 _ hq]; exact hm'.2
    rw [dist_zero_right, (hval N F hN hF _ hq hqN).2]
    rwa [← fderiv_eq_of_static hO hI hstat' hm' hqI hT₀] at *
  refine ⟨fun N F hN hF => ?_, fun N F hN hF hxN => ?_, fun N F hN hF hyN => ?_,
    fun N g hN hg hgz t htN => ?_, fun N g hN hg hgz t htN => ?_,
    fun N F hN hF q hq hqN hint => ?_⟩
  · refine ContinuousOn.congr ?_ fun q hq => (hval N F hN hF q hq.1 hq.2).2
    obtain ⟨hO, hτ, -⟩ := key N F hN hF
    exact ((hτ.continuousOn_fderiv_of_isOpen hO (by simp)).comp
      ((continuousOn_id.prodMk (CR.continuousOn_rep ξ)).mono inter_subset_left)
      fun q hq => (hval N F hN hF q hq.1 hq.2).1).clm_apply
        (continuousOn_const.prodMk ((CR.continuousOn_rep δ).mono inter_subset_left))
  · refine htends N F hN hF (I := Iio (-R)) (T₀ := -(R + 1)) hxN isOpen_Iio
      (by simp) (Iio_mem_atBot _) tendsto_abs_atBot_atTop
      (fun s hs => h.zero_neg _ (h.subset_source ⟨⟨hs, mem_univ _⟩, mem_ball_self h.radius_pos⟩)
        (by simp)) fun w hw t hwt ht => h.static_neg w t hw hwt ht
  · refine htends N F hN hF (I := Ioi R) (T₀ := R + 1) hyN isOpen_Ioi
      (by simp) (Ioi_mem_atTop _) tendsto_abs_atTop_atTop
      (fun s hs => h.zero_pos _ (h.subset_source ⟨⟨hs, mem_univ _⟩, mem_ball_self h.radius_pos⟩)
        (by simp)) fun w hw t hwt ht => h.static_pos w t hw hwt ht
  · obtain ⟨hm, he⟩ := hval N g hN hg (0, t) ⟨⟨le_rfl, zero_le_one⟩, trivial⟩ htN
    rw [he]
    exact fderiv_eq_zero_of_real (key N g hN hg).1 (key N g hN hg).2.1
      (fun v hv hvr hm' => hgz _ ⟨hm'.2, (h.edge_zero t v hv).2 hvr⟩) hm (hball _) (CR.rep_mem_left ξ t) (CR.rep_mem_left δ t)
  · obtain ⟨hm, he⟩ := hval N g hN hg (1, t) ⟨⟨zero_le_one, le_rfl⟩, trivial⟩ htN
    rw [he]
    exact fderiv_eq_zero_of_real (key N g hN hg).1 (key N g hN hg).2.1
      (fun v hv hvr hm' => hgz _ ⟨hm'.2, (h.edge_one t v hv).2 hvr⟩) hm (hball _) (CR.rep_mem_right ξ t) (CR.rep_mem_right δ t)
  · obtain ⟨hO, hτ, hfd⟩ := key N F hN hF
    have hm := (hval N F hN hF q (interior_subset hq) hqN).1
    have hev : (fun q => valueDeriv F (stripForm u q)
        (GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep δ q))) =ᶠ[𝓝 q]
        fun q => fderiv ℝ (F ∘ Φ) (q, CR.rep ξ q) (0, CR.rep δ q) := by
      have hc : ContinuousAt (stripForm u) q :=
        (StripDisc.continuousOn_stripForm u).continuousAt (mem_interior_iff_mem_nhds.1 hq)
      filter_upwards [isOpen_interior.mem_nhds hq, hc.eventually_mem (hN.mem_nhds hqN)]
        with q' hq' hqN'
      exact (hval N F hN hF q' (interior_subset hq') hqN').2
    have hξd := (hsm.contDiffAt (isOpen_interior.mem_nhds hq)).differentiableAt (by simp)
    have hδd := (hδsm.contDiffAt (isOpen_interior.mem_nhds hq)).differentiableAt (by simp)
    obtain ⟨L, hL, hLe⟩ := hasFDerivAt_transition_field hO hτ hξd hδd hm
    refine ⟨hL.differentiableAt.congr_of_eventuallyEq hev, ?_⟩
    rw [hev.fderiv_eq, hL.fderiv]
    rw [hξ.2 q (interior_subset hq)] at hint
    obtain ⟨M, hMN, hM, hqM⟩ := _root_.mem_nhds_iff.1 hint
    set O₁ : Set ((ℝ × ℝ) × (Fin d → ℂ)) := (V ∩ Φ ⁻¹' (N ∩ M)) with hO₁
    have hO₁o : IsOpen O₁ :=
      h.contMDiffOn.continuousOn.isOpen_inter_preimage h.isOpen_source (hN.inter hM)
    have hexpr : ∀ z : TR.Jet d, (q, z.1) ∈ O₁ →
        (fun w : ℂ × ℂ × ℂ => w.2.1 + Complex.I * w.2.2) (transitionJet (F ∘ Φ) q z) =
          fderiv ℝ (F ∘ Φ) (q, z.1) (0,
            TR.jetExpr (TR.chartLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => Jp)
              (TR.chartZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => Jp) q (0, z)) := by
      rintro z ⟨hzV, hzN, hzM⟩
      show fderiv ℝ (F ∘ Φ) (q, z.1) ((1, 0), z.2.1) +
        Complex.I * fderiv ℝ (F ∘ Φ) (q, z.1) ((0, 1), z.2.2) = _
      rw [hfd _ ⟨hzV, hzN⟩]
      simp only [ContinuousLinearMap.comp_apply]
      rw [← hMN hzM, ← map_add]
      exact congrArg (valueDeriv F (Φ (q, z.1)))
        (flatDeriv_expression (J := Jp) (h.isInvertible _ hzV) z.2.1 z.2.2)
    have he0 := GLUB.exists_section_of_disc hJ.1 h.isOpen_source h.contMDiffOn h.isInvertible
      h.contMDiffOn_inverse h.right_inv hu fun q' hq' => (hξ.eq_inverse h hq').1
    have hzero : TR.jetExpr (TR.chartLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => Jp)
        (TR.chartZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => Jp) q
        (0, CR.rep ξ q, fderiv ℝ (CR.rep ξ) q (1, 0), fderiv ℝ (CR.rep ξ) q (0, 1)) = 0 := by
      have hee : (fun q' => Ψ (q', stripForm u q')) =ᶠ[𝓝 q] CR.rep ξ :=
        mem_of_superset (isOpen_interior.mem_nhds hq) fun q' hq' =>
          (hξ.eq_inverse h (interior_subset hq')).2
      have := he0.2.2.2 q (CR.interior_strip.subset hq).1
      dsimp only at this
      rw [hee.fderiv_eq, show Ψ (q, stripForm u q) = CR.rep ξ q from hee.eq_of_nhds] at this
      exact this
    have hτ₁ : ContDiffOn ℝ ∞ (F ∘ Φ) O₁ :=
      hτ.mono (inter_subset_inter_right _ (preimage_mono inter_subset_left))
    have h₁ := fderiv_expression_transition hO₁o hτ₁
      (e' := fun w : ℂ × ℂ × ℂ => w.2.1 + Complex.I * w.2.2)
      (z := (CR.rep ξ q, fderiv ℝ (CR.rep ξ) q (1, 0), fderiv ℝ (CR.rep ξ) q (0, 1)))
      ⟨hm.1, hm.2, hqM⟩ hexpr
      (differentiableAt_jetExpr_right hab (mem_univ 0) (interior_subset hq) (hball q))
      (by fun_prop) hzero
      (CR.rep δ q, fderiv ℝ (CR.rep δ) q (1, 0), fderiv ℝ (CR.rep δ) q (0, 1))
    rw [hLe, hδeq q hq, show ((0 : ℝ × ℝ), (0 : Fin d → ℂ)) = 0 from rfl, map_zero] at h₁
    refine Eq.trans ?_ h₁
    symm
    have hlin : HasFDerivAt (fun w : ℂ × ℂ × ℂ => w.2.1 + Complex.I * w.2.2)
        (((fst ℝ ℂ ℂ).comp (snd ℝ ℂ (ℂ × ℂ))) +
          Complex.I • ((snd ℝ ℂ ℂ).comp (snd ℝ ℂ (ℂ × ℂ))))
        (transitionJet (F ∘ Φ) q
          (CR.rep ξ q, fderiv ℝ (CR.rep ξ) q (1, 0), fderiv ℝ (CR.rep ξ) q (0, 1))) :=
      (((fst ℝ ℂ ℂ).comp (snd ℝ ℂ (ℂ × ℂ))) +
        Complex.I • ((snd ℝ ℂ ℂ).comp (snd ℝ ℂ (ℂ × ℂ)))).hasFDerivAt
    rw [hlin.fderiv]
    simp

end FloerAnalysis.GLUA

end
