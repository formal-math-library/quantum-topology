/-
The derivative of the equation of discs when structures are carried along by diffeomorphisms.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.Basic
import Canon.Lemmas.FloerAnalysis.MINUS.Transport.Regular
import Canon.Lemmas.FloerAnalysis.TR.AugmentedChart

/-!
# The derivative of the equation in a parameter

Let diffeomorphisms `θ s` of a manifold, with `θ 0` the identity, carry the paths of structures
`K s` to the path `J`.  At a disc `u` of `K 0`, a section of a chart family, the derivative of the
equation for `K s` in the parameter is the linearised equation for the field `∂_s θ_s(u)`: what `u`
is for `K s` the map `θ s ∘ u` is for `J`.

## Main results

* `FloerAnalysis.GenericCurves.fderiv_equation_of_intertwines`: the two equations.
* `FloerAnalysis.GenericCurves.fderiv_stripMap_of_intertwines`: the derivative.
-/

open FloerAnalysis.TR Filter HeegaardFloer HeegaardFloer.ModuliTransport MeasureTheory Metric Set
open scoped ENNReal Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis.GenericCurves

/-- A parameter derivative of a smooth function may be taken before the other ones. -/
theorem hasDerivAt_fderiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × E → F} {y : E} (hf : ContDiffAt ℝ 2 f (0, y))
    (w : E) :
    HasDerivAt (fun s => fderiv ℝ (fun z => f (s, z)) y w)
      (fderiv ℝ (fun z => deriv (fun s => f (s, z)) 0) y w) 0 := by
  have h1 : ∀ᶠ a in 𝓝 (0, y), DifferentiableAt ℝ f a :=
    ((hf.of_le (m := 1) (by norm_num)).eventually (by simp)).mono fun a ha =>
      ha.differentiableAt one_ne_zero
  have h2 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (0, y)) (0, y) :=
    ((hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have hs := hf.isSymmSndFDerivAt (by simp) (1, 0) (0, w)
  have e1 : (fun s => fderiv ℝ (fun z => f (s, z)) y w) =ᶠ[𝓝 0]
      fun s => fderiv ℝ f (s, y) (0, w) := by
    filter_upwards [(Continuous.prodMk_left y).tendsto (0 : ℝ) |>.eventually h1] with s hs
    exact DFunLike.congr_fun (hs.hasFDerivAt.comp y (hasFDerivAt_prodMk_right s y)).fderiv w
  have e2 : (fun z => deriv (fun s => f (s, z)) 0) =ᶠ[𝓝 y] fun z => fderiv ℝ f (0, z) (1, 0) := by
    filter_upwards [(Continuous.prodMk_right (0 : ℝ)).tendsto y |>.eventually h1] with z hz
    exact (hz.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) z))).deriv
  generalize fderiv ℝ (fderiv ℝ f) (0, y) = T at h2 hs
  have h3 : HasFDerivAt (fun z => fderiv ℝ f (0, z) (1, 0))
      ((ContinuousLinearMap.apply ℝ F ((1 : ℝ), (0 : E))).comp (T.comp (.inr ℝ ℝ E))) y :=
    (ContinuousLinearMap.apply ℝ F ((1 : ℝ), (0 : E))).hasFDerivAt.comp y
      (h2.comp y (hasFDerivAt_prodMk_right (0 : ℝ) y))
  have h4 : HasDerivAt (fun s => fderiv ℝ f (s, y) (0, w)) (T (1, 0) (0, w)) 0 :=
    (ContinuousLinearMap.apply ℝ F ((0 : ℝ), w)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (h2.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) y)))
  refine (h4.congr_of_eventuallyEq e1).congr_deriv ?_
  rw [e2.fderiv_eq, h3.fderiv, hs]
  rfl

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The equation read in a chart family is the equation in the manifold. -/
theorem fibreDeriv_equation {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {ξ : ℝ × ℝ → Fin d → ℂ} {q : ℝ × ℝ}
    (hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ (q, ξ q))
    (hξ : DifferentiableAt ℝ ξ q) (hf : (GLUB.fibreDeriv Φ (q, ξ q)).IsInvertible) :
    GLUB.fibreDeriv Φ (q, ξ q) (fderiv ℝ ξ q (1, 0) +
        GLUB.chartA Φ J (q, ξ q) (fderiv ℝ ξ q (0, 1)) + GLUB.chartB Φ J (q, ξ q)) =
      GLUB.flatDeriv (fun a => Φ (a, ξ a)) q (1, 0) +
        GLUB.flatPath J q.1 (Φ (q, ξ q)) (GLUB.flatDeriv (fun a => Φ (a, ξ a)) q (0, 1)) := by
  rw [GLUB.mfderiv_chart_section hΦ hξ, GLUB.mfderiv_chart_section hΦ hξ]
  simp only [GLUB.chartA, GLUB.chartB, ContinuousLinearMap.comp_apply, map_add,
    hf.self_apply_inverse]
  abel

/-- The derivative along the fibre of a chart family after a map of the fibre. -/
theorem flatDeriv_comp_fibre {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {g : (Fin d → ℂ) → Fin d → ℂ}
    {q : ℝ × ℝ} {v : Fin d → ℂ}
    (hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ (q, g v))
    (hg : DifferentiableAt ℝ g v) :
    GLUB.flatDeriv (fun v => Φ (q, g v)) v = (GLUB.fibreDeriv Φ (q, g v)).comp (fderiv ℝ g v) := by
  have h1 : HasFDerivAt (fun v => (q, g v)) ((ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ)).comp
      (fderiv ℝ g v)) v := (hasFDerivAt_prodMk_right q (g v)).comp v hg.hasFDerivAt
  have h2 := mfderiv_comp (I := 𝓘(ℝ, Fin d → ℂ)) (I' := 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)))
    (I'' := 𝓘(ℝ, Fin d → ℂ)) v hΦ h1.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, h1.fderiv] at h2
  exact h2

variable {Tα Tβ : Set X} {x y : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}

/-- A diffeomorphism that carries one path of structures to another carries the equation at a
section to the equation at its image. -/
theorem fderiv_equation_of_intertwines (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    {θ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X} {J K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hθ : Intertwines θ K J) {ξ : ℝ × ℝ → Fin d → ℂ} {q : ℝ × ℝ} (hξ : DifferentiableAt ℝ ξ q)
    (hV : (q, ξ q) ∈ V) (hW : (q, θ (Φ (q, ξ q))) ∈ W) {η : ℝ × ℝ → Fin d → ℂ}
    (hη : ∀ a, η a = Ψ (a, θ (Φ (a, ξ a)))) :
    fderiv ℝ (fun v => Ψ (q, θ (Φ (q, v)))) (ξ q) (fderiv ℝ ξ q (1, 0) +
        GLUB.chartA Φ K (q, ξ q) (fderiv ℝ ξ q (0, 1)) + GLUB.chartB Φ K (q, ξ q)) =
      fderiv ℝ η q (1, 0) + GLUB.chartA Φ J (q, η q) (fderiv ℝ η q (0, 1)) +
        GLUB.chartB Φ J (q, η q) := by
  have hmd : ∀ a ∈ V, MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ a :=
    fun a ha =>
      (h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds ha)).mdifferentiableAt (by simp)
  have hθΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) (θ ∘ Φ) (q, ξ q) :=
    (θ.mdifferentiable (by simp) _).comp _ (hmd _ hV)
  have hηV : (q, η q) ∈ V := hη q ▸ (h.right_inv _ hW).1
  have hηq : Φ (q, η q) = θ (Φ (q, ξ q)) := hη q ▸ (h.right_inv _ hW).2
  have hg : ContDiffAt ℝ ∞ (fun a : (ℝ × ℝ) × (Fin d → ℂ) => Ψ (a.1, θ (Φ a))) (q, ξ q) :=
    ((h.contMDiffOn_inverse.contMDiffAt (h.isOpen_target.mem_nhds hW)).comp (q, ξ q)
      (contDiff_fst.contDiffAt.contMDiffAt.prodMk ((θ.contMDiff _).comp (q, ξ q)
        (h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds hV))))).contDiffAt
  have hgd := hg.differentiableAt (by simp)
  have hnear : ∀ᶠ a in 𝓝 (q, ξ q), (a.1, θ (Φ a)) ∈ W :=
    (continuousAt_fst.prodMk (θ.continuous.continuousAt.comp (hmd _ hV).continuousAt)).eventually
      (h.isOpen_target.mem_nhds hW)
  have hev : (fun a => Φ (a, η a)) =ᶠ[𝓝 q] fun a => (θ ∘ Φ) (a, ξ a) := by
    filter_upwards [(continuousAt_id.prodMk hξ.continuousAt).eventually hnear] with a ha
    rw [hη]
    exact (h.right_inv _ ha).2
  have hηd : DifferentiableAt ℝ η q := by
    rw [funext hη]
    exact hgd.comp (g := fun a => Ψ (a.1, θ (Φ a))) q (differentiableAt_id.prodMk hξ)
  have hin : HasFDerivAt (fun v : Fin d → ℂ => (q, v)) (.inr ℝ (ℝ × ℝ) (Fin d → ℂ)) (ξ q) :=
    hasFDerivAt_prodMk_right q (ξ q)
  have hfib : (GLUB.fibreDeriv Φ (q, η q)).comp (fderiv ℝ (fun v => Ψ (q, θ (Φ (q, v)))) (ξ q)) =
      GLUB.fibreDeriv (θ ∘ Φ) (q, ξ q) := by
    have hgd' : DifferentiableAt ℝ (fun v => Ψ (q, θ (Φ (q, v)))) (ξ q) :=
      DifferentiableAt.comp (g := fun a : (ℝ × ℝ) × (Fin d → ℂ) => Ψ (a.1, θ (Φ a))) (ξ q) hgd
        hin.differentiableAt
    have h1 := flatDeriv_comp_fibre (g := fun v => Ψ (q, θ (Φ (q, v)))) (hη q ▸ hmd _ hηV) hgd'
    have h2 := flatDeriv_comp_fibre (Φ := θ ∘ Φ) (g := id) (v := ξ q) hθΦ differentiableAt_id
    rw [fderiv_id, ContinuousLinearMap.comp_id] at h2
    rw [hη q, ← h1]
    refine Eq.trans (EventuallyEq.mfderiv_eq ?_) h2
    filter_upwards [hin.continuousAt.eventually hnear] with v hv using (h.right_inv _ hv).2
  refine (h.isInvertible _ hηV).bijective.1 ?_
  rw [fibreDeriv_equation (hmd _ hηV) hηd (h.isInvertible _ hηV), hηq,
    ← chartA_comp_diffeomorph hθ, ← chartB_comp_diffeomorph hθ]
  refine (DFunLike.congr_fun hfib _).trans ((fibreDeriv_equation hθΦ hξ ?_).trans ?_)
  · have h1 : GLUB.fibreDeriv (θ ∘ Φ) (q, ξ q) = ((modelDeriv θ (Φ (q, ξ q)) :
        (Fin d → ℂ) →L[ℝ] Fin d → ℂ)).comp (GLUB.fibreDeriv Φ (q, ξ q)) := by
      rw [GLUB.fibreDeriv, flatDeriv_comp_diffeomorph, ContinuousLinearMap.comp_assoc]
      rfl
    exact h1 ▸ ContinuousLinearMap.isInvertible_equiv.comp (h.isInvertible _ hV)
  · have h1 : GLUB.flatDeriv (E := Fin d → ℂ) (fun a => (θ ∘ Φ) (a, ξ a)) q =
        GLUB.flatDeriv (fun a => Φ (a, η a)) q := hev.symm.mfderiv_eq
    rw [h1]
    rfl

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- **The derivative in the parameter**, at one point. -/
theorem deriv_equation_of_intertwines (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {θ : ℝ → X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X} {δ : ℝ} (hδ : 0 < δ)
    (hθ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun a : ℝ × X => θ a.1 a.2) (Ioo (-δ) δ ×ˢ univ))
    (hθ0 : ∀ z, θ 0 z = z) (hK : ∀ s ∈ Ioo (-δ) δ, Intertwines (θ s) (K s) J)
    {ξ : ℝ × ℝ → Fin d → ℂ} {q : ℝ × ℝ} (hq : q.1 ∈ Ioo (0 : ℝ) 1) (hξ : ContDiffAt ℝ ∞ ξ q)
    (hV : (q, ξ q) ∈ V) (hsol : fderiv ℝ ξ q (1, 0) +
      GLUB.chartA Φ (K 0) (q, ξ q) (fderiv ℝ ξ q (0, 1)) + GLUB.chartB Φ (K 0) (q, ξ q) = 0)
    {E' : Fin d → ℂ} (hE : HasDerivAt (fun s => fderiv ℝ ξ q (1, 0) +
      GLUB.chartA Φ (K s) (q, ξ q) (fderiv ℝ ξ q (0, 1)) + GLUB.chartB Φ (K s) (q, ξ q)) E' 0) :
    E' = linearExpr Φ J ξ (fun a => deriv (fun s => Ψ (a, θ s (Φ (a, ξ a)))) 0) q := by
  have hleft := h.left_inv _ hV
  have hW : (q, θ 0 (Φ (q, ξ q))) ∈ W := by
    rw [hθ0]
    exact hleft.1
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.2 hδ, hδ⟩
  have hθΦ : ContMDiffAt 𝓘(ℝ, ℝ × ((ℝ × ℝ) × (Fin d → ℂ))) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun a : ℝ × ((ℝ × ℝ) × (Fin d → ℂ)) => θ a.1 (Φ a.2)) (0, (q, ξ q)) :=
    ContMDiffAt.comp (g := fun a : ℝ × X => θ a.1 a.2) (0, (q, ξ q))
      (hθ.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨h0, mem_univ _⟩))
      (contDiffAt_fst.contMDiffAt.prodMk (ContMDiffAt.comp (g := Φ) (0, (q, ξ q))
        (h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds hV)) contDiffAt_snd.contMDiffAt))
  -- the joint function
  have hg : ContDiffAt ℝ ∞ (fun a : ℝ × ((ℝ × ℝ) × (Fin d → ℂ)) => Ψ (a.2.1, θ a.1 (Φ a.2)))
      (0, (q, ξ q)) :=
    (ContMDiffAt.comp (g := Ψ) (0, (q, ξ q)) (h.contMDiffOn_inverse.contMDiffAt
      (h.isOpen_target.mem_nhds hW)) ((contDiffAt_fst.comp _ contDiffAt_snd).contMDiffAt.prodMk
        hθΦ)).contDiffAt
  have hf : ContDiffAt ℝ ∞ (fun a : ℝ × (ℝ × ℝ) => Ψ (a.2, θ a.1 (Φ (a.2, ξ a.2)))) (0, q) :=
    ContDiffAt.comp (g := fun a : ℝ × ((ℝ × ℝ) × (Fin d → ℂ)) => Ψ (a.2.1, θ a.1 (Φ a.2))) (0, q)
      hg (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk (hξ.comp (0, q) contDiffAt_snd)))
  have hG : DifferentiableAt ℝ (fun s => fderiv ℝ (fun v => Ψ (q, θ s (Φ (q, v)))) (ξ q)) 0 := by
    refine (ContDiffAt.fderiv (m := ∞) (n := ∞) (f := fun s v => Ψ (q, θ s (Φ (q, v))))
      (g := fun _ => ξ q) ?_ contDiffAt_const le_rfl).differentiableAt (by simp)
    exact ContDiffAt.comp (g := fun a : ℝ × ((ℝ × ℝ) × (Fin d → ℂ)) => Ψ (a.2.1, θ a.1 (Φ a.2)))
      (0, ξ q) hg (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd))
  have hG0 : fderiv ℝ (fun v => Ψ (q, θ 0 (Φ (q, v)))) (ξ q) = .id ℝ _ := by
    refine Eq.trans (EventuallyEq.fderiv_eq ?_) fderiv_id
    filter_upwards [(Continuous.prodMk_right q).continuousAt.eventually
      (h.isOpen_source.mem_nhds hV)] with v hv
    rw [hθ0]
    exact (h.left_inv _ hv).2
  have hc : ContinuousAt (fun s => (q, θ s (Φ (q, ξ q)))) 0 := continuousAt_const.prodMk
    (ContinuousAt.comp (g := fun a : ℝ × ((ℝ × ℝ) × (Fin d → ℂ)) => θ a.1 (Φ a.2)) (x := (0 : ℝ))
      (f := fun s => (s, (q, ξ q))) hθΦ.continuousAt (Continuous.prodMk_left _).continuousAt)
  have h1 := hG.hasDerivAt.clm_apply hE
  rw [hsol, map_zero, zero_add, hG0, ContinuousLinearMap.id_apply] at h1
  refine h1.unique ?_
  have hF : HasDerivAt (fun s => fderiv ℝ (fun a => Ψ (a, θ s (Φ (a, ξ a)))) q (1, 0) +
      GLUB.chartA Φ J (q, Ψ (q, θ s (Φ (q, ξ q))))
        (fderiv ℝ (fun a => Ψ (a, θ s (Φ (a, ξ a)))) q (0, 1)) +
      GLUB.chartB Φ J (q, Ψ (q, θ s (Φ (q, ξ q)))))
      (linearExpr Φ J ξ (fun a => deriv (fun s => Ψ (a, θ s (Φ (a, ξ a)))) 0) q) 0 := by
    have hσ : DifferentiableAt ℝ (fun s => Ψ (q, θ s (Φ (q, ξ q)))) 0 :=
      DifferentiableAt.comp (g := fun a : ℝ × (ℝ × ℝ) => Ψ (a.2, θ a.1 (Φ (a.2, ξ a.2))))
        (f := fun s => (s, q)) (0 : ℝ) (hf.differentiableAt (by simp)) (by fun_prop)
    have hzero : Ψ (q, θ 0 (Φ (q, ξ q))) = ξ q := by
      rw [hθ0]
      exact hleft.2
    have hzero' : (fun a => Ψ (a, θ 0 (Φ (a, ξ a)))) =ᶠ[𝓝 q] ξ := by
      filter_upwards [(continuousAt_id.prodMk hξ.continuousAt).eventually
        (h.isOpen_source.mem_nhds hV)] with a ha
      rw [hθ0]
      exact (h.left_inv _ ha).2
    have hsm := GLUB.contDiffOn_chartA_and_chartB h.isOpen_source h.contMDiffOn h.isInvertible hJ
    have hnhd : V ∩ {a : (ℝ × ℝ) × (Fin d → ℂ) | a.1.1 ∈ Icc (0 : ℝ) 1} ∈ 𝓝 (q, ξ q) :=
      mem_of_superset ((h.isOpen_source.inter (isOpen_Ioo.preimage
        (continuous_fst.comp continuous_fst))).mem_nhds ⟨hV, hq⟩)
        fun c hc => ⟨hc.1, Ioo_subset_Icc_self hc.2⟩
    have hin : DifferentiableAt ℝ (fun v : Fin d → ℂ => (q, v)) (ξ q) := by fun_prop
    have hA := (((hsm.1.contDiffAt hnhd).differentiableAt (by simp)).comp (ξ q)
      hin).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hσ.hasDerivAt hzero.symm
    have hB := (((hsm.2.contDiffAt hnhd).differentiableAt (by simp)).comp (ξ q)
      hin).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hσ.hasDerivAt hzero.symm
    have hf2 := hf.of_le (m := 2) ENat.LEInfty.out
    refine (((hasDerivAt_fderiv hf2 (1, 0)).add (hA.clm_apply (hasDerivAt_fderiv hf2
      (0, 1)))).add hB).congr_deriv ?_
    simp only [linearExpr, hzero'.fderiv_eq, Function.comp_def, hzero]
    abel
  refine hF.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.eventually_mem h0, hc.eventually (h.isOpen_target.mem_nhds hW)]
    with s hs hs'
  exact fderiv_equation_of_intertwines h (hK s hs) (hξ.differentiableAt (by simp)) hV hs'
    fun a => rfl

/-- **The derivative in the parameter.**  For structures carried along by diffeomorphisms `θ s` the
derivative of the equation in `s` at a disc `u` is the linearised equation for the field
`∂_s θ_s(u)`. -/
theorem fderiv_stripMap_of_intertwines {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {θ : ℝ → X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X} {δ : ℝ} (hδ : 0 < δ)
    (hθ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun a : ℝ × X => θ a.1 a.2) (Ioo (-δ) δ ×ˢ univ))
    (hθ0 : ∀ z, θ 0 z = z) (hK : ∀ s ∈ Ioo (-δ) δ, Intertwines (θ s) (K s) J)
    (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hcoeff : IsStripCoeff (Ioo (-δ) δ) ρ (R + 1) (chartLead Φ K) (chartZero Φ K))
    {u : C(closedBall (0 : ℂ) 1, X)} {ξ : StripSections d p} (hξ : IsSectionOf Φ ρ ξ u)
    (hsm : ContDiffOn ℝ ∞ (CR.rep ξ) openStrip)
    (hsol : stripMap (chartLead Φ K) (chartZero Φ K) (0, ξ) = 0) :
    fderiv ℝ (stripMap (chartLead Φ K) (chartZero Φ K)) (0, ξ) (1, 0) =ᵐ[volume.restrict strip]
      linearExpr Φ J (CR.rep ξ) fun q => deriv (fun s => Ψ (q, θ s (stripForm u q))) 0 := by
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.2 hδ, hδ⟩
  have hz : ((0 : ℝ), ξ) ∈ stripDomain (d := d) (p := p) (Ioo (-δ) δ) ρ := ⟨h0, hξ.1⟩
  have hval := stripMap_ae hp hp' hcoeff hz
  rw [hsol] at hval
  refine (fderiv_stripMap_ae hp hp' hcoeff hz (1, 0)).trans ?_
  filter_upwards [hval, Lp.coeFn_zero (Fin d → ℂ) p ((volume : Measure (ℝ × ℝ)).restrict strip),
    jet_ae_eq_fderiv (hsm.of_le (by simp)),
    Lp.coeFn_zero ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p
      ((volume : Measure (ℝ × ℝ)).restrict strip), ae_mem_openStrip] with q e₁ e₂ e₃ e₄ hq
  rw [e₂, e₃] at e₁
  rw [e₃, show (CR.jet (0 : StripSections d p)) q = 0 from e₄]
  set z : Jet d := (CR.rep ξ q, fderiv ℝ (CR.rep ξ) q (1, 0), fderiv ℝ (CR.rep ξ) q (0, 1))
  have hq' := openStrip_subset_strip hq
  obtain ⟨r, hr, hb⟩ := hξ.1
  have hd := (differentiableAt_jetExpr hcoeff hq (z := ((0 : ℝ), z)) h0
    (mem_ball_zero_iff.2 ((hb q).trans_lt hr))).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) z))
  refine (deriv_equation_of_intertwines h hJ hδ hθ hθ0 hK hq.1
    (hsm.contDiffAt (isOpen_openStrip.mem_nhds hq)) (h.rep_mem_source hξ hq') e₁.symm hd).trans ?_
  have hev : (fun a => deriv (fun s => Ψ (a, θ s (Φ (a, CR.rep ξ a)))) 0) =ᶠ[𝓝 q]
      fun a => deriv (fun s => Ψ (a, θ s (stripForm u a))) 0 := by
    filter_upwards [isOpen_openStrip.mem_nhds hq] with a ha
    rw [hξ.2 a (openStrip_subset_strip ha)]
  simp only [linearExpr, hev.fderiv_eq, hev.eq_of_nhds]

end FloerAnalysis.GenericCurves
