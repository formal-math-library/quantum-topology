/-
The end of a representative in a chart family that depends only on the abscissa there.
-/
import Canon.Lemmas.FloerAnalysis.CPT.StructureFamily
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.EndCalculus
import Canon.Lemmas.FloerAnalysis.TRI.TriangleCoefficientMaps
import Canon.Lemmas.FloerAnalysis.Transverse.ChartRep

/-!
# Ends where a chart family depends only on the abscissa

Let a chart family `Φ` have the constant zero section `z` along a curve `γ`, and let a
representative be, late at an end, the family at the points `(γ (S q), F q)` with its fibre
derivative as frame, `S` tending to the abscissa and `F` to zero.  The chart family at
`(γ s, w)` gives, for a path `J` of structures, the leading coefficient at `w` and the base
derivative along `γ` read in the fibre.  If the potential is the combination of their derivatives
in `w` of which the limit is the one of the second, then the representative has its end at `z`:
the limit is the derivative of the frame in `s`, read in the frame.

## Main results

* `FarFloer.Signs.chartPotential_eq_of_static`: the potential where the family depends on the
  abscissa alone.
* `FarFloer.Signs.endLimit_chartA_curve`: the leading coefficient along the curve has a limit.
* `FarFloer.Signs.endLimit_curveBase`: the base derivative along the curve tends to zero.
* `FarFloer.Signs.hasEnd_of_static`: the end.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter ContinuousLinearMap HeegaardFloer HeegaardFloer.PathCoefficients
open FloerAnalysis FloerAnalysis.Orientation

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}

/-- Compositions of fields of linear maps with limits have the composed limit. -/
theorem endLimit_clm_comp {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] [FiniteDimensional ℝ C] {σ : ℤˣ}
    {f : ℝ × ℝ → B →L[ℝ] C} {g : ℝ × ℝ → A →L[ℝ] B} {l : ℝ → B →L[ℝ] C} {l' : ℝ → A →L[ℝ] B}
    (hf : EndLimit f l σ) (hg : EndLimit g l' σ) :
    EndLimit (fun q => (f q).comp (g q)) (fun s => (l s).comp (l' s)) σ :=
  (hf.prodMk hg).comp_contDiff (Φ := fun a : (B →L[ℝ] C) × (A →L[ℝ] B) => a.1.comp a.2)
    (contDiff_fst.clm_comp contDiff_snd)

/-- The combination of a leading coefficient `A`, its derivative `dA` in a direction tending to
zero and the derivative `dB` of the term of order zero tends to the limit of `dB` when the factor
`ν` of the last tends to one. -/
theorem endLimit_staticPotential {σ : ℤˣ} {v₀ : ℝ × ℝ → Fin d → ℂ} {η ν : ℝ × ℝ → ℂ}
    {η₀ : ℝ → ℂ} (hv₀ : EndLimit v₀ (fun _ => 0) σ) (hη : EndLimit η η₀ σ)
    (hν : EndLimit ν (fun _ => 1) σ) {A dB : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {dA : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {a b : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {a' : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hA : EndLimit A a σ)
    (hdA : EndLimit dA a' σ) (hdB : EndLimit dB b σ) :
    EndLimit (fun q => (Punctured.cornerFactor (A q) (η q)).comp
        ((ContinuousLinearMap.apply ℝ (Fin d → ℂ) (v₀ q)).comp (dA q)) +
      (Punctured.cornerFactor (A q) (ν q)).comp (dB q)) b σ := by
  have : FiniteDimensional ℝ ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :=
    ContinuousLinearMap.finiteDimensional
  have hcf : ContDiff ℝ ∞ fun a : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) × ℂ =>
      Punctured.cornerFactor a.1 a.2 :=
    ((Complex.reCLM.contDiff.comp contDiff_snd).smul contDiff_const).sub
      ((Complex.imCLM.contDiff.comp contDiff_snd).smul contDiff_fst)
  have h1 : EndLimit (fun q => Punctured.cornerFactor (A q) (η q))
      (fun s => Punctured.cornerFactor (a s) (η₀ s)) σ := (hA.prodMk hη).comp_contDiff hcf
  have h2 : EndLimit (fun q => Punctured.cornerFactor (A q) (ν q))
      (fun s => Punctured.cornerFactor (a s) 1) σ := (hA.prodMk hν).comp_contDiff hcf
  have h3 : EndLimit (fun q => ContinuousLinearMap.apply ℝ (Fin d → ℂ) (v₀ q))
      (fun _ => (ContinuousLinearMap.apply ℝ (Fin d → ℂ) (0 : Fin d → ℂ) :
        ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) →L[ℝ] (Fin d → ℂ))) σ :=
    hv₀.comp_contDiff (Φ := fun v => ContinuousLinearMap.apply ℝ (Fin d → ℂ) v)
      (contDiff_clm_apply_iff.2 fun C => C.contDiff)
  refine ((endLimit_clm_comp h1 (endLimit_clm_comp h3 hdA)).add
    (endLimit_clm_comp h2 hdB)).congr_limit fun s _ => ContinuousLinearMap.ext fun w => ?_
  simp [Punctured.cornerFactor_apply]

/-- **The potential where the family depends on the abscissa alone.**  If at `p` the values and
fibre derivatives are those at `p₁` and the base derivative is `u ↦ Re (m u)` times a vector
`v w`, the potential is that of the coefficient and of this vector read in the fibre at `p₁`. -/
theorem chartPotential_eq_of_static {ρ : ℝ} {p p₁ : ℝ × ℝ} {m : ℂ}
    {P : ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q}
    {v : (Fin d → ℂ) → (Fin d → ℂ)} {f : ℝ × ℝ → Fin d → ℂ} (hf : ‖f p‖ < ρ)
    (hinv : ∀ w ∈ ball (0 : Fin d → ℂ) ρ, (GLUB.fibreDeriv Φ (p₁, w)).IsInvertible)
    (hval : ∀ w ∈ ball (0 : Fin d → ℂ) ρ, Φ (p, w) = Φ (p₁, w) ∧
      GLUB.fibreDeriv Φ (p, w) = GLUB.fibreDeriv Φ (p₁, w))
    (hbase : ∀ w ∈ ball (0 : Fin d → ℂ) ρ, ∀ u : ℝ × ℝ, GLUB.baseDeriv Φ (p, w) u =
      (m * Complex.equivRealProdCLM.symm u).re • v w)
    (hA : DifferentiableAt ℝ (fun w => GLUB.chartA Φ (fun _ => P) (p₁, w)) (f p))
    (hB : DifferentiableAt ℝ (fun w => (GLUB.fibreDeriv Φ (p₁, w)).inverse (v w)) (f p)) :
    Transverse.chartPotential Φ (fun _ => P) f p =
      (ContinuousLinearMap.apply ℝ (Fin d → ℂ)
          (fderivWithin ℝ f HeegaardFloer.strip p (0, 1) -
            m.im • (GLUB.fibreDeriv Φ (p₁, f p)).inverse (v (f p)))).comp
        (fderiv ℝ (fun w => GLUB.chartA Φ (fun _ => P) (p₁, w)) (f p)) +
      (Punctured.cornerFactor (GLUB.chartA Φ (fun _ => P) (p₁, f p)) m).comp
        (fderiv ℝ (fun w => (GLUB.fibreDeriv Φ (p₁, w)).inverse (v w)) (f p)) := by
  set A := fun w => GLUB.chartA Φ (fun _ => P) (p₁, w)
  set b := fun w => (GLUB.fibreDeriv Φ (p₁, w)).inverse (v w)
  have hmem : ball (0 : Fin d → ℂ) ρ ∈ 𝓝 (f p) :=
    isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hf)
  have hflat : ∀ z : X, GLUB.flatPath (fun _ => P) p.1 z = GLUB.flatPath (fun _ => P) p₁.1 z :=
    fun _ => rfl
  have eA : (fun w => GLUB.chartA Φ (fun _ => P) (p, w)) =ᶠ[𝓝 (f p)] A := by
    filter_upwards [hmem] with w hw
    simp only [A, GLUB.chartA, (hval w hw).2, (hval w hw).1, hflat]
  have eB : (fun w => GLUB.chartB Φ (fun _ => P) (p, w)) =ᶠ[𝓝 (f p)]
      fun w => m.re • b w - m.im • A w (b w) := by
    filter_upwards [hmem] with w hw
    simp only [GLUB.chartB, hbase w hw, A, b, GLUB.chartA, (hval w hw).2,
      ContinuousLinearMap.comp_apply, (hval w hw).1, hflat, map_add, map_smul]
    have hi : ∀ u, GLUB.fibreDeriv Φ (p₁, w) ((GLUB.fibreDeriv Φ (p₁, w)).inverse u) = u :=
      fun u => (hinv w hw).self_apply_inverse u
    simp [Complex.equivRealProdCLM_symm_apply, sub_eq_add_neg, hi]
  have hd : HasFDerivAt (fun w => m.re • b w - m.im • A w (b w))
      (m.re • fderiv ℝ b (f p) - m.im • ((A (f p)).comp (fderiv ℝ b (f p)) +
        (fderiv ℝ A (f p)).flip (b (f p)))) (f p) :=
    (hB.hasFDerivAt.fun_const_smul m.re).fun_sub
      ((hA.hasFDerivAt.clm_apply hB.hasFDerivAt).fun_const_smul m.im)
  simp only [Transverse.chartPotential]
  rw [eA.fderiv_eq, eB.fderiv_eq, hd.fderiv]
  refine ContinuousLinearMap.ext fun h => ?_
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, ContinuousLinearMap.flip_apply, map_sub, map_smul,
    Punctured.cornerFactor_apply, A, b]
  module

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {γ : ℝ → ℝ × ℝ}
  {z : X} (hV : IsOpen V)
  (hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ Φ V)
  (hinv : ∀ q ∈ V, (GLUB.fibreDeriv Φ q).IsInvertible) (hγ : ContDiff ℝ ∞ γ)
  (hγV : ∀ s ∈ Icc (0 : ℝ) 1, (γ s, (0 : Fin d → ℂ)) ∈ V)
  (hz : ∀ s ∈ Icc (0 : ℝ) 1, Φ (γ s, 0) = z)
include hV hΦ hinv hγ

/-- The leading coefficient for the structures of a path is smooth near the curve. -/
theorem contDiffOn_chartA_curve {O : Set (ℝ × (Fin d → ℂ))} (hO : ∀ a ∈ O, (γ a.1, a.2) ∈ V)
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) :
    ContDiffOn ℝ ∞ (fun a : ℝ × (ℝ × (Fin d → ℂ)) =>
      GLUB.chartA Φ (fun _ => J a.1) (γ a.2.1, a.2.2)) (Icc (0 : ℝ) 1 ×ˢ O) := by
  refine (contDiffOn_chartA_chartB_family hV hΦ hinv
    (π := fun a : ℝ × (ℝ × (Fin d → ℂ)) => (γ a.2.1, a.2.2))
    (((hγ.comp (contDiff_fst.comp contDiff_snd)).prodMk
      (contDiff_snd.comp contDiff_snd)).contDiffOn) (fun a ha => hO _ ha.2) (fun a => J a.1)
    fun x₀ => ?_).1
  exact (contDiffOn_coefficients hJ.2 x₀).comp
    ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
    fun b hb => ⟨hb.1.1, hb.2⟩

include hγV hz

/-- Near the curve the map in the chart at `z`, the frame there, and the base derivative along the
curve read in the fibre are smooth; on the curve the last is zero and its derivative in the fibre
is the derivative of the frame along the curve read in the frame. -/
theorem exists_curveChart :
    ∃ (O : Set (ℝ × (Fin d → ℂ))) (G : ℝ × (Fin d → ℂ) → Fin d → ℂ)
      (L : ℝ × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)), IsOpen O ∧
      (∀ s ∈ Icc (0 : ℝ) 1, (s, (0 : Fin d → ℂ)) ∈ O) ∧
      ContDiffOn ℝ ∞ G O ∧ ContDiffOn ℝ ∞ L O ∧
      ContDiffOn ℝ ∞ (fun a : ℝ × (Fin d → ℂ) =>
        (GLUB.fibreDeriv Φ (γ a.1, a.2)).inverse
          (GLUB.baseDeriv Φ (γ a.1, a.2) (deriv γ a.1))) O ∧
      (∀ a ∈ O, (γ a.1, a.2) ∈ V ∧ Φ (γ a.1, a.2) ∈ (chartAt (Fin d → ℂ) z).source ∧
        G a = extChartAt 𝓘(ℝ, Fin d → ℂ) z (Φ (γ a.1, a.2)) ∧ (L a).IsInvertible ∧
        L a = (show (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) from mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
          (extChartAt 𝓘(ℝ, Fin d → ℂ) z) (Φ (γ a.1, a.2))).comp
            (GLUB.fibreDeriv Φ (γ a.1, a.2))) ∧
      ∀ s ∈ Icc (0 : ℝ) 1,
        (GLUB.fibreDeriv Φ (γ s, 0)).inverse (GLUB.baseDeriv Φ (γ s, 0) (deriv γ s)) = 0 ∧
        fderiv ℝ (fun w => (GLUB.fibreDeriv Φ (γ s, w)).inverse
            (GLUB.baseDeriv Φ (γ s, w) (deriv γ s))) 0 =
          (L (s, 0)).inverse.comp (derivWithin (fun s => L (s, 0)) (Icc 0 1) s) := by
  set g := extChartAt 𝓘(ℝ, Fin d → ℂ) z ∘ Φ with hg
  set U := V ∩ Φ ⁻¹' (chartAt (Fin d → ℂ) z).source
  have hUo : IsOpen U :=
    hΦ.continuousOn.isOpen_inter_preimage hV (chartAt (Fin d → ℂ) z).open_source
  have hgs : ContDiffOn ℝ ∞ g U :=
    contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (I := 𝓘(ℝ, Fin d → ℂ))).comp
      (hΦ.mono inter_subset_left) fun _ hq => hq.2)
  set e : ℝ × (Fin d → ℂ) → (ℝ × ℝ) × (Fin d → ℂ) := fun a => (γ a.1, a.2)
  have he : ContDiff ℝ ∞ e := (hγ.comp contDiff_fst).prodMk contDiff_snd
  have heO : ∀ a ∈ e ⁻¹' U, e a ∈ U := fun a ha => ha
  have hDg : ContDiffOn ℝ ∞ (fun a => fderiv ℝ g (e a)) (e ⁻¹' U) :=
    (hgs.fderiv_of_isOpen hUo le_rfl).comp he.contDiffOn heO
  set inrE := ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ)
  set L : ℝ × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    fun a => (fderiv ℝ g (e a)).comp inrE
  have hchain : ∀ q ∈ U, ∀ w, fderiv ℝ g q w =
      (show (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) from mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
        (extChartAt 𝓘(ℝ, Fin d → ℂ) z) (Φ q)) (GLUB.flatDeriv Φ q w) := fun q hq w =>
    GLUB.fderiv_extChartAt_comp
      ((hΦ.contMDiffAt (hV.mem_nhds hq.1)).mdifferentiableAt (by simp)) hq.2 w
  have hLeq : ∀ a ∈ e ⁻¹' U, L a = (show (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) from
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) z) (Φ (e a))).comp
        (GLUB.fibreDeriv Φ (e a)) := fun a ha => ContinuousLinearMap.ext fun w => hchain _ ha _
  have hLi : ∀ a ∈ e ⁻¹' U, (L a).IsInvertible := fun a ha => by
    rw [hLeq a ha]
    exact ((isInvertible_mfderiv_extChartAt (I := 𝓘(ℝ, Fin d → ℂ)) (x := z)
      (by rw [extChartAt_source]; exact ha.2))).comp (hinv _ ha.1)
  have hLs : ContDiffOn ℝ ∞ L (e ⁻¹' U) := hDg.clm_comp contDiffOn_const
  set N : ℝ × (Fin d → ℂ) → Fin d → ℂ :=
    fun a => fderiv ℝ g (e a) (deriv γ a.1, (0 : Fin d → ℂ))
  have hNs : ContDiffOn ℝ ∞ N (e ⁻¹' U) :=
    hDg.clm_apply (((contDiff_infty_iff_deriv.1 hγ).2.comp contDiff_fst).contDiffOn.prodMk
      contDiffOn_const)
  have hb : ∀ a ∈ e ⁻¹' U, (GLUB.fibreDeriv Φ (e a)).inverse
      (GLUB.baseDeriv Φ (e a) (deriv γ a.1)) = Ring.inverse (L a) (N a) := fun a ha => by
    rw [ContinuousLinearMap.ringInverse_eq_inverse]
    refine (hLi a ha).bijective.1 ?_
    rw [(hLi a ha).self_apply_inverse, hLeq a ha, ContinuousLinearMap.comp_apply,
      (hinv _ ha.1).self_apply_inverse]
    exact (hchain _ ha _).symm
  have hbs : ContDiffOn ℝ ∞ (fun a => (GLUB.fibreDeriv Φ (e a)).inverse
      (GLUB.baseDeriv Φ (e a) (deriv γ a.1))) (e ⁻¹' U) := by
    refine ContDiffOn.congr ?_ hb
    refine ContDiffOn.clm_apply (fun a ha => ?_) hNs
    have hu : IsUnit (L a) := ContinuousLinearMap.isUnit_iff_bijective.2 (hLi a ha).bijective
    obtain ⟨u, hu'⟩ := hu
    exact (hu' ▸ contDiffAt_ringInverse ℝ u : ContDiffAt ℝ ∞ Ring.inverse (L a))
      |>.comp_contDiffWithinAt a (hLs a ha)
  have h0 : ∀ s ∈ Icc (0 : ℝ) 1, (s, (0 : Fin d → ℂ)) ∈ e ⁻¹' U := fun s hs => by
    refine ⟨hγV s hs, ?_⟩
    show Φ (γ s, 0) ∈ (chartAt (Fin d → ℂ) z).source
    rw [hz s hs]
    exact mem_chart_source _ z
  refine ⟨e ⁻¹' U, g ∘ e, L, hUo.preimage he.continuous, h0, hgs.comp he.contDiffOn heO, hLs,
    hbs, fun a ha => ⟨ha.1, ha.2, rfl, hLi a ha, hLeq a ha⟩, fun s hs => ?_⟩
  have hU0 : (γ s, (0 : Fin d → ℂ)) ∈ U := h0 s hs
  have hg2 : ContDiffAt ℝ ∞ g (γ s, 0) := hgs.contDiffAt (hUo.mem_nhds hU0)
  set D := fderiv ℝ (fderiv ℝ g) (γ s, (0 : Fin d → ℂ))
  have hD : HasFDerivAt (fderiv ℝ g) D (γ s, 0) :=
    ((hg2.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt
      (by simp)).hasFDerivAt
  have hsym : ∀ u w, D u w = D w u := fun u w =>
    ContDiffAt.isSymmSndFDerivAt hg2 (by simp; exact WithTop.coe_le_coe.2 le_top) u w
  have hline : HasDerivAt (fun s' : ℝ => (γ s', (0 : Fin d → ℂ)))
      (deriv γ s, (0 : Fin d → ℂ)) s :=
    ((hγ.differentiable (by simp)) s).hasDerivAt.prodMk (hasDerivAt_const s _)
  -- the map is constant along the curve
  have hN0 : N (s, 0) = 0 := by
    have h1 := (hg2.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hline
    refine (uniqueDiffOn_Icc zero_lt_one s hs).eq_deriv (Icc (0 : ℝ) 1) h1.hasDerivWithinAt
      ((hasDerivWithinAt_const s (Icc (0 : ℝ) 1) (extChartAt 𝓘(ℝ, Fin d → ℂ) z z)).congr_of_mem
        (fun a ha => ?_) hs)
    simp [hg, hz a ha]
  have hl : derivWithin (fun s => L (s, 0)) (Icc 0 1) s =
      (D (deriv γ s, (0 : Fin d → ℂ))).comp inrE := by
    have h1 : HasDerivAt (fun s' : ℝ => L (s', 0)) ((D (deriv γ s, (0 : Fin d → ℂ))).comp inrE) s :=
      ((ContinuousLinearMap.compL ℝ (Fin d → ℂ) ((ℝ × ℝ) × (Fin d → ℂ)) (Fin d → ℂ)).flip
        inrE).hasFDerivAt.comp_hasDerivAt s (hD.comp_hasDerivAt s hline)
    exact h1.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)
  refine ⟨by rw [show (γ s, (0 : Fin d → ℂ)) = e (s, 0) from rfl, hb _ (h0 s hs), hN0, map_zero],
    ?_⟩
  have hfib : HasFDerivAt (fun w : Fin d → ℂ => e (s, w)) inrE 0 :=
    hasFDerivAt_prodMk_right (γ s) 0
  have hNd : HasFDerivAt (fun w => N (s, w)) (derivWithin (fun s => L (s, 0)) (Icc 0 1) s) 0 := by
    have h1 := (hD.comp (0 : Fin d → ℂ) hfib).clm_apply
      (hasFDerivAt_const (deriv γ s, (0 : Fin d → ℂ)) (0 : Fin d → ℂ))
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    rw [hl]
    simp [inrE, hsym]
  have hopen : IsOpen (e ⁻¹' U) := hUo.preimage he.continuous
  have hev : ∀ᶠ w in 𝓝 (0 : Fin d → ℂ), (s, w) ∈ e ⁻¹' U :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (hopen.mem_nhds (h0 s hs))
  have hLd : DifferentiableAt ℝ (fun w => Ring.inverse (L (s, w))) 0 := by
    have hu : IsUnit (L (s, 0)) :=
      ContinuousLinearMap.isUnit_iff_bijective.2 (hLi _ (h0 s hs)).bijective
    obtain ⟨u, hu'⟩ := hu
    refine DifferentiableAt.comp (g := Ring.inverse) (f := fun w => L (s, w)) 0
      ((hu' ▸ contDiffAt_ringInverse ℝ u : ContDiffAt ℝ ∞ Ring.inverse (L (s, 0))).differentiableAt
        (by simp)) ?_
    exact ((hLs.contDiffAt (hopen.mem_nhds (h0 s hs))).differentiableAt (by simp)).comp
      (0 : Fin d → ℂ) ((differentiableAt_const s).prodMk differentiableAt_id)
  have hprod := (hLd.hasFDerivAt.clm_apply hNd).congr_of_eventuallyEq
    (hev.mono fun w hw => hb (s, w) hw)
  refine hprod.fderiv.trans (ContinuousLinearMap.ext fun w => ?_)
  simp [ContinuousLinearMap.ringInverse_eq_inverse, hN0]

variable {σ : ℤˣ} {S : ℝ × ℝ → ℝ} {F : ℝ × ℝ → Fin d → ℂ} (hS : EndLimit S id σ)
  (hF : EndLimit F (fun _ => 0) σ)
include hS hF

/-- The base derivative along the curve, read in the fibre, tends to zero. -/
theorem endLimit_curveBase : EndLimit (fun q => (GLUB.fibreDeriv Φ (γ (S q), F q)).inverse
    (GLUB.baseDeriv Φ (γ (S q), F q) (deriv γ (S q)))) (fun _ => 0) σ := by
  obtain ⟨O, G, L, hO, h0, -, -, hb, -, hc⟩ := exists_curveChart hV hΦ hinv hγ hγV hz
  exact ((hS.prodMk hF).comp (Φ := fun a : ℝ × (ℝ × (Fin d → ℂ)) =>
      (GLUB.fibreDeriv Φ (γ a.2.1, a.2.2)).inverse
        (GLUB.baseDeriv Φ (γ a.2.1, a.2.2) (deriv γ a.2.1)))
    (isOpen_univ.prod hO) (hb.comp contDiffOn_snd fun a ha => ha.2.2)
    fun s hs => ⟨mem_univ _, h0 s hs⟩).congr_limit fun s hs => ((hc s hs).1).symm

omit hz in
/-- The leading coefficient along the curve has a limit. -/
theorem endLimit_chartA_curve {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) :
    EndLimit (fun q => GLUB.chartA Φ (fun _ => J q.1) (γ (S q), F q))
      (fun s => GLUB.chartA Φ (fun _ => J s) (γ s, 0)) σ := by
  set O := (fun a : ℝ × (Fin d → ℂ) => (γ a.1, a.2)) ⁻¹' V
  have hO : IsOpen O := hV.preimage ((hγ.continuous.comp continuous_fst).prodMk continuous_snd)
  exact (hS.prodMk hF).comp
    (Φ := fun a : ℝ × (ℝ × (Fin d → ℂ)) => GLUB.chartA Φ (fun _ => J a.1) (γ a.2.1, a.2.2))
    (isOpen_univ.prod hO)
    ((contDiffOn_chartA_curve hV hΦ hinv hγ (fun a ha => ha) hJ).mono
      fun a ha => ⟨ha.1.1, ha.2.2⟩)
    fun s hs => ⟨mem_univ _, hγV s hs⟩

/-- **The end.**  A representative that late at an end is the family at `(γ (S q), F q)` with the
frame of the fibre and the combined potential has its end at `z`. -/
theorem hasEnd_of_static {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) {r : StripRep d X} {v₀ : ℝ × ℝ → Fin d → ℂ}
    {η ν : ℝ × ℝ → ℂ} {η₀ : ℝ → ℂ} (hv₀ : EndLimit v₀ (fun _ => 0) σ) (hη : EndLimit η η₀ σ)
    (hν : EndLimit ν (fun _ => 1) σ) {T : ℝ}
    (hr : ∀ q ∈ HeegaardFloer.strip, T ≤ ((σ : ℤ) : ℝ) * q.2 →
      r.map q = Φ (γ (S q), F q) ∧ r.frame q = GLUB.fibreDeriv Φ (γ (S q), F q) ∧
      r.potential q =
        (Punctured.cornerFactor (GLUB.chartA Φ (fun _ => J q.1) (γ (S q), F q)) (η q)).comp
          ((ContinuousLinearMap.apply ℝ (Fin d → ℂ) (v₀ q)).comp
            (fderiv ℝ (fun w => GLUB.chartA Φ (fun _ => J q.1) (γ (S q), w)) (F q))) +
        (Punctured.cornerFactor (GLUB.chartA Φ (fun _ => J q.1) (γ (S q), F q)) (ν q)).comp
          (fderiv ℝ (fun w => (GLUB.fibreDeriv Φ (γ (S q), w)).inverse
            (GLUB.baseDeriv Φ (γ (S q), w) (deriv γ (S q)))) (F q))) :
    r.HasEnd z σ := by
  obtain ⟨O, G, L, hO, h0, hG, hLs, hb, hOm, hc⟩ := exists_curveChart hV hΦ hinv hγ hγV hz
  set b : ℝ × (Fin d → ℂ) → Fin d → ℂ := fun a => (GLUB.fibreDeriv Φ (γ a.1, a.2)).inverse
    (GLUB.baseDeriv Φ (γ a.1, a.2) (deriv γ a.1))
  -- the leading coefficient and its derivative in the fibre
  set D : Set (ℝ × (ℝ × (Fin d → ℂ))) := Icc (0 : ℝ) 1 ×ˢ O
  set A : ℝ × (ℝ × (Fin d → ℂ)) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    fun a => GLUB.chartA Φ (fun _ => J a.1) (γ a.2.1, a.2.2)
  have hAs : ContDiffOn ℝ ∞ A D :=
    contDiffOn_chartA_curve hV hΦ hinv hγ (fun a ha => (hOm a ha).1) hJ
  have hDu : UniqueDiffOn ℝ D := (uniqueDiffOn_Icc zero_lt_one).prod hO.uniqueDiffOn
  set dA : ℝ × (ℝ × (Fin d → ℂ)) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    fun a => fderiv ℝ (fun w => A (a.1, (a.2.1, w))) a.2.2
  have hdA : ContDiffOn ℝ ∞ dA D := by
    refine ((hAs.fderivWithin hDu le_rfl).clm_comp (contDiffOn_const
      (c := (ContinuousLinearMap.inr ℝ ℝ (ℝ × (Fin d → ℂ))).comp
        (ContinuousLinearMap.inr ℝ ℝ (Fin d → ℂ))))).congr fun a ha => ?_
    have hN : (fun w : Fin d → ℂ => (a.2.1, w)) ⁻¹' O ∈ 𝓝 a.2.2 :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (hO.mem_nhds ha.2)
    have hi : HasFDerivWithinAt (fun w : Fin d → ℂ => (a.1, (a.2.1, w)))
        ((ContinuousLinearMap.inr ℝ ℝ (ℝ × (Fin d → ℂ))).comp
          (ContinuousLinearMap.inr ℝ ℝ (Fin d → ℂ)))
        ((fun w : Fin d → ℂ => (a.2.1, w)) ⁻¹' O) a.2.2 :=
      ((hasFDerivAt_prodMk_right (𝕜 := ℝ) a.1 (a.2.1, a.2.2)).comp a.2.2
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) a.2.1 a.2.2)).hasFDerivWithinAt
    exact (((hAs.differentiableOn (by simp) a ha).hasFDerivWithinAt.comp a.2.2 hi
      fun w hw => (⟨ha.1, hw⟩ : (a.1, (a.2.1, w)) ∈ D)).hasFDerivAt hN).fderiv
  set dB : ℝ × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    fun a => fderiv ℝ (fun w => b (a.1, w)) a.2
  have hdB : ContDiffOn ℝ ∞ dB O := by
    refine ((hb.fderiv_of_isOpen hO le_rfl).clm_comp
      (contDiffOn_const (c := ContinuousLinearMap.inr ℝ ℝ (Fin d → ℂ)))).congr fun a ha => ?_
    exact (((hb.contDiffAt (hO.mem_nhds ha)).differentiableAt (by simp)).hasFDerivAt.comp a.2
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) a.1 a.2)).fderiv
  -- limits
  have hSF := hS.prodMk hF
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, (s, (s, (0 : Fin d → ℂ))) ∈ (univ : Set ℝ) ×ˢ O :=
    fun s hs => ⟨mem_univ _, h0 s hs⟩
  have hdom : (Icc (0 : ℝ) 1 ×ˢ univ) ∩ ((univ : Set ℝ) ×ˢ O) ⊆ D := fun a ha => ⟨ha.1.1, ha.2.2⟩
  have hAl := hSF.comp (Φ := A) (isOpen_univ.prod hO) (hAs.mono hdom) hmem
  have hdAl := hSF.comp (Φ := dA) (isOpen_univ.prod hO) (hdA.mono hdom) hmem
  have hdBl := hSF.comp (Φ := fun a : ℝ × (ℝ × (Fin d → ℂ)) => dB a.2) (isOpen_univ.prod hO)
    (hdB.comp contDiffOn_snd fun a ha => ha.2.2) hmem
  have hGl := hSF.comp (Φ := fun a : ℝ × (ℝ × (Fin d → ℂ)) => G a.2) (isOpen_univ.prod hO)
    (hG.comp contDiffOn_snd fun a ha => ha.2.2) hmem
  have hLl := hSF.comp (Φ := fun a : ℝ × (ℝ × (Fin d → ℂ)) => L a.2) (isOpen_univ.prod hO)
    (hLs.comp contDiffOn_snd fun a ha => ha.2.2) hmem
  have hP := (endLimit_staticPotential hv₀ hη hν hAl hdAl hdBl).congr_limit
    fun s hs => ((hc s hs).2).symm
  -- late, the point lies in `O`
  obtain ⟨T₁, hT₁⟩ : ∃ T₁ : ℝ, ∀ q ∈ HeegaardFloer.strip, T₁ ≤ ((σ : ℤ) : ℝ) * q.2 →
      (S q, F q) ∈ O := by
    obtain ⟨T', δ, C, -, hT'0, -, hδ, -, hd⟩ := hSF.exists_bounds_ge 0
    have hK : IsCompact ((fun s => (s, (0 : Fin d → ℂ))) '' Icc (0 : ℝ) 1) :=
      isCompact_Icc.image (continuous_id.prodMk continuous_const)
    obtain ⟨ρ', hρ', hsub⟩ := hK.exists_thickening_subset_open hO (image_subset_iff.2 h0)
    obtain ⟨T₂, hT₂⟩ := Filter.eventually_atTop.1 ((show Tendsto
      (fun t => C * Real.exp (-δ * t)) atTop (𝓝 0) by
        simpa using (Real.tendsto_exp_atBot.comp ((tendsto_id (α := ℝ)).const_mul_atTop_of_neg
          (neg_neg_of_pos hδ))).const_mul C).eventually_lt_const hρ')
    refine ⟨max T' T₂, fun q hq hqT => hsub (Metric.mem_thickening_iff.2
      ⟨(q.1, (0 : Fin d → ℂ)), mem_image_of_mem _ hq.1, ?_⟩)⟩
    have e : Transverse.endMap σ (q.1, ((σ : ℤ) : ℝ) * q.2) = q := by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [Transverse.endMap_apply]
    have h1 := hd (q.1, ((σ : ℤ) : ℝ) * q.2) ⟨hq.1, (le_max_left _ _).trans hqT⟩
    rw [e] at h1
    rw [dist_eq_norm]
    exact h1.trans_lt (hT₂ _ ((le_max_right _ _).trans hqT))
  refine ⟨fun s => L (s, 0), fun s => (L (s, 0)).inverse, fun s hs => ?_,
    hLs.comp (contDiffOn_id.prodMk contDiffOn_const) fun s hs => h0 s hs,
    ⟨max T T₁, fun q hq hqT => ?_⟩,
    ((hGl.congr (T₀ := max T T₁) fun q hq hqT => ?_).congr_limit fun s hs => ?_).convergesAtEnd,
    (hLl.congr (T₀ := max T T₁) fun q hq hqT => ?_).convergesAtEnd,
    (hP.congr (T₀ := T) fun q hq hqT => (hr q hq hqT).2.2).convergesAtEnd⟩
  · have hi := (hOm _ (h0 s hs)).2.2.2.1
    exact ⟨ContinuousLinearMap.ext fun w => hi.self_apply_inverse w,
      ContinuousLinearMap.ext fun w => hi.inverse_apply_self w⟩
  · rw [extChartAt_source, (hr q hq ((le_max_left _ _).trans hqT)).1]
    exact (hOm _ (hT₁ q hq ((le_max_right _ _).trans hqT))).2.1
  · rw [(hr q hq ((le_max_left _ _).trans hqT)).1]
    exact ((hOm _ (hT₁ q hq ((le_max_right _ _).trans hqT))).2.2.1).symm
  · show extChartAt 𝓘(ℝ, Fin d → ℂ) z z = G (s, 0)
    rw [(hOm _ (h0 s hs)).2.2.1, hz s hs]
  · obtain ⟨hm, hf, -⟩ := hr q hq ((le_max_left _ _).trans hqT)
    rw [(hOm _ (hT₁ q hq ((le_max_right _ _).trans hqT))).2.2.2.2]
    simp only [StripRep.frameInChart, hf]
    rw [hm]
    rfl

end FarFloer.Signs
