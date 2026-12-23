/-
Tools for the coefficients of families over the triangle in chart families.
-/
import Canon.Lemmas.FloerAnalysis.TR.PathFamily
import Canon.Lemmas.FloerAnalysis.TRI.CornerRegion
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedCoeff
import Canon.Lemmas.FloerAnalysis.GLUB.ChartEquation

/-!
# Coefficients in a chart family along a triangle: tools

The coefficients of structures depending smoothly on a parameter in a smooth chart family are
smooth in the parameter, and so their derivatives in some of the variables are continuous in all.
A chart family that deep in the end at the puncture depends only on the abscissa `σ` there has
base derivative `u ↦ dσ(u) X`; as `dσ` is the real part of multiplication by the derivative `κ`
of the end coordinate, the term of order zero times `Re κ⁻¹ - Im κ⁻¹ J` is then `X` read in the
fibre, whatever the structure `J`.

## Main results

* `FloerAnalysis.contDiffOn_chartA_chartB_family`: smoothness in the parameter.
* `FloerAnalysis.continuousOn_iteratedFDeriv_section`: continuity of derivatives of sections.
* `FloerAnalysis.exists_extension_abscissa`: the abscissa at the puncture and its derivative.
* `FloerAnalysis.baseDeriv_eq_of_eventuallyEq`: the base derivative of a family of one variable.
* `FloerAnalysis.Punctured.cornerFactor_chartB`: the transformed term of order zero.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter ContinuousLinearMap HeegaardFloer HeegaardFloer.PathCoefficients

noncomputable section

namespace FloerAnalysis

/-- Derivatives are unique in the strip without the origin. -/
theorem uniqueDiffOn_triangleStrip : UniqueDiffOn ℝ triangleStrip :=
  ((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ).inter isOpen_ne

/-- The derivatives of the sections `z ↦ F (a, z)` of a smooth function are continuous in both
variables. -/
theorem continuousOn_iteratedFDeriv_section {A B G : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {S : Set A} (hS : UniqueDiffOn ℝ S) {O : Set B} (hO : IsOpen O)
    {F : A × B → G} (hF : ContDiffOn ℝ ∞ F (S ×ˢ O)) (n : ℕ) :
    ContinuousOn (fun q : A × B => iteratedFDeriv ℝ n (fun z => F (q.1, z)) q.2) (S ×ˢ O) := by
  refine ((ContinuousMultilinearMap.compContinuousLinearMapL
    fun _ : Fin n => inr ℝ A B).continuous.comp_continuousOn
      (hF.continuousOn_iteratedFDerivWithin (m := n) (by exact_mod_cast le_top)
        (hS.prod hO.uniqueDiffOn))).congr fun q hq => ?_
  rw [← iteratedFDerivWithin_of_isOpen n hO hq.2,
    iteratedFDerivWithin_section hS hO.uniqueDiffOn hF n hq.1 hq.2]
  rfl

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}

/-- The base derivative of a chart family is the derivative along the strip. -/
theorem baseDeriv_apply {p : ℝ × ℝ} {v : Fin d → ℂ}
    (hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ (p, v)) (u : ℝ × ℝ) :
    GLUB.baseDeriv Φ (p, v) u = GLUB.flatDeriv (fun q => Φ (q, v)) p u := by
  rw [GLUB.mfderiv_chart_section (ξ := fun _ => v) hΦ (differentiableAt_const v)]
  simp

/-- If near a point of a set with unique derivatives a chart family depends on one function `κ` of
the point only, through the curve `γ`, then its base derivative there is `u ↦ dκ(u) X`. -/
theorem baseDeriv_eq_of_eventuallyEq {S : Set (ℝ × ℝ)} {p : ℝ × ℝ} {v : Fin d → ℂ}
    (hS : UniqueDiffWithinAt ℝ S p) (hp : p ∈ S)
    {κ : ℝ × ℝ → ℝ} (hκ : DifferentiableAt ℝ κ p) {γ : ℝ → ℝ × ℝ}
    (hγ : DifferentiableAt ℝ γ (κ p))
    (hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ (p, v))
    (hΦγ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ (γ (κ p), v))
    (heq : (fun q => Φ (q, v)) =ᶠ[𝓝[S] p] fun q => Φ (γ (κ q), v)) (u : ℝ × ℝ) :
    GLUB.baseDeriv Φ (p, v) u =
      fderiv ℝ κ p u • GLUB.baseDeriv Φ (γ (κ p), v) (deriv γ (κ p)) := by
  rw [baseDeriv_apply hΦ, baseDeriv_apply hΦγ]
  have hf : ∀ q, MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ (q, v) →
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) (fun q => Φ (q, v)) q := fun q h =>
    MDifferentiableAt.comp (f := fun q : ℝ × ℝ => (q, v)) q h
      (differentiableAt_id.prodMk (differentiableAt_const v)).mdifferentiableAt
  have hm : HasFDerivAt (fun q => γ (κ q))
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv γ (κ p))).comp (fderiv ℝ κ p)) p :=
    (hγ.hasDerivAt.hasFDerivAt).comp p hκ.hasFDerivAt
  have hcomp := mfderiv_comp (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := 𝓘(ℝ, Fin d → ℂ)) p
    (g := fun q => Φ (q, v)) (f := fun q => γ (κ q)) (hf _ hΦγ)
    hm.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, hm.fderiv] at hcomp
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) S p :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hS
  have hd : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) (fun q => Φ (q, v)) p =
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ((fun q => Φ (q, v)) ∘ fun q => γ (κ q)) p := by
    rw [← mfderivWithin_eq_mfderiv hu (hf p hΦ), ← mfderivWithin_eq_mfderiv hu
      ((hf _ hΦγ).comp p hm.differentiableAt.mdifferentiableAt)]
    exact heq.mfderivWithin_eq (heq.eq_of_nhdsWithin hp)
  show mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) (fun q => Φ (q, v)) p u = _
  rw [hd, hcomp]
  exact (GLUB.flatDeriv (E := Fin d → ℂ) (fun q => Φ (q, v)) (γ (κ p))).map_smul
    (fderiv ℝ κ p u) _

/-- A smooth function near the punctured strip that is the abscissa at the puncture there; its
derivative is the real part of multiplication by the derivative of that coordinate. -/
theorem exists_extension_abscissa : ∃ (O : Set (ℝ × ℝ)) (κ : ℝ × ℝ → ℝ), IsOpen O ∧
    triangleStrip ⊆ O ∧ ContDiffOn ℝ ∞ κ O ∧ ∀ p ∈ triangleStrip, κ p = (cornerCoord p).1 ∧
      ∀ u, fderiv ℝ κ p u = (cornerDeriv 0 (Complex.equivRealProdCLM.symm p) *
        Complex.equivRealProdCLM.symm u).re := by
  obtain ⟨O, g, hO, hsub, hg, he⟩ := exists_extension_cornerCoord
  refine ⟨O, fun p => (g p).1, hO, hsub, hg.fst,
    fun p hp => ⟨congrArg Prod.fst (he hp), fun u => ?_⟩⟩
  set Z := Complex.equivRealProdCLM.symm
  set I₀ : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ univ
  have hI₀ : IsOpen I₀ := isOpen_Ioo.prod isOpen_univ
  have hI₀s : I₀ ⊆ triangleStrip := fun q hq => ⟨⟨Ioo_subset_Icc_self hq.1, mem_univ _⟩,
    fun h0 => lt_irrefl (0 : ℝ) (by simpa [mem_singleton_iff.1 h0] using hq.1.1)⟩
  have hint : EqOn (fun q => fderiv ℝ (fun q => (g q).1) q u)
      (fun q => (cornerDeriv 0 (Z q) * Z u).re) I₀ := fun q hq => by
    have hz : Z q ∈ complexStrip := by
      simpa [complexStrip, Z, Complex.equivRealProdCLM_symm_apply] using hq.1
    have h1 := Complex.reCLM.hasFDerivAt.comp q
      ((((hasDerivAt_cornerMap (c := 0) hz).hasFDerivAt).restrictScalars ℝ).comp q
        Z.hasFDerivAt)
    have h2 : (fun q => (g q).1) =ᶠ[𝓝 q] Complex.reCLM ∘ cornerMap 0 ∘ Z := by
      filter_upwards [hI₀.mem_nhds hq] with y hy
      show (g y).1 = _
      rw [he (hI₀s hy)]
      rfl
    simp only
    rw [(h1.congr_of_eventuallyEq h2).fderiv]
    simp [mul_comm]
  refine hint.of_subset_closure (t := triangleStrip) ?_ ?_ hI₀s ?_ hp
  · exact (((hg.fst).continuousOn_fderiv_of_isOpen hO (by simp)).mono hsub).clm_apply
      continuousOn_const
  · refine Complex.continuous_re.comp_continuousOn (ContinuousOn.mul ?_ continuousOn_const)
    intro q hq
    obtain ⟨hre, hsz⟩ := equivRealProd_symm_mem hq
    have hexp : Continuous fun q : ℝ × ℝ => cornerExp 0 (Z q) := by
      unfold cornerExp; fun_prop
    refine (hexp.continuousWithinAt.div (continuous_const.sub hexp).continuousWithinAt ?_)
    intro h
    refine hsz ?_
    rw [cornerSize, show cornerExp 0 (Complex.equivRealProdCLM.symm q) - 1 = 0 by
      linear_combination -h, map_zero]
  · refine sdiff_subset.trans ?_
    rw [closure_prod_eq, closure_Ioo zero_ne_one, closure_univ]
    exact Subset.rfl

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {V : Set ((ℝ × ℝ) × (Fin d → ℂ))}

/-- The coefficients of smoothly parametrised structures in a smooth chart family are smooth. -/
theorem contDiffOn_chartA_chartB_family {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (hV : IsOpen V) (hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ Φ V)
    (hinv : ∀ q ∈ V, (GLUB.fibreDeriv Φ q).IsInvertible) {S : Set Q}
    {π : Q → (ℝ × ℝ) × (Fin d → ℂ)} (hπ : ContDiffOn ℝ ∞ π S) (hπV : MapsTo π S V)
    (J : Q → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (hJ : ∀ x₀ : X, ContDiffOn ℝ ∞
      (fun b : Q × (Fin d → ℂ) => coefficients (fun _ => J b.1) x₀ (0, b.2))
      (S ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)) :
    ContDiffOn ℝ ∞ (fun q => GLUB.chartA Φ (fun _ => J q) (π q)) S ∧
      ContDiffOn ℝ ∞ (fun q => GLUB.chartB Φ (fun _ => J q) (π q)) S := by
  suffices h : ∀ q₀ ∈ S, ∃ N ∈ 𝓝[S] q₀,
      ContDiffOn ℝ ∞ (fun q => GLUB.chartA Φ (fun _ => J q) (π q)) N ∧
      ContDiffOn ℝ ∞ (fun q => GLUB.chartB Φ (fun _ => J q) (π q)) N by
    constructor <;> intro q hq <;> obtain ⟨N, hN, h₁, h₂⟩ := h q hq
    exacts [(h₁ q (mem_of_mem_nhdsWithin hq hN)).mono_of_mem_nhdsWithin hN,
      (h₂ q (mem_of_mem_nhdsWithin hq hN)).mono_of_mem_nhdsWithin hN]
  intro q₀ hq₀
  set x₀ := Φ (π q₀)
  set O := V ∩ Φ ⁻¹' (chartAt (Fin d → ℂ) x₀).source
  have hO : IsOpen O := hΦ.continuousOn.isOpen_inter_preimage hV
    (chartAt (Fin d → ℂ) x₀).open_source
  set g := extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ ∘ Φ with hg'
  have hg : ContDiffOn ℝ ∞ g O :=
    contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (I := 𝓘(ℝ, Fin d → ℂ))).comp
      (hΦ.mono inter_subset_left) fun q hq => hq.2)
  set N := S ∩ π ⁻¹' O
  have hN : N ∈ 𝓝[S] q₀ := inter_mem self_mem_nhdsWithin
    ((hπ.continuousOn q₀ hq₀).preimage_mem_nhdsWithin
      (hO.mem_nhds ⟨hπV hq₀, mem_chart_source (Fin d → ℂ) _⟩))
  have hmaps : MapsTo π N O := fun q hq => hq.2
  have hπN := hπ.mono (inter_subset_left : N ⊆ S)
  have hgc : ContDiffOn ℝ ∞ (fun q => g (π q)) N := hg.comp hπN hmaps
  have hd : ContDiffOn ℝ ∞ (fun q => fderiv ℝ g (π q)) N :=
    (hg.fderiv_of_isOpen hO le_rfl).comp hπN hmaps
  have hfib : ContDiffOn ℝ ∞
      (fun q => (fderiv ℝ g (π q)).comp (inr ℝ (ℝ × ℝ) (Fin d → ℂ))) N :=
    hd.clm_comp contDiffOn_const
  have heq : ∀ q ∈ N, let g' := fderiv ℝ g (π q)
      (g'.comp (inr ℝ (ℝ × ℝ) (Fin d → ℂ))).IsInvertible ∧
        GLUB.chartA Φ (fun _ => J q) (π q) = (g'.comp (inr ℝ (ℝ × ℝ) (Fin d → ℂ))).inverse.comp
          ((coefficients (fun _ => J q) x₀ ((π q).1.1, g (π q))).comp
            (g'.comp (inr ℝ (ℝ × ℝ) (Fin d → ℂ)))) ∧
        GLUB.chartB Φ (fun _ => J q) (π q) = (g'.comp (inr ℝ (ℝ × ℝ) (Fin d → ℂ))).inverse
          (g' ((1, 0), 0) +
            coefficients (fun _ => J q) x₀ ((π q).1.1, g (π q)) (g' ((0, 1), 0))) :=
    fun q hq => GLUB.chart_coefficients_eq
      ((hΦ.contMDiffAt (hV.mem_nhds (hmaps hq).1)).mdifferentiableAt (by simp)) (hmaps hq).2
      (hinv _ (hmaps hq).1)
  have hinvd : ContDiffOn ℝ ∞
      (fun q => ((fderiv ℝ g (π q)).comp (inr ℝ (ℝ × ℝ) (Fin d → ℂ))).inverse) N :=
    fun q hq => ContDiffAt.comp_contDiffWithinAt (g := ContinuousLinearMap.inverse) q
      (heq q hq).1.contDiffAt_map_inverse (hfib q hq)
  have hco : ContDiffOn ℝ ∞
      (fun q => coefficients (fun _ => J q) x₀ ((π q).1.1, g (π q))) N :=
    (hJ x₀).comp (contDiffOn_id.prodMk hgc) fun q hq => ⟨hq.1,
      (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).map_source (by rw [extChartAt_source]; exact (hmaps hq).2)⟩
  refine ⟨N, hN, ?_, ?_⟩
  · exact (hinvd.clm_comp (hco.clm_comp hfib)).congr fun q hq => (heq q hq).2.1
  · exact (hinvd.clm_apply ((hd.clm_apply contDiffOn_const).add
      (hco.clm_apply (hd.clm_apply contDiffOn_const)))).congr fun q hq => (heq q hq).2.2

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Where the base derivative kills `i k`, the term of order zero times `Re k - Im k J` is the
base derivative of `k` read in the fibre. -/
theorem Punctured.cornerFactor_chartB
    {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {q : (ℝ × ℝ) × (Fin d → ℂ)} (hinv : (GLUB.fibreDeriv Φ q).IsInvertible)
    (hJ : ∀ w, GLUB.flatPath J q.1.1 (Φ q) (GLUB.flatPath J q.1.1 (Φ q) w) = -w) {k : ℂ}
    (hk : GLUB.baseDeriv Φ q (-k.im, k.re) = 0) :
    cornerFactor (GLUB.chartA Φ J q) k (GLUB.chartB Φ J q) =
      (GLUB.fibreDeriv Φ q).inverse (GLUB.baseDeriv Φ q (k.re, k.im)) := by
  set L := GLUB.baseDeriv Φ q
  set M := GLUB.flatPath J q.1.1 (Φ q)
  have hsplit : ∀ a b : ℝ, L (a, b) = a • L (1, 0) + b • L (0, 1) := fun a b => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    simp
  rw [hsplit] at hk ⊢
  set X₁ := L (1, 0) with hX₁
  set Y₁ := L (0, 1) with hY₁
  have hk' : -k.im • M X₁ + k.re • M Y₁ = 0 :=
    ((map_add M _ _).trans (congrArg₂ (· + ·) (M.map_smul _ _) (M.map_smul _ _))).symm.trans
      ((congrArg M hk).trans (map_zero M))
  have hb : GLUB.chartB Φ J q = (GLUB.fibreDeriv Φ q).inverse (X₁ + M Y₁) := rfl
  have hab : GLUB.chartA Φ J q (GLUB.chartB Φ J q) =
      (GLUB.fibreDeriv Φ q).inverse (M X₁ - Y₁) := by
    show (GLUB.fibreDeriv Φ q).inverse (M (GLUB.fibreDeriv Φ q (GLUB.chartB Φ J q))) = _
    rw [hb, hinv.self_apply_inverse, map_add, hJ, sub_eq_add_neg]
  rw [cornerFactor_apply, hab, hb, ← map_smul, ← map_smul, ← map_sub]
  congr 1
  linear_combination (norm := module) hk'

end FloerAnalysis
