/-
Coefficients of fields of structures in chart families that are static near the punctures.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.ChartBounds
import Canon.Lemmas.FloerAnalysis.REG.StripDisc
import Canon.Lemmas.FloerAnalysis.TR.ChartStripCoeff
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedIntertwiner
import Canon.Lemmas.FloerAnalysis.TRI.RectangleChartData
import Canon.Lemmas.FloerAnalysis.TRI.TriangleCoefficientMaps
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRegular
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedChartCoefficients.Basic
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedStructures

/-!
# Coefficients in static chart families on the punctured strip

A chart family on the strip without spaced punctures that deep in every end depends only on the
abscissa there, and a smooth field of almost complex structures that deep in every end factors
through a compact set, give coefficients of the equation on the punctured strip: deep in an end
the leading term factors through a compact set, and so does the term of order zero, transformed at
a puncture, where it depends only on the abscissa.

## Main results

* `FloerAnalysis.Punctured.hasFibreBounds_of_ends`: bounds from those deep in the ends.
* `FloerAnalysis.Punctured.exists_isPuncturedCoeff_of_static`: the coefficients.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter HeegaardFloer HeegaardFloer.PathCoefficients
open Complex (equivRealProdCLM)

noncomputable section

namespace FloerAnalysis

/-- The exponential at a puncture is that at the origin, moved. -/
theorem cornerExp_add_vertical (c : ℝ) (p : ℝ × ℝ) :
    cornerExp 0 (equivRealProdCLM.symm (p + (0, -c))) = cornerExp c (equivRealProdCLM.symm p) := by
  simp only [cornerExp, Complex.equivRealProdCLM_symm_apply, Prod.fst_add, Prod.snd_add, add_zero]
  push_cast
  ring_nf

/-- The translate of a point of the punctured strip avoids the origin. -/
theorem Punctured.add_vertical_mem_triangleStrip {C : Finset ℝ} {c : ℝ} (hc : c ∈ C) {p : ℝ × ℝ}
    (hp : p ∈ Punctured.puncturedStrip C) : p + (0, -c) ∈ triangleStrip := by
  refine ⟨⟨by simpa using hp.1.1, trivial⟩, fun h0 => hp.2 c hc ?_⟩
  rw [mem_singleton_iff] at h0
  rw [cornerSize, ← cornerExp_add_vertical, h0]
  simp [cornerExp]

/-- Bounds on the punctured strip follow from bounds far along it and deep at the punctures. -/
theorem Punctured.hasFibreBounds_of_ends {C : Finset ℝ} {P E G : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {U : Set P} (hU : IsOpen U) {ρ M ε : ℝ} (hε : 0 < ε)
    {f : ℝ × ℝ → P × E → G}
    (hf : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × P × E => f q.1 q.2)
      (Punctured.puncturedStrip C ×ˢ U ×ˢ ball 0 ρ))
    (hfar : ∀ e : Bool, ∀ K, K ⊆ U → IsCompact K → ∀ r < ρ, ∀ n : ℕ, ∃ B,
      ∀ p ∈ {p : ℝ × ℝ | p ∈ Punctured.puncturedStrip C ∧ M < if e then p.2 else -p.2},
        ∀ z ∈ K ×ˢ closedBall (0 : E) r, ‖iteratedFDeriv ℝ n (f p) z‖ ≤ B)
    (hdeep : ∀ c ∈ C, ∀ K, K ⊆ U → IsCompact K → ∀ r < ρ, ∀ n : ℕ, ∃ B,
      ∀ p ∈ {p : ℝ × ℝ | p ∈ Punctured.puncturedStrip C ∧
          cornerSize c (equivRealProdCLM.symm p) < ε},
        ∀ z ∈ K ×ˢ closedBall (0 : E) r, ‖iteratedFDeriv ℝ n (f p) z‖ ≤ B) :
    Punctured.HasFibreBounds C U ρ f := by
  intro K hKU hK r hr n
  set Z : Set (ℝ × ℝ) := (Icc (0 : ℝ) 1 ×ˢ Icc (-M) M) ∩
    ⋂ c ∈ C, {q | ε ≤ cornerSize c (equivRealProdCLM.symm q)}
  have hZc : IsCompact Z := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_biInter fun c _ => isClosed_le continuous_const (contDiff_cornerSize c).continuous)
  have hZs : Z ⊆ Punctured.puncturedStrip C := fun q hq => ⟨⟨hq.1.1, trivial⟩, fun c hc h0 => by
    have := mem_iInter₂.1 hq.2 c hc
    simp only [mem_ofPred_eq, h0] at this
    exact absurd this (not_le.2 hε)⟩
  choose B₁ hB₁ using fun c : C => hdeep c c.2 K hKU hK r hr n
  choose B₃ hB₃ using fun e => hfar e K hKU hK r hr n
  obtain ⟨B₂, hB₂⟩ := Punctured.exists_fibre_bound_of_compact (g := f) (f := f) (A := Z)
    (θ := id) hZc hU (mapsTo_id Z) (fun m => (continuousOn_iteratedFDeriv_section
      (Punctured.uniqueDiffOn_puncturedStrip C) (hU.prod isOpen_ball) hf m).mono
        (prod_mono hZs subset_rfl)) (fun p _ z _ => rfl) hKU hK hr n
  refine ⟨|B₂| + |B₃ true| + |B₃ false| + ∑ c, |B₁ c|, fun p hp z hz => ?_⟩
  have hs : 0 ≤ ∑ c, |B₁ c| := Finset.sum_nonneg fun c _ => abs_nonneg (B₁ c)
  have h3 := abs_nonneg (B₃ true)
  have h4 := abs_nonneg (B₃ false)
  by_cases hd : ∀ c ∈ C, ε ≤ cornerSize c (equivRealProdCLM.symm p)
  · by_cases hup : M < p.2
    · linarith [hB₃ true p ⟨hp, hup⟩ z hz, le_abs_self (B₃ true), abs_nonneg B₂]
    by_cases hdn : M < -p.2
    · linarith [hB₃ false p ⟨hp, hdn⟩ z hz, le_abs_self (B₃ false), abs_nonneg B₂]
    linarith [hB₂ p ⟨⟨hp.1.1, by constructor <;> linarith⟩, mem_iInter₂.2 hd⟩ z hz,
      le_abs_self B₂]
  · push Not at hd
    obtain ⟨c, hc, hlt⟩ := hd
    linarith [hB₁ ⟨c, hc⟩ p ⟨hp, hlt⟩ z hz, le_abs_self (B₁ ⟨c, hc⟩), abs_nonneg B₂,
      Finset.single_le_sum (f := fun c => |B₁ c|) (fun c _ => abs_nonneg (B₁ c))
        (Finset.mem_univ (⟨c, hc⟩ : C))]

/-- Deep at each of spaced punctures smooth curves run across the end at a given depth. -/
theorem Punctured.exists_cornerCurves {C : Finset ℝ} (hC : IsSpaced C) {M : ℝ} (hM : 1 ≤ M) :
    ∃ γ : ℝ → ℝ → ℝ × ℝ, ∀ c ∈ C, ∀ s ∈ Icc (0 : ℝ) 1, γ c s ∈ Punctured.puncturedStrip C ∧
      cornerSize c (equivRealProdCLM.symm (γ c s)) < Real.exp (-(2 * Real.pi * M)) ∧
      holoMap (cornerMap c) (γ c s) = (s, -(M + 1)) ∧ ContDiffAt ℝ ∞ (γ c) s := by
  set γ : ℝ → ℝ → ℝ × ℝ := fun c s => holoMap (cornerInv 0) (s, -(M + 1)) + (0, c) with hγ
  refine ⟨γ, fun c hc s hs => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := cornerInv_point (w := (s, -(M + 1))) hs (by simp only; linarith)
  set P₀ := holoMap (cornerInv 0) (s, -(M + 1))
  have hback : γ c s + (0, -c) = P₀ := by ext <;> simp [hγ, P₀]
  have hco : holoMap (cornerMap c) (γ c s) = (s, -(M + 1)) := by
    rw [holoMap_cornerMap_eq, hback, h₂]
  have hsize : cornerSize c (equivRealProdCLM.symm (γ c s)) =
      Real.exp (2 * Real.pi * (-(M + 1))) := by
    have h := Punctured.cornerSize_eq_exp (C := {0}) (c := 0) (Finset.mem_singleton_self _)
      (p := P₀) (puncturedStrip_zero ▸ h₁)
    rw [← cornerCoord, h₂] at h
    rw [cornerSize, ← cornerExp_add_vertical, hback]
    exact h
  have h128 : cornerSize c (equivRealProdCLM.symm (γ c s)) < 1 / 12 := by
    have h2 : 12 < Real.exp (2 * Real.pi * (M + 1)) := by
      have := Real.add_one_le_exp (2 * Real.pi * (M + 1))
      nlinarith [Real.pi_gt_three]
    rw [hsize, mul_neg, Real.exp_neg, one_div]
    exact inv_strictAnti₀ (by norm_num) h2
  refine ⟨⟨⟨by have := h₁.1.1; simpa [hγ, P₀] using this, trivial⟩, fun c' hc' => ?_⟩, ?_, hco,
    (h₃.comp s (f := fun s : ℝ => ((s, -(M + 1)) : ℝ × ℝ))
      (contDiffAt_id.prodMk contDiffAt_const)).add contDiffAt_const⟩
  · rcases eq_or_ne c c' with rfl | hne
    · exact (hsize ▸ Real.exp_pos _ : 0 < cornerSize c (equivRealProdCLM.symm (γ c s))).ne'
    · exact (lt_of_lt_of_le (by norm_num) (hC.le_cornerSize hc hc' hne h128)).ne'
  · rw [hsize, Real.exp_lt_exp]
    nlinarith [Real.pi_pos]

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {C : Finset ℝ} {x v : X} {y : ℝ → X}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {ρ R : ℝ} {P Y : Type*} [NormedAddCommGroup P]
  [NormedSpace ℝ P] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {U : Set P}
  {J : P → ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {G : ℝ → Y → P → ∀ x : X,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {θ : ℝ → ℝ × ℝ → Y} {Zc : ℝ → Set Y} {T : ℝ}
  {Ge : Bool → Y → P → ∀ x : X,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {θe : Bool → ℝ × ℝ → Y} {Ze : Bool → Set Y}

/-- **Coefficients in a static chart family.**  A chart family on the strip without spaced
punctures, static with constant zero section deep in the ends, and a smooth field of almost
complex structures, read through a compact set deep in each of the ends and totally real along the edges,
give coefficients of the equation on the punctured strip. -/
theorem Punctured.exists_isPuncturedCoeff_of_static (hC : IsSpaced C)
    (hV : IsOpen V) (hρ : 0 < ρ) (hR : 0 ≤ R)
    (hsub : Punctured.puncturedStrip C ×ˢ ball 0 ρ ⊆ V)
    (hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ Φ V)
    (hinv : ∀ q ∈ V, (GLUB.fibreDeriv Φ q).IsInvertible)
    (hspos : ∀ (q : (ℝ × ℝ) × (Fin d → ℂ)) (t : ℝ), q ∈ V → R < q.1.2 → R < t →
      ((q.1.1, t), q.2) ∈ V ∧ Φ q = Φ ((q.1.1, t), q.2))
    (hsneg : ∀ (q : (ℝ × ℝ) × (Fin d → ℂ)) (t : ℝ), q ∈ V → q.1.2 < -R → t < -R →
      ((q.1.1, t), q.2) ∈ V ∧ Φ q = Φ ((q.1.1, t), q.2))
    (hspunct : ∀ c ∈ C, ∀ (q : (ℝ × ℝ) × (Fin d → ℂ)) (p : ℝ × ℝ), q ∈ V →
      q.1 ∈ Punctured.puncturedStrip C → p ∈ Punctured.puncturedStrip C →
      (holoMap (cornerMap c) q.1).2 < -R → (holoMap (cornerMap c) p).2 < -R →
      (holoMap (cornerMap c) q.1).1 = (holoMap (cornerMap c) p).1 →
      (p, q.2) ∈ V ∧ Φ q = Φ (p, q.2))
    (hzpos : ∀ p : ℝ × ℝ, (p, (0 : Fin d → ℂ)) ∈ V → R < p.2 → Φ (p, 0) = v)
    (hzneg : ∀ p : ℝ × ℝ, (p, (0 : Fin d → ℂ)) ∈ V → p.2 < -R → Φ (p, 0) = x)
    (hzpunct : ∀ c ∈ C, ∀ p ∈ Punctured.puncturedStrip C,
      (holoMap (cornerMap c) p).2 < -R → Φ (p, 0) = y c)
    (hU : IsOpen U)
    (hsm : ∀ x₀ : X, ContDiffOn ℝ ∞
      (fun q : P × ((ℝ × ℝ) × (Fin d → ℂ)) => coefficients (fun _ => J q.1 q.2.1) x₀ (0, q.2.2))
      (U ×ˢ (Punctured.puncturedStrip C ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)))
    (hsq : ∀ c ∈ U, ∀ p ∈ Punctured.puncturedStrip C, ∀ (q : X)
      (w : TangentSpace 𝓘(ℝ, Fin d → ℂ) q), J c p q (J c p q w) = -w)
    (hZe : ∀ e, IsCompact (Ze e) ∧ UniqueDiffOn ℝ (Ze e))
    (hJend : ∀ e : Bool, ∀ p ∈ Punctured.puncturedStrip C, T < (if e then p.2 else -p.2) →
      θe e p ∈ Ze e ∧ ∀ u ∈ U, J u p = Ge e (θe e p) u)
    (hGe : ∀ e, ∀ x₀ : X, ContDiffOn ℝ ∞
      (fun q : (Y × P) × (Fin d → ℂ) => coefficients (fun _ => Ge e q.1.1 q.1.2) x₀ (0, q.2))
      ((Ze e ×ˢ U) ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target))
    (hZc : ∀ c ∈ C, IsCompact (Zc c) ∧ UniqueDiffOn ℝ (Zc c))
    (hJpunct : ∀ c ∈ C, ∀ p ∈ Punctured.puncturedStrip C, (holoMap (cornerMap c) p).2 < -T →
      θ c p ∈ Zc c ∧ ∀ u ∈ U, J u p = G c (θ c p) u)
    (hG : ∀ c ∈ C, ∀ x₀ : X, ContDiffOn ℝ ∞
      (fun e : (Y × P) × (Fin d → ℂ) => coefficients (fun _ => G c e.1.1 e.1.2) x₀ (0, e.2))
      ((Zc c ×ˢ U) ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target))
    (hedge : ∀ p ∈ Punctured.puncturedStrip C, p.1 = 0 ∨ p.1 = 1 → ∃ Tk : Set X,
      (∀ u ∈ ball (0 : Fin d → ℂ) ρ, Φ (p, u) ∈ Tk ↔ u ∈ realVectors d) ∧
      ∀ c ∈ U, ∀ q ∈ Tk,
        ∃ H, TorusChart.IsStraightening (fun _ => J c p) q Tk (TorusChart.coordIm d) H) :
    ∃ R', Punctured.IsPuncturedCoeff C U ρ R'
      (fun p z => GLUB.chartA Φ (fun _ => J z.1 p) (p, z.2))
      (fun p z => GLUB.chartB Φ (fun _ => J z.1 p) (p, z.2)) := by
  classical
  set S := Punctured.puncturedStrip C with hSdef
  set a : TR.LeadCoeff d P := fun p z => GLUB.chartA Φ (fun _ => J z.1 p) (p, z.2) with ha
  set b : TR.ZeroCoeff d P := fun p z => GLUB.chartB Φ (fun _ => J z.1 p) (p, z.2) with hb
  have hmemV : ∀ {p : ℝ × ℝ} {w : Fin d → ℂ}, p ∈ S → w ∈ ball (0 : Fin d → ℂ) ρ → (p, w) ∈ V :=
    fun hp hw => hsub ⟨hp, hw⟩
  have hmd : ∀ q ∈ V, MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ q :=
    fun q hq => (hΦ.contMDiffAt (hV.mem_nhds hq)).mdifferentiableAt (by simp)
  -- smoothness
  obtain ⟨hAs, hBs⟩ : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × P × (Fin d → ℂ) => a q.1 q.2)
      (S ×ˢ U ×ˢ ball 0 ρ) ∧
      ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × P × (Fin d → ℂ) => b q.1 q.2)
      (S ×ˢ U ×ˢ ball 0 ρ) := by
    refine contDiffOn_chartA_chartB_family (π := fun q : (ℝ × ℝ) × P × (Fin d → ℂ) => (q.1, q.2.2))
      hV hΦ hinv (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)).contDiffOn
      (fun q hq => hmemV hq.1 hq.2.2) (fun q => J q.2.1 q.1) fun x₀ => ?_
    exact (hsm x₀).comp ((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).prodMk
      ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)).contDiffOn
      fun e he => ⟨he.1.2.1, he.1.1, he.2⟩
  have hcorS : ∀ c : ℝ, ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × P × (Fin d → ℂ) =>
      Punctured.cornerZero a b c q.1 q.2) (S ×ˢ U ×ˢ ball 0 ρ) :=
    fun c => Punctured.contDiffOn_cornerZero hAs hBs c
  have hcut : ∀ c : ℝ, ContDiff ℝ ∞ fun q : (ℝ × ℝ) × P × (Fin d → ℂ) =>
      punctureCut Punctured.hole c q.1 :=
    fun c => (contDiff_punctureCut (contDiff_profile _ _) c).comp contDiff_fst
  -- the threshold
  set M := max (max R T) (1 + ∑ c ∈ C, |c|) with hM
  have hRM : R ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hTM : T ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hCM : ∀ c ∈ C, 1 + |c| ≤ M := fun c hc => le_trans (
    add_le_add (by norm_num) (Finset.single_le_sum (fun a _ => abs_nonneg a) hc)) (le_max_right _ _)
  have hsum : 0 ≤ ∑ c ∈ C, |c| := Finset.sum_nonneg fun a _ => abs_nonneg a
  have h1M : 1 ≤ M := le_trans (le_add_of_nonneg_right hsum) (le_max_right _ _)
  set sz : ℝ → ℝ × ℝ → ℝ := fun c p => cornerSize c (equivRealProdCLM.symm p) with hsz
  have hszc : ∀ c, Continuous (sz c) := fun c => (contDiff_cornerSize c).continuous
  set ε := Real.exp (-(2 * Real.pi * M)) with hεd
  have hε128 : ε ≤ 1 / 128 := calc
    ε ≤ Real.exp (-5) := Real.exp_le_exp.2 (by nlinarith [Real.pi_gt_three])
    _ ≤ _ := by
      rw [Real.exp_neg, one_div]
      refine inv_anti₀ (by norm_num) ?_
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact le_trans (by norm_num)
        (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9] :
          (27 / 10 : ℝ) ≤ Real.exp 1) 5)
  -- deep in the end at a puncture
  have hlow : ∀ c ∈ C, ∀ p ∈ S, sz c p < ε → (holoMap (cornerMap c) p).2 < -M := by
    intro c hc p hp hlt
    rw [hsz] at hlt
    simp only [Punctured.cornerSize_eq_exp hc hp, hεd, Real.exp_lt_exp] at hlt
    nlinarith [Real.pi_pos]
  have hone : ∀ c ∈ C, ∀ p : ℝ × ℝ, sz c p < ε → punctureCut Punctured.hole c p = 1 :=
    fun c _ p hlt => profile_of_le (by norm_num) (hlt.le.trans hε128)
  have hother : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ∀ p : ℝ × ℝ, sz c p < ε →
      1 / 12 ≤ sz c' p := fun c hc c' hc' hne p hlt =>
    hC.le_cornerSize hc hc' hne (hlt.trans_le (hε128.trans (by norm_num)))
  obtain ⟨γ, hγp⟩ := Punctured.exists_cornerCurves hC h1M
  have habs : ∀ c ∈ C, ∀ p ∈ S, (holoMap (cornerMap c) p).1 ∈ Icc (0 : ℝ) 1 := fun c hc p hp => by
    rw [holoMap_cornerMap_eq]
    exact cornerCoord_fst_mem (Punctured.add_vertical_mem_triangleStrip hc hp)
  have hslice : ∀ c ∈ C, ∀ p ∈ S, sz c p < ε → ∀ w ∈ ball (0 : Fin d → ℂ) ρ,
      Φ (p, w) = Φ (γ c (holoMap (cornerMap c) p).1, w) ∧
        GLUB.fibreDeriv Φ (p, w) =
          GLUB.fibreDeriv Φ (γ c (holoMap (cornerMap c) p).1, w) := by
    intro c hc p hp hlt w hw
    obtain ⟨hγm, -, hγc, -⟩ := hγp c hc _ (habs c hc p hp)
    have heq : ∀ u ∈ ball (0 : Fin d → ℂ) ρ,
        Φ (p, u) = Φ (γ c (holoMap (cornerMap c) p).1, u) := fun u hu =>
      (hspunct c hc (p, u) _ (hmemV hp hu) hp hγm
        ((hlow c hc p hp hlt).trans_le (neg_le_neg hRM))
        (by rw [hγc]; simp only; exact neg_lt_neg (lt_add_of_le_of_pos hRM zero_lt_one))
            (by rw [hγc])).2
    exact ⟨heq w hw, fibreDeriv_eq_of_eventuallyEq (hmd _ (hmemV hp hw)) (hmd _ (hmemV hγm hw))
      (eventually_of_mem (isOpen_ball.mem_nhds hw) heq)⟩
  have hnear : ∀ c, ∀ p ∈ S, sz c p < ε → ∀ᶠ q in 𝓝[S] p, q ∈ S ∧ sz c q < ε :=
    fun c p _ hlt => eventually_mem_nhdsWithin.and
      (mem_nhdsWithin_of_mem_nhds ((isOpen_lt (hszc c) continuous_const).mem_nhds hlt))
  obtain ⟨O, κ, hO, hOs, hκ, hκd⟩ := exists_extension_abscissa
  have hκc : ∀ c ∈ C, ∀ p ∈ S, DifferentiableAt ℝ (fun q => κ (q + (0, -c))) p ∧
      κ (p + (0, -c)) = (holoMap (cornerMap c) p).1 ∧
      ∀ u, fderiv ℝ (fun q => κ (q + (0, -c))) p u =
        (cornerDeriv c (equivRealProdCLM.symm p) * equivRealProdCLM.symm u).re := by
    intro c hc p hp
    have hp' := Punctured.add_vertical_mem_triangleStrip hc hp
    refine ⟨((hκ.contDiffAt (hO.mem_nhds (hOs hp'))).differentiableAt (by simp)).comp p
      (differentiableAt_id.add_const _), ?_, fun u => ?_⟩
    · rw [holoMap_cornerMap_eq]; exact (hκd _ hp').1
    · rw [fderiv_comp_add_right, (hκd _ hp').2]
      simp only [cornerDeriv, cornerExp_add_vertical]
  have hbase : ∀ c ∈ C, ∀ p ∈ S, sz c p < ε → ∀ w ∈ ball (0 : Fin d → ℂ) ρ, ∀ u,
      GLUB.baseDeriv Φ (p, w) u = fderiv ℝ (fun q => κ (q + (0, -c))) p u •
        GLUB.baseDeriv Φ (γ c (holoMap (cornerMap c) p).1, w)
          (deriv (γ c) (holoMap (cornerMap c) p).1) := by
    intro c hc p hp hlt w hw u
    obtain ⟨hd, hval, -⟩ := hκc c hc p hp
    obtain ⟨hγm, -, -, hγd⟩ := hγp c hc _ (habs c hc p hp)
    rw [← hval]
    refine baseDeriv_eq_of_eventuallyEq (Punctured.uniqueDiffOn_puncturedStrip C p hp) hp hd ?_
      (hmd _ (hmemV hp hw)) ?_ ?_ u
    · rw [hval]; exact hγd.differentiableAt (by simp)
    · rw [hval]; exact hmd _ (hmemV hγm hw)
    · exact (hnear c p hp hlt).mono fun q hq => by
        show Φ (q, w) = Φ (γ c (κ (q + (0, -c))), w)
        rw [(hκc c hc q hq.1).2.1]
        exact (hslice c hc q hq.1 hq.2 w hw).1
  have hcorner : ∀ c ∈ C, ∀ p ∈ S, sz c p < ε → ∀ z ∈ U ×ˢ ball (0 : Fin d → ℂ) ρ,
      Punctured.cornerZero a b c p z =
        (GLUB.fibreDeriv Φ (γ c (holoMap (cornerMap c) p).1, z.2)).inverse
          (GLUB.baseDeriv Φ (γ c (holoMap (cornerMap c) p).1, z.2)
            (deriv (γ c) (holoMap (cornerMap c) p).1)) := by
    intro c hc p hp hlt z hz
    set k : ℂ := (cornerDeriv c (equivRealProdCLM.symm p))⁻¹ with hk
    have hne : cornerDeriv c (equivRealProdCLM.symm p) ≠ 0 :=
      div_ne_zero (Complex.exp_ne_zero _) (sub_ne_zero.2 fun e =>
        hp.2 c hc (by simp [cornerSize, ← e]))
    have hZ : ∀ s t : ℝ, equivRealProdCLM.symm ((s, t) : ℝ × ℝ) = (s : ℂ) + t * Complex.I :=
      fun s t => by simp [Complex.equivRealProdCLM_symm_apply]
    have hk0 : fderiv ℝ (fun q => κ (q + (0, -c))) p (-k.im, k.re) = 0 := by
      rw [(hκc c hc p hp).2.2,
        show equivRealProdCLM.symm ((-k.im, k.re) : ℝ × ℝ) = k * Complex.I by
          rw [hZ]; apply Complex.ext <;> simp, ← mul_assoc, hk, mul_inv_cancel₀ hne, one_mul,
        Complex.I_re]
    have hk1 : fderiv ℝ (fun q => κ (q + (0, -c))) p (k.re, k.im) = 1 := by
      rw [(hκc c hc p hp).2.2, show equivRealProdCLM.symm ((k.re, k.im) : ℝ × ℝ) = k by
        rw [hZ, Complex.re_add_im], hk, mul_inv_cancel₀ hne, Complex.one_re]
    show Punctured.cornerFactor (GLUB.chartA Φ (fun _ => J z.1 p) (p, z.2)) k
      (GLUB.chartB Φ (fun _ => J z.1 p) (p, z.2)) = _
    rw [Punctured.cornerFactor_chartB (J := fun _ => J z.1 p)
      (hinv _ (hmemV hp hz.2)) (fun w => hsq z.1 hz.1 _ hp _ w)
      (by rw [hbase c hc p hp hlt z.2 hz.2, hk0, zero_smul]),
      hbase c hc p hp hlt z.2 hz.2, hk1, one_smul, (hslice c hc p hp hlt z.2 hz.2).2]
  have hcornerγ : ∀ c ∈ C, ∀ p ∈ S, sz c p < ε → ∀ z ∈ U ×ˢ ball (0 : Fin d → ℂ) ρ,
      Punctured.cornerZero a b c p z =
        Punctured.cornerZero a b c (γ c (holoMap (cornerMap c) p).1) z := by
    intro c hc p hp hlt z hz
    obtain ⟨hγm, hγlt, hγc, -⟩ := hγp c hc _ (habs c hc p hp)
    rw [hcorner c hc p hp hlt z hz, hcorner c hc _ hγm hγlt z hz, hγc]
  -- away from the punctures
  -- far along the strip
  set A : Bool → Set (ℝ × ℝ) := fun e => {p | p ∈ S ∧ M + 1 < if e then p.2 else -p.2} with hA
  have hAabs : ∀ e, ∀ p ∈ A e, M + 1 < |p.2| := by
    intro e p hp
    rcases e <;> simp only [hA, mem_ofPred_eq, if_true, Bool.false_eq_true, if_false] at hp
    · exact hp.2.trans_le (neg_le_abs _)
    · exact hp.2.trans_le (le_abs_self _)
  set far : Bool → ℝ := fun e => if e then M + 1 else -(M + 1) with hfar
  have hclamp : ∀ e, ∀ p ∈ A e, GLUB.clampTime (M + 1) p = (p.1, far e) := by
    intro e p hp
    rcases e <;> simp only [hA, mem_ofPred_eq, if_true, Bool.false_eq_true, if_false] at hp <;>
      refine Prod.ext rfl ?_ <;> show max (-(M + 1)) (min (M + 1) p.2) = _ <;>
      simp only [hfar, if_true, Bool.false_eq_true, if_false]
    · rw [min_eq_right (by linarith [hp.2]), max_eq_left (le_neg.2 hp.2.le)]
    · rw [min_eq_left hp.2.le, max_eq_right
        (neg_le_self (add_nonneg (zero_le_one.trans h1M) zero_le_one))]
  have hfaraway : ∀ w : ℝ × ℝ, M + 1 ≤ |w.2| → ∀ c ∈ C, 1 / 4 ≤ sz c w := fun w hw c hc => by
    refine not_lt.1 fun hlt => ?_
    have := abs_sub_lt_of_cornerSize_lt hlt
    rw [StripDisc.im_equivRealProdCLM_symm] at this
    have := abs_sub_abs_le_abs_sub w.2 c
    linarith [hCM c hc]
  have hfarS : ∀ e, ∀ s ∈ Icc (0 : ℝ) 1, (s, far e) ∈ S := fun e s hs =>
    ⟨⟨hs, trivial⟩, fun c hc h0 => by
      have := hfaraway (s, far e) (by
        rcases e <;> simp only [hfar, if_true, Bool.false_eq_true, if_false, abs_neg] <;>
          exact le_abs_self _) c hc
      simp only [hsz, h0] at this
      exact this.not_gt (by norm_num)⟩
  have hzero : ∀ w : ℝ × ℝ, M + 1 ≤ |w.2| → ∀ c ∈ C, punctureCut Punctured.hole c w = 0 :=
    fun w hw c hc => profile_of_ge (by norm_num) (le_trans (by norm_num) (hfaraway w hw c hc))
  have hgeS : ∀ e,
      ContDiffOn ℝ ∞ (fun q : (ℝ × Y) × (P × (Fin d → ℂ)) =>
        GLUB.chartA Φ (fun _ => Ge e q.1.2 q.2.1) ((q.1.1, far e), q.2.2))
        ((Icc (0 : ℝ) 1 ×ˢ Ze e) ×ˢ (U ×ˢ ball 0 ρ)) ∧
      ContDiffOn ℝ ∞ (fun q : (ℝ × Y) × (P × (Fin d → ℂ)) =>
        GLUB.chartB Φ (fun _ => Ge e q.1.2 q.2.1) ((q.1.1, far e), q.2.2))
        ((Icc (0 : ℝ) 1 ×ˢ Ze e) ×ˢ (U ×ˢ ball 0 ρ)) := fun e => by
    refine contDiffOn_chartA_chartB_family
      (π := fun q : (ℝ × Y) × (P × (Fin d → ℂ)) => ((q.1.1, far e), q.2.2)) hV hΦ hinv
      (((contDiff_fst.comp contDiff_fst).prodMk contDiff_const).prodMk
        (contDiff_snd.comp contDiff_snd)).contDiffOn
      (fun q hq => hmemV (hfarS e _ hq.1.1) hq.2.2) (fun q => Ge e q.1.2 q.2.1) fun x₀ => ?_
    exact (hGe e x₀).comp
      (((contDiff_snd.comp (contDiff_fst.comp contDiff_fst)).prodMk
        (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))).prodMk contDiff_snd).contDiffOn
      fun q hq => ⟨⟨hq.1.1.2, hq.1.2.1⟩, hq.2⟩
  have hθe : ∀ e, MapsTo (fun p => (p.1, θe e p)) (A e) (Icc (0 : ℝ) 1 ×ˢ Ze e) := fun e p hp =>
    ⟨hp.1.1.1, (hJend e p hp.1 (lt_of_le_of_lt (le_add_of_le_of_nonneg hTM zero_le_one) hp.2)).1⟩
  have hend : ∀ e, ∀ p ∈ A e, ∀ z ∈ U ×ˢ ball (0 : Fin d → ℂ) ρ,
      a p z = GLUB.chartA Φ (fun _ => Ge e (θe e p) z.1) ((p.1, far e), z.2) ∧
      b p z = GLUB.chartB Φ (fun _ => Ge e (θe e p) z.1) ((p.1, far e), z.2) := by
    intro e p hp z hz
    have hJ := (hJend e p hp.1 (lt_of_le_of_lt (le_add_of_le_of_nonneg hTM zero_le_one) hp.2)).2 z.1
        hz.1
    have hcl := GLUB.chart_coefficients_eq_clamp_of_ends
      (J := fun _ => J z.1 p) (show 0 ≤ M from zero_le_one.trans h1M) hV hΦ
      (fun e t he h₁ h₂ => hspos e t he (hRM.trans_lt h₁) (hRM.trans_lt h₂))
      (fun e t he h₁ h₂ => hsneg e t he (h₁.trans_le (neg_le_neg hRM))
        (h₂.trans_le (neg_le_neg hRM))) (hmemV hp.1 hz.2)
    rw [hclamp e p hp] at hcl
    exact ⟨hcl.1.trans (by rw [hJ]), hcl.2.trans (by rw [hJ])⟩
  have hbzero : ∀ p ∈ S, ∀ u : P, (∀ w, GLUB.baseDeriv Φ (p, (0 : Fin d → ℂ)) w = 0) →
      b p (u, 0) = 0 := fun p _ u h => by simp [hb, GLUB.chartB, h]
  refine ⟨M + 1, ⟨hU, hρ, hAs, hBs, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · refine Punctured.hasFibreBounds_of_ends (M := M + 1) hU (Real.exp_pos (-(2 * Real.pi * M))) hAs (fun e K hKU hK r hr n => Punctured.exists_fibre_bound_of_compact
      (g := fun y z => GLUB.chartA Φ (fun _ => Ge e y.2 z.1) ((y.1, far e), z.2))
      (isCompact_Icc.prod (hZe e).1) hU (hθe e)
      (fun m => continuousOn_iteratedFDeriv_section
        ((uniqueDiffOn_Icc zero_lt_one).prod (hZe e).2) (hU.prod isOpen_ball) (hgeS e).1 m)
      (fun p hp z hz => (hend e p hp z hz).1) hKU hK hr n) fun c hc K hKU hK r hr n => ?_
    set g : ℝ × Y → P × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun e z =>
      GLUB.chartA Φ (fun _ => G c e.2 z.1) (γ c e.1, z.2) with hg
    have hgs : ContDiffOn ℝ ∞ (fun q : (ℝ × Y) × (P × (Fin d → ℂ)) => g q.1 q.2)
        ((Icc (0 : ℝ) 1 ×ˢ Zc c) ×ˢ (U ×ˢ ball 0 ρ)) := by
      refine (contDiffOn_chartA_chartB_family
        (π := fun q : (ℝ × Y) × (P × (Fin d → ℂ)) => (γ c q.1.1, q.2.2))
        hV hΦ hinv (fun q hq => ?_)
        (fun q hq => hmemV (hγp c hc _ hq.1.1).1 hq.2.2) (fun q => G c q.1.2 q.2.1) fun x₀ => ?_).1
      · exact (((hγp c hc _ hq.1.1).2.2.2.comp q (contDiffAt_fst.comp q contDiffAt_fst)).prodMk
          (contDiffAt_snd.comp q contDiffAt_snd)).contDiffWithinAt
      · exact (hG c hc x₀).comp
          (((contDiff_snd.comp (contDiff_fst.comp contDiff_fst)).prodMk
            (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))).prodMk contDiff_snd).contDiffOn
          fun e he => ⟨⟨he.1.1.2, he.1.2.1⟩, he.2⟩
    refine Punctured.exists_fibre_bound_of_compact (g := g)
      (θ := fun p => ((holoMap (cornerMap c) p).1, θ c p))
      (isCompact_Icc.prod (hZc c hc).1) hU ?_
      (fun m => continuousOn_iteratedFDeriv_section
        ((uniqueDiffOn_Icc zero_lt_one).prod (hZc c hc).2) (hU.prod isOpen_ball) hgs m) ?_
      hKU hK hr n
    · rintro p ⟨hp, hlt⟩
      exact ⟨habs c hc p hp,
        (hJpunct c hc p hp ((hlow c hc p hp hlt).trans_le (neg_le_neg hTM))).1⟩
    · rintro p ⟨hp, hlt⟩ z hz
      show GLUB.chartA Φ (fun _ => J z.1 p) (p, z.2) = _
      rw [(hJpunct c hc p hp ((hlow c hc p hp hlt).trans_le (neg_le_neg hTM))).2 z.1 hz.1]
      simp only [hg, GLUB.chartA, (hslice c hc p hp hlt z.2 hz.2).2,
        (hslice c hc p hp hlt z.2 hz.2).1]
      rfl
  · refine Punctured.hasFibreBounds_of_ends (M := M + 1) hU (Real.exp_pos (-(2 * Real.pi * M))) ?_ (fun e K hKU hK r hr n => Punctured.exists_fibre_bound_of_compact
      (g := fun y z => GLUB.chartB Φ (fun _ => Ge e y.2 z.1) ((y.1, far e), z.2))
      (isCompact_Icc.prod (hZe e).1) hU (hθe e)
      (fun m => continuousOn_iteratedFDeriv_section
        ((uniqueDiffOn_Icc zero_lt_one).prod (hZe e).2) (hU.prod isOpen_ball) (hgeS e).2 m)
      (fun p hp z hz => ?_) hKU hK hr n) fun c hc K hKU hK r hr n => ⟨0, fun p hp z hz => ?_⟩
    · exact ((contDiff_mainCut (contDiff_profile _ _) C).comp contDiff_fst).contDiffOn.smul hBs
    · show mainCut Punctured.hole C p • b p z = _
      rw [mainCut, Finset.sum_eq_zero (hzero p (hAabs e p hp).le), sub_zero, one_smul]
      exact (hend e p hp z hz).2
    · have h0 : (fun z : P × (Fin d → ℂ) => mainCut Punctured.hole C p • b p z) = fun _ => 0 := by
        have hm : mainCut Punctured.hole C p = 0 := by
          rw [mainCut, hC.sum_punctureCut (P := Punctured.hole) (b := 1 / 64) (by norm_num)
            (fun t ht => profile_of_ge (by norm_num) ht) hc
            (hp.2.trans_le (hε128.trans (by norm_num))), hone c hc p hp.2, sub_self]
        exact funext fun z => by rw [hm, zero_smul]
      rw [h0, iteratedFDeriv_fun_zero]
      simp
  · intro c' hc'
    refine Punctured.hasFibreBounds_of_ends (M := M + 1) hU (Real.exp_pos (-(2 * Real.pi * M)))
      ((hcut c').contDiffOn.smul (hcorS c'))
      (fun e K _ _ r _ n => ⟨0, fun p hp z _ => ?_⟩) fun c hc K hKU hK r hr n => ?_
    · have h0 : (fun z : P × (Fin d → ℂ) =>
          punctureCut Punctured.hole c' p • Punctured.cornerZero a b c' p z) = fun _ => 0 :=
        funext fun z => by rw [hzero p (hAabs e p hp).le c' hc', zero_smul]
      rw [h0, iteratedFDeriv_fun_zero]
      simp
    rcases eq_or_ne c c' with rfl | hne
    · refine Punctured.exists_fibre_bound_of_compact
        (g := fun s => Punctured.cornerZero a b c (γ c s))
        (θ := fun p => (holoMap (cornerMap c) p).1)
        (isCompact_Icc (a := (0 : ℝ)) (b := 1)) hU (fun p hp => habs c hc p hp.1)
        (fun m => ?_) ?_ hKU hK hr n
      · refine continuousOn_iteratedFDeriv_section (uniqueDiffOn_Icc zero_lt_one)
          (hU.prod isOpen_ball) (F := fun q : ℝ × (P × (Fin d → ℂ)) =>
            Punctured.cornerZero a b c (γ c q.1) q.2) ?_ m
        refine (hcorS c).comp (f := fun q : ℝ × (P × (Fin d → ℂ)) => (γ c q.1, q.2))
          (fun q hq => ?_) fun q hq => ⟨(hγp c hc _ hq.1).1, hq.2⟩
        exact (((hγp c hc _ hq.1).2.2.2.comp q contDiffAt_fst).prodMk
          contDiffAt_snd).contDiffWithinAt
      · rintro p ⟨hp, hlt⟩ z hz
        show punctureCut Punctured.hole c p • Punctured.cornerZero a b c p z = _
        rw [hone c hc p hlt, one_smul, hcornerγ c hc p hp hlt z hz]
    · refine ⟨0, fun p hp z hz => ?_⟩
      have h0 : (fun z : P × (Fin d → ℂ) =>
          punctureCut Punctured.hole c' p • Punctured.cornerZero a b c' p z) = fun _ => 0 := by
        have hm : punctureCut Punctured.hole c' p = 0 :=
          profile_of_ge (by norm_num) (le_trans (by norm_num) (hother c hc c' hc' hne p hp.2))
        exact funext fun z => by rw [hm, zero_smul]
      rw [h0, iteratedFDeriv_fun_zero]
      simp
  · intro p hp ht u _
    have hp0 : (p, (0 : Fin d → ℂ)) ∈ V := hmemV hp (mem_ball_self hρ)
    have hev : ∀ᶠ p' in 𝓝 p, (p', (0 : Fin d → ℂ)) ∈ V :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hV.mem_nhds hp0)
    rcases lt_or_ge R p.2 with hlt | hge
    · refine GLUB.chartB_eq_zero (y := v) (hmd _ hp0) ?_
      filter_upwards [hev, (isOpen_lt continuous_const continuous_snd).mem_nhds hlt]
        with p' h₁ h₂ using hzpos p' h₁ h₂
    · have hlt : p.2 < -R := by
        by_contra hn
        have := abs_le.2 ⟨not_lt.1 hn, hge⟩
        exact ht.not_gt (lt_add_of_le_of_pos (this.trans hRM) zero_lt_one)
      refine GLUB.chartB_eq_zero (y := x) (hmd _ hp0) ?_
      filter_upwards [hev, (isOpen_lt continuous_snd continuous_const).mem_nhds hlt]
        with p' h₁ h₂ using hzneg p' h₁ h₂
  · intro c hc p hp hs u _
    have hlt : sz c p < ε := hs.trans_lt (by
      rw [hεd, Real.exp_lt_exp]; nlinarith [Real.pi_pos])
    refine hbzero p hp u fun w => ?_
    have hev : (fun e => Φ (e, (0 : Fin d → ℂ))) =ᶠ[𝓝[S] p] fun _ => Φ (p, 0) :=
      (hnear c p hp hlt).mono fun e he => by
        show Φ (e, 0) = Φ (p, 0)
        rw [hzpunct c hc e he.1 ((hlow c hc e he.1 he.2).trans_le (neg_le_neg hRM)),
          hzpunct c hc p hp ((hlow c hc p hp hlt).trans_le (neg_le_neg hRM))]
    rw [baseDeriv_eq_of_eventuallyEq (κ := fun _ => (0 : ℝ)) (γ := fun _ => p)
      (Punctured.uniqueDiffOn_puncturedStrip C p hp) hp (differentiableAt_const _)
      (differentiableAt_const _) (hmd _ (hmemV hp (mem_ball_self hρ)))
      (hmd _ (hmemV hp (mem_ball_self hρ))) hev w]
    simp
  · intro p hp z hz w
    have hi := hinv _ (hmemV hp hz.2)
    simp only [ha, GLUB.chartA, ContinuousLinearMap.comp_apply, hi.self_apply_inverse]
    rw [show GLUB.flatPath (fun _ => J z.1 p) p.1 (Φ (p, z.2))
        (GLUB.flatPath (fun _ => J z.1 p) p.1 (Φ (p, z.2))
          (GLUB.fibreDeriv Φ (p, z.2) w)) = -GLUB.fibreDeriv Φ (p, z.2) w from
      hsq z.1 hz.1 _ hp _ _, map_neg, hi.inverse_apply_self]
  · intro p hp he z hz hzr w hw haw
    obtain ⟨Tk, hreal, hstr⟩ := hedge p hp he
    obtain ⟨H, hH⟩ := hstr z.1 hz.1 _ ((hreal z.2 hz.2).2 hzr)
    exact TR.eq_zero_of_chartA_real hp.1.1 (hmd _ (hmemV hp hz.2))
      (hinv _ (hmemV hp hz.2)) hz.2 hzr (fun u hu hur => (hreal u hu).2 hur) hH hw haw

end FloerAnalysis
