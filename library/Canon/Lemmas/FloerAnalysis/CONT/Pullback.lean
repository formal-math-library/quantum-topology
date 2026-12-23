/-
Paths of almost complex structures pulled back by a diffeomorphism converge with all derivatives.
-/
import Canon.Lemmas.FloerAnalysis.CONT.PathCoefficients
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Pullback of paths by a diffeomorphism is continuous

Smooth paths of almost complex structures that converge in the `C^∞` topology still converge
there after being carried by a fixed diffeomorphism.  In charts this is the fact that
`G ↦ (q ↦ Λ q (G (H q)))` is continuous for the uniform convergence of all derivatives on compact
sets, for smooth `Λ` and `H`.

## Main results

* `FloerAnalysis.eventually_norm_iteratedFDerivWithin_apply_comp_lt`: the fact of analysis.
* `FloerAnalysis.tendsto_of_intertwines`: pullback of paths is continuous.
-/

open scoped Manifold ContDiff Topology
open HeegaardFloer HeegaardFloer.PathCoefficients HeegaardFloer.ModuliTransport Set Filter

namespace FloerAnalysis

section Analysis

variable {D₀ D₁ F G : Type*} [NormedAddCommGroup D₀] [NormedSpace ℝ D₀] [NormedAddCommGroup D₁]
  [NormedSpace ℝ D₁] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- If all derivatives of `g_i` tend to zero uniformly on the compact subsets of `t`, then so do
those of `q ↦ Λ q (g_i (H q))` on the compact subsets of `s`, for smooth `Λ` and `H`. -/
theorem eventually_norm_iteratedFDerivWithin_apply_comp_lt {ι : Type*} {l : Filter ι} {s : Set D₀}
    {t : Set D₁} (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t) {Λ : D₀ → F →L[ℝ] G}
    (hΛ : ContDiffOn ℝ ∞ Λ s) {H : D₀ → D₁} (hH : ContDiffOn ℝ ∞ H s) (hHt : MapsTo H s t)
    {g : ι → D₁ → F} (hg : ∀ᶠ i in l, ContDiffOn ℝ ∞ (g i) t)
    (hlim : ∀ (j : ℕ) (L : Set D₁), IsCompact L → L ⊆ t → ∀ ε > 0,
      ∀ᶠ i in l, ∀ z ∈ L, ‖iteratedFDerivWithin ℝ j (g i) t z‖ < ε)
    (k : ℕ) {K : Set D₀} (hK : IsCompact K) (hKs : K ⊆ s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ q ∈ K,
      ‖iteratedFDerivWithin ℝ k (fun q => Λ q (g i (H q))) s q‖ < ε := by
  have hbΛ : ∀ j : ℕ, ∃ C : ℝ, ∀ q ∈ K, ‖iteratedFDerivWithin ℝ j Λ s q‖ ≤ C := fun j =>
    hK.exists_bound_of_continuousOn
      ((hΛ.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hs).mono hKs)
  have hbH : ∀ j : ℕ, ∃ C : ℝ, ∀ q ∈ K, ‖iteratedFDerivWithin ℝ j H s q‖ ≤ C := fun j =>
    hK.exists_bound_of_continuousOn
      ((hH.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hs).mono hKs)
  choose B hB using hbΛ
  choose C hC using hbH
  set R : ℝ := 1 + ∑ j ∈ Finset.range (k + 1), |C j| with hR
  have hR1 : 1 ≤ R := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => abs_nonneg _)
  set M : ℝ := ∑ j ∈ Finset.range (k + 1),
    (k.choose j : ℝ) * |B j| * (((k - j).factorial : ℝ) * R ^ (k - j)) with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun j _ => by positivity
  set δ : ℝ := ε / (M + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have hL : IsCompact (H '' K) := hK.image_of_continuousOn (hH.continuousOn.mono hKs)
  have hLt : H '' K ⊆ t := (image_mono hKs).trans hHt.image_subset
  have hev : ∀ᶠ i in l, ∀ j ∈ Finset.range (k + 1), ∀ z ∈ H '' K,
      ‖iteratedFDerivWithin ℝ j (g i) t z‖ < δ :=
    (Finset.eventually_all _).2 fun j _ => hlim j _ hL hLt δ hδ0
  filter_upwards [hg, hev] with i hgi hi q hq
  have hqs := hKs hq
  have hgH : ContDiffOn ℝ ∞ (fun q => g i (H q)) s := hgi.comp hH hHt
  have hcomp : ∀ m ≤ k, ‖iteratedFDerivWithin ℝ m (fun q => g i (H q)) s q‖ ≤
      (m.factorial : ℝ) * δ * R ^ m := by
    intro m hm
    refine norm_iteratedFDerivWithin_comp_le hgi hH (by exact_mod_cast le_top) ht hs hHt hqs
      (fun j hj => (hi j (Finset.mem_range.2 (by omega)) _ ⟨q, hq, rfl⟩).le) fun j hj1 hj => ?_
    calc ‖iteratedFDerivWithin ℝ j H s q‖ ≤ |C j| := (hC j q hq).trans (le_abs_self _)
      _ ≤ ∑ j ∈ Finset.range (k + 1), |C j| :=
        Finset.single_le_sum (f := fun j => |C j|) (fun j _ => abs_nonneg _)
          (Finset.mem_range.2 (by omega))
      _ ≤ R := by rw [hR]; linarith
      _ ≤ R ^ j := le_self_pow₀ hR1 (by omega)
  have hbil := (ContinuousLinearMap.id ℝ (F →L[ℝ] G)).norm_iteratedFDerivWithin_le_of_bilinear
    hΛ hgH hs hqs (n := k) (by exact_mod_cast le_top)
  simp only [ContinuousLinearMap.id_apply] at hbil
  refine lt_of_le_of_lt (hbil.trans ?_) (show δ * M < ε by
    rw [hδ, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith)
  refine (mul_le_mul ContinuousLinearMap.norm_id_le le_rfl
    (Finset.sum_nonneg fun j _ => by positivity) zero_le_one).trans ?_
  rw [one_mul, hM, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  calc (k.choose j : ℝ) * ‖iteratedFDerivWithin ℝ j Λ s q‖ *
        ‖iteratedFDerivWithin ℝ (k - j) (fun q => g i (H q)) s q‖
      ≤ (k.choose j : ℝ) * |B j| * (((k - j).factorial : ℝ) * δ * R ^ (k - j)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left ((hB j q hq).trans (le_abs_self _))
          (by positivity)) (hcomp _ (Nat.sub_le k j)) (norm_nonneg _) (by positivity)
    _ = δ * ((k.choose j : ℝ) * |B j| * (((k - j).factorial : ℝ) * R ^ (k - j))) := by ring

end Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X X' : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  [TopologicalSpace X'] [ChartedSpace E X'] [IsManifold 𝓘(ℝ, E) ∞ X']

omit [FiniteDimensional ℝ E] in
/-- The derivatives within `[0, 1] × T` and within `[0, 1]` times a larger open set agree on
`[0, 1] × T`, for `T` open. -/
theorem iteratedFDerivWithin_Icc_prod_of_subset {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {T T' : Set E} (hT : IsOpen T) (hTT' : T ⊆ T') (f : ℝ × E → G) (k : ℕ)
    {q : ℝ × E} (hq : q.2 ∈ T) :
    iteratedFDerivWithin ℝ k f (Icc (0 : ℝ) 1 ×ˢ T) q =
      iteratedFDerivWithin ℝ k f (Icc (0 : ℝ) 1 ×ˢ T') q := by
  have h : Icc (0 : ℝ) 1 ×ˢ T = Icc (0 : ℝ) 1 ×ˢ T' ∩ (univ ×ˢ T) := by
    rw [prod_inter_prod, inter_univ, inter_eq_right.2 hTT']
  have hq' : q ∈ (univ : Set ℝ) ×ˢ T := ⟨mem_univ _, hq⟩
  rw [h, iteratedFDerivWithin_inter_open (isOpen_univ.prod hT) hq']

/-- **Pullback by a diffeomorphism is continuous.**  If smooth paths `J'_i` of almost complex
structures converge to `J'` in the `C^∞` topology, and a diffeomorphism carries `J_i` to `J'_i`
and `J` to `J'`, then `J_i` converges to `J`. -/
theorem tendsto_of_intertwines {ι : Type*} {l : Filter ι}
    {Φ : X ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ X'} {J : ι → EndomorphismPath 𝓘(ℝ, E) X}
    {J₀ : EndomorphismPath 𝓘(ℝ, E) X} {J' : ι → EndomorphismPath 𝓘(ℝ, E) X'}
    {J'₀ : EndomorphismPath 𝓘(ℝ, E) X'} (hJ' : ∀ᶠ i in l, IsAlmostComplexPath 𝓘(ℝ, E) (J' i))
    (hJ'₀ : IsAlmostComplexPath 𝓘(ℝ, E) J'₀) (h : ∀ᶠ i in l, Intertwines Φ (J i) (J' i))
    (h₀ : Intertwines Φ J₀ J'₀) (hlim : Tendsto J' l (𝓝 J'₀)) : Tendsto J l (𝓝 J₀) := by
  have : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have : IsManifold 𝓘(ℝ, E) 1 X' := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have : ProperSpace E := FiniteDimensional.proper_real E
  simp only [nhds_iInf, nhds_induced, tendsto_iInf, tendsto_comap_iff] at hlim ⊢
  intro x₀ k
  rw [UniformOnFun.tendsto_iff_tendstoUniformlyOn]
  rintro K ⟨hK, hKS⟩
  simp only [Function.comp_def, UniformOnFun.toFun_ofFun, pathInChart_eq_coefficients]
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  refine hK.induction_on (p := fun A => ∀ᶠ i in l, ∀ q ∈ A,
      dist (iteratedFDerivWithin ℝ k (coefficients J₀ x₀)
          (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target) q)
        (iteratedFDerivWithin ℝ k (coefficients (J i) x₀)
          (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target) q) < ε)
    (Eventually.of_forall fun i q hq => hq.elim)
    (fun A B hAB hB => hB.mono fun i hi q hq => hi q (hAB hq))
    (fun A B hA hB => (hA.and hB).mono fun i hi q hq => hq.elim (hi.1 q) (hi.2 q))
    fun q₀ hq₀ => ?_
  set x₁ : X' := Φ ((extChartAt 𝓘(ℝ, E) x₀).symm q₀.2)
  set T : Set E := chartMapDomain (E := E) Φ x₀ x₁ with hTdef
  have hT : IsOpen T := isOpen_chartMapDomain Φ.continuous x₀ x₁
  have hTsub : T ⊆ (extChartAt 𝓘(ℝ, E) x₀).target := inter_subset_left
  have hq₀T : q₀.2 ∈ T := ⟨(hKS hq₀).2, mem_chart_source E x₁⟩
  obtain ⟨r, hr, hrT⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hT.mem_nhds hq₀T)
  refine ⟨K ∩ univ ×ˢ Metric.closedBall q₀.2 r, inter_mem self_mem_nhdsWithin
    (nhdsWithin_le_nhds (prod_mem_nhds univ_mem (Metric.closedBall_mem_nhds _ hr))), ?_⟩
  set s : Set (ℝ × E) := Icc (0 : ℝ) 1 ×ˢ T with hsdef
  set t : Set (ℝ × E) := Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₁).target with htdef
  have hus : UniqueDiffOn ℝ s := (uniqueDiffOn_Icc zero_lt_one).prod hT.uniqueDiffOn
  have hut : UniqueDiffOn ℝ t :=
    (uniqueDiffOn_Icc zero_lt_one).prod (isOpen_extChartAt_target x₁).uniqueDiffOn
  have hmem : ∀ y ∈ T, chartMap Φ x₀ x₁ y ∈ chartMapDomain (E := E) Φ.symm x₁ x₀ := by
    intro y hy
    refine ⟨(extChartAt 𝓘(ℝ, E) x₁).map_source (by rw [extChartAt_source]; exact hy.2), ?_⟩
    simp only [mem_preimage, Function.comp_apply, chartMap]
    rw [(extChartAt 𝓘(ℝ, E) x₁).left_inv (by rw [extChartAt_source]; exact hy.2),
      Φ.symm_apply_apply, ← extChartAt_source 𝓘(ℝ, E) x₀]
    exact (extChartAt 𝓘(ℝ, E) x₀).map_target hy.1
  set H : ℝ × E → ℝ × E := fun q => (q.1, chartMap Φ x₀ x₁ q.2) with hHdef
  have hh : ContDiffOn ℝ ∞ (fun q : ℝ × E => chartMap (E := E) Φ x₀ x₁ q.2) s :=
    (contDiffOn_chartMap Φ.contMDiff x₀ x₁).comp contDiff_snd.contDiffOn fun q hq => hq.2
  have hH : ContDiffOn ℝ ∞ H s := contDiff_fst.contDiffOn.prodMk hh
  have hHt : MapsTo H s t := fun q hq => ⟨hq.1, (hmem q.2 hq.2).1⟩
  set L : ℝ × E → (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) := fun q =>
    (ContinuousLinearMap.compL ℝ E E E
        (fderiv ℝ (chartMap Φ.symm x₁ x₀) (chartMap Φ x₀ x₁ q.2))).comp
      ((ContinuousLinearMap.compL ℝ E E E).flip (fderiv ℝ (chartMap Φ x₀ x₁) q.2)) with hLdef
  have hL : ContDiffOn ℝ ∞ L s := by
    have hA : ContDiffOn ℝ ∞
        (fun q : ℝ × E => fderiv ℝ (chartMap Φ.symm x₁ x₀) (chartMap Φ x₀ x₁ q.2)) s :=
      ((contDiffOn_chartMap Φ.symm.contMDiff x₁ x₀).fderiv_of_isOpen
        (isOpen_chartMapDomain Φ.symm.continuous x₁ x₀) (m := ∞) le_rfl).comp hh
        fun q hq => hmem q.2 hq.2
    have hB : ContDiffOn ℝ ∞ (fun q : ℝ × E => fderiv ℝ (chartMap (E := E) Φ x₀ x₁) q.2) s :=
      ((contDiffOn_chartMap Φ.contMDiff x₀ x₁).fderiv_of_isOpen hT (m := ∞) le_rfl).comp
        contDiff_snd.contDiffOn fun q hq => hq.2
    exact ((ContinuousLinearMap.compL ℝ E E E).contDiff.comp_contDiffOn hA).clm_comp
      ((ContinuousLinearMap.compL ℝ E E E).flip.contDiff.comp_contDiffOn hB)
  have hsm₀ : ContDiffOn ℝ ∞ (coefficients J'₀ x₁) t := contDiffOn_coefficients hJ'₀.2 x₁
  have hsm : ∀ᶠ i in l, ContDiffOn ℝ ∞ (coefficients (J' i) x₁ - coefficients J'₀ x₁) t :=
    hJ'.mono fun i hi => (contDiffOn_coefficients hi.2 x₁).sub hsm₀
  have hzero : ∀ (j : ℕ) (A : Set (ℝ × E)), IsCompact A → A ⊆ t → ∀ δ > 0, ∀ᶠ i in l, ∀ z ∈ A,
      ‖iteratedFDerivWithin ℝ j (coefficients (J' i) x₁ - coefficients J'₀ x₁) t z‖ < δ := by
    intro j A hA hAt δ hδ
    have hj := (UniformOnFun.tendsto_iff_tendstoUniformlyOn.1 (hlim x₁ j)) A ⟨hA, hAt⟩
    simp only [Function.comp_def, UniformOnFun.toFun_ofFun, pathInChart_eq_coefficients] at hj
    filter_upwards [hJ', Metric.tendstoUniformlyOn_iff.1 hj δ hδ] with i hi hd z hz
    rw [iteratedFDerivWithin_sub_apply
      (((contDiffOn_coefficients hi.2 x₁) z (hAt hz)).of_le (by exact_mod_cast le_top))
      ((hsm₀ z (hAt hz)).of_le (by exact_mod_cast le_top)) hut (hAt hz), ← dist_eq_norm,
      dist_comm]
    exact hd z hz
  set K' : Set (ℝ × E) := K ∩ univ ×ˢ Metric.closedBall q₀.2 r
  have hK' : IsCompact K' := hK.inter_right (isClosed_univ.prod Metric.isClosed_closedBall)
  have hK's : K' ⊆ s := fun q hq => ⟨(hKS hq.1).1, hrT hq.2.2⟩
  have hmain := eventually_norm_iteratedFDerivWithin_apply_comp_lt hus hut hL hH hHt hsm hzero k
    hK' hK's hε
  filter_upwards [h, hJ', hmain] with i hi hJi hmi q hq
  have hqs := hK's hq
  have hform : ∀ (A : EndomorphismPath 𝓘(ℝ, E) X) (A' : EndomorphismPath 𝓘(ℝ, E) X'),
      Intertwines Φ A A' → EqOn (coefficients A x₀) (fun q => L q (coefficients A' x₁ (H q))) s :=
    fun A A' hA p hp => coefficients_of_intertwines hA hp.2 p.1
  have hd : ∀ (A' : EndomorphismPath 𝓘(ℝ, E) X'), IsAlmostComplexPath 𝓘(ℝ, E) A' →
      ContDiffOn ℝ ∞ (fun q => L q (coefficients A' x₁ (H q))) s := fun A' hA' =>
    hL.clm_apply ((contDiffOn_coefficients hA'.2 x₁).comp hH hHt)
  rw [← iteratedFDerivWithin_Icc_prod_of_subset hT hTsub _ k hqs.2,
    ← iteratedFDerivWithin_Icc_prod_of_subset hT hTsub _ k hqs.2,
    iteratedFDerivWithin_congr (hform _ _ h₀) hqs, iteratedFDerivWithin_congr (hform _ _ hi) hqs,
    dist_comm, dist_eq_norm, ← iteratedFDerivWithin_sub_apply
      (((hd _ hJi) q hqs).of_le (by exact_mod_cast le_top))
      (((hd _ hJ'₀) q hqs).of_le (by exact_mod_cast le_top)) hus hqs]
  have heq : (fun q => L q (coefficients (J' i) x₁ (H q))) -
      (fun q => L q (coefficients J'₀ x₁ (H q))) =
      fun q => L q ((coefficients (J' i) x₁ - coefficients J'₀ x₁) (H q)) := by
    funext p
    simp only [Pi.sub_apply, map_sub]
  rw [heq]
  exact hmi q hq

end FloerAnalysis
