/-
Paths of classifying maps over the unit interval.
-/
import Canon.Lemmas.ChernSimons.ClassicalLine
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Paths of classifying maps over the unit interval

The paths of classifying maps in the definition of the Chern–Simons line are defined for all real
parameters.  The paths over the unit interval, a manifold with boundary, give the same line: they
act by the phase `exp (2πi h(k_*(s × y)))`, for any smooth simplex `s` of the interval from `0` to
`1`.

## Main results

* `Manifold.SmoothSimplex.exists_map_unitPath_eq`: a smooth one-simplex extends to the line.
* `ChernSimons.UniversalData.mem_lineAt_iff_unitInterval`.
-/

open Bundle MulOpposite Manifold
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.SmoothSimplex

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Every smooth one-simplex is the restriction of a smooth curve defined for all real numbers. -/
theorem exists_map_unitPath_eq (s : SmoothSimplex I M 1) :
    ∃ (r : ℝ → M) (hr : ContMDiff 𝓘(ℝ, ℝ) I ∞ r), unitPath.map hr = s := by
  obtain ⟨U, g, hU, hsub, hg, hs⟩ := s.2
  let e : ℝ → Fin 2 → ℝ := fun t => ![1 - t, t]
  have he : ContDiff ℝ ∞ e := contDiff_pi.2 fun i => by
    fin_cases i
    · exact contDiff_const.sub contDiff_id
    · exact contDiff_id
  have hmem {t : ℝ} (ht : t ∈ Metric.closedBall (1 / 2 : ℝ) (1 / 2)) :
      e t ∈ stdSimplex ℝ (Fin 2) := by
    rw [Real.closedBall_eq_Icc] at ht
    norm_num at ht
    refine ⟨fun i => ?_, by simp [e, Fin.sum_univ_two]⟩
    fin_cases i
    · exact sub_nonneg.2 ht.2
    · exact ht.1
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_closedBall (1 / 2 : ℝ) (1 / 2)).exists_thickening_subset_open
    (hU.preimage he.continuous) fun t ht => hsub (hmem ht)
  let b : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2, 1 / 2 + δ, by norm_num, by linarith⟩
  let ψ : ℝ → ℝ := fun t => 1 / 2 + b t * (t - 1 / 2)
  have hψ : ContDiff ℝ ∞ ψ := contDiff_const.add (b.contDiff.mul (contDiff_id.sub contDiff_const))
  have hψU (t : ℝ) : e (ψ t) ∈ U := by
    refine hδU ?_
    rw [thickening_closedBall hδ (by norm_num), Metric.mem_ball, Real.dist_eq, add_comm δ]
    simp only [ψ, add_sub_cancel_left, abs_mul]
    by_cases ht : t ∈ Metric.ball (1 / 2 : ℝ) (1 / 2 + δ)
    · refine lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) ?_) (Real.dist_eq t _ ▸ ht)
      rw [abs_of_nonneg b.nonneg]
      exact b.le_one
    · rw [b.zero_of_le_dist (not_lt.1 ht), abs_zero, zero_mul]
      linarith
  refine ⟨fun t => g (e (ψ t)), hg.comp_contMDiff (he.comp hψ).contMDiff hψU, Subtype.ext ?_⟩
  funext x
  have hx : x.1 0 + x.1 1 = 1 := (Fin.sum_univ_two _).symm.trans x.2.2
  have hψx : ψ (x.1 1) = x.1 1 := by
    simp only [ψ]
    rw [b.one_of_mem_closedBall, one_mul, add_sub_cancel]
    rw [Real.closedBall_eq_Icc]
    norm_num
    exact ⟨x.2.1 1, by linarith [x.2.1 0]⟩
  have hex : e (x.1 1) = x.1 := funext fun i => by
    fin_cases i
    · exact (eq_sub_of_add_eq hx).symm
    · rfl
  exact (congrArg g ((congrArg e hψx).trans hex)).trans (hs x)

/-- The unit interval has a smooth one-simplex from `0` to `1`. -/
theorem exists_unitInterval : ∃ s : SmoothSimplex (𝓡∂ 1) unitInterval 1,
    s.1 (stdSimplex.vertex 0) = 0 ∧ s.1 (stdSimplex.vertex 1) = 1 := by
  have hr : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ fun t : ℝ =>
      (⟨Real.smoothTransition t, Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩ :
        unitInterval) :=
    contMDiff_iff_comp_subtypeVal_Icc.2 ⟨Real.smoothTransition.continuous.subtype_mk _,
      Real.smoothTransition.contDiff.contMDiff⟩
  refine ⟨unitPath.map hr, Subtype.ext ?_, Subtype.ext ?_⟩
  · show Real.smoothTransition (unitPath.1 _) = 0
    rw [unitPath_vertex_zero, Real.smoothTransition.zero]
  · show Real.smoothTransition (unitPath.1 _) = 1
    rw [unitPath_vertex_one, Real.smoothTransition.one]

end Manifold.SmoothSimplex

namespace ChernSimons.UniversalData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} (D : UniversalData I G ξ lam)
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  {EQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] {HQ : Type} [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {Q : PrincipalBundle.{0} G Y} [ChartedSpace HQ Q.E]
  {A : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G}

/-- The value at the end of a path over the unit interval is the phase of the path times the value
at its start. -/
theorem apply_eq_of_unitInterval {y : SmoothSimplex (𝓡 2) Y 2 →₀ ℤ}
    {σ : PrincipalBundle.connectionMaps D.connection A → ℂ} (hσ : σ ∈ D.lineAt A y)
    {F₀ F₁ : PrincipalBundle.connectionMaps D.connection A} {K : unitInterval × Q.E → D.bundle.E}
    (hK : PrincipalBundle.IsConnectionFamily (𝓡∂ 1) D.connection A K)
    (h0 : ∀ q, K (0, q) = F₀.1 q) (h1 : ∀ q, K (1, q) = F₁.1 q) {k : unitInterval × Y → D.B}
    (hk : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) D.IB ∞ k)
    (hkK : ∀ t q, k (t, Q.proj q) = D.bundle.proj (K (t, q)))
    {s : SmoothSimplex (𝓡∂ 1) unitInterval 1} (hs0 : s.1 (stdSimplex.vertex 0) = 0)
    (hs1 : s.1 (stdSimplex.vertex 1) = 1) :
    σ F₁ = D.productPhase hk (Finsupp.single s 1) y * σ F₀ := by
  obtain ⟨r, hr, rfl⟩ := s.exists_map_unitPath_eq
  have hr0 : r 0 = 0 := (congrArg r SmoothSimplex.unitPath_vertex_zero).symm.trans hs0
  have hr1 : r 1 = 1 := (congrArg r SmoothSimplex.unitPath_vertex_one).symm.trans hs1
  have hk' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞ fun x : ℝ × Y => k (r x.1, x.2) :=
    hk.comp (hr.prodMap contMDiff_id)
  rw [hσ F₀ F₁ _ (PrincipalBundle.PullsBackToProd.reparam hK hr) (fun q => by rw [hr0, h0])
    (fun q => by rw [hr1, h1]) _ hk' fun t q => hkK (r t) q, cylinderPhase, productPhase,
    productPhase, ← pushChain_single hr, ← pushChain_pushChain (hr.prodMap contMDiff_id) hk,
    ← crossOne_pushChain hr contMDiff_id,
    pushChain_eq_self (contMDiff_id (M := Y)) fun _ => rfl]

variable [T2Space Y] [CompactSpace Y] [IsManifold (𝓡 2) ∞ Y] [IsManifold IQ ∞ Q.E]
  {hQ : Q.IsSmooth (𝓡 2) I IQ}

/-- **Paths over the unit interval.** The line of a connection `A` on a closed surface at a cycle
`y` consists of the functions `σ` of the classifying maps with `σ(F₁) = τ_K σ(F₀)` for every path
`K : [0, 1] × Q → E` from `F₀` to `F₁`, where `τ_K = exp (2πi h(k_*(s × y)))` for the map of bases
`k` of `K` and any smooth simplex `s` of the interval from `0` to `1`. -/
theorem mem_lineAt_iff_unitInterval (hA : Q.IsConnection I IQ hQ A)
    {y : SmoothSimplex (𝓡 2) Y 2 →₀ ℤ} (hy : chainBoundary 1 y = 0)
    {σ : PrincipalBundle.connectionMaps D.connection A → ℂ} :
    σ ∈ D.lineAt A y ↔ ∀ (F₀ F₁ : PrincipalBundle.connectionMaps D.connection A)
      (K : unitInterval × Q.E → D.bundle.E),
      PrincipalBundle.IsConnectionFamily (𝓡∂ 1) D.connection A K →
      (∀ q, K (0, q) = F₀.1 q) → (∀ q, K (1, q) = F₁.1 q) →
      ∀ (k : unitInterval × Y → D.B) (hk : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) D.IB ∞ k),
        (∀ t q, k (t, Q.proj q) = D.bundle.proj (K (t, q))) →
        ∀ s : SmoothSimplex (𝓡∂ 1) unitInterval 1,
          s.1 (stdSimplex.vertex 0) = 0 → s.1 (stdSimplex.vertex 1) = 1 →
            σ F₁ = D.productPhase hk (Finsupp.single s 1) y * σ F₀ := by
  refine ⟨fun h F₀ F₁ K hK h0 h1 k hk hkK s hs0 hs1 =>
    D.apply_eq_of_unitInterval h hK h0 h1 hk hkK hs0 hs1,
    fun h F₀ F₁ K hK h0 h1 k hk hkK => ?_⟩
  obtain ⟨u, hu, hu1, -⟩ := D.exists_lineAt_generator hA hy
  obtain ⟨s, hs0, hs1⟩ := SmoothSimplex.exists_unitInterval
  have hv : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (Subtype.val : unitInterval → ℝ) :=
    contMDiff_subtypeVal_Icc
  have hK' := PrincipalBundle.PullsBackToProd.reparam hK hv
  have hk' : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) D.IB ∞ fun x : unitInterval × Y => k (x.1.1, x.2) :=
    hk.comp (hv.prodMap contMDiff_id)
  have e := h F₀ F₁ _ hK' h0 h1 _ hk' (fun t q => hkK t q) s hs0 hs1
  have e' := D.apply_eq_of_unitInterval hu hK' h0 h1 hk' (fun t q => hkK t q) hs0 hs1
  have hne : u F₀ ≠ 0 := norm_ne_zero_iff.1 (by rw [hu1]; exact one_ne_zero)
  rw [e, mul_right_cancel₀ hne (e'.symm.trans (hu F₀ F₁ K hK h0 h1 k hk hkK))]

end ChernSimons.UniversalData
