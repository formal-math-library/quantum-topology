/-
The energy of a tamed map into a symmetric product on small half discs, bounded independently of
the map.
-/
import Canon.Lemmas.FloerAnalysis.CPT.LogCutoff
import Canon.Lemmas.FloerAnalysis.CPT.PullbackForm
import Mathlib.Algebra.Order.Chebyshev

/-!
# No energy in small discs

Let `v` map a half disc of radius `2 ^ n r` smoothly into the symmetric product, so that the
entries of its values lie in an open set `O` of the surface where the Kähler form is `dlam`, with
`lam ^ 2 ≤ C₂ g`, and so that, off finitely many points, its derivative lifts to vectors whose
squared lengths are at most `C₁` times their Kähler area.  If the edge lies in a torus of a family
of sets whose tangent vectors `lam` kills, the Kähler area of the half disc of radius `r` is at
most a universal multiple of `(d + 1) C₁ C₂ / n`.  Nothing else about `v` enters, so this holds
uniformly in holomorphic discs, their classes and their structures.

## Main statement

* `FloerAnalysis.exists_lintegral_pullArea_le`.
-/

open Set Filter MeasureTheory HeegaardFloer
open scoped Manifold ContDiff Topology ComplexConjugate ENNReal

noncomputable section

namespace FloerAnalysis

open SymmetricProductSpace

universe u

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- The derivative of the inverse of a preferred chart at the centre is the identity. -/
theorem mapJac_chartAt_symm_self (p : S) :
    CPT.mapJac (chartAt ℂ p).symm (chartAt ℂ p p) = ContinuousLinearMap.id ℝ ℂ := by
  have hp := (chartAt ℂ p).map_source (mem_chart_source ℂ p)
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ p).symm (chartAt ℂ p p) :=
    (mdifferentiable_chart (I := 𝓘(ℝ, ℂ)) p).symm.mdifferentiableAt hp
  rw [CPT.mapJac, hd.mfderiv]
  have hev : writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ p p) (chartAt ℂ p).symm
      =ᶠ[𝓝 (chartAt ℂ p p)] id := by
    filter_upwards [(chartAt ℂ p).open_target.mem_nhds hp] with y hy
    simp [writtenInExtChartAt, chartAt_self_eq, (chartAt ℂ p).left_inv (mem_chart_source ℂ p),
      (chartAt ℂ p).right_inv hy]
  simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  rw [show extChartAt 𝓘(ℝ, ℂ) (chartAt ℂ p p) (chartAt ℂ p p) = chartAt ℂ p p by
      simp [chartAt_self_eq],
    hev.fderiv_eq, fderiv_id]

variable {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
  fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}

variable [Nonempty S] {d : ℕ} {a : ℝ} {v : ℝ × ℝ → SymmetricProductSpace S d}
  {U : Set (ℝ × ℝ)} {z₀ : ℝ × ℝ}

/-- Along an edge that lies in a torus, a primitive that kills the tangent vectors of the sets of
the family pulls back to zero on the direction of the edge. -/
theorem pullOne_edge_eq_zero (hg : IsInvariantI g) {lam : S → ℂ →L[ℝ] ℝ} {A : Fin d → Set S}
    (hAc : ∀ i, IsClosed (A i)) (hAd : Pairwise fun i j => Disjoint (A i) (A j))
    (hAlam : ∀ i, ∀ (p : S) (τ : ℂ), IsTangentVector (A i) p τ → lam p τ = 0)
    (hU : IsOpen U) (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ v (U ∩ halfPlane a))
    (hzU : z₀ ∈ U) (hz : z₀.1 = a) (hnd : (points (v z₀)).Nodup)
    (hedge : ∀ z ∈ U, z.1 = a → v z ∈ torus A) :
    pullOne lam a (0, 1) v z₀ = 0 := by
  have hz₀ : z₀ ∈ U ∩ halfPlane a := ⟨hzU, mem_halfPlane.2 hz.ge⟩
  obtain ⟨p₀, hp⟩ := mk_surjective (v z₀)
  obtain ⟨N, R, hNo, hzN, hNU, hR0, hRs, hRt, hRp, -, hP⟩ := exists_chartSums hg lam hU hv hz₀
    (nodup_points_mk.1 (hp ▸ hnd)) hp
  rw [hP z₀ ⟨hzN, hz₀.2⟩]
  refine Finset.sum_eq_zero fun k _ => ?_
  set c := chartAt ℂ (p₀ k) with hc
  set τ := fderivWithin ℝ (R k) (halfPlane a) z₀ (0, 1) with hτ
  have hval : CPT.formPullback lam c.symm (R k z₀) τ = lam (p₀ k) τ := by
    rw [CPT.formPullback, hR0 k, mapJac_chartAt_symm_self, c.left_inv (mem_chart_source ℂ _)]
    rfl
  rw [hval]
  set path : ℝ → S := fun t => c.symm (R k (a, z₀.2 + t)) with hpath
  have hline : HasDerivAt (fun t : ℝ => ((a, z₀.2 + t) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) 0 :=
    (hasDerivAt_const (0 : ℝ) a).prodMk ((hasDerivAt_id (0 : ℝ)).const_add z₀.2)
  have hz0 : ((a, z₀.2 + 0) : ℝ × ℝ) = z₀ := by rw [← hz, add_zero]
  have hmemN : ∀ᶠ t : ℝ in 𝓝 0, ((a, z₀.2 + t) : ℝ × ℝ) ∈ N ∩ halfPlane a := by
    refine (hline.continuousAt.eventually_mem (hNo.mem_nhds ?_)).mono
      fun t ht => ⟨ht, mem_halfPlane.2 le_rfl⟩
    rw [hz0]
    exact hzN
  have hRd : DifferentiableWithinAt ℝ (R k) (halfPlane a) z₀ :=
    (((hRs k).differentiableOn (by simp)) z₀ ⟨hzN, hz₀.2⟩).mono_of_mem_nhdsWithin
      (inter_halfPlane_mem (hNo.mem_nhds hzN))
  have hder : HasDerivAt (fun t : ℝ => R k (a, z₀.2 + t)) τ 0 := by
    have h := hRd.hasFDerivWithinAt
    rw [← hz0] at h
    have := h.comp_hasDerivWithinAt (0 : ℝ) (hline.hasDerivWithinAt (s := univ))
      fun t _ => mem_halfPlane.2 le_rfl
    rw [hz0] at this
    exact hasDerivWithinAt_univ.1 this
  have hp0 : path 0 = p₀ k := by
    show c.symm (R k (a, z₀.2 + 0)) = p₀ k
    rw [hz0, hR0 k, c.left_inv (mem_chart_source ℂ _)]
  have hcont : ContinuousAt path 0 := by
    refine (c.continuousAt_symm ?_).comp (f := fun t => R k (a, z₀.2 + t)) hder.continuousAt
    rw [hz0]
    exact hRt k z₀ ⟨hzN, hz₀.2⟩
  have hmem : ∀ᶠ t : ℝ in 𝓝 0, path t ∈ ⋃ j, A j := by
    filter_upwards [hmemN] with t ht
    have h := hRp k _ ht
    obtain ⟨q, hq, hqv⟩ := hedge _ (hNU ht.1) rfl
    rw [← hqv] at h
    obtain ⟨j, hj⟩ := mem_points_mk.1 h
    exact mem_iUnion.2 ⟨j, (show path t = q j from hj.symm) ▸ hq j⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hmem.self_of_nhds)
  have hothers : ∀ᶠ t : ℝ in 𝓝 0, ∀ j, j ≠ i → path t ∉ A j := by
    refine eventually_all.2 fun j => ?_
    by_cases hji : j = i
    · exact Eventually.of_forall fun t h => absurd hji h
    · refine (hcont.eventually_mem ((hAc j).isOpen_compl.mem_nhds fun h => ?_)).mono
        fun t ht _ => ht
      exact disjoint_left.1 (hAd hji) h hi
  have hin : ∀ᶠ t : ℝ in 𝓝 0, path t ∈ A i := by
    filter_upwards [hmem, hothers] with t ht hto
    obtain ⟨j, hj⟩ := mem_iUnion.1 ht
    by_cases hji : j = i
    · exact hji ▸ hj
    · exact absurd hj (hto j hji)
  classical
  set γ : ℝ → S := fun t => if path t ∈ A i then path t else p₀ k with hγ
  have hγev : γ =ᶠ[𝓝 0] path := hin.mono fun t ht => if_pos ht
  refine hAlam i (p₀ k) τ ⟨γ, ?_, fun t => ?_, ?_, ?_⟩
  · rw [hγev.self_of_nhds, hp0]
  · simp only [hγ]
    split_ifs with ht
    · exact ht
    · exact hp0 ▸ hi
  · exact hcont.congr hγev.symm
  · refine hder.congr_of_eventuallyEq ?_
    filter_upwards [hγev, hmemN] with t ht htN
    rw [ht]
    exact c.right_inv (hRt k _ htN)

/-- A pointwise form of the bound: if the lifted derivative of `v` is bounded by its Kähler area,
so is the square of the pullback of a bounded one-form. -/
theorem pullOne_sq_le {lam : S → ℂ →L[ℝ] ℝ} {O : Set S} {C₁ C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    {z : ℝ × ℝ} (hnd : (points (v z)).Nodup) (hO : ∀ p ∈ points (v z), p ∈ O)
    (hlam : ∀ p ∈ O, ∀ τ, lam p τ ^ 2 ≤ C₂ * metricAt g p τ τ)
    (hC₁ : ∀ (p : Fin d → S) (x y : Fin d → ℂ), mk p = v z → Function.Injective p →
      mkDeriv p x = halfDeriv a v z (1, 0) → mkDeriv p y = halfDeriv a v z (0, 1) →
      ∑ k, (metricAt g (p k) (x k) (x k) + metricAt g (p k) (y k) (y k)) ≤
        C₁ * ∑ k, metricAt g (p k) (Complex.I * x k) (y k))
    {e : ℝ × ℝ} (he : e = (1, 0) ∨ e = (0, 1)) :
    pullOne lam a e v z ^ 2 ≤ (d + 1) * C₁ * C₂ * pullArea g a v z := by
  obtain ⟨p, hp⟩ := mk_surjective (v z)
  have hinj := nodup_points_mk.1 (hp ▸ hnd)
  obtain ⟨x, hx⟩ := (bijective_mkDeriv hinj).2 (halfDeriv a v z (1, 0))
  obtain ⟨y, hy⟩ := (bijective_mkDeriv hinj).2 (halfDeriv a v z (0, 1))
  have hnn : ∀ (q : S) (τ : ℂ), 0 ≤ metricAt g q τ τ := fun q τ => by
    rcases eq_or_ne τ 0 with rfl | hτ
    · simp
    · exact (g.pos q τ hτ).le
  have hsum := hC₁ p x y hp hinj hx hy
  have harea : pullArea g a v z = ∑ k, metricAt g (p k) (Complex.I * x k) (y k) :=
    liftEval_eq hp hinj hx hy
  obtain ⟨u, hu, hbound⟩ : ∃ u : Fin d → ℂ, mkDeriv p u = halfDeriv a v z e ∧
      ∀ k, metricAt g (p k) (u k) (u k) ≤
        metricAt g (p k) (x k) (x k) + metricAt g (p k) (y k) (y k) := by
    rcases he with rfl | rfl
    · exact ⟨x, hx, fun k => le_add_of_nonneg_right (hnn _ _)⟩
    · exact ⟨y, hy, fun k => le_add_of_nonneg_left (hnn _ _)⟩
  have hone : pullOne lam a e v z = ∑ k, lam (p k) (u k) := liftEval_eq hp hinj hu hu
  have hd : (d : ℝ) ≤ d + 1 := by linarith
  calc pullOne lam a e v z ^ 2 ≤ (d : ℝ) * ∑ k, lam (p k) (u k) ^ 2 := by
        rw [hone]
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun k => lam (p k) (u k))
    _ ≤ (d + 1) * ∑ k, C₂ * (metricAt g (p k) (x k) (x k) + metricAt g (p k) (y k) (y k)) := by
        refine mul_le_mul hd (Finset.sum_le_sum fun k _ => ?_)
          (Finset.sum_nonneg fun k _ => sq_nonneg _) (by positivity)
        exact (hlam _ (hO _ (hp ▸ mem_points_mk.2 ⟨k, rfl⟩)) _).trans
          (mul_le_mul_of_nonneg_left (hbound k) hC₂)
    _ ≤ (d + 1) * (C₂ * (C₁ * ∑ k, metricAt g (p k) (Complex.I * x k) (y k))) := by
        rw [← Finset.mul_sum]
        gcongr
    _ = (d + 1) * C₁ * C₂ * pullArea g a v z := by rw [harea]; ring

/-- **No energy in small discs.**  There is a universal `K` such that the Kähler area of `v` over
the half disc of radius `r` is at most `K (d + 1) C₁ C₂ / n` when the hypotheses hold on an open
set that contains the half disc of radius `2 ^ n r`. -/
theorem exists_lintegral_pullArea_le : ∃ K : ℝ, 0 ≤ K ∧ ∀
    {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    {O : Set S} {lam : S → ℂ →L[ℝ] ℝ} {A : Fin d → Set S} {C₁ C₂ r : ℝ} {c : ℝ × ℝ} {n : ℕ}
    {a : ℝ} {v : ℝ × ℝ → SymmetricProductSpace S d} {U Z : Set (ℝ × ℝ)},
    IsInvariantI g → IsAreaPrimitive g O lam →
    (∀ p ∈ O, ∀ τ, lam p τ ^ 2 ≤ C₂ * metricAt g p τ τ) →
    (∀ i, IsClosed (A i)) → Pairwise (fun i j => Disjoint (A i) (A j)) →
    (∀ i, ∀ (p : S) (τ : ℂ), IsTangentVector (A i) p τ → lam p τ = 0) →
    0 < C₁ → 0 < C₂ → 0 < r → n ≠ 0 →
    IsOpen U → Cutoff.halfDisc a c (2 ^ n * r) ⊆ U →
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ v (U ∩ halfPlane a) →
    (∀ z ∈ U ∩ halfPlane a, ∀ p ∈ points (v z), p ∈ O) →
    (∀ z ∈ U, z.1 = a → v z ∈ torus A) →
    Z.Finite → (∀ z ∈ U ∩ halfPlane a, z ∉ Z → (points (v z)).Nodup) →
    (∀ z ∈ U, a < z.1 → z ∉ Z → ∀ (p : Fin d → S) (x y : Fin d → ℂ), mk p = v z →
      Function.Injective p → mkDeriv p x = halfDeriv a v z (1, 0) →
      mkDeriv p y = halfDeriv a v z (0, 1) →
      ∑ k, (metricAt g (p k) (x k) (x k) + metricAt g (p k) (y k) (y k)) ≤
        C₁ * ∑ k, metricAt g (p k) (Complex.I * x k) (y k)) →
    ∫⁻ z in Cutoff.halfDisc a c r, ENNReal.ofReal (pullArea g a v z) ≤
      ENNReal.ofReal (K * ((d + 1) * C₁ * C₂) / n) := by
  obtain ⟨K, hK, hmain⟩ := Cutoff.exists_lintegral_le
  refine ⟨K, hK, fun {S} _ _ _ _ {g O lam A C₁ C₂ r c n a v U Z} hg hlam hbd hAc hAd hAlam hC₁
    hC₂ hr hn hU
    hDU hv hO hedge hZ hnd htame => ?_⟩
  set D := Cutoff.halfDisc a c (2 ^ n * r) \ Z with hD
  have hsub : ∀ z ∈ D, z ∈ U ∩ halfPlane a := fun z hz => ⟨hDU hz.1, mem_halfPlane.2 hz.1.1⟩
  have hin : D ⊆ halfPlane a := fun z hz => (hsub z hz).2
  have hPc : ∀ e, ContinuousOn (pullOne lam a e v) D := fun e z hz =>
    (continuousWithinAt_pullOne hg hlam hU hv (hsub z hz) (hnd z (hsub z hz) hz.2) hO e).mono hin
  have heC : ContinuousOn (pullArea g a v) D := fun z hz =>
    (continuousWithinAt_pullArea hg hU hv (hsub z hz) (hnd z (hsub z hz) hz.2)).mono hin
  have hbound : ∀ z ∈ D, ∀ e : ℝ × ℝ, e = (1, 0) ∨ e = (0, 1) →
      pullOne lam a e v z ^ 2 ≤ (d + 1) * C₁ * C₂ * pullArea g a v z := by
    intro z hz e he
    have hzU := hsub z hz
    set P := {w : ℝ × ℝ | a < w.1} with hP
    have hPsub : P ⊆ halfPlane a := fun w (hw : a < w.1) => mem_halfPlane.2 hw.le
    have hcl : z ∈ closure P := by
      rw [show P = Ioi a ×ˢ (univ : Set ℝ) by ext; simp [hP], closure_prod_eq, closure_Ioi]
      exact ⟨hz.1.1, subset_closure (mem_univ _)⟩
    have : (𝓝[P] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    have hz' := hnd z hzU hz.2
    refine le_of_tendsto_of_tendsto
      (((continuousWithinAt_pullOne hg hlam hU hv hzU hz' hO e).mono hPsub).pow 2)
      (((continuousWithinAt_pullArea hg hU hv hzU hz').mono hPsub).const_mul _) ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds ((hU.sdiff hZ.isClosed).mem_nhds ⟨hzU.1, hz.2⟩)] with w hw hwU
    have hwH : w ∈ U ∩ halfPlane a := ⟨hwU.1, hPsub hw⟩
    exact pullOne_sq_le hC₂.le (hnd w hwH hwU.2) (hO w hwH) hbd (htame w hwU.1 hw hwU.2) he
  refine hmain (by positivity) hr hn hZ (hPc (1, 0)) (hPc (0, 1)) heC
    (fun z hz hza => pullArea_eq_curl hg hlam hU hv (hsub z hz).1 hza
      (hnd z (hsub z hz) hz.2) hO)
    (fun z hz => ⟨hbound z hz _ (Or.inl rfl), hbound z hz _ (Or.inr rfl)⟩)
    fun z hz hza => pullOne_edge_eq_zero hg hAc hAd hAlam hU hv (hsub z hz).1 hza
      (hnd z (hsub z hz) hz.2) hedge

end FloerAnalysis
