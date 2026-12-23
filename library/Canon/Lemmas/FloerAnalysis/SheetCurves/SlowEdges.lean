/-
Holomorphic maps to the symmetric product of a surface move slowly near the edges of a square where
all their points lie near the curves of a family.
-/
import Canon.Lemmas.FloerAnalysis.SheetCurves.TotallyRealTorus
import Canon.Lemmas.SymmetricProduct.Tori
import Canon.Manifold3.PointedHeegaardDiagram

/-!
# Slow maps near the curves of a family

A holomorphic map of a square to the symmetric product of a surface has one edge in the torus of a
family of smooth curves, and all its points lie near the curves.  Then its derivative is small up to
the edge, so it stays near one tuple along a segment that ends at the edge.

## Main result

* `FloerAnalysis.exists_forall_mem_of_mem`
-/

open Complex Filter HeegaardFloer HeegaardFloer.CurveFamily Set SymmetricProductSpace Topology
open scoped ContDiff Manifold

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {g : ℕ} {b : Fin g → Circle → S}

/-- **Near thin edges** strips move slowly: if all points lie near the curves, a strip that is near
a tuple at the middle of a segment stays near it up to the edge. -/
theorem exists_forall_mem_of_mem (hb : IsCurveFamily b)
    (hbs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b i (Circle.exp θ))
    {y : SymmetricProductSpace S g} {U : Set (SymmetricProductSpace S g)} (hU : U ∈ 𝓝 y) :
    ∃ V ∈ 𝓝 y, ∃ B : Set S, IsOpen B ∧ Manifold3.circleSet b ⊆ B ∧
      ∀ f : ℂ → SymmetricProductSpace S g, ContinuousOn f (Icc 0 1 ×ℂ Icc (-1) 1) →
        MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) f (Ioo 0 1 ×ℂ Ioo (-1) 1) →
        (∀ t ∈ Icc (-1 : ℝ) 1, f (t * I) ∈ torus fun j => range (b j)) →
        (∀ ζ ∈ Icc (0 : ℝ) 1 ×ℂ Icc (-1) 1, ∀ p ∈ points (f ζ), p ∈ B) → f (1 / 2) ∈ V →
          ∀ s ∈ Icc (0 : ℝ) (1 / 2), f s ∈ U := by
  have hS : CompactSpace (SymmetricProductSpace S g) := ⟨by
    rw [← mk_surjective.range_eq]
    exact isCompact_range isOpenQuotientMap_mk.continuous⟩
  have hcl (j : Fin g) : IsCompact (range (b j)) := isCompact_range (hb.continuous j)
  have hTc : IsCompact (torus fun j => range (b j)) :=
    (isCompact_pi_infinite hcl).image (mk (S := S) (d := g)).continuous
  obtain ⟨n, e, he, hemb, -⟩ := exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, Fin g → ℂ))
    (M := SymmetricProductSpace S g)
  obtain ⟨ε, hε, hεU⟩ : ∃ ε > 0, ∀ q, dist (e q) (e y) < ε → q ∈ U := by
    rw [hemb.isInducing.nhds_eq_comap] at hU
    exact (Metric.nhds_basis_ball.comap e).mem_iff.1 hU
  obtain ⟨N, hNo, hTN, hN⟩ := (isTotallyRealSet_torus hb hbs).exists_gradient_bound hTc
    (he.of_le (by norm_cast)) (half_pos hε)
  obtain ⟨W, hW, hWd, hWN⟩ := exists_torus_subset hcl hb.disjoint hNo hTN
  refine ⟨{q | dist (e q) (e y) < ε / 2},
    (he.continuous.dist continuous_const).continuousAt.eventually_lt continuousAt_const
      (by simpa using half_pos hε), ⋃ j, W j, isOpen_iUnion fun j => (hW j).1,
    iUnion_mono fun j => (hW j).2, fun f hf hfd h0 hB hV s hs => hεU _ ?_⟩
  have hfN : ∀ ζ ∈ Icc (0 : ℝ) 1 ×ℂ Icc (-1) 1, f ζ ∈ N := by
    have h1 := subset_torus_of_isPreconnected (fun j => (hW j).1) hWd
      ((((convex_Icc (0 : ℝ) 1).linear_preimage reLm).inter
        ((convex_Icc (-1 : ℝ) 1).linear_preimage imLm)).isPreconnected.image f hf)
      (forall_mem_image.2 hB) ⟨f 0, ⟨0, by simp, rfl⟩, ?_⟩
    · exact fun ζ hζ => hWN (h1 (mem_image_of_mem f hζ))
    · obtain ⟨p, hp, h2⟩ := h0 0 (by simp)
      exact ⟨p, fun j => (hW j).2 (hp j), h2.trans (by simp)⟩
  have hgrad : ∀ z ∈ Ioo (0 : ℝ) (1 / 2) ×ˢ ({0} : Set ℝ),
      DifferentiableAt ℝ (fun q => e (f (equivRealProdCLM.symm q))) z ∧
        ‖fderiv ℝ (fun q => e (f (equivRealProdCLM.symm q))) z‖ ≤ ε := by
    rintro ⟨x, _⟩ ⟨hx, rfl⟩
    simp only at hx
    have h1 := hN f 0 (x + 1 / 2) (by linarith [hx.1]) (by linarith [hx.2]) (fun z hz => ?_)
      (fun t ht => ?_) (x, 0) ⟨⟨hx.1, by linarith [hx.2]⟩, by
        constructor <;> simp only <;> linarith [hx.1]⟩
    · refine ⟨h1.1, h1.2.trans ?_⟩
      rw [div_le_iff₀ (by linarith [hx.1])]
      nlinarith [hx.1]
    · obtain ⟨⟨h2, h3⟩, h4, h5⟩ := hz
      have h6 : equivRealProdCLM.symm z ∈ Ioo (0 : ℝ) 1 ×ℂ Ioo (-1) 1 := by
        simp only [mem_reProdIm, equivRealProdCLM_symm_apply_re, equivRealProdCLM_symm_apply_im]
        exact ⟨⟨h2, by linarith [hx.2]⟩, by linarith [hx.2], by linarith [hx.2]⟩
      refine ⟨hfN _ ⟨Ioo_subset_Icc_self h6.1, Ioo_subset_Icc_self h6.2⟩, ?_⟩
      have hopen : IsOpen (Ioo (0 : ℝ) 1 ×ℂ Ioo (-1) 1) := isOpen_Ioo.reProdIm isOpen_Ioo
      filter_upwards [hopen.mem_nhds h6] with ζ hζ
      exact hfd.mdifferentiableAt (hopen.mem_nhds hζ)
    · have h2 : equivRealProdCLM.symm (0, t) = t * I := by simp [equivRealProdCLM_symm_apply]
      have h3 : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.2, ht.1], by linarith [hx.2, ht.2]⟩
      rw [h2]
      refine Tendsto.mono_right ?_ (nhds_le_nhdsSet (h0 t (Ioo_subset_Icc_self h3)))
      have h4 : t * I ∈ Icc (0 : ℝ) 1 ×ℂ Icc (-1) 1 := by
        simpa [mem_reProdIm] using Ioo_subset_Icc_self h3
      refine (hf _ h4).mono_of_mem_nhdsWithin ?_
      have hopen : IsOpen (Iio (1 : ℝ) ×ℂ Ioo (-1) 1) := isOpen_Iio.reProdIm isOpen_Ioo
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds
        (x := t * I) (by simpa [mem_reProdIm] using h3))] with ζ h5 h6
      exact ⟨⟨le_of_lt h5, le_of_lt h6.1⟩, Ioo_subset_Icc_self h6.2⟩
  have hcl : closure (Ioo (0 : ℝ) (1 / 2) ×ˢ ({0} : Set ℝ)) = Icc 0 (1 / 2) ×ˢ {0} := by
    rw [closure_prod_eq, closure_Ioo (by norm_num), closure_singleton]
  have hlip : LipschitzOnWith ε.toNNReal (fun q => e (f (equivRealProdCLM.symm q)))
      (Icc 0 (1 / 2) ×ˢ {0}) := by
    rw [← hcl]
    refine LipschitzOnWith.closure ?_ (((convex_Ioo _ _).prod
      (convex_singleton _)).lipschitzOnWith_of_nnnorm_fderiv_le (fun z hz => (hgrad z hz).1)
        fun z hz => ?_)
    · rw [hcl]
      refine he.continuous.comp_continuousOn
        (hf.comp equivRealProdCLM.symm.continuous.continuousOn ?_)
      rintro ⟨x, _⟩ ⟨hx, rfl⟩
      simp only [mem_reProdIm, equivRealProdCLM_symm_apply_re, equivRealProdCLM_symm_apply_im]
      exact ⟨⟨hx.1, by linarith [hx.2]⟩, by norm_num⟩
    · rw [← norm_toNNReal]
      exact Real.toNNReal_le_toNNReal (hgrad z hz).2
  have h1 := hlip.dist_le_mul (s, 0) ⟨hs, rfl⟩ (1 / 2, 0) ⟨by norm_num, rfl⟩
  have h2 : dist (s, (0 : ℝ)) (1 / 2, 0) ≤ 1 / 2 := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, abs_le]
    constructor <;> linarith [hs.1, hs.2]
  simp only [equivRealProdCLM_symm_apply, ofReal_zero, zero_mul, add_zero,
    Real.coe_toNNReal _ hε.le] at h1
  push_cast at h1
  calc dist (e (f s)) (e y) ≤ dist (e (f s)) (e (f (1 / 2))) + dist (e (f (1 / 2))) (e y) :=
        dist_triangle _ _ _
    _ < ε * (1 / 2) + ε / 2 :=
        add_lt_add_of_le_of_lt (h1.trans (mul_le_mul_of_nonneg_left h2 hε.le)) hV
    _ = ε := by ring

end FloerAnalysis
