/-
Points at which the curves of a family of holomorphic families of tuples are smooth.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.CleanPoint
import Canon.Lemmas.FloerAnalysis.GenericCurves.StripTuples

/-!
# Clean points of a family of curves

The curves swept out by a family of holomorphic families of tuples are clean near a point, if smooth
functions of the tuples whose derivative is onto have regular zeros along them.

## Main result

* `FloerAnalysis.GenericCurves.eventually_isCleanPoint_of_surjective`
-/

open Filter Metric Module Set SymmetricProductSpace Topology
open scoped Manifold ContDiff

namespace FloerAnalysis.GenericCurves

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
  {s₀ : SymmetricProductSpace S d}

/-- A holomorphic function of the tuples is smooth in the coordinates at a tuple. -/
theorem eventually_contDiffAt_chart {M F : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    {g : SymmetricProductSpace S d → F}
    (hg : ∀ᶠ s in 𝓝 s₀, ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, F) ω g s) (x₀ : M) :
    ∀ᶠ a in 𝓝 (chartAt (Fin d → ℂ) s₀ s₀, x₀),
      ContDiffAt ℝ ∞ (fun a : (Fin d → ℂ) × M => g ((chartAt (Fin d → ℂ) s₀).symm a.1)) a := by
  have h1 := mem_chart_target (Fin d → ℂ) s₀
  have h2 := ((chartAt (Fin d → ℂ) s₀).continuousAt_symm h1).tendsto
  rw [(chartAt (Fin d → ℂ) s₀).left_inv (mem_chart_source _ _)] at h2
  filter_upwards [continuousAt_fst.eventually (h2.eventually hg), continuousAt_fst.eventually_mem
    ((chartAt (Fin d → ℂ) s₀).open_target.mem_nhds h1)] with a h3 h4
  have h5 : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, F) ω
      (fun e => g ((chartAt (Fin d → ℂ) s₀).symm e)) a.1 :=
    ContMDiffAt.comp a.1 h3 (contMDiffOn_chart_symm.contMDiffAt
      ((chartAt (Fin d → ℂ) s₀).open_target.mem_nhds h4))
  exact (ContDiffAt.comp a ((contMDiffAt_iff_contDiffAt.1 h5).restrict_scalars ℝ)
    contDiffAt_fst).of_le (by simp)

/-- The local polynomial is smooth in the coordinates at a tuple. -/
theorem eventually_contDiffAt_localPoly {ψ : OpenPartialHomeomorph S ℂ} {c : ℂ} {r : ℝ}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hc : closedBall c r ⊆ ψ.target)
    (hs : ∀ p ∈ points s₀, p ∈ ψ.source → ‖ψ p - c‖ ≠ r) (x₀ : ℂ) :
    ∀ᶠ a in 𝓝 (chartAt (Fin d → ℂ) s₀ s₀, x₀), ContDiffAt ℝ ∞ (fun a : (Fin d → ℂ) × ℂ =>
      localPoly ψ c r ((chartAt (Fin d → ℂ) s₀).symm a.1) a.2) a := by
  filter_upwards [continuousAt_fst.eventually_mem ((isOpen_setOf_forall_ne hc
    (chartAt (Fin d → ℂ) s₀)).mem_nhds ⟨mem_chart_target _ _, by
      rwa [(chartAt (Fin d → ℂ) s₀).left_inv (mem_chart_source _ _)]⟩)] with a ha
  exact ((contDiffAt_localPoly_chart hψ hc (chart_mem_atlas _ _) ha.1 ha.2
    a.2).restrict_scalars ℝ).of_le (by simp)

/-- **Clean points of a family of curves.** -/
theorem eventually_isCleanPoint_of_surjective {X : Type*} {l : Filter X}
    {W : X → ℂ → SymmetricProductSpace S d} {ζ₀ : ℂ}
    (hlim : Tendsto (fun a : X × ℂ => W a.1 a.2) (l ×ˢ 𝓝 ζ₀) (𝓝 s₀))
    (hW : ∀ᶠ a in l ×ˢ 𝓝 ζ₀, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) (W a.1) a.2)
    (hgen : ∀ {M F : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {f : (Fin d → ℂ) × M → F}
      {x₀ : M}, (∀ᶠ a in 𝓝 (chartAt (Fin d → ℂ) s₀ s₀, x₀), ContDiffAt ℝ ∞ f a) →
      Function.Surjective (fderiv ℝ (fun e => f (e, x₀)) (chartAt (Fin d → ℂ) s₀ s₀)) →
      ∀ᶠ o in l ×ˢ 𝓝 (ζ₀, x₀), f (chartAt (Fin d → ℂ) s₀ (W o.1 o.2.1), o.2.2) = 0 →
        Function.Surjective
          (fderiv ℝ (fun w : ℂ × M => f (chartAt (Fin d → ℂ) s₀ (W o.1 w.1), w.2)) o.2)) (z q : S) :
    ∀ᶠ o in l ×ˢ 𝓝 (ζ₀, q), o.2.2 ∈ points (W o.1 o.2.1) → IsCleanPoint z (W o.1) o.2.1 o.2.2 := by
  have hπ : Tendsto (fun o : X × ℂ × S => (o.1, o.2.1)) (l ×ˢ 𝓝 (ζ₀, q)) (l ×ˢ 𝓝 ζ₀) :=
    tendsto_fst.prodMk (continuousAt_fst.tendsto.comp tendsto_snd)
  have hq' : Tendsto (fun o : X × ℂ × S => o.2.2) (l ×ˢ 𝓝 (ζ₀, q)) (𝓝 q) :=
    continuousAt_snd.tendsto.comp tendsto_snd
  have hWq : Tendsto (fun o : X × ℂ × S => W o.1 o.2.1) (l ×ˢ 𝓝 (ζ₀, q)) (𝓝 s₀) := hlim.comp hπ
  by_cases hq : q ∈ points s₀
  swap
  · filter_upwards [(hWq.prodMk_nhds hq').eventually
      (isClosed_setOf_snd_mem_points.isOpen_compl.mem_nhds hq)] with o ho ho' using (ho ho').elim
  have hqψ := mem_chart_source ℂ q
  have hψ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) q
  generalize chartAt ℂ q = ψ at hqψ hψ
  obtain ⟨r, hr, hc₀, hne⟩ := exists_radius hqψ s₀
  have hψq := ψ.left_inv hqψ
  have hsurj := surjective_mfderiv_localPoly hψ hc₀ hne (mem_ball_self hr) (by rwa [hψq])
  set κ := chartAt (Fin d → ℂ) s₀
  -- the equation of the curve
  have h1 : ∀ᶠ o in l ×ˢ 𝓝 (ζ₀, q), localPoly ψ (ψ q) r (κ.symm (κ (W o.1 o.2.1))) (ψ o.2.2) = 0 →
      Function.Surjective (fderiv ℝ (fun w : ℂ × ℂ =>
        localPoly ψ (ψ q) r (κ.symm (κ (W o.1 w.1))) w.2) (o.2.1, ψ o.2.2)) :=
    (tendsto_fst.prodMk ((tendsto_snd.comp hπ).prodMk_nhds
      ((ψ.continuousAt hqψ).tendsto.comp hq'))).eventually
        (hgen (f := fun a : (Fin d → ℂ) × ℂ => localPoly ψ (ψ q) r (κ.symm a.1) a.2) (x₀ := ψ q)
          (eventually_contDiffAt_localPoly hψ hc₀ hne _) (surjective_fderiv_chart
            ((contMDiffAt_localPoly_left hψ hc₀ hne (ψ q)).mdifferentiableAt (by simp)) hsurj))
  -- functions of the tuples
  have key {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
      [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] {g : SymmetricProductSpace S d → F}
      (hg : ∀ᶠ s in 𝓝 s₀, ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, F) ω g s)
      (hs : Function.Surjective (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, F) g s₀)) :
      ∀ᶠ o in l ×ˢ 𝓝 (ζ₀, q), g (κ.symm (κ (W o.1 o.2.1))) = 0 →
        Function.Surjective (fderiv ℝ (fun w : ℂ × (Fin 0 → ℝ) => g (κ.symm (κ (W o.1 w.1))))
          (o.2.1, 0)) :=
    (tendsto_fst.prodMk ((tendsto_snd.comp hπ).prodMk_nhds tendsto_const_nhds)).eventually
      (hgen (eventually_contDiffAt_chart hg 0)
        (surjective_fderiv_chart (hg.self_of_nhds.mdifferentiableAt (by simp)) hs))
  have hN := eventually_countP_eq hc₀ hne
  have h2 : ∀ᶠ o in l ×ˢ 𝓝 (ζ₀, q), o.2.2 = z →
      (localPoly ψ (ψ q) r (κ.symm (κ (W o.1 o.2.1))) (ψ z) = 0 →
        Function.Surjective (fderiv ℝ (fun w : ℂ × (Fin 0 → ℝ) =>
          localPoly ψ (ψ q) r (κ.symm (κ (W o.1 w.1))) (ψ z)) (o.2.1, 0)) ∧
        deriv (localPoly ψ (ψ q) r (κ.symm (κ (W o.1 o.2.1)))) (ψ z) ≠ 0) := by
    obtain rfl | hz := eq_or_ne q z
    swap
    · filter_upwards [hq'.eventually_ne hz] with o ho h using (ho h).elim
    have h3 : ∀ᶠ o in l ×ˢ 𝓝 (ζ₀, q), localPoly ψ (ψ q) r (κ.symm (κ (W o.1 o.2.1))) (ψ q) = 0 →
        deriv (localPoly ψ (ψ q) r (κ.symm (κ (W o.1 o.2.1)))) (ψ q) ≠ 0 := by
      by_cases hd : deriv (localPoly ψ (ψ q) r s₀) (ψ q) = 0
      · filter_upwards [key (hN.mono fun s hs =>
          (contMDiffAt_localPoly_left hψ hc₀ hs.1 (ψ q)).prodMk_space
            (contMDiffAt_deriv_localPoly hψ hc₀ hs.1 (ψ q)))
          (surjective_mfderiv_localPoly_deriv hψ hc₀ hne (mem_ball_self hr) (by rwa [hψq]) hd)]
          with o ho h3 h4
        have h5 := LinearMap.finrank_le_finrank_of_surjective (ho (Prod.ext h3 h4))
        simp [Complex.finrank_real_complex] at h5
      · have h4 := (contMDiffAt_deriv_localPoly hψ hc₀ hne (ψ q)).continuousAt.eventually_ne hd
        filter_upwards [hWq.eventually h4, hWq.eventually_mem
          (κ.open_source.mem_nhds (mem_chart_source _ _))] with o ho ho' _
        rwa [κ.left_inv ho']
    filter_upwards [key (hN.mono fun s hs => contMDiffAt_localPoly_left hψ hc₀ hs.1 (ψ q)) hsurj,
      h3] with o h2 h3 _ h4 using ⟨h2 h4, h3 h4⟩
  have hnot {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] {L : M →L[ℝ] F}
      (hL : Function.Surjective L) : ¬ 1 + finrank ℝ L.range < finrank ℝ F := by
    rw [LinearMap.range_eq_top.2 hL, finrank_top]
    omega
  filter_upwards [h1, h2, hπ.eventually hW, hWq.eventually hN, hWq.eventually_mem
    (κ.open_source.mem_nhds (mem_chart_source _ _)),
    hq'.eventually_mem (ψ.open_source.mem_nhds hqψ),
    hq'.eventually_mem ((ψ.continuousAt hqψ).preimage_mem_nhds (ball_mem_nhds _ hr))]
    with o a1 a2 a3 a4 a5 a6 a7 ho
  have h0 : localPoly ψ (ψ q) r (κ.symm (κ (W o.1 o.2.1))) (ψ o.2.2) = 0 := by
    rw [κ.left_inv a5]
    exact (localPoly_eq_zero_iff hc₀ a7).2 (by rwa [ψ.left_inv a6])
  refine isCleanPoint_of_rank hψ hc₀ (chart_mem_atlas (Fin d → ℂ) s₀) a3 a5 a4.1 a6
    (mem_ball_iff_norm.1 a7) (hnot (a1 h0)) (fun h => hnot (a2 h (h ▸ h0)).1) fun h => ?_
  rw [← κ.left_inv a5]
  exact (a2 h (h ▸ h0)).2

end FloerAnalysis.GenericCurves
