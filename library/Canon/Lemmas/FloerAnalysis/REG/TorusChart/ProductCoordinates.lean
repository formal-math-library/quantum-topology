/-
Coordinates on the symmetric product near a tuple of distinct points from coordinates on the
surface at each of the points.
-/
import Canon.Lemmas.FloerAnalysis.REG.TorusChart.CircleStraightening
import Canon.Lemmas.HeegaardFloer.ComplexStructurePath
import Canon.Lemmas.SymmetricProduct.ContinuouslyDifferentiable
import Canon.HeegaardFloer.Holomorphic.SymmetricProduct

/-!
# Product coordinates on the symmetric product

At a tuple of distinct points the quotient map from the product of the surface is a local
diffeomorphism, so coordinates of the surface at the points give coordinates of the symmetric
product.  They are written over the chart of the symmetric product at the image of the tuple.

## Main results

* `FloerAnalysis.TorusChart.exists_productCoordinates`: the coordinates, with their derivative at the centre.
* `FloerAnalysis.TorusChart.mk_mem_torus_iff`: membership in a torus of a tuple near one point of it.
-/

open Filter Topology Set
open scoped Manifold ContDiff

namespace FloerAnalysis.TorusChart

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- A tuple whose `k`-th entry lies on no set of the family but possibly the one numbered `τ k`
gives a point of the torus of the family exactly when all its entries lie on these sets. -/
theorem mk_mem_torus_iff {c : Fin d → Set S} {q : Fin d → S} (τ : Equiv.Perm (Fin d))
    (hsep : ∀ k j, j ≠ τ k → q k ∉ c j) :
    (SymmetricProductSpace.mk q : SymmetricProductSpace S d) ∈ HeegaardFloer.torus c ↔
      ∀ k, q k ∈ c (τ k) := by
  constructor
  · rintro ⟨q', hq', he⟩ k
    obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff q q').1 he.symm
    by_contra hk
    by_cases hj : σ.symm k = τ k
    · exact hk (hj ▸ by simpa using hq' (σ.symm k))
    · exact hsep k _ hj (by simpa using hq' (σ.symm k))
  · intro h
    refine ⟨q ∘ τ.symm, fun j => by simpa using h (τ.symm j), ?_⟩
    exact ((SymmetricProductSpace.mk_eq_mk_iff q _).2 ⟨τ.symm, rfl⟩).symm

/-- At a tuple `p` of distinct points, diffeomorphisms `L k` onto open sets of the charts at the
`p k` give a diffeomorphism `G` onto an open subset of the chart at the image of `p`: its value at
`z` is the coordinate of the tuple of the points `L k (z k)`, and its derivative at the centre is
the derivative of the quotient map after those of the `L k`.  The points may be kept in given open
sets. -/
theorem exists_productCoordinates {p : Fin d → S} (hp : Function.Injective p)
    {L : Fin d → OpenPartialHomeomorph ℂ ℂ} (h0 : ∀ k, (0 : ℂ) ∈ (L k).source)
    (hL0 : ∀ k, L k 0 = chartAt ℂ (p k) (p k))
    (hs : ∀ k, ContDiffOn ℝ ∞ (L k) (L k).source)
    (hs' : ∀ k, ContDiffOn ℝ ∞ (L k).symm (L k).target)
    {O : Fin d → Set S} (hO : ∀ k, IsOpen (O k)) (hpO : ∀ k, p k ∈ O k) :
    ∃ G : OpenPartialHomeomorph (Fin d → ℂ) (Fin d → ℂ),
      (0 : Fin d → ℂ) ∈ G.source ∧
      G 0 = extChartAt 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace.mk p : SymmetricProductSpace S d)
        (SymmetricProductSpace.mk p) ∧
      G.target ⊆ (extChartAt 𝓘(ℝ, Fin d → ℂ)
        (SymmetricProductSpace.mk p : SymmetricProductSpace S d)).target ∧
      ContDiffOn ℝ ∞ G G.source ∧ ContDiffOn ℝ ∞ G.symm G.target ∧
      (∀ z ∈ G.source, ∀ k, z k ∈ (L k).source ∧ (chartAt ℂ (p k)).symm (L k (z k)) ∈ O k) ∧
      (∀ z ∈ G.source, (extChartAt 𝓘(ℝ, Fin d → ℂ)
          (SymmetricProductSpace.mk p : SymmetricProductSpace S d)).symm (G z) =
        SymmetricProductSpace.mk fun k => (chartAt ℂ (p k)).symm (L k (z k))) ∧
      ∀ v : Fin d → ℂ, fderiv ℝ G 0 v =
        mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
          (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) p
          fun k => fderiv ℝ (L k) 0 (v k) := by
  classical
  obtain ⟨hφ, hsrc⟩ := Classical.choose_spec
    (SymmetricProductSpace.exists_mem_maximalAtlas_forall_mem_source
      (SymmetricProductSpace.mk p : SymmetricProductSpace S d))
  set φ := Classical.choose (SymmetricProductSpace.exists_mem_maximalAtlas_forall_mem_source
      (SymmetricProductSpace.mk p : SymmetricProductSpace S d)) with hφdef
  set e := extChartAt 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace.mk p : SymmetricProductSpace S d)
    with he
  set pt : (Fin d → ℂ) → Fin d → S := fun z k => (chartAt ℂ (p k)).symm (L k (z k)) with hpt
  set Ψ : (Fin d → ℂ) → Fin d → ℂ := fun z k => L k (z k) with hΨ
  set W : (Fin d → ℂ) → Fin d → ℂ := fun w => SymmetricProductSpace.coefficients (fun z : ℂ => z)
    (SymmetricProductSpace.mk fun k => φ ((chartAt ℂ (p k)).symm (w k))) with hWdef
  set F : (Fin d → ℂ) → Fin d → ℂ := fun z => e (SymmetricProductSpace.mk (pt z)) with hF
  have hFW : F = W ∘ Ψ := by
    funext z i
    show SymmetricProductSpace.coefficients φ (SymmetricProductSpace.mk (pt z)) i =
      SymmetricProductSpace.coefficients (fun z : ℂ => z)
        (SymmetricProductSpace.mk fun k => φ (pt z k)) i
    rw [SymmetricProductSpace.coefficients_mk, SymmetricProductSpace.coefficients_mk]
  -- the region of definition
  set U : Set (Fin d → ℂ) := ⋂ k, (fun z : Fin d → ℂ => z k) ⁻¹'
    ((L k).source ∩ (L k) ⁻¹' ((chartAt ℂ (p k)).target ∩
      (chartAt ℂ (p k)).symm ⁻¹' (φ.source ∩ O k))) with hU
  have hUo : IsOpen U := isOpen_iInter_of_finite fun k => ((L k).isOpen_inter_preimage
    ((chartAt ℂ (p k)).symm.isOpen_inter_preimage (φ.open_source.inter (hO k)))).preimage
    (continuous_apply k)
  have hmem : ∀ k, (chartAt ℂ (p k)).symm (L k 0) = p k := fun k => by
    rw [hL0, (chartAt ℂ (p k)).left_inv (mem_chart_source ℂ (p k))]
  have hU0 : (0 : Fin d → ℂ) ∈ U := mem_iInter.2 fun k => ⟨h0 k,
    hL0 k ▸ (chartAt ℂ (p k)).map_source (mem_chart_source ℂ (p k)), by
      show (chartAt ℂ (p k)).symm (L k 0) ∈ φ.source ∩ O k
      rw [hmem]
      exact ⟨hsrc _ (SymmetricProductSpace.mem_points_mk.2 ⟨k, rfl⟩), hpO k⟩⟩
  have hUk : ∀ z ∈ U, ∀ k, z k ∈ (L k).source ∧ L k (z k) ∈ (chartAt ℂ (p k)).target ∧
      pt z k ∈ φ.source ∧ pt z k ∈ O k := fun z hz k => by
    obtain ⟨h1, h2, h3, h4⟩ := mem_iInter.1 hz k
    exact ⟨h1, h2, h3, h4⟩
  have hesrc : ∀ z ∈ U, (SymmetricProductSpace.mk (pt z) : SymmetricProductSpace S d) ∈
      e.source := fun z hz => by
    rw [he, extChartAt_source]
    intro y hy
    obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 hy
    exact (hUk z hz k).2.2.1
  -- smoothness
  have hΨs : ContDiffOn ℝ ∞ Ψ U := contDiffOn_pi.2 fun k =>
    (hs k).comp (contDiff_apply ℝ ℂ k).contDiffOn fun z hz => (hUk z hz k).1
  have hWan : ∀ w : Fin d → ℂ, (∀ k, w k ∈ (chartAt ℂ (p k)).target ∧
      (chartAt ℂ (p k)).symm (w k) ∈ φ.source) → ContDiffAt ℂ ω W w := by
    intro w hw
    refine contDiffAt_pi.2 fun i => ?_
    simp only [hWdef, SymmetricProductSpace.coefficients_mk]
    refine Polynomial.contDiffAt_coeff_prod _ _ (fun k _ m => ?_) _
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
    refine contDiffAt_const.sub ?_
    by_cases hm : m = 0
    · simp only [hm, if_true]
      have hcomp := (contDiffGroupoid ω 𝓘(ℂ)).compatible_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (p k)) hφ
      rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at hcomp
      have h1 : ContDiffOn ℂ ω (φ ∘ (chartAt ℂ (p k)).symm)
          ((chartAt ℂ (p k)).symm ≫ₕ φ).source := by
        simpa [contDiffPregroupoid, Function.comp_def] using hcomp.1
      exact ContDiffAt.comp (g := φ ∘ (chartAt ℂ (p k)).symm) (f := fun z : Fin d → ℂ => z k) _
        (h1.contDiffAt (((chartAt ℂ (p k)).symm ≫ₕ φ).open_source.mem_nhds ⟨(hw k).1, (hw k).2⟩))
        (contDiffAt_apply (𝕜 := ℂ) (E := ℂ) k _)
    · simp only [hm, if_false]
      exact contDiffAt_const
  have hWat : ∀ z ∈ U, ContDiffAt ℂ ω W (Ψ z) := fun z hz =>
    hWan _ fun k => ⟨(hUk z hz k).2.1, (hUk z hz k).2.2.1⟩
  have hFs : ContDiffOn ℝ ∞ F U := fun z hz => by
    rw [hFW]
    exact (((hWat z hz).restrict_scalars ℝ).of_le le_top).comp_contDiffWithinAt z (hΨs z hz)
  -- the derivative at the centre
  have hΨ0 : Ψ 0 = fun k => chartAt ℂ (p k) (p k) := funext fun k => hL0 k
  have hder : ∀ v : Fin d → ℂ, fderiv ℝ F 0 v =
      mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
        (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) p
        fun k => fderiv ℝ (L k) 0 (v k) := by
    intro v
    have hWd : DifferentiableAt ℂ W (Ψ 0) := (hWat 0 hU0).differentiableAt (by simp)
    have hΨd : HasFDerivAt Ψ (ContinuousLinearMap.pi fun k =>
        (fderiv ℝ (L k) 0).comp (ContinuousLinearMap.proj k)) 0 :=
      hasFDerivAt_pi.2 fun k => (((hs k).contDiffAt ((L k).open_source.mem_nhds (h0 k))
        ).differentiableAt (by simp)).hasFDerivAt.comp (0 : Fin d → ℂ) (hasFDerivAt_apply k 0)
    rw [hFW, fderiv_comp _ (hWd.restrictScalars ℝ) hΨd.differentiableAt, hΨd.fderiv,
      hWd.fderiv_restrictScalars ℝ, HeegaardFloer.ComplexStructurePath.mfderiv_mk_real,
      (SymmetricProductSpace.mdifferentiable_mk p).mfderiv,
      SymmetricProductSpace.writtenInExtChartAt_mk,
      show range (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) = univ from
        eq_univ_of_forall fun y => ⟨y, rfl⟩, fderivWithin_univ, hΨ0]
    rfl
  have hinj : Function.Injective (fderiv ℝ F 0) := by
    intro v w hvw
    rw [hder, hder, HeegaardFloer.ComplexStructurePath.mfderiv_mk_real,
      HeegaardFloer.ComplexStructurePath.mfderiv_mk_real] at hvw
    have h := (SymmetricProductSpace.bijective_mfderiv_mk hp).1 hvw
    funext k
    have hk : DifferentiableAt ℝ (L k) 0 :=
      ((hs k).contDiffAt ((L k).open_source.mem_nhds (h0 k))).differentiableAt (by simp)
    have hk' : DifferentiableAt ℝ (L k).symm (L k 0) :=
      ((hs' k).contDiffAt ((L k).open_target.mem_nhds
        ((L k).map_source (h0 k)))).differentiableAt (by simp)
    have hid := ((hk'.hasFDerivAt.comp (0 : ℂ) hk.hasFDerivAt).congr_of_eventuallyEq
      (f₁ := id) (((L k).eventually_left_inverse (h0 k)).mono fun y hy => hy.symm)).unique
      (hasFDerivAt_id (0 : ℂ))
    have h' := congrArg (fderiv ℝ (L k).symm (L k 0)) (congrFun h k)
    exact ((ContinuousLinearMap.ext_iff.1 hid (v k)).symm.trans h').trans
      (ContinuousLinearMap.ext_iff.1 hid (w k))
  obtain ⟨G, hG0, hGU, hGF, hGs, hGs'⟩ := exists_localDiffeo hUo hU0 hFs hinj
  refine ⟨G, hG0, ?_, ?_, hGs, hGs', fun z hz k => ⟨(hUk z (hGU hz) k).1, (hUk z (hGU hz) k).2.2.2⟩,
    fun z hz => ?_, fun v => hGF ▸ hder v⟩
  · rw [hGF]
    show e (SymmetricProductSpace.mk (pt 0)) = _
    rw [show pt 0 = p from funext hmem]
  · intro b hb
    obtain ⟨z, hz, rfl⟩ : ∃ z ∈ G.source, G z = b := ⟨_, G.map_target hb, G.right_inv hb⟩
    rw [hGF]
    exact e.map_source (hesrc z (hGU hz))
  · rw [hGF]
    exact e.left_inv (hesrc z (hGU hz))

end FloerAnalysis.TorusChart
