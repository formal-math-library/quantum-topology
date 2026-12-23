/-
The kernel of the linearised equation at a product of small triangles.
-/
import Canon.Lemmas.FloerAnalysis.HS.BoxCoordinates
import Canon.Lemmas.FloerAnalysis.HS.ImmersedChart
import Canon.Lemmas.FloerAnalysis.HS.SmallTriangles
import Canon.Lemmas.FloerAnalysis.HS.StripKernel
import Canon.Lemmas.FloerAnalysis.NICE.RegularLinearised
import Canon.Lemmas.FloerAnalysis.REG.StripDisc
import Canon.Lemmas.FloerAnalysis.TRI.TriangleChart
import Canon.Lemmas.HeegaardFloer.ComplexStructurePath

/-!
# No kernel at a product of small triangles

In a chart family along a triangle let a product of triangles with disjoint images, each in an
immersed chart, be the image of a section `ξ` that solves the equation of `Sym^d(j)`.  A section
with real values on the edges and limit zero at the three ends that solves the equation linearised
at `ξ` is zero.  Its variation in the coordinates along the lift of the product is holomorphic, is
tangent to the sides and vanishes at the vertices, and such a variation is zero.

## Main results

* `FloerAnalysis.dbar_variation`: the variation is holomorphic.
* `FloerAnalysis.eqOn_zero_of_linearised_productTriangle`: the kernel is zero.
-/

noncomputable section

open Set Filter Topology Complex HeegaardFloer
open scoped Manifold ContDiff

namespace FloerAnalysis

section Variation

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℝ F] {X : Type*}
  [TopologicalSpace X] [ChartedSpace F X] [IsManifold 𝓘(ℂ, F) ω X] [IsManifold 𝓘(ℝ, F) ∞ X]

/-- The variation, in holomorphic coordinates, of a solution of the equation of the complex
structure along a solution of the linearised equation solves the Cauchy-Riemann equation. -/
theorem dbar_variation {Φ : (ℝ × ℝ) × F → X} {V : Set ((ℝ × ℝ) × F)} (hV : IsOpen V)
    (hΦ : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × F) 𝓘(ℝ, F) ∞ Φ V)
    (hinv : ∀ q ∈ V, (GLUB.fibreDeriv Φ q).IsInvertible) {e : X → F} {x : ℝ × ℝ}
    {ξ : ℝ × ℝ → F} (hxV : (x, ξ x) ∈ V) (hx : x.1 ∈ Ioo (0 : ℝ) 1)
    (he : ∀ᶠ q in 𝓝 (Φ (x, ξ x)), MDifferentiableAt 𝓘(ℂ, F) 𝓘(ℂ, F) e q)
    (he2 : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ e (Φ (x, ξ x))) (hξ : DifferentiableAt ℝ ξ x)
    (hsol : fderiv ℝ ξ x (1, 0) +
      GLUB.chartA Φ StandardDisk.smulI (x, ξ x) (fderiv ℝ ξ x (0, 1)) +
      GLUB.chartB Φ StandardDisk.smulI (x, ξ x) = 0)
    {δ : ℝ × ℝ → F} (hδ : DifferentiableAt ℝ δ x)
    (hlin : fderiv ℝ δ x (1, 0) +
      GLUB.chartA Φ StandardDisk.smulI (x, ξ x) (fderiv ℝ δ x (0, 1)) +
      fderiv ℝ (fun v => GLUB.chartA Φ StandardDisk.smulI (x, v)) (ξ x) (δ x)
        (fderiv ℝ ξ x (0, 1)) +
      fderiv ℝ (fun v => GLUB.chartB Φ StandardDisk.smulI (x, v)) (ξ x) (δ x) = 0) :
    DifferentiableAt ℝ (fun y => fderiv ℝ (e ∘ Φ) (y, ξ y) (0, δ y)) x ∧
      fderiv ℝ (fun y => fderiv ℝ (e ∘ Φ) (y, ξ y) (0, δ y)) x (1, 0) +
        I • fderiv ℝ (fun y => fderiv ℝ (e ∘ Φ) (y, ξ y) (0, δ y)) x (0, 1) = 0 := by
  have hVn : V ∈ 𝓝 (x, ξ x) := hV.mem_nhds hxV
  have hΦx : ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × F) 𝓘(ℝ, F) ∞ Φ (x, ξ x) := hΦ.contMDiffAt hVn
  have hH : ContDiffAt ℝ 2 (e ∘ Φ) (x, ξ x) :=
    (contMDiffAt_iff_contDiffAt.1 (he2.comp _ hΦx)).of_le (WithTop.coe_le_coe.2 le_top)
  have hJ := ComplexStructurePath.isAlmostComplexPath_smul_I (E := F) (X := X)
  obtain ⟨hA, hB⟩ := GLUB.contDiffOn_chartA_and_chartB hV hΦ hinv hJ
  have hfib : ∀ {G : Type _} [NormedAddCommGroup G] [NormedSpace ℝ G] {c : (ℝ × ℝ) × F → G},
      ContDiffOn ℝ ∞ c (V ∩ {q | q.1.1 ∈ Icc (0 : ℝ) 1}) →
        DifferentiableAt ℝ (fun v => c (x, v)) (ξ x) := fun {G} _ _ {c} hc => by
    have hn : V ∩ {q : (ℝ × ℝ) × F | q.1.1 ∈ Icc (0 : ℝ) 1} ∈ 𝓝 (x, ξ x) :=
      inter_mem hVn (mem_of_superset ((isOpen_Ioo.preimage
        (continuous_fst.comp continuous_fst)).mem_nhds hx) fun q hq => Ioo_subset_Icc_self hq)
    exact ((hc.contDiffAt hn).differentiableAt (by simp)).comp (ξ x)
      (hasFDerivAt_prodMk_right x (ξ x)).differentiableAt
  have hnear : ∀ᶠ v in 𝓝 (ξ x), (x, v) ∈ V ∧
      MDifferentiableAt 𝓘(ℂ, F) 𝓘(ℂ, F) e (Φ (x, v)) := by
    have hc : ContinuousAt (fun v : F => ((x, v) : (ℝ × ℝ) × F)) (ξ x) := by fun_prop
    exact (hc.eventually_mem hVn).and
      ((hΦx.continuousAt.comp hc).eventually he)
  have hid : ∀ᶠ v in 𝓝 (ξ x), _ ∧ _ := hnear.mono fun v hv => fibreDeriv_chartA_smulI
    ((hΦ.contMDiffAt (hV.mem_nhds hv.1)).mdifferentiableAt (by simp)) hv.2 (hinv _ hv.1)
  set L : F →L[ℝ] F := (I • ContinuousLinearMap.id ℂ F).restrictScalars ℝ
  have key := dbar_fderiv_comp (H := e ∘ Φ) (L := L) hH
    (hid.mono fun v hv => hv.1) (hid.mono fun v hv => hv.2) (hfib hA) (hfib hB) hξ hδ hsol
  have hfd : DifferentiableAt ℝ (fun y => fderiv ℝ (e ∘ Φ) (y, ξ y)) x :=
    ((hH.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).comp x
      ((hasFDerivAt_id x).prodMk hξ.hasFDerivAt).differentiableAt
  refine ⟨hfd.clm_apply ((differentiableAt_const _).prodMk hδ), ?_⟩
  rw [hlin, Prod.mk_zero_zero, map_zero] at key
  exact key

end Variation

open SymmetricProductSpace HeegaardFloer.CurveFamily HeegaardFloer.ClassMaslov
open scoped Real

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {φ : Fin d → OpenPartialHomeomorph S ℂ} {U : Fin d → Set S}
  {e : SymmetricProductSpace S d → Fin d → ℂ}

omit [Nonempty S] in
/-- On an edge the variation of a real vector is tangent to the circles of that edge. -/
theorem exists_smul_variation_edge {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
    (hU : ∀ k, IsOpen (U k)) (hφ : ∀ k, φ k ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hs : ∀ k, U k ⊆ (φ k).source)
    (he : ∀ p : Fin d → S, (∀ k, p k ∈ U k) → e (mk p) = fun k => φ k (p k))
    {γ : Fin d → Circle → S} (hγ : IsCurveFamily γ) {π₀ : Equiv.Perm (Fin d)}
    {σ : Fin d → Circle} (hσ : ∀ k, γ (π₀ k) (σ k) ∈ U k) {x : ℝ × ℝ} {w v : Fin d → ℂ}
    (hΦc : ContinuousAt Φ (x, w)) (hx0 : Φ (x, w) = mk fun k => γ (π₀ k) (σ k))
    (hd : DifferentiableAt ℝ (e ∘ Φ) (x, w))
    (hedge : ∀ᶠ t : ℝ in 𝓝 0, Φ (x, w + t • v) ∈ torus fun k => range (γ k)) (k : Fin d) :
    ∃ r : ℝ, fderiv ℝ (e ∘ Φ) (x, w) (0, v) k =
      r * chartVelocity (φ k) (γ (π₀ k)) (σ k) := by
  have hbox : IsOpen {p : Fin d → S | ∀ k, p k ∈ U k} := by
    simpa [Set.pi] using isOpen_set_pi (s := fun k => U k) finite_univ fun k _ => hU k
  have hc : ContinuousAt (fun t : ℝ => ((x, w + t • v) : (ℝ × ℝ) × (Fin d → ℂ))) 0 := by fun_prop
  have hΦt : Tendsto (fun t : ℝ => Φ (x, w + t • v)) (𝓝 0) (𝓝 (Φ (x, w))) := by
    have h := hΦc.tendsto.comp (f := fun t : ℝ => ((x, w + t • v) : (ℝ × ℝ) × (Fin d → ℂ)))
      (by simpa using hc.tendsto)
    exact h
  have hq : ∀ᶠ t : ℝ in 𝓝 0, ∃ q : Fin d → S, (∀ k, q k ∈ U k) ∧ mk q = Φ (x, w + t • v) :=
    (hΦt.eventually ((isOpenMap_mk _ hbox).mem_nhds ⟨_, hσ, hx0.symm⟩)).mono
      fun t ⟨q, h1, h2⟩ => ⟨q, h1, h2⟩
  set g : ℝ → S := fun t => (φ k).symm (e (Φ (x, w + t • v)) k)
  have hgq : ∀ {t : ℝ} {q : Fin d → S}, (∀ k, q k ∈ U k) → mk q = Φ (x, w + t • v) → g t = q k := by
    intro t q h1 h2
    simp only [g, ← h2, he q h1, (φ k).left_inv (hs k (h1 k))]
  have hg0 : g 0 = γ (π₀ k) (σ k) := hgq (q := fun k => γ (π₀ k) (σ k)) hσ (by simp [hx0])
  have hline : HasDerivAt (fun t : ℝ => ((x, w + t • v) : (ℝ × ℝ) × (Fin d → ℂ))) (0, v) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) x).prodMk
      (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add w)
    simpa using h
  have hder : HasDerivAt (fun t : ℝ => e (Φ (x, w + t • v)) k)
      (fderiv ℝ (e ∘ Φ) (x, w) (0, v) k) 0 :=
    hasDerivAt_pi.1 (hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)) k
  refine exists_smul_chartVelocity hγ (hφ k) (hs k (hσ k)) ?_ ?_ hg0 ?_
  · refine ((φ k).continuousAt_symm ?_).comp hder.continuousAt
    simp [hx0, he _ hσ, (φ k).map_source (hs k (hσ k))]
  · refine hder.congr_of_eventuallyEq ?_
    filter_upwards [hq] with t ⟨q, h1, h2⟩
    rw [hgq h1 h2, ← h2, he q h1]
  · filter_upwards [hq, hedge] with t ⟨q, h1, h2⟩ ht
    rw [hgq h1 h2]
    exact mem_iUnion_of_mem_points ht (h2 ▸ mem_points_mk.2 ⟨k, rfl⟩)

/-- The fibre derivative in the box coordinates is injective. -/
theorem eq_zero_of_variation_eq_zero {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
    (hU : ∀ k, IsOpen (U k)) (hφ : ∀ k, φ k ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hs : ∀ k, U k ⊆ (φ k).source)
    (he : ∀ p : Fin d → S, (∀ k, p k ∈ U k) → e (mk p) = fun k => φ k (p k))
    {p : Fin d → S} (hp : ∀ k, p k ∈ U k) {x : ℝ × ℝ} {w v : Fin d → ℂ}
    (hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ (x, w))
    (hinv : (GLUB.fibreDeriv Φ (x, w)).IsInvertible) (hx0 : Φ (x, w) = mk p)
    (hd : DifferentiableAt ℝ (e ∘ Φ) (x, w)) (h0 : fderiv ℝ (e ∘ Φ) (x, w) (0, v) = 0) :
    v = 0 := by
  have hbox : IsOpen {q : Fin d → S | ∀ k, q k ∈ U k} := by
    simpa [Set.pi] using isOpen_set_pi (s := fun k => U k) finite_univ fun k _ => hU k
  have hmem : Φ (x, w) ∈ (chartAt (Fin d → ℂ) (mk p)).source := hx0 ▸ mem_chart_source _ _
  obtain ⟨hinj, -, -⟩ := GLUB.chart_coefficients_eq
    (J := StandardDisk.smulI (E := Fin d → ℂ)) hΦ hmem hinv
  have hev : extChartAt 𝓘(ℝ, Fin d → ℂ) (mk p) ∘ Φ =ᶠ[𝓝 (x, w)]
      boxChartMap φ (mk p) ∘ (e ∘ Φ) := by
    filter_upwards [hΦ.continuousAt.eventually_mem
      ((isOpenMap_mk _ hbox).mem_nhds ⟨p, hp, hx0.symm⟩)] with y ⟨q, h1, h2⟩
    simp only [Function.comp_apply, ← h2, he q h1, boxChartMap]
    refine congrArg (fun r => chartAt (Fin d → ℂ) (mk p) (mk r)) (funext fun k => ?_)
    exact ((φ k).left_inv (hs k (h1 k))).symm
  have hB : DifferentiableAt ℝ (boxChartMap φ (mk p)) ((e ∘ Φ) (x, w)) := by
    rw [Function.comp_apply, hx0, he p hp]
    exact ((contDiffAt_boxChartMap hφ (fun k => hs k (hp k))
      (mem_chart_source _ _)).restrict_scalars ℝ).differentiableAt one_ne_zero
  apply hinj.bijective.1
  rw [map_zero, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, hev.fderiv_eq,
    fderiv_comp _ hB hd, ContinuousLinearMap.comp_apply, h0, map_zero]

variable {h : Fin d → ℂ → S} {O : Fin d → Set ℂ}
  {χ : Fin d → ℂ → OpenPartialHomeomorph S ℂ} {w : Fin d → ℂ → ℂ}
  {α β γ : Fin d → Circle → S}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace S d)} {ρ R : ℝ}
  {x y v : SymmetricProductSpace S d}

/-- **No kernel at a product of triangles.**  The factors `h k ∘ w k` lie in immersed charts and
have disjoint images, the directions of the circles along their sides, read in the charts along
`w k`, have the continuous arguments `La`, `Lb`, `Lc`, which
turn at the vertices as straight sides do, and in the chart family `Φ` the product is the image of
a solution `ξ` of the equation of the complex structure, real on the edges.  A solution `δ` of the
equation linearised at `ξ` that is real on the edges and tends to zero at the three ends
vanishes. -/
theorem eqOn_zero_of_linearised_productTriangle
    (hχ : ∀ k, IsImmersedChart (h k) (O k) (χ k))
    (hwc : ∀ k, ContinuousOn (w k) (Metric.closedBall 0 1))
    (hwO : ∀ k, MapsTo (w k) (Metric.closedBall 0 1) (O k))
    (hdisj : Pairwise (Function.onFun Disjoint fun k => (h k ∘ w k) '' Metric.closedBall 0 1))
    (hα : IsCurveFamily α) (hβ : IsCurveFamily β) (hγ : IsCurveFamily γ)
    (πa πb πc : Equiv.Perm (Fin d))
    {σa σb σc : ℝ → Fin d → Circle} {La Lb Lc : ℝ → Fin d → ℝ}
    (hσa : ∀ t ∈ Icc (-(π / 2)) (π / 2), ∀ k, α (πa k) (σa t k) = h k (w k (exp (t * I))))
    (hσc : ∀ t ∈ Icc (π / 2) π, ∀ k, γ (πc k) (σc t k) = h k (w k (exp (t * I))))
    (hσb : ∀ t ∈ Icc π (3 * π / 2), ∀ k, β (πb k) (σb t k) = h k (w k (exp (t * I))))
    (hLac : ∀ k, ContinuousOn (fun t => La t k) (Icc (-(π / 2)) (π / 2)))
    (hLcc : ∀ k, ContinuousOn (fun t => Lc t k) (Icc (π / 2) π))
    (hLbc : ∀ k, ContinuousOn (fun t => Lb t k) (Icc π (3 * π / 2)))
    (hLa : ∀ t ∈ Icc (-(π / 2)) (π / 2), ∀ k,
      turn (chartVelocity (χ k (w k (exp (t * I)))) (α (πa k)) (σa t k)) =
        exp ((2 * La t k : ℝ) * I))
    (hLc : ∀ t ∈ Icc (π / 2) π, ∀ k,
      turn (chartVelocity (χ k (w k (exp (t * I)))) (γ (πc k)) (σc t k)) =
        exp ((2 * Lc t k : ℝ) * I))
    (hLb : ∀ t ∈ Icc π (3 * π / 2), ∀ k,
      turn (chartVelocity (χ k (w k (exp (t * I)))) (β (πb k)) (σb t k)) =
        exp ((2 * Lb t k : ℝ) * I))
    {mx my mv : Fin d → ℤ}
    (hmx : ∀ k, Lb (3 * π / 2) k - La (-(π / 2)) k + mx k * π ∈ Ioo 0 π)
    (hmy : ∀ k, Lc π k - Lb π k + my k * π ∈ Ioo 0 π)
    (hmv : ∀ k, Lc (π / 2) k - La (π / 2) k + mv k * π ∈ Ioo 0 π)
    (hm : ∀ k, mv k = mx k + my k)
    (hΦ : IsTriangleChart (torus fun k => range (α k)) (torus fun k => range (β k))
      (torus fun k => range (γ k)) x y v Φ Ψ V W ρ R)
    {ξ : ℝ × ℝ → Fin d → ℂ} {r : ℝ} (hrρ : r < ρ) (hξc : ContinuousOn ξ triangleStrip)
    (hξr : ∀ q ∈ triangleStrip, ‖ξ q‖ ≤ r)
    (hξe : ∀ q ∈ triangleStrip, q.1 = 0 ∨ q.1 = 1 → ξ q ∈ realVectors d)
    (hsec : ∀ q ∈ triangleStrip,
      Φ (q, ξ q) = mk fun k => h k (w k (stripMap (equivRealProdCLM.symm q))))
    (hξd : ∀ q : ℝ × ℝ, q.1 ∈ Ioo (0 : ℝ) 1 → DifferentiableAt ℝ ξ q)
    (hsol : ∀ q : ℝ × ℝ, q.1 ∈ Ioo (0 : ℝ) 1 → fderiv ℝ ξ q (1, 0) +
      GLUB.chartA Φ StandardDisk.smulI (q, ξ q) (fderiv ℝ ξ q (0, 1)) +
      GLUB.chartB Φ StandardDisk.smulI (q, ξ q) = 0)
    {δ : ℝ × ℝ → Fin d → ℂ} (hδc : ContinuousOn δ triangleStrip)
    (hδd : ∀ q : ℝ × ℝ, q.1 ∈ Ioo (0 : ℝ) 1 → DifferentiableAt ℝ δ q)
    (hδr : ∀ q ∈ triangleStrip, q.1 = 0 ∨ q.1 = 1 → δ q ∈ realVectors d)
    (hend : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ q ∈ triangleStrip, (T ≤ |q.2| ∨
      cornerSize 0 (equivRealProdCLM.symm q) ≤ Real.exp (-(2 * π * T))) → ‖δ q‖ ≤ ε)
    (hlin : ∀ q : ℝ × ℝ, q.1 ∈ Ioo (0 : ℝ) 1 → fderiv ℝ δ q (1, 0) +
      GLUB.chartA Φ StandardDisk.smulI (q, ξ q) (fderiv ℝ δ q (0, 1)) +
      fderiv ℝ (fun w => GLUB.chartA Φ StandardDisk.smulI (q, w)) (ξ q) (δ q)
        (fderiv ℝ ξ q (0, 1)) +
      fderiv ℝ (fun w => GLUB.chartB Φ StandardDisk.smulI (q, w)) (ξ q) (δ q) = 0) :
    EqOn δ 0 triangleStrip := by
  obtain ⟨U', hU', hKU', hdisjU'⟩ := exists_disjoint_opens
    (fun k => (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
      (fun z hz => ((hχ k).continuousAt (hwO k hz)).comp_continuousWithinAt (hwc k z hz))) hdisj
  -- the compact set of tuples of lifted points
  set L₀ : Set (Fin d → ℂ) := {v | ∀ k, v k ∈ w k '' Metric.closedBall 0 1}
  have hL₀c : IsCompact L₀ := by
    simpa [L₀, Set.pi] using isCompact_univ_pi fun k =>
      (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (hwc k)
  have hL₀O : ∀ v ∈ L₀, ∀ k, v k ∈ O k := fun v hv k => (hwO k).image_subset (hv k)
  set pv : (Fin d → ℂ) → Fin d → S := fun v k => h k (v k)
  set φv : (Fin d → ℂ) → Fin d → OpenPartialHomeomorph S ℂ := fun v k => χ k (v k)
  set U : (Fin d → ℂ) → Fin d → Set S := fun v k => U' k ∩ (φv v k).source
  have hU : ∀ v k, IsOpen (U v k) := fun v k => (hU' k).inter (φv v k).open_source
  have hpvU : ∀ v ∈ L₀, ∀ k, pv v k ∈ U v k := fun v hv k => by
    obtain ⟨z, hz, he⟩ := hv k
    refine ⟨hKU' k ⟨z, hz, ?_⟩, ((hχ k).mem_source (hL₀O v hv k)).1⟩
    show h k (w k z) = h k (v k)
    rw [he]
  have hs : ∀ v k, U v k ⊆ (φv v k).source := fun v k q hq => hq.2
  have hatlas : ∀ v ∈ L₀, ∀ k, φv v k ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S := fun v hv k =>
    (hχ k).mem_maximalAtlas _ (hL₀O v hv k)
  choose! e he using fun v (hv : v ∈ L₀) => exists_boxCoordinates (hU v)
    (fun i j hij => (hdisjU' hij).mono inter_subset_left inter_subset_left) (hatlas v hv) (hs v)
  have he' := fun v hv p hp => (he v hv p hp).1
  have hre : ∀ q : ℝ × ℝ, (equivRealProdCLM.symm q).re = q.1 := StripDisc.re_equivRealProdCLM_symm
  set vq : ℝ × ℝ → Fin d → ℂ := fun q k => w k (stripMap (equivRealProdCLM.symm q))
  have hdisc : ∀ q ∈ triangleStrip,
      stripMap (equivRealProdCLM.symm q) ∈ Metric.closedBall (0 : ℂ) 1 := fun q hq =>
    mem_closedBall_zero_iff.2 (norm_stripMap_le (hre q ▸ hq.1.1.1) (hre q ▸ hq.1.1.2))
  have hvq : ∀ q ∈ triangleStrip, vq q ∈ L₀ := fun q hq k => mem_image_of_mem _ (hdisc q hq)
  have hvqc : ContinuousOn vq triangleStrip := continuousOn_pi.2 fun k => by
    refine (hwc k).comp (fun q hq => ?_) hdisc
    refine ((StripDisc.contDiffAt_stripMap (n := 0) ?_).continuousAt.comp
      equivRealProdCLM.symm.continuous.continuousAt).continuousWithinAt
    exact exp_pi_I_mul_add_I_ne_zero (by rw [hre]; exact hq.1.1.1) (by rw [hre]; exact hq.1.1.2)
  have hball : ∀ q ∈ triangleStrip, ∀ w : Fin d → ℂ, ‖w‖ ≤ r → (q, w) ∈ V := fun q hq w hw =>
    hΦ.subset_source ⟨hq, mem_ball_zero_iff.2 (hw.trans_lt hrρ)⟩
  have hΦat : ∀ q ∈ triangleStrip, ∀ w : Fin d → ℂ, ‖w‖ ≤ r →
      ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ Φ (q, w) := fun q hq w hw =>
    hΦ.contMDiffOn.contMDiffAt (hΦ.isOpen_source.mem_nhds (hball q hq w hw))
  have hpvc : ContinuousOn (fun v => mk (pv v)) L₀ :=
    mk.continuous.comp_continuousOn (continuousOn_pi.2 fun k v hv =>
      (((hχ k).continuousAt (hL₀O v hv k)).comp (f := fun v : Fin d → ℂ => v k)
        (continuous_apply k).continuousAt).continuousWithinAt)
  set H : (Fin d → ℂ) → (ℝ × ℝ) × (Fin d → ℂ) → Fin d → ℂ := fun v => e v ∘ Φ with hHdef
  have hH : ∀ q ∈ triangleStrip, ∀ w : Fin d → ℂ, ‖w‖ ≤ r → ∀ v ∈ L₀, Φ (q, w) = mk (pv v) →
      ContDiffAt ℝ ∞ (H v) (q, w) := fun q hq w hw v hv hP => by
    refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp _ ?_ (hΦat q hq w hw))
    rw [hP]
    exact (he v hv _ (hpvU v hv)).2.2
  have hHd : ∀ q ∈ triangleStrip, DifferentiableAt ℝ (H (vq q)) (q, ξ q) := fun q hq =>
    (hH q hq _ (hξr q hq) _ (hvq q hq) (hsec q hq)).differentiableAt (by simp)
  -- the coordinates at two nearby lifts agree
  have hHeq : ∀ v ∈ L₀, ∀ v₀ ∈ L₀, (∀ k, v k ∈ (φv v₀ k).target) →
      ∀ z, ContinuousAt Φ z → Φ z = mk (pv v) → H v =ᶠ[𝓝 z] H v₀ := by
    intro v hv v₀ hv₀ hnear z hzc hz
    have hsame : ∀ᶠ p in 𝓝 (pv v), ∀ k, p k ∈ U v k ∧ p k ∈ U v₀ k ∧
        φv v k (p k) = φv v₀ k (p k) := eventually_all.2 fun k => by
      refine ((continuous_apply (A := fun _ : Fin d => S) k).tendsto (pv v)).eventually
        (p := fun q => q ∈ U v k ∧ q ∈ U v₀ k ∧ φv v k q = φv v₀ k q) ?_
      filter_upwards [(hU v k).mem_nhds (hpvU v hv k), (hU v₀ k).mem_nhds
          ⟨(hpvU v hv k).1, ((hχ k).mem_source_of_mem_target (hL₀O v₀ hv₀ k) (hnear k)).1⟩,
        (hχ k).eventuallyEq_chart (hL₀O v₀ hv₀ k) (hL₀O v hv k) (hnear k)] with q h1 h2 h3
      exact ⟨h1, h2, h3⟩
    obtain ⟨Wp, hWp, hWo, hvW⟩ := mem_nhds_iff.1 hsame
    filter_upwards [hzc.eventually_mem ((isOpenMap_mk _ hWo).mem_nhds ⟨_, hvW, hz.symm⟩)]
      with y ⟨p, hp, hpe⟩
    have hp' := hWp hp
    simp only [hHdef, Function.comp_apply, ← hpe, he' v hv p fun k => (hp' k).1,
      he' v₀ hv₀ p fun k => (hp' k).2.1]
    exact funext fun k => (hp' k).2.2
  have hopen : ∀ q : ℝ × ℝ, q.1 ∈ Ioo (0 : ℝ) 1 → q ∈ triangleStrip := fun q hq =>
    ⟨⟨Ioo_subset_Icc_self hq, trivial⟩, fun h0 => by
      rw [mem_singleton_iff] at h0
      simp [h0] at hq⟩
  set η : ℝ × ℝ → Fin d → ℂ := fun q => fderiv ℝ (H (vq q)) (q, ξ q) (0, δ q) with hη
  -- the derivative along the fibre, bounded at the three ends
  set M' : ((ℝ × ℝ) × (Fin d → ℂ)) × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun z =>
    (fderiv ℝ (H z.2) z.1).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ))
  set Q : Set (((ℝ × ℝ) × (Fin d → ℂ)) × (Fin d → ℂ)) :=
    {z | z.1 ∈ triangleStrip ×ˢ Metric.closedBall 0 r ∧ z.2 ∈ L₀ ∧ Φ z.1 = mk (pv z.2)}
  have hM' : ContinuousOn M' Q := fun z₀ ⟨hz, hv₀, hP⟩ => by
    have hv₀t : ∀ᶠ v in 𝓝 z₀.2, ∀ k, v k ∈ (φv z₀.2 k).target := eventually_all.2 fun k =>
      (continuous_apply k).continuousAt.eventually_mem
        ((φv z₀.2 k).open_target.mem_nhds ((hχ k).mem_target _ (hL₀O _ hv₀ k)))
    have hfix : ContinuousAt (fun z : ((ℝ × ℝ) × (Fin d → ℂ)) × (Fin d → ℂ) =>
        (fderiv ℝ (H z₀.2) z.1).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ))) z₀ :=
      ((((hH z₀.1.1 hz.1 z₀.1.2 (mem_closedBall_zero_iff.1 hz.2) _ hv₀ hP).fderiv_right (m := 1)
        (WithTop.coe_le_coe.2 le_top)).continuousAt).comp (x := z₀)
          (f := Prod.fst) continuous_fst.continuousAt).clm_comp
          continuousAt_const
    refine hfix.continuousWithinAt.congr_of_eventuallyEq ?_ rfl
    filter_upwards [(continuous_snd.continuousWithinAt (s := Q) (x := z₀)).eventually hv₀t,
      self_mem_nhdsWithin] with z hzt hzQ
    simp only [M']
    rw [(hHeq _ hzQ.2.1 _ hv₀ hzt z.1
      (hΦat _ hzQ.1.1 _ (mem_closedBall_zero_iff.1 hzQ.1.2)).continuousAt hzQ.2.2).fderiv_eq]
  set M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun q => M' ((q, ξ q), vq q)
  have hM : ContinuousOn M triangleStrip :=
    hM'.comp ((continuousOn_id.prodMk hξc).prodMk hvqc) fun q hq =>
      ⟨⟨hq, mem_closedBall_zero_iff.2 (hξr q hq)⟩, hvq q hq, hsec q hq⟩
  have hηM : ∀ q, η q = M q (δ q) := fun q => rfl
  have hηc : ContinuousOn η triangleStrip := hM.clm_apply hδc
  have hMeq : ∀ q ∈ triangleStrip, ∀ q' ∈ triangleStrip,
      (∀ w, (q, w) ∈ V → Φ (q, w) = Φ (q', w)) →
        ((q', ξ q), vq q) ∈ Q ∧ M q = M' ((q', ξ q), vq q) := by
    intro q hq q' hq' h
    have hw := hball q hq _ (hξr q hq)
    have hP' : Φ (q', ξ q) = mk (pv (vq q)) := (h _ hw).symm.trans (hsec q hq)
    refine ⟨⟨⟨hq', mem_closedBall_zero_iff.2 (hξr q hq)⟩, hvq q hq, hP'⟩, ?_⟩
    have h1 := (hHd q hq).hasFDerivAt.comp (ξ q) (hasFDerivAt_prodMk_right q (ξ q))
    have h2 := ((hH q' hq' _ (hξr q hq) _ (hvq q hq) hP').differentiableAt
      (by simp)).hasFDerivAt.comp (ξ q) (hasFDerivAt_prodMk_right q' (ξ q))
    refine h1.unique (h2.congr_of_eventuallyEq ?_)
    have hc : ContinuousAt (fun w : Fin d → ℂ => ((q, w) : (ℝ × ℝ) × (Fin d → ℂ))) (ξ q) := by
      fun_prop
    filter_upwards [hc.eventually_mem (hΦ.isOpen_source.mem_nhds hw)] with w hw
    simp only [Function.comp_apply, hHdef, h w hw]
  have hR0 := hΦ.time_nonneg
  set T₀ : ℝ := R + 1
  set cp : ℝ → ℝ × ℝ := fun s => equivRealProdCLM (cornerInv 0 ⟨s, -T₀⟩)
  have hwne : ∀ s : ℝ, cexp (-(π * I * (⟨s, -T₀⟩ : ℂ))) ≠ 1 := fun s h => by
    have := congrArg norm h
    rw [norm_exp, norm_one, Real.exp_eq_one_iff] at this
    simp at this
    nlinarith [Real.pi_pos, this, hR0]
  have hcp : ∀ s ∈ Icc (0 : ℝ) 1, cp s ∈ triangleStrip ∧ cornerCoord (cp s) = (s, -T₀) := by
    intro s hs
    have hexp := cornerExp_cornerInv (c := 0) (hwne s)
    refine ⟨⟨⟨(re_cornerInv (c := 0) (w := ⟨s, -T₀⟩) hs).1, trivial⟩, fun h0 => ?_⟩, ?_⟩
    · rw [mem_singleton_iff] at h0
      have h1 : cornerInv 0 (⟨s, -T₀⟩ : ℂ) = 0 :=
        equivRealProdCLM.injective (by simpa [cp] using h0)
      rw [h1, cornerExp] at hexp
      simp at hexp
      exact exp_ne_zero _ (by linear_combination hexp)
    · have hlog : log (cornerExp 0 (cornerInv 0 (⟨s, -T₀⟩ : ℂ)) - 1) =
          -(π * I * (⟨s, -T₀⟩ : ℂ)) + π * I := by
        rw [hexp, sub_sub_cancel_left,
          show -cexp (-(π * I * (⟨s, -T₀⟩ : ℂ))) =
            cexp (-(π * I * (⟨s, -T₀⟩ : ℂ)) + π * I) by
              rw [exp_add, exp_pi_mul_I, mul_neg, mul_one],
          log_exp]
        · simp; nlinarith [Real.pi_pos, hs.2]
        · simp; nlinarith [Real.pi_pos, hs.1]
      show holoMap (cornerMap 0) (cp s) = _
      simp only [holoMap, cp, ContinuousLinearEquiv.symm_apply_apply]
      rw [cornerMap, hlog, show (1 : ℂ) + I / π * (-(π * I * (⟨s, -T₀⟩ : ℂ)) + π * I) =
          (⟨s, -T₀⟩ : ℂ) by
        field_simp
        linear_combination (1 - (⟨s, -T₀⟩ : ℂ)) * I_mul_I]
      rfl
  have hcpc : ContinuousOn cp (Icc 0 1) := by
    refine equivRealProdCLM.continuous.comp_continuousOn (continuousOn_cornerInv.comp ?_
      fun s hs => ⟨hs, hwne s⟩)
    exact (show Continuous fun s : ℝ => (s : ℂ) + (-T₀ : ℝ) * I by fun_prop).continuousOn.congr
      fun s _ => Complex.ext (by simp) (by simp)
  have hend₀ : ∀ t : ℝ, t ≠ 0 → ∀ s ∈ Icc (0 : ℝ) 1, ((s, t) : ℝ × ℝ) ∈ triangleStrip :=
    fun t ht s hs => ⟨⟨hs, trivial⟩, fun h0 => by
      rw [mem_singleton_iff] at h0
      exact ht (congrArg Prod.snd h0)⟩
  obtain ⟨C, hC⟩ : ∃ C, ∀ q ∈ triangleStrip, (T₀ ≤ |q.2| ∨ (cornerCoord q).2 ≤ -T₀) →
      (cornerCoord q).1 ∈ Icc (0 : ℝ) 1 → ‖M q‖ ≤ C := by
    have hb : ∀ f : ℝ → ℝ × ℝ, ContinuousOn f (Icc 0 1) → MapsTo f (Icc 0 1) triangleStrip →
        ∃ C, ∀ s ∈ Icc (0 : ℝ) 1, ∀ w v, ((f s, w), v) ∈ Q → ‖M' ((f s, w), v)‖ ≤ C := by
      intro f hf hm
      set A : Set ((ℝ × ℝ) × (Fin d → ℂ)) :=
        (f '' Icc 0 1) ×ˢ Metric.closedBall (0 : Fin d → ℂ) r
      have hsub : A ⊆ triangleStrip ×ˢ Metric.closedBall 0 r := prod_mono hm.image_subset subset_rfl
      have hcpt : IsCompact (A ×ˢ L₀) :=
        ((isCompact_Icc.image_of_continuousOn hf).prod (isCompact_closedBall _ _)).prod hL₀c
      have hΦc : ContinuousOn Φ A :=
        hΦ.contMDiffOn.continuousOn.mono fun z hz =>
          hball z.1 (hsub hz).1 z.2 (mem_closedBall_zero_iff.1 hz.2)
      have hcl : IsClosed {z ∈ A ×ˢ L₀ | Φ z.1 = mk (pv z.2)} :=
        hcpt.isClosed.isClosed_eq (hΦc.comp continuousOn_fst fun z hz => hz.1)
          (hpvc.comp continuousOn_snd fun z hz => hz.2)
      obtain ⟨C, hC⟩ := (hcpt.of_isClosed_subset hcl fun z hz => hz.1).exists_bound_of_continuousOn
        (hM'.mono fun z hz => ⟨hsub hz.1.1, hz.1.2, hz.2⟩)
      exact ⟨C, fun s hs w v hw => hC _ ⟨⟨⟨mem_image_of_mem _ hs, hw.1.2⟩, hw.2.1⟩, hw.2.2⟩⟩
    have hT : T₀ ≠ 0 := by linarith
    obtain ⟨C₁, h₁⟩ := hb (fun s => (s, T₀)) (by fun_prop) (hend₀ _ hT)
    obtain ⟨C₂, h₂⟩ := hb (fun s => (s, -T₀)) (by fun_prop) (hend₀ _ (neg_ne_zero.2 hT))
    obtain ⟨C₃, h₃⟩ := hb cp hcpc fun s hs => (hcp s hs).1
    refine ⟨max C₁ (max C₂ C₃), fun q hq h hc1 => ?_⟩
    rcases h with h | h
    · rcases le_abs.1 h with h | h
      · obtain ⟨hQ, heq⟩ := hMeq q hq (q.1, T₀) (hend₀ _ hT _ hq.1.1) fun w hw =>
          (hΦ.static_pos (q, w) T₀ hw (by linarith) (by linarith)).2
        exact heq ▸ (h₁ _ hq.1.1 _ _ hQ).trans (le_max_left _ _)
      · obtain ⟨hQ, heq⟩ := hMeq q hq (q.1, -T₀) (hend₀ _ (neg_ne_zero.2 hT) _ hq.1.1)
          fun w hw => (hΦ.static_neg (q, w) (-T₀) hw (by linarith) (by linarith)).2
        exact heq ▸ (h₂ _ hq.1.1 _ _ hQ).trans (le_max_of_le_right (le_max_left _ _))
    · obtain ⟨hm', he''⟩ := hcp _ hc1
      obtain ⟨hQ, heq⟩ := hMeq q hq _ hm' fun w hw =>
        (hΦ.static_corner (q, w) _ hw hq hm' (by linarith)
          (by rw [he'']; linarith) (by rw [he''])).2
      exact heq ▸ (h₃ _ hc1 _ _ hQ).trans (le_max_of_le_right (le_max_right _ _))
  -- the three limits
  have hcoord : ∀ q ∈ triangleStrip, (cornerCoord q).1 ∈ Icc (0 : ℝ) 1 := fun q hq =>
    re_cornerMap_mem (c := 0) (z := equivRealProdCLM.symm q) (hre q ▸ hq.1.1)
  have hlim : ∀ {l : Filter ℂ},
      (∀ᶠ w in l, equivRealProdCLM w ∈ triangleStrip) →
      (∀ T : ℝ, ∀ᶠ w in l, T ≤ |(equivRealProdCLM w).2| ∨
        ((cornerCoord (equivRealProdCLM w)).2 ≤ -T ∧
          cornerSize 0 w ≤ Real.exp (-(2 * π * T)))) →
      ∀ k, Tendsto (fun w => η (equivRealProdCLM w) k) l (𝓝 0) := by
    intro l hmem hdeep k
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hε' : 0 < ε / 2 / (|C| + 1) := by positivity
    obtain ⟨T, hT⟩ := hend _ hε'
    filter_upwards [hmem, hdeep (max T T₀)] with w hw hd
    have hmono : Real.exp (-(2 * π * max T T₀)) ≤ Real.exp (-(2 * π * T)) :=
      Real.exp_le_exp.2 (by nlinarith [Real.pi_pos, le_max_left T T₀])
    have h1 : ‖δ (equivRealProdCLM w)‖ ≤ ε / 2 / (|C| + 1) := hT _ hw (hd.imp
      (le_max_left _ _).trans fun h => by
        rw [ContinuousLinearEquiv.symm_apply_apply]; exact h.2.trans hmono)
    have h2 : ‖M (equivRealProdCLM w)‖ ≤ |C| + 1 :=
      (hC _ hw (hd.imp (le_max_right _ _).trans fun h =>
        h.1.trans (neg_le_neg (le_max_right _ _))) (hcoord _ hw)).trans
        (by linarith [le_abs_self C])
    rw [dist_zero_right]
    refine (norm_le_pi_norm (η (equivRealProdCLM w)) k).trans_lt ?_
    rw [hηM]
    refine ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul h2 h1 (norm_nonneg _)
      (by positivity))).trans_lt ?_
    rw [mul_div_cancel₀ _ (by positivity)]
    linarith
  have hstrip : ∀ w : ℂ, w.re ∈ Icc (0 : ℝ) 1 → w ≠ 0 → equivRealProdCLM w ∈ triangleStrip :=
    fun w hw h0 => ⟨⟨hw, trivial⟩, fun h => h0 (equivRealProdCLM.injective (by simpa using h))⟩
  have hbot : ∀ k, Tendsto (fun w => η (equivRealProdCLM w) k)
      (comap im atBot ⊓ 𝓟 {w | w.re ∈ Icc (0 : ℝ) 1}) (𝓝 0) := by
    have hev : ∀ T : ℝ, ∀ᶠ w in comap im atBot ⊓ 𝓟 {w | w.re ∈ Icc (0 : ℝ) 1}, w.im ≤ T :=
      fun T => (tendsto_comap.mono_left inf_le_left).eventually (eventually_le_atBot T)
    refine hlim ?_ fun T => (hev (-T)).mono fun w hw => Or.inl ?_
    · filter_upwards [hev (-1), mem_inf_of_right (mem_principal_self _)] with w hw hw'
      exact hstrip w hw' fun h => by simp [h] at hw; linarith
    · exact (by linarith : T ≤ -w.im).trans (neg_le_abs _)
  have htop : ∀ k, Tendsto (fun w => η (equivRealProdCLM w) k)
      (comap im atTop ⊓ 𝓟 {w | w.re ∈ Icc (0 : ℝ) 1}) (𝓝 0) := by
    have hev : ∀ T : ℝ, ∀ᶠ w in comap im atTop ⊓ 𝓟 {w | w.re ∈ Icc (0 : ℝ) 1}, T ≤ w.im :=
      fun T => (tendsto_comap.mono_left inf_le_left).eventually (eventually_ge_atTop T)
    refine hlim ?_ fun T => (hev T).mono fun w hw => Or.inl (hw.trans (le_abs_self _))
    filter_upwards [hev 1, mem_inf_of_right (mem_principal_self _)] with w hw hw'
    exact hstrip w hw' fun h => by simp [h] at hw; linarith
  have hnear : ∀ k, Tendsto (fun w => η (equivRealProdCLM w) k)
      (𝓝[{w | w.re ∈ Icc (0 : ℝ) 1} \ {0}] 0) (𝓝 0) := by
    refine hlim (eventually_nhdsWithin_of_forall fun w hw => hstrip w hw.1 hw.2) fun T => ?_
    have hc0 : ContinuousAt (fun w => ‖cornerExp 0 w - 1‖) 0 := by
      unfold cornerExp; fun_prop
    have hsmall : ∀ᶠ w in 𝓝[{w | w.re ∈ Icc (0 : ℝ) 1} \ {0}] 0,
        ‖cornerExp 0 w - 1‖ ∈ Ioo (0 : ℝ) (Real.exp (-(π * T))) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hc0.eventually_lt_const
        (u := Real.exp (-(π * T))) (by simp [cornerExp, Real.exp_pos]))] with w hw hlt
      refine ⟨norm_pos_iff.2 fun h => hw.2 ?_, hlt⟩
      rw [mem_singleton_iff]
      simpa using (cornerSize_eq_zero_iff (c := 0) hw.1).1 (by simp [cornerSize, h])
    filter_upwards [hsmall] with w hw
    refine Or.inr ⟨?_, ?_⟩
    · show (holoMap (cornerMap 0) (equivRealProdCLM w)).2 ≤ -T
      simp only [holoMap, ContinuousLinearEquiv.symm_apply_apply]
      simp only [equivRealProdCLM_apply, im_cornerMap]
      rw [div_le_iff₀ Real.pi_pos]
      have := Real.log_le_log hw.1 hw.2.le
      rw [Real.log_exp] at this
      linarith
    · rw [cornerSize, normSq_eq_norm_sq, show -(2 * π * T) = -(π * T) + -(π * T) by ring,
        Real.exp_add, ← sq]
      exact pow_le_pow_left₀ hw.1.le hw.2.le 2
  -- holomorphic inside
  have hdiff : ∀ k, DifferentiableOn ℂ (fun w => η (equivRealProdCLM w) k)
      {w | w.re ∈ Ioo (0 : ℝ) 1} := by
    intro k z hz
    set q : ℝ × ℝ := equivRealProdCLM z
    have hq : q.1 ∈ Ioo (0 : ℝ) 1 := hz
    have hqs := hopen q hq
    have hbox : IsOpen (SymmetricProductSpace.mk '' {p : Fin d → S | ∀ j, p j ∈ U (vq q) j}) := by
      refine isOpenMap_mk _ ?_
      simpa [Set.pi] using isOpen_set_pi (s := fun j => U (vq q) j) finite_univ
        fun j _ => hU (vq q) j
    have hbx : Φ (q, ξ q) ∈ SymmetricProductSpace.mk '' {p : Fin d → S | ∀ j, p j ∈ U (vq q) j} :=
      ⟨pv (vq q), hpvU _ (hvq q hqs), (hsec q hqs).symm⟩
    obtain ⟨hd1, hd2⟩ := dbar_variation (e := e (vq q)) hΦ.isOpen_source hΦ.contMDiffOn
      hΦ.isInvertible (hball q hqs _ (hξr q hqs)) hq
      (eventually_of_mem (hbox.mem_nhds hbx)
        fun r ⟨p, hp, hpr⟩ => hpr ▸ (he _ (hvq q hqs) p hp).2.1)
      (by rw [hsec q hqs]; exact (he _ (hvq q hqs) _ (hpvU _ (hvq q hqs))).2.2)
      (hξd q hq) (hsol q hq) (hδd q hq) (hlin q hq)
    have hloc : η =ᶠ[𝓝 q] fun y => fderiv ℝ (H (vq q)) (y, ξ y) (0, δ y) := by
      have ho : ∀ᶠ y : ℝ × ℝ in 𝓝 q, y.1 ∈ Ioo (0 : ℝ) 1 :=
        continuous_fst.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hq)
      have hc : ContinuousAt vq q := hvqc.continuousAt
        (mem_of_superset ho fun y hy => hopen y hy)
      filter_upwards [ho, hc.eventually (p := fun v => ∀ j, v j ∈ (φv (vq q) j).target)
        (eventually_all.2 fun j => (continuous_apply j).continuousAt.eventually_mem
          ((φv (vq q) j).open_target.mem_nhds ((hχ j).mem_target _ (hL₀O _ (hvq q hqs) j))))]
        with y hy hyt
      simp only [hη]
      rw [(hHeq _ (hvq y (hopen y hy)) _ (hvq q hqs) hyt (y, ξ y)
        (hΦat _ (hopen y hy) _ (hξr y (hopen y hy))).continuousAt
        (hsec y (hopen y hy))).fderiv_eq]
    have hk := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℂ) k).hasFDerivAt.comp q
      (hd1.hasFDerivAt.congr_of_eventuallyEq hloc)).comp z equivRealProdCLM.hasFDerivAt
    refine (differentiableAt_complex_iff_differentiableAt_real.2
      ⟨hk.differentiableAt, ?_⟩).differentiableWithinAt
    have h := congrFun hd2 k
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h
    rw [hk.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      equivRealProdCLM_apply, I_re, I_im, one_re, one_im, smul_eq_mul,
      ContinuousLinearMap.proj_apply]
    linear_combination (-I) * h +
      fderiv ℝ (fun y => fderiv ℝ (H (vq q)) (y, ξ y) (0, δ y)) q (0, 1) k * I_mul_I
  -- tangent to the sides
  have hside : ∀ {ψ : Fin d → Circle → S} (hψ : IsCurveFamily ψ) {π₀ : Equiv.Perm (Fin d)}
      {σ : Fin d → Circle} {L : Fin d → ℝ} {t : ℝ} {q : ℝ × ℝ},
      q ∈ triangleStrip → (q.1 = 0 ∨ q.1 = 1) →
      stripMap (equivRealProdCLM.symm q) = exp (t * I) →
      (∀ k, ψ (π₀ k) (σ k) = h k (w k (exp (t * I)))) →
      (∀ ξ ∈ Metric.ball (0 : Fin d → ℂ) ρ, ξ ∈ realVectors d →
        Φ (q, ξ) ∈ torus fun k => range (ψ k)) →
      (∀ k, turn (chartVelocity (χ k (w k (exp (t * I)))) (ψ (π₀ k)) (σ k)) =
        exp ((2 * L k : ℝ) * I)) →
      ∀ k, ∃ r : ℝ, η q k = r * exp (L k * I) := by
    intro ψ hψ π₀ σ L t q hq hq01 hqt hσ hedge hL k
    have hσU : ∀ k, ψ (π₀ k) (σ k) ∈ U (vq q) k := fun k => by
      rw [hσ k, ← hqt]; exact hpvU _ (hvq q hq) k
    have hev : ∀ᶠ t : ℝ in 𝓝 0, Φ (q, ξ q + t • δ q) ∈ torus fun k => range (ψ k) := by
      have hsmall : ∀ᶠ t : ℝ in 𝓝 0, ξ q + t • δ q ∈ Metric.ball (0 : Fin d → ℂ) ρ :=
        ContinuousAt.eventually_mem (by fun_prop)
          (Metric.isOpen_ball.mem_nhds (by simpa using (hξr q hq).trans_lt hrρ))
      filter_upwards [hsmall] with t ht
      exact hedge _ ht fun j => by
        simp [show (δ q j).im = 0 from hδr q hq hq01 j,
          show (ξ q j).im = 0 from hξe q hq hq01 j]
    obtain ⟨r₁, hr⟩ := exists_smul_variation_edge (v := δ q) (hU _) (hatlas _ (hvq q hq)) (hs _)
      (he' _ (hvq q hq)) hψ hσU
      (hΦat q hq _ (hξr q hq)).continuousAt
      ((hsec q hq).trans (congrArg _ (funext fun k => by rw [hσ k, hqt]))) (hHd q hq) hev k
    set c := chartVelocity (χ k (vq q k)) (ψ (π₀ k)) (σ k)
    obtain ⟨r', hr'⟩ : ∃ r' : ℝ, c = r' * exp (L k * I) := by
      have h : (c / ‖c‖) ^ 2 = exp (L k * I) ^ 2 := by
        rw [← exp_nat_mul]
        refine ((by simpa only [c, vq, hqt] using hL k : turn c = _)).trans ?_
        push_cast
        ring_nf
      have hw0 : c ≠ 0 := fun h0 =>
        pow_ne_zero 2 (exp_ne_zero _) (h.symm.trans (by simp [h0]))
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
      · exact ⟨‖c‖, by rw [← h, mul_div_cancel₀]; simpa using hw0⟩
      · refine ⟨-‖c‖, ?_⟩
        rw [ofReal_neg, neg_mul, ← mul_neg, ← h, mul_div_cancel₀]
        simpa using hw0
    exact ⟨r₁ * r', by rw [hη]; simp only [hHdef]; rw [hr, hr']; push_cast; ring⟩
  have hcirc : ∀ t : ℝ, ‖exp (t * I)‖ = 1 := norm_exp_ofReal_mul_I
  have hedgept : ∀ {t : ℝ}, exp (t * I) ≠ -I → exp (t * I) ≠ I → exp (t * I) ≠ -1 →
      equivRealProdCLM (stripInv (exp (t * I))) ∈ triangleStrip ∧
        stripMap (equivRealProdCLM.symm (equivRealProdCLM (stripInv (exp (t * I))))) =
          exp (t * I) := fun {t} h1 h2 h3 => by
    have hz := stripMap_stripInv_of_ne (hcirc t).le h1 h2
    refine ⟨hstrip _ (re_stripInv_mem (hcirc t).le h1 h2) fun h => h3 ?_,
      by rw [ContinuousLinearEquiv.symm_apply_apply]; exact hz⟩
    rw [← hz, h, stripMap_zero_eq]
  have key : ∀ k, EqOn (fun w => η (equivRealProdCLM w) k) 0
      ({w | w.re ∈ Icc (0 : ℝ) 1} \ {0}) := by
    intro k
    refine eqOn_zero_of_tangent_strip
      (((continuous_apply k).comp_continuousOn hηc).comp equivRealProdCLM.continuous.continuousOn
        fun w hw => hstrip w hw.1 hw.2) (hdiff k) (hbot k) (htop k) (hnear k) (hLac k) (hLcc k)
      (hLbc k) (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_) (hmx k) (hmy k) (hmv k) (hm k)
    all_goals
      have hpi := Real.pi_pos
    · have hre' : 0 < (exp (t * I)).re := by
        rw [exp_ofReal_mul_I_re]; exact Real.cos_pos_of_mem_Ioo ht
      obtain ⟨hq, hqt⟩ := hedgept (t := t) (fun h => by simp [h] at hre')
        (fun h => by simp [h] at hre') (fun h => by simp [h] at hre'; linarith)
      have h1 := re_stripInv_eq_one (hcirc t) hre'
      refine hside hα hq (Or.inr h1) hqt (hσa t (Ioo_subset_Icc_self ht)) (fun ξ hξ hξr => ?_)
        (hLa t (Ioo_subset_Icc_self ht)) k
      rw [show equivRealProdCLM (stripInv (exp (t * I))) = (_, (stripInv (exp (t * I))).im) from
        Prod.ext h1 rfl]
      exact (hΦ.edge_one _ ξ hξ).2 hξr
    · have him' : 0 < (exp (t * I)).im := by
        rw [exp_ofReal_mul_I_im]
        exact Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) ht.2
      have hre' : (exp (t * I)).re < 0 := by
        rw [exp_ofReal_mul_I_re]
        exact Real.cos_neg_of_pi_div_two_lt_of_lt ht.1 (by linarith [ht.2])
      obtain ⟨hq, hqt⟩ := hedgept (t := t) (fun h => by simp [h] at hre')
        (fun h => by simp [h] at hre') (fun h => by simp [h] at him')
      have h1 := re_stripInv_eq_zero (hcirc t) hre'
      have h2 : 0 < (stripInv (exp (t * I))).im := by
        rw [← im_stripMap_pos_iff (by rw [h1]; simp),
          stripMap_stripInv_of_ne (hcirc t).le (fun h => by simp [h] at hre')
            (fun h => by simp [h] at hre')]
        exact him'
      refine hside hγ hq (Or.inl h1) hqt (hσc t (Ioo_subset_Icc_self ht)) (fun ξ hξ hξr => ?_)
        (hLc t (Ioo_subset_Icc_self ht)) k
      rw [show equivRealProdCLM (stripInv (exp (t * I))) = (_, (stripInv (exp (t * I))).im) from
        Prod.ext h1 rfl]
      exact (hΦ.edge_upper _ h2 ξ hξ).2 hξr
    · have him' : (exp (t * I)).im < 0 := by
        rw [exp_ofReal_mul_I_im, show t = t - 2 * π + 2 * π by ring, Real.sin_add_two_pi]
        exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [ht.2]) (by linarith [ht.1])
      have hre' : (exp (t * I)).re < 0 := by
        rw [exp_ofReal_mul_I_re]
        exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [ht.1]) (by linarith [ht.2])
      obtain ⟨hq, hqt⟩ := hedgept (t := t) (fun h => by simp [h] at hre')
        (fun h => by simp [h] at hre') (fun h => by simp [h] at him')
      have h1 := re_stripInv_eq_zero (hcirc t) hre'
      have h2 : (stripInv (exp (t * I))).im < 0 := by
        rw [← im_stripMap_neg_iff (by rw [h1]; simp),
          stripMap_stripInv_of_ne (hcirc t).le (fun h => by simp [h] at hre')
            (fun h => by simp [h] at hre')]
        exact him'
      refine hside hβ hq (Or.inl h1) hqt (hσb t (Ioo_subset_Icc_self ht)) (fun ξ hξ hξr => ?_)
        (hLb t (Ioo_subset_Icc_self ht)) k
      rw [show equivRealProdCLM (stripInv (exp (t * I))) = (_, (stripInv (exp (t * I))).im) from
        Prod.ext h1 rfl]
      exact (hΦ.edge_lower _ h2 ξ hξ).2 hξr
  intro q hq
  refine eq_zero_of_variation_eq_zero (hU _) (hatlas _ (hvq q hq)) (hs _) (he' _ (hvq q hq))
    (hpvU _ (hvq q hq))
    ((hΦat q hq _ (hξr q hq)).mdifferentiableAt (by simp))
    (hΦ.isInvertible _ (hball q hq _ (hξr q hq))) (hsec q hq) (hHd q hq) (funext fun k => ?_)
  have h := key k (x := equivRealProdCLM.symm q) ⟨by rw [mem_ofPred_eq, hre]; exact hq.1.1,
    fun h => hq.2 (by
      rw [mem_singleton_iff] at h
      exact equivRealProdCLM.symm.injective (h.trans (map_zero _).symm))⟩
  simpa [hη] using h

end FloerAnalysis
