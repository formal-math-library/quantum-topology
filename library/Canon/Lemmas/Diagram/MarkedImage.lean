/-
The image of a marked diagram on a surface is a link diagram given by its image.
-/
import Canon.Diagram.Marked
import Canon.Lemmas.Diagram.SurfaceDoublePoints
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.SurfaceDiagram.Basic
import Canon.Lemmas.SurfaceDiagram.LocalModels
import Canon.Lemmas.SurfaceDiagram.PlaneChart
import Canon.Skein.SurfaceDiagram
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Order.Compact

/-!
# From parametrised marked diagrams to link diagrams given by their image

The library has two forms of a link diagram on a surface with marked corners at each vertex:
`Diagram.MarkedDiagram`, a family of parametrised closed curves in general position with marks
at the parameters of the vertices, and `Skein.SurfaceDiagram`, a compact subset which is locally
an arc or a transverse crossing with a marked pair of opposite corners (or the end of an arc on
the boundary).  This file shows that the union of the curves of a marked diagram on a Hausdorff
surface is a link diagram in the second sense, with the vertices as crossings and with the
corner marked by the marked diagram and its opposite corner as the marked pair
(`Diagram.MarkedDiagram.exists_surfaceDiagram`).

The proof builds, at a vertex, smooth local coordinates in which the two branches are the two
coordinate axes, parametrised by the parameters of the curves (inverse function theorem), and
shows by compactness that near the vertex the diagram consists of these two branches only.
-/

open Set Function
open scoped Topology ContDiff Manifold

namespace Diagram

/-! ### Local coordinates of the plane adapted to two transversal curves -/

/-- The norm of a vector of the plane is at most the sum of the absolute values of its
coordinates. -/
theorem norm_vec2_le (x y : ℝ) : ‖(!₂[x, y] : EuclideanSpace ℝ (Fin 2))‖ ≤ |x| + |y| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [Real.sqrt_le_left (by positivity)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [abs_nonneg x, abs_nonneg y, sq_abs x, sq_abs y]

/-- **Local coordinates adapted to two transversal branches.**  Let `α` and `β` be smooth curves
in the plane, defined near `0`, with linearly independent velocities at `0`.  Then there are
smooth local coordinates `ψ` of the plane in which the point `α x + β y` has the coordinates
`(x, y)`, for all small `x` and `y`. -/
theorem exists_chart_of_transversal {α β : ℝ → EuclideanSpace ℝ (Fin 2)} {ε : ℝ} (hε : 0 < ε)
    (hα : ContDiffOn ℝ ∞ α (Ioo (-ε) ε)) (hβ : ContDiffOn ℝ ∞ β (Ioo (-ε) ε))
    (hli : LinearIndependent ℝ ![deriv α 0, deriv β 0]) :
    ∃ (ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))) (δ : ℝ),
      0 < δ ∧ δ ≤ ε ∧ ContDiffOn ℝ ∞ ψ ψ.source ∧ ContDiffOn ℝ ∞ ψ.symm ψ.target ∧
      ∀ x y : ℝ, |x| < δ → |y| < δ → α x + β y ∈ ψ.source ∧ ψ (α x + β y) = !₂[x, y] := by
  classical
  let P := EuclideanSpace ℝ (Fin 2)
  let g : P → P := fun u => α (u 0) + β (u 1)
  let U : Set P := {u | u 0 ∈ Ioo (-ε) ε ∧ u 1 ∈ Ioo (-ε) ε}
  have hp : ∀ i : Fin 2, ContDiff ℝ ∞ fun u : P => u i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hU : IsOpen U :=
    (isOpen_Ioo.preimage (hp 0).continuous).inter (isOpen_Ioo.preimage (hp 1).continuous)
  have h0U : (0 : P) ∈ U := by
    refine ⟨?_, ?_⟩ <;> simp [hε]
  have hg : ContDiffOn ℝ ∞ g U :=
    (hα.comp (hp 0).contDiffOn fun u hu => hu.1).add (hβ.comp (hp 1).contDiffOn fun u hu => hu.2)
  have hmem : Ioo (-ε) ε ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds (by simp [hε])
  have hα' : HasDerivAt α (deriv α 0) 0 :=
    ((hα.contDiffAt hmem).differentiableAt (by simp)).hasDerivAt
  have hβ' : HasDerivAt β (deriv β 0) 0 :=
    ((hβ.contDiffAt hmem).differentiableAt (by simp)).hasDerivAt
  have hgd : HasFDerivAt g
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv α 0)).comp
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv β 0)).comp
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) 0 := by
    have h1 : HasFDerivAt (fun u : P => α (u 0))
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv α 0)).comp
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) 0 :=
      HasFDerivAt.comp (0 : P) (g := α) (f := fun u : P => u 0) hα'.hasFDerivAt
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
    have h2 : HasFDerivAt (fun u : P => β (u 1))
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv β 0)).comp
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) 0 :=
      HasFDerivAt.comp (0 : P) (g := β) (f := fun u : P => u 1) hβ'.hasFDerivAt
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
    exact h1.add h2
  have hinj : Injective (fderiv ℝ g 0) := by
    rw [hgd.fderiv, injective_iff_map_eq_zero]
    intro u hu
    have h3 : u 0 • deriv α 0 + u 1 • deriv β 0 = 0 := by
      have h := hu
      simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.smulRight_apply, one_apply_eq_self] at h
      exact h
    obtain ⟨h4, h5⟩ := LinearIndependent.pair_iff.1 hli (u 0) (u 1) h3
    ext i
    fin_cases i
    · simpa using h4
    · simpa using h5
  obtain ⟨q, -, L, Θ, V, hV, h0V, -, hΘ, hΘ', hΘg⟩ :=
    Manifold.exists_straightening (n := ∞) (by simp) hU h0U hg hinj
  let A : P →ₗ[ℝ] P := (L : (P × q) →ₗ[ℝ] P) ∘ₗ LinearMap.inl ℝ P q
  have hA : Injective A := fun u v huv => by
    have := L.injective huv
    simpa using this
  let Ae : P ≃L[ℝ] P := (LinearEquiv.ofInjectiveEndo A hA).toContinuousLinearEquiv
  have hAe : ∀ u, Ae u = L (u, 0) := fun u => rfl
  let ψ : OpenPartialHomeomorph P P := Θ.trans Ae.symm.toHomeomorph.toOpenPartialHomeomorph
  have hψs : ψ.source = Θ.source := by simp [ψ]
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hV 0 h0V
  refine ⟨ψ, min (r / 2) ε, lt_min (by positivity) hε, min_le_right _ _, ?_, ?_, ?_⟩
  · rw [hψs]
    exact Ae.symm.contDiff.comp_contDiffOn hΘ
  · have h1 : ψ.target = Ae ⁻¹' Θ.target := by
      ext z
      simp [ψ]
    rw [h1]
    exact hΘ'.comp Ae.contDiff.contDiffOn fun z hz => hz
  · intro x y hx hy
    have hu : (!₂[x, y] : P) ∈ V := by
      apply hrV
      rw [Metric.mem_ball, dist_zero_right]
      have h1 := norm_vec2_le x y
      have h2 := lt_of_lt_of_le hx (min_le_left _ _)
      have h3 := lt_of_lt_of_le hy (min_le_left _ _)
      linarith
    obtain ⟨h1, h2⟩ := hΘg _ hu
    have h3 : g !₂[x, y] = α x + β y := by simp [g]
    rw [h3] at h1 h2
    refine ⟨hψs ▸ h1, ?_⟩
    show Ae.symm (Θ (α x + β y)) = !₂[x, y]
    rw [h2, ← hAe, Ae.symm_apply_apply]


/-! ### Curves on a manifold read in a chart -/

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- A smooth curve on a manifold, read in the chart around its point at the parameter `s` and
reparametrised by `τ ↦ s + σ * τ`, is a smooth curve in the model vector space for small `τ`,
and it stays in the domain of the chart. -/
theorem exists_contDiffOn_extChartAt_comp [IsManifold J ∞ F] {c : ℝ → F}
    (hc : ContMDiff 𝓘(ℝ, ℝ) J ∞ c) (s σ : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧
      ContDiffOn ℝ ∞ (fun τ => extChartAt J (c s) (c (s + σ * τ))) (Ioo (-ε) ε) ∧
      ∀ τ ∈ Ioo (-ε) ε, c (s + σ * τ) ∈ (chartAt H (c s)).source := by
  have hW : IsOpen (c ⁻¹' (chartAt H (c s)).source) :=
    (chartAt H (c s)).open_source.preimage hc.continuous
  have h1 : ContMDiffOn J 𝓘(ℝ, E) ∞ (extChartAt J (c s)) (chartAt H (c s)).source :=
    contMDiffOn_extChartAt
  have h2 : ContDiffOn ℝ ∞ (extChartAt J (c s) ∘ c) (c ⁻¹' (chartAt H (c s)).source) :=
    (h1.comp hc.contMDiffOn fun x hx => hx).contDiffOn
  have hA : ContDiff ℝ ∞ fun τ : ℝ => s + σ * τ := by fun_prop
  have hW' : IsOpen ((fun τ : ℝ => s + σ * τ) ⁻¹' (c ⁻¹' (chartAt H (c s)).source)) :=
    hW.preimage hA.continuous
  have h0 : (0 : ℝ) ∈ (fun τ : ℝ => s + σ * τ) ⁻¹' (c ⁻¹' (chartAt H (c s)).source) := by
    show c (s + σ * 0) ∈ (chartAt H (c s)).source
    rw [mul_zero, add_zero]
    exact mem_chart_source H (c s)
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hW' 0 h0
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hsub
  exact ⟨ε, hε, h2.comp hA.contDiffOn fun τ hτ => hsub hτ, fun τ hτ => hsub hτ⟩

/-- The velocity at `τ = 0` of the curve `τ ↦ c (s + σ * τ)` read in the chart around `c s`. -/
theorem deriv_extChartAt_comp {c : ℝ → F} (hc : ContMDiff 𝓘(ℝ, ℝ) J ∞ c) (s σ : ℝ) :
    deriv (fun τ => extChartAt J (c s) (c (s + σ * τ))) 0 =
      σ • (mfderiv 𝓘(ℝ, ℝ) J c s (1 : ℝ) : E) := by
  have h1 := (hasStrictDerivAt_extChartAt_comp
    ((hc.of_le (by simp)).contMDiffAt (x := s) : ContMDiffAt 𝓘(ℝ, ℝ) J 1 c s)).hasDerivAt
  have h2 : HasDerivAt (fun τ : ℝ => s + σ * τ) σ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul σ).const_add s
  have h3 : s + σ * 0 = s := by ring
  rw [← h3] at h1
  have h4 := HasDerivAt.scomp (0 : ℝ) h1 h2
  rw [h3] at h4
  exact h4.deriv

end Chart

end Diagram

namespace Skein.SurfaceDiagram

/-! ### Local models from adapted coordinates -/

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- The first coordinate of an interior point of a surface, read in the chart around it, is
positive. -/
theorem zero_lt_extChartAt_of_isInteriorPoint {p : F} (hp : (𝓡∂ 2).IsInteriorPoint p) :
    0 < extChartAt (𝓡∂ 2) p p 0 := by
  have h := hp
  rw [ModelWithCorners.IsInteriorPoint, interior_range_modelWithCornersEuclideanHalfSpace] at h
  exact h

/-- **Local coordinates of a surface adapted to two transversal branches.**  Let `p` be an
interior point of the surface `F`, and let `α` and `β` be smooth curves in the plane, defined
near `0`, with linearly independent velocities at `0`, where `α 0` is the point `p` read in the
chart around `p` and `β 0 = 0`.  Then there are smooth local coordinates `e` of `F` near `p` in
which the point that the chart around `p` sends to `α x + β y` has the coordinates `(x, y)`, for
all small `x` and `y`. -/
theorem exists_isSmoothChart_of_transversal [IsManifold (𝓡∂ 2) ∞ F] {p : F}
    (hp : (𝓡∂ 2).IsInteriorPoint p)
    {α β : ℝ → EuclideanSpace ℝ (Fin 2)} {ε : ℝ} (hε : 0 < ε)
    (hα : ContDiffOn ℝ ∞ α (Ioo (-ε) ε)) (hβ : ContDiffOn ℝ ∞ β (Ioo (-ε) ε))
    (hα0 : α 0 = extChartAt (𝓡∂ 2) p p) (hβ0 : β 0 = 0)
    (hli : LinearIndependent ℝ ![deriv α 0, deriv β 0]) :
    ∃ (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (δ : ℝ), 0 < δ ∧ δ ≤ ε ∧
      IsSmoothChart (𝓡 2) e ∧
      ∀ q ∈ (chartAt (EuclideanHalfSpace 2) p).source, ∀ x y : ℝ, |x| < δ → |y| < δ →
        extChartAt (𝓡∂ 2) p q = α x + β y → q ∈ e.source ∧ e q = !₂[x, y] := by
  obtain ⟨ψ, δ₀, hδ₀, hδ₀ε, hψ, hψ', hG⟩ := Diagram.exists_chart_of_transversal hε hα hβ hli
  have h0 : 0 < α 0 0 := by
    rw [hα0]
    exact zero_lt_extChartAt_of_isInteriorPoint hp
  have hmem : Ioo (-ε) ε ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds (by simp [hε])
  have hpc : Continuous fun u : EuclideanSpace ℝ (Fin 2) => u 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hcα : ContinuousAt (fun x => α x 0) 0 :=
    hpc.continuousAt.comp (hα.continuousOn.continuousAt hmem)
  have hcβ : ContinuousAt (fun y => β y 0) 0 :=
    hpc.continuousAt.comp (hβ.continuousOn.continuousAt hmem)
  obtain ⟨δ₁, hδ₁, hα1⟩ := Metric.continuousAt_iff.1 hcα (α 0 0 / 2) (by positivity)
  obtain ⟨δ₂, hδ₂, hβ1⟩ := Metric.continuousAt_iff.1 hcβ (α 0 0 / 2) (by positivity)
  let ψ₁ := ψ.restrOpen {x | 0 < x 0} isOpen_setOf_zero_lt_apply_zero
  have hs : ψ₁.source = ψ.source ∩ {x | 0 < x 0} := ψ.restrOpen_source _ _
  have h₁ : ψ₁.source ⊆ {x | 0 < x 0} := hs ▸ inter_subset_right
  have hψ₁ : ContDiffOn ℝ ∞ ψ₁ ψ₁.source := hψ.mono (hs ▸ inter_subset_left)
  have hψ₁' : ContDiffOn ℝ ∞ ψ₁.symm ψ₁.target := by
    refine hψ'.mono fun y hy => ?_
    have : y ∈ (ψ.toPartialEquiv.restr {x | 0 < x 0}).target := hy
    rw [PartialEquiv.restr_target] at this
    exact this.1
  have hc : IsSmoothChart (𝓡∂ 2) (chartAt (EuclideanHalfSpace 2) p) :=
    ⟨contMDiffOn_chart, contMDiffOn_chart_symm⟩
  refine ⟨chartAt (EuclideanHalfSpace 2) p ≫ₕ halfPlaneChart ψ₁ h₁, min δ₀ (min δ₁ δ₂),
    lt_min hδ₀ (lt_min hδ₁ hδ₂), (min_le_left _ _).trans hδ₀ε,
    hc.trans (contMDiffOn_halfPlaneChart ψ₁ h₁ hψ₁) (contMDiffOn_halfPlaneChart_symm ψ₁ h₁ hψ₁'),
    ?_⟩
  intro q hq x y hx hy hxy
  have hx0 := lt_of_lt_of_le hx (min_le_left _ _)
  have hy0 := lt_of_lt_of_le hy (min_le_left _ _)
  have hx1 := lt_of_lt_of_le hx ((min_le_right _ _).trans (min_le_left _ _))
  have hy2 := lt_of_lt_of_le hy ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨h1, h2⟩ := hG x y hx0 hy0
  have h3 : 0 < (α x + β y) 0 := by
    have h4 := hα1 (show dist x 0 < δ₁ by rwa [Real.dist_eq, sub_zero])
    have h5 := hβ1 (show dist y 0 < δ₂ by rwa [Real.dist_eq, sub_zero])
    rw [Real.dist_eq] at h4 h5
    rw [hβ0] at h5
    have h6 := abs_lt.1 h4
    have h7 := abs_lt.1 h5
    have h8 : (α x + β y) 0 = α x 0 + β y 0 := rfl
    have h9 : (0 : EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
    rw [h8]
    rw [h9] at h7
    linarith [h6.1, h7.1]
  have h4 : (chartAt (EuclideanHalfSpace 2) p q).1 = α x + β y := hxy
  constructor
  · rw [OpenPartialHomeomorph.trans_source]
    refine ⟨hq, ?_⟩
    show (chartAt (EuclideanHalfSpace 2) p q).1 ∈ ψ₁.source
    rw [h4, hs]
    exact ⟨h1, h3⟩
  · show ψ (chartAt (EuclideanHalfSpace 2) p q).1 = !₂[x, y]
    rw [h4, h2]

/-- The open square of half-width `δ` around the origin of the plane is open. -/
theorem isOpen_setOf_abs_lt (δ : ℝ) :
    IsOpen {y : EuclideanSpace ℝ (Fin 2) | |y 0| < δ ∧ |y 1| < δ} := by
  have hp : ∀ i : Fin 2, Continuous fun u : EuclideanSpace ℝ (Fin 2) => |u i| := fun i =>
    continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  exact (isOpen_lt (hp 0) continuous_const).inter (isOpen_lt (hp 1) continuous_const)

/-- A point of the plane is determined by its two coordinates. -/
theorem eq_vec2 (y : EuclideanSpace ℝ (Fin 2)) : y = !₂[y 0, y 1] := by
  ext i
  fin_cases i <;> rfl

/-- **A crossing from adapted coordinates.**  Let `e` be smooth local coordinates of the surface
in which two curves `a` and `b` in `K` are the two coordinate axes near the origin, and suppose
that near the point `p = a 0` every point of `K` lies on one of these two curves.  Then `K` is a
crossing near `p`, and the pair of opposite corners which `e` sends to the first and the third
quadrant consists of the corner between the half-branches `a τ` and `b τ`, `τ > 0`, and of the
opposite corner. -/
theorem isCrossingAt_of_chart {K : Set F} {p : F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (he : IsSmoothChart (𝓡 2) e)
    {a b : ℝ → F} {δ : ℝ} (hδ : 0 < δ) (ha0 : a 0 = p)
    (ha : ∀ τ, |τ| < δ → a τ ∈ K ∧ a τ ∈ e.source ∧ e (a τ) = !₂[τ, 0])
    (hb : ∀ τ, |τ| < δ → b τ ∈ K ∧ b τ ∈ e.source ∧ e (b τ) = !₂[0, τ])
    {N : Set F} (hN : IsOpen N) (hpN : p ∈ N)
    (hK : ∀ q ∈ K ∩ N, (∃ τ, |τ| < δ ∧ q = a τ) ∨ ∃ τ, |τ| < δ ∧ q = b τ) :
    IsCrossingAt K p ((fun q => 0 < e q 0 * e q 1 : F → Prop) : Filter.Germ (𝓝 p) Prop) := by
  have hU : IsOpen (N ∩ (e.source ∩ e ⁻¹' {y | |y 0| < δ ∧ |y 1| < δ})) :=
    hN.inter (e.isOpen_inter_preimage (isOpen_setOf_abs_lt δ))
  have h0 := ha 0 (by simpa using hδ)
  rw [ha0] at h0
  have hp0 : e p = 0 := by
    rw [h0.2.2]
    ext i
    fin_cases i <;> rfl
  refine isCrossingAt_iff.2 ⟨e.restrOpen _ hU, he.restrOpen _ hU, ?_, hp0, ?_, rfl⟩
  · rw [e.restrOpen_source]
    refine ⟨h0.2.1, hpN, h0.2.1, ?_⟩
    show |e p 0| < δ ∧ |e p 1| < δ
    rw [hp0]
    exact ⟨by simpa using hδ, by simpa using hδ⟩
  · intro q hq
    rw [e.restrOpen_source] at hq
    obtain ⟨hqs, hqN, -, hq0, hq1⟩ := hq
    change q ∈ K ↔ e q 0 = 0 ∨ e q 1 = 0
    constructor
    · intro hqK
      rcases hK q ⟨hqK, hqN⟩ with ⟨τ, hτ, rfl⟩ | ⟨τ, hτ, rfl⟩
      · right
        rw [(ha τ hτ).2.2]
        rfl
      · left
        rw [(hb τ hτ).2.2]
        rfl
    · rintro (h | h)
      · obtain ⟨h1, h2, h3⟩ := hb (e q 1) hq1
        have h4 : e (b (e q 1)) = e q := by
          rw [h3, eq_vec2 (e q), h]
          rfl
        rw [← e.injOn h2 hqs h4]
        exact h1
      · obtain ⟨h1, h2, h3⟩ := ha (e q 0) hq0
        have h4 : e (a (e q 0)) = e q := by
          rw [h3, eq_vec2 (e q), h]
          rfl
        rw [← e.injOn h2 hqs h4]
        exact h1

/-- **An arc from adapted coordinates.**  Let `e` be smooth local coordinates of the surface in
which a curve `a` in `K` is the first coordinate axis near the origin, and suppose that near the
point `p = a 0` every point of `K` lies on this curve.  Then `K` is an arc near `p`. -/
theorem isArcAt_of_chart {K : Set F} {p : F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} (he : IsSmoothChart (𝓡 2) e)
    {a : ℝ → F} {δ : ℝ} (hδ : 0 < δ) (ha0 : a 0 = p)
    (ha : ∀ τ, |τ| < δ → a τ ∈ K ∧ a τ ∈ e.source ∧ e (a τ) = !₂[τ, 0])
    {N : Set F} (hN : IsOpen N) (hpN : p ∈ N) (hK : ∀ q ∈ K ∩ N, ∃ τ, |τ| < δ ∧ q = a τ) :
    IsArcAt K p := by
  have hU : IsOpen (N ∩ (e.source ∩ e ⁻¹' {y | |y 0| < δ ∧ |y 1| < δ})) :=
    hN.inter (e.isOpen_inter_preimage (isOpen_setOf_abs_lt δ))
  have h0 := ha 0 (by simpa using hδ)
  rw [ha0] at h0
  have hp0 : e p = 0 := by
    rw [h0.2.2]
    ext i
    fin_cases i <;> rfl
  refine isArcAt_iff.2 ⟨e.restrOpen _ hU, he.restrOpen _ hU, ?_, hp0, ?_⟩
  · rw [e.restrOpen_source]
    refine ⟨h0.2.1, hpN, h0.2.1, ?_⟩
    show |e p 0| < δ ∧ |e p 1| < δ
    rw [hp0]
    exact ⟨by simpa using hδ, by simpa using hδ⟩
  · intro q hq
    rw [e.restrOpen_source] at hq
    obtain ⟨hqs, hqN, -, hq0, hq1⟩ := hq
    change q ∈ K ↔ e q 1 = 0
    constructor
    · intro hqK
      obtain ⟨τ, hτ, rfl⟩ := hK q ⟨hqK, hqN⟩
      rw [(ha τ hτ).2.2]
      rfl
    · intro h
      obtain ⟨h1, h2, h3⟩ := ha (e q 0) hq0
      have h4 : e (a (e q 0)) = e q := by
        rw [h3, eq_vec2 (e q), h]
        rfl
      rw [← e.injOn h2 hqs h4]
      exact h1

end Skein.SurfaceDiagram

namespace Diagram

namespace MarkedDiagram

/-! ### Near a point, a marked diagram consists of the branches through it -/

section Near

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {n : ℕ}

/-- A component of a marked diagram takes the same value at parameters which differ by a
multiple of `2π`. -/
theorem apply_sub_int_mul (D : MarkedDiagram J F n) (k : Fin n) (u : ℝ) (m : ℤ) :
    D k (u - m * (2 * Real.pi)) = D k u := by
  have h := (D.periodic k).sub_zsmul_eq (x := u) m
  rwa [zsmul_eq_mul] at h

/-- Near a point `p` of a Hausdorff surface, a marked diagram passes only at parameters close to
those at which it passes through `p`. -/
theorem exists_isOpen_forall_near [T2Space F] (D : MarkedDiagram J F n) (p : F) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ N : Set F, IsOpen N ∧ p ∈ N ∧ ∀ k u, D k u ∈ N → ∃ u', D k u' = p ∧ |u - u'| < δ := by
  let C : Fin n → Set ℝ := fun k =>
    Icc 0 (2 * Real.pi) ∩ ⋂ u' ∈ {u' | D k u' = p}, {u | δ ≤ |u - u'|}
  have hC : ∀ k, IsCompact (C k) := fun k =>
    isCompact_Icc.inter_right (isClosed_biInter fun u' _ =>
      isClosed_le continuous_const (continuous_abs.comp (continuous_id.sub continuous_const)))
  have hcl : ∀ k, IsClosed (D k '' C k) := fun k =>
    ((hC k).image (D.contMDiff k).continuous).isClosed
  refine ⟨⋂ k, (D k '' C k)ᶜ, isOpen_iInter_of_finite fun k => (hcl k).isOpen_compl, ?_, ?_⟩
  · refine mem_iInter.2 fun k => ?_
    rintro ⟨u, hu, hup⟩
    have h1 := mem_iInter₂.1 hu.2 u hup
    have h2 : δ ≤ |u - u| := h1
    rw [sub_self, abs_zero] at h2
    exact absurd h2 (not_le.2 hδ)
  · intro k u hu
    have hT : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
    have h1 := toIcoMod_mem_Ico hT 0 u
    rw [zero_add] at h1
    have h2 : toIcoMod hT 0 u = u - toIcoDiv hT 0 u * (2 * Real.pi) := by
      rw [← self_sub_toIcoDiv_zsmul hT 0 u, zsmul_eq_mul]
    have h3 : D k (toIcoMod hT 0 u) = D k u := by rw [h2, D.apply_sub_int_mul]
    have h4 : toIcoMod hT 0 u ∉ C k := fun hmem =>
      (mem_iInter.1 hu k) ⟨_, hmem, h3⟩
    have h5 : ¬ ∀ u' ∈ {u' | D k u' = p}, δ ≤ |toIcoMod hT 0 u - u'| := fun h =>
      h4 ⟨⟨h1.1, h1.2.le⟩, mem_iInter₂.2 h⟩
    push Not at h5
    obtain ⟨u', hu', hlt⟩ := h5
    refine ⟨u' + toIcoDiv hT 0 u * (2 * Real.pi), ?_, ?_⟩
    · have h6 := D.apply_sub_int_mul k (u' + toIcoDiv hT 0 u * (2 * Real.pi)) (toIcoDiv hT 0 u)
      rw [add_sub_cancel_right] at h6
      rw [← h6]
      exact hu'
    · rw [h2] at hlt
      have h7 : u - (u' + toIcoDiv hT 0 u * (2 * Real.pi)) =
          u - toIcoDiv hT 0 u * (2 * Real.pi) - u' := by ring
      rw [h7]
      exact hlt

/-- Near a vertex of a marked diagram on a Hausdorff surface, the diagram consists of the two
branches through the vertex. -/
theorem exists_isOpen_forall_branches [T2Space F] (D : MarkedDiagram J F n) {i j : Fin n}
    {s t : ℝ} (h : D i s = D j t) (hne : ¬ SameParam i j s t) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : Set F, IsOpen N ∧ D i s ∈ N ∧ ∀ k u, D k u ∈ N →
      (∃ u', |u' - s| < δ ∧ D k u = D i u') ∨ ∃ u', |u' - t| < δ ∧ D k u = D j u' := by
  obtain ⟨N, hN, hpN, hK⟩ := D.exists_isOpen_forall_near (D i s) hδ
  refine ⟨N, hN, hpN, fun k u hu => ?_⟩
  obtain ⟨u₁, hu₁, hlt⟩ := hK k u hu
  rcases D.no_triple hu₁ h with ⟨rfl, m, hm⟩ | h1 | ⟨rfl, m, hm⟩
  · refine Or.inl ⟨u - m * (2 * Real.pi), ?_, (D.apply_sub_int_mul k u m).symm⟩
    have : u - m * (2 * Real.pi) - s = u - u₁ := by linarith
    rw [this]
    exact hlt
  · exact (hne h1).elim
  · refine Or.inr ⟨u - m * (2 * Real.pi), ?_, (D.apply_sub_int_mul k u m).symm⟩
    have : u - m * (2 * Real.pi) - t = u - u₁ := by linarith
    rw [this]
    exact hlt

/-- Near a point of a marked diagram on a Hausdorff surface which is not a vertex, the diagram
consists of the branch through the point. -/
theorem exists_isOpen_forall_branch [T2Space F] (D : MarkedDiagram J F n) {i : Fin n} {s : ℝ}
    (hs : ∀ j t, D j t = D i s → SameParam j i t s) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : Set F, IsOpen N ∧ D i s ∈ N ∧ ∀ k u, D k u ∈ N → ∃ u', |u' - s| < δ ∧ D k u = D i u' := by
  obtain ⟨N, hN, hpN, hK⟩ := D.exists_isOpen_forall_near (D i s) hδ
  refine ⟨N, hN, hpN, fun k u hu => ?_⟩
  obtain ⟨u₁, hu₁, hlt⟩ := hK k u hu
  obtain ⟨rfl, m, hm⟩ := hs k u₁ hu₁
  refine ⟨u - m * (2 * Real.pi), ?_, (D.apply_sub_int_mul k u m).symm⟩
  have : u - m * (2 * Real.pi) - s = u - u₁ := by linarith
  rw [this]
  exact hlt

end Near

/-! ### The image of a marked diagram -/

section Image

open Skein.SurfaceDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {n : ℕ}

/-- The sign recording a mark has square one. -/
theorem aheadSign_mul_self (D : MarkedDiagram (𝓡∂ 2) F n) (i : Fin n) (s : ℝ) :
    D.aheadSign i s * D.aheadSign i s = 1 := by
  unfold aheadSign
  split_ifs <;> norm_num

/-- The sign recording a mark has absolute value one. -/
theorem abs_aheadSign (D : MarkedDiagram (𝓡∂ 2) F n) (i : Fin n) (s : ℝ) :
    |D.aheadSign i s| = 1 := by
  unfold aheadSign
  split_ifs <;> norm_num

/-- The sign recording a mark does not vanish. -/
theorem aheadSign_ne_zero (D : MarkedDiagram (𝓡∂ 2) F n) (i : Fin n) (s : ℝ) :
    D.aheadSign i s ≠ 0 := by
  unfold aheadSign
  split_ifs <;> norm_num

/-- Two linearly independent vectors stay linearly independent when each is multiplied by a
non-zero scalar. -/
theorem linearIndependent_smul_smul {V : Type*} [AddCommGroup V] [Module ℝ V] {v w : V}
    (h : LinearIndependent ℝ ![v, w]) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    LinearIndependent ℝ ![a • v, b • w] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  intro x y hxy
  rw [smul_smul, smul_smul] at hxy
  obtain ⟨h1, h2⟩ := h _ _ hxy
  exact ⟨(mul_eq_zero.1 h1).resolve_right ha, (mul_eq_zero.1 h2).resolve_right hb⟩

/-- The sign recording a mark is the same at parameters which differ by a multiple of `2π`. -/
theorem aheadSign_add_int_mul (D : MarkedDiagram (𝓡∂ 2) F n) (i : Fin n) (t : ℝ) (k : ℤ) :
    D.aheadSign i (t + k * (2 * Real.pi)) = D.aheadSign i t := by
  have h : D.IsAhead i (t + k * (2 * Real.pi)) ↔ D.IsAhead i t := by
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
      have h : t + ((k : ℤ) + 1 : ℤ) * (2 * Real.pi) =
          t + (k : ℤ) * (2 * Real.pi) + 2 * Real.pi := by
        push_cast
        ring
      rw [h, D.isAhead_periodic]
      exact ih
    | pred k ih =>
      have h : t + (-(k : ℤ) : ℤ) * (2 * Real.pi) =
          t + (-(k : ℤ) - 1 : ℤ) * (2 * Real.pi) + 2 * Real.pi := by
        push_cast
        ring
      rw [h, D.isAhead_periodic] at ih
      exact ih
  unfold aheadSign
  by_cases h1 : D.IsAhead i t
  · rw [if_pos h1, if_pos (h.2 h1)]
  · rw [if_neg h1, if_neg fun h2 => h1 (h.1 h2)]

/-- The half-branch which bounds the marked corner is the same for two parameters of the same
point of a circle. -/
theorem apply_add_aheadSign_mul_of_sameParam (D : MarkedDiagram (𝓡∂ 2) F n) {i i' : Fin n}
    {s s' : ℝ} (h : SameParam i i' s s') (τ : ℝ) :
    D i (s + D.aheadSign i s * τ) = D i' (s' + D.aheadSign i' s' * τ) := by
  obtain ⟨rfl, m, hm⟩ := h
  have h1 : s = s' + m * (2 * Real.pi) := by linarith
  rw [h1, D.aheadSign_add_int_mul]
  have h2 := D.apply_sub_int_mul i (s' + m * (2 * Real.pi) + D.aheadSign i s' * τ) m
  rw [← h2]
  congr 1
  ring

/-- The union of the curves of a marked diagram is compact. -/
theorem isCompact_iUnion_range (D : MarkedDiagram (𝓡∂ 2) F n) :
    IsCompact (⋃ k, range (D k)) := by
  have h : (⋃ k, range (D k)) = ⋃ k, D k '' Icc 0 (2 * Real.pi) := by
    refine Subset.antisymm (iUnion_mono fun k => ?_) (iUnion_mono fun k => image_subset_range _ _)
    rintro _ ⟨u, rfl⟩
    have hT : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
    have h1 := toIcoMod_mem_Ico hT 0 u
    rw [zero_add] at h1
    refine ⟨toIcoMod hT 0 u, ⟨h1.1, h1.2.le⟩, ?_⟩
    rw [← self_sub_toIcoDiv_zsmul hT 0 u, zsmul_eq_mul, D.apply_sub_int_mul]
  rw [h]
  exact isCompact_iUnion fun k => isCompact_Icc.image (D.contMDiff k).continuous

variable [IsManifold (𝓡∂ 2) ∞ F]

/-- **The local form of a marked diagram at a vertex.**  At a vertex of a marked diagram on a
Hausdorff surface there are smooth local coordinates in which the two branches are the two
coordinate axes, each parametrised by the parameter of its curve, with the positive half-axes on
the half-branches which bound the marked corner.  So the union of the curves is a crossing
there, and the marked corner and its opposite are the first and the third quadrant. -/
theorem exists_isCrossingAt [T2Space F] (D : MarkedDiagram (𝓡∂ 2) F n) {i j : Fin n} {s t : ℝ}
    (h : D i s = D j t) (hne : ¬ SameParam i j s t) :
    ∃ e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)),
      IsSmoothChart (𝓡 2) e ∧ D i s ∈ e.source ∧
      IsCrossingAt (⋃ k, range (D k)) (D i s)
        ((fun q => 0 < e q 0 * e q 1 : F → Prop) : Filter.Germ (𝓝 (D i s)) Prop) ∧
      ∀ᶠ τ in 𝓝 (0 : ℝ), e (D i (s + D.aheadSign i s * τ)) = !₂[τ, 0] ∧
        e (D j (t + D.aheadSign j t * τ)) = !₂[0, τ] := by
  obtain ⟨ε₁, hε₁, hα, hαs⟩ :=
    exists_contDiffOn_extChartAt_comp (D.contMDiff i) s (D.aheadSign i s)
  obtain ⟨ε₂, hε₂, hβ, hβs⟩ :=
    exists_contDiffOn_extChartAt_comp (D.contMDiff j) t (D.aheadSign j t)
  have hdα := deriv_extChartAt_comp (D.contMDiff i) s (D.aheadSign i s)
  have hdβ := deriv_extChartAt_comp (D.contMDiff j) t (D.aheadSign j t)
  rw [← h] at hβ hβs hdβ
  have hmin : Ioo (-min ε₁ ε₂) (min ε₁ ε₂) ⊆ Ioo (-ε₁) ε₁ ∩ Ioo (-ε₂) ε₂ := fun τ hτ =>
    ⟨⟨by linarith [hτ.1, min_le_left ε₁ ε₂], lt_of_lt_of_le hτ.2 (min_le_left _ _)⟩,
      ⟨by linarith [hτ.1, min_le_right ε₁ ε₂], lt_of_lt_of_le hτ.2 (min_le_right _ _)⟩⟩
  have hβ' : ContDiffOn ℝ ∞ (fun τ => extChartAt (𝓡∂ 2) (D i s)
      (D j (t + D.aheadSign j t * τ)) - extChartAt (𝓡∂ 2) (D i s) (D i s))
      (Ioo (-min ε₁ ε₂) (min ε₁ ε₂)) :=
    (hβ.mono fun τ hτ => (hmin hτ).2).sub contDiffOn_const
  have hβ0 : (fun τ => extChartAt (𝓡∂ 2) (D i s) (D j (t + D.aheadSign j t * τ)) -
      extChartAt (𝓡∂ 2) (D i s) (D i s)) 0 = 0 := by
    show extChartAt (𝓡∂ 2) (D i s) (D j (t + D.aheadSign j t * 0)) -
      extChartAt (𝓡∂ 2) (D i s) (D i s) = 0
    rw [mul_zero, add_zero, ← h, sub_self]
  have hα0 : (fun τ => extChartAt (𝓡∂ 2) (D i s) (D i (s + D.aheadSign i s * τ))) 0 =
      extChartAt (𝓡∂ 2) (D i s) (D i s) := by
    show extChartAt (𝓡∂ 2) (D i s) (D i (s + D.aheadSign i s * 0)) = _
    rw [mul_zero, add_zero]
  have hli : LinearIndependent ℝ
      ![deriv (fun τ => extChartAt (𝓡∂ 2) (D i s) (D i (s + D.aheadSign i s * τ))) 0,
        deriv (fun τ => extChartAt (𝓡∂ 2) (D i s) (D j (t + D.aheadSign j t * τ)) -
          extChartAt (𝓡∂ 2) (D i s) (D i s)) 0] := by
    rw [deriv_sub_const, hdα, hdβ]
    exact linearIndependent_smul_smul (D.transversal h hne) (D.aheadSign_ne_zero i s)
      (D.aheadSign_ne_zero j t)
  obtain ⟨e, δ, hδ, hδε, he, hch⟩ := exists_isSmoothChart_of_transversal (D.interior' i s)
    (lt_min hε₁ hε₂) (hα.mono fun τ hτ => (hmin hτ).1) hβ' hα0 hβ0 hli
  have hIoo : ∀ τ : ℝ, |τ| < δ → τ ∈ Ioo (-min ε₁ ε₂) (min ε₁ ε₂) := fun τ hτ =>
    ⟨by linarith [(abs_lt.1 hτ).1], lt_of_lt_of_le (abs_lt.1 hτ).2 hδε⟩
  have ha : ∀ τ, |τ| < δ → D i (s + D.aheadSign i s * τ) ∈ ⋃ k, range (D k) ∧
      D i (s + D.aheadSign i s * τ) ∈ e.source ∧
      e (D i (s + D.aheadSign i s * τ)) = !₂[τ, 0] := by
    intro τ hτ
    refine ⟨mem_iUnion.2 ⟨i, _, rfl⟩, ?_⟩
    refine hch _ (hαs τ (hmin (hIoo τ hτ)).1) τ 0 hτ (by simpa using hδ) ?_
    show _ = _ + (extChartAt (𝓡∂ 2) (D i s) (D j (t + D.aheadSign j t * 0)) -
      extChartAt (𝓡∂ 2) (D i s) (D i s))
    rw [mul_zero, add_zero, ← h, sub_self, add_zero]
  have hb : ∀ τ, |τ| < δ → D j (t + D.aheadSign j t * τ) ∈ ⋃ k, range (D k) ∧
      D j (t + D.aheadSign j t * τ) ∈ e.source ∧
      e (D j (t + D.aheadSign j t * τ)) = !₂[0, τ] := by
    intro τ hτ
    refine ⟨mem_iUnion.2 ⟨j, _, rfl⟩, ?_⟩
    refine hch _ (hβs τ (hmin (hIoo τ hτ)).2) 0 τ (by simpa using hδ) hτ ?_
    show _ = extChartAt (𝓡∂ 2) (D i s) (D i (s + D.aheadSign i s * 0)) + _
    rw [mul_zero, add_zero, add_sub_cancel]
  obtain ⟨N, hN, hpN, hK⟩ := D.exists_isOpen_forall_branches h hne hδ
  have h0 := ha 0 (by simpa using hδ)
  rw [mul_zero, add_zero] at h0
  refine ⟨e, he, h0.2.1, ?_, ?_⟩
  · refine isCrossingAt_of_chart he hδ (a := fun τ => D i (s + D.aheadSign i s * τ))
      (b := fun τ => D j (t + D.aheadSign j t * τ)) ?_ ha hb hN hpN ?_
    · show D i (s + D.aheadSign i s * 0) = D i s
      rw [mul_zero, add_zero]
    · rintro q ⟨hqK, hqN⟩
      obtain ⟨k, u, rfl⟩ := mem_iUnion.1 hqK
      rcases hK k u hqN with ⟨u', hu', hq⟩ | ⟨u', hu', hq⟩
      · refine Or.inl ⟨D.aheadSign i s * (u' - s), ?_, ?_⟩
        · rwa [abs_mul, D.abs_aheadSign, one_mul]
        · show D k u = D i (s + D.aheadSign i s * (D.aheadSign i s * (u' - s)))
          rw [← mul_assoc, D.aheadSign_mul_self, one_mul, add_sub_cancel, hq]
      · refine Or.inr ⟨D.aheadSign j t * (u' - t), ?_, ?_⟩
        · rwa [abs_mul, D.abs_aheadSign, one_mul]
        · show D k u = D j (t + D.aheadSign j t * (D.aheadSign j t * (u' - t)))
          rw [← mul_assoc, D.aheadSign_mul_self, one_mul, add_sub_cancel, hq]
  · have hball : ∀ᶠ τ in 𝓝 (0 : ℝ), |τ| < δ := by
      have := Metric.ball_mem_nhds (0 : ℝ) hδ
      filter_upwards [this] with τ hτ
      rwa [Metric.mem_ball, Real.dist_eq, sub_zero] at hτ
    filter_upwards [hball] with τ hτ
    exact ⟨(ha τ hτ).2.2, (hb τ hτ).2.2⟩

/-- A non-zero vector of the plane and its rotation by a quarter turn are linearly
independent. -/
theorem linearIndependent_rotate {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    LinearIndependent ℝ ![v, (!₂[-v 1, v 0] : EuclideanSpace ℝ (Fin 2))] := by
  rw [LinearIndependent.pair_iff]
  intro x y hxy
  have h0 : x * v 0 + y * (-v 1) = 0 := by
    simpa using congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 0) hxy
  have h1 : x * v 1 + y * v 0 = 0 := by
    simpa using congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 1) hxy
  have hpos : 0 < v 0 ^ 2 + v 1 ^ 2 := by
    by_contra hle
    have h2 : v 0 ^ 2 + v 1 ^ 2 = 0 := le_antisymm (not_lt.1 hle) (by positivity)
    have h3 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have h4 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    apply hv
    ext i
    fin_cases i
    · exact h3
    · exact h4
  have hx : x * (v 0 ^ 2 + v 1 ^ 2) = 0 := by linear_combination v 0 * h0 + v 1 * h1
  have hy : y * (v 0 ^ 2 + v 1 ^ 2) = 0 := by linear_combination v 0 * h1 - v 1 * h0
  exact ⟨(mul_eq_zero.1 hx).resolve_right hpos.ne', (mul_eq_zero.1 hy).resolve_right hpos.ne'⟩

/-- **The local form of a marked diagram away from the vertices.**  Near a point which is not a
vertex, the union of the curves of a marked diagram on a Hausdorff surface is an arc. -/
theorem isArcAt_of_forall_sameParam [T2Space F] (D : MarkedDiagram (𝓡∂ 2) F n) {i : Fin n}
    {s : ℝ} (hs : ∀ j t, D j t = D i s → SameParam j i t s) :
    IsArcAt (⋃ k, range (D k)) (D i s) := by
  obtain ⟨ε, hε, hα, hαs⟩ := exists_contDiffOn_extChartAt_comp (D.contMDiff i) s 1
  have hdα := deriv_extChartAt_comp (D.contMDiff i) s 1
  rw [one_smul] at hdα
  have hv : (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (D i) s (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h0 =>
    D.mfderiv_ne_zero' i s (ContinuousLinearMap.ext_ring h0)
  set v : EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (D i) s (1 : ℝ) with hvdef
  have hβ : ContDiffOn ℝ ∞ (fun τ : ℝ => τ • (!₂[-v 1, v 0] : EuclideanSpace ℝ (Fin 2)))
      (Ioo (-ε) ε) := (contDiff_id.smul contDiff_const).contDiffOn
  have hdβ : deriv (fun τ : ℝ => τ • (!₂[-v 1, v 0] : EuclideanSpace ℝ (Fin 2))) 0 =
      !₂[-v 1, v 0] := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const (!₂[-v 1, v 0] : EuclideanSpace ℝ (Fin 2))).deriv
    rwa [one_smul] at this
  have hα0 : (fun τ => extChartAt (𝓡∂ 2) (D i s) (D i (s + 1 * τ))) 0 =
      extChartAt (𝓡∂ 2) (D i s) (D i s) := by
    show extChartAt (𝓡∂ 2) (D i s) (D i (s + 1 * 0)) = _
    rw [mul_zero, add_zero]
  have hli : LinearIndependent ℝ
      ![deriv (fun τ => extChartAt (𝓡∂ 2) (D i s) (D i (s + 1 * τ))) 0,
        deriv (fun τ : ℝ => τ • (!₂[-v 1, v 0] : EuclideanSpace ℝ (Fin 2))) 0] := by
    rw [hdα, hdβ]
    exact linearIndependent_rotate hv
  obtain ⟨e, δ, hδ, hδε, he, hch⟩ := exists_isSmoothChart_of_transversal (D.interior' i s)
    hε hα hβ hα0 (zero_smul ℝ _) hli
  have ha : ∀ τ, |τ| < δ → D i (s + 1 * τ) ∈ ⋃ k, range (D k) ∧
      D i (s + 1 * τ) ∈ e.source ∧ e (D i (s + 1 * τ)) = !₂[τ, 0] := by
    intro τ hτ
    refine ⟨mem_iUnion.2 ⟨i, _, rfl⟩, ?_⟩
    have hτ' : τ ∈ Ioo (-ε) ε :=
      ⟨by linarith [(abs_lt.1 hτ).1], lt_of_lt_of_le (abs_lt.1 hτ).2 hδε⟩
    refine hch _ (hαs τ hτ') τ 0 hτ (by simpa using hδ) ?_
    show _ = _ + (0 : ℝ) • (!₂[-v 1, v 0] : EuclideanSpace ℝ (Fin 2))
    rw [zero_smul, add_zero]
  obtain ⟨N, hN, hpN, hK⟩ := D.exists_isOpen_forall_branch hs hδ
  refine isArcAt_of_chart he hδ (a := fun τ => D i (s + 1 * τ)) ?_ ha hN hpN ?_
  · show D i (s + 1 * 0) = D i s
    rw [mul_zero, add_zero]
  · rintro q ⟨hqK, hqN⟩
    obtain ⟨k, u, rfl⟩ := mem_iUnion.1 hqK
    obtain ⟨u', hu', hq⟩ := hK k u hqN
    refine ⟨u' - s, hu', ?_⟩
    show D k u = D i (s + 1 * (u' - s))
    rw [one_mul, add_sub_cancel, hq]

/-- **The marked corners at a vertex.**  At a vertex of a marked diagram on a Hausdorff surface
there is a germ of a pair of opposite corners of the crossing which, for every way of writing the
vertex as the common point of two branches, is the union of the first and the third quadrant of
smooth local coordinates whose positive half-axes are the half-branches which bound the marked
corner. -/
theorem exists_mark [T2Space F] (D : MarkedDiagram (𝓡∂ 2) F n) {i₀ j₀ : Fin n} {s₀ t₀ : ℝ}
    (h₀ : D i₀ s₀ = D j₀ t₀) (hne₀ : ¬ SameParam i₀ j₀ s₀ t₀) :
    ∃ m : Filter.Germ (𝓝 (D i₀ s₀)) Prop, IsCrossingAt (⋃ k, range (D k)) (D i₀ s₀) m ∧
      ∀ i j s t, D i s = D i₀ s₀ → D j t = D i₀ s₀ → ¬ SameParam i j s t →
        ∃ e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)),
          IsSmoothChart (𝓡 2) e ∧ D i₀ s₀ ∈ e.source ∧
          m = ((fun q => 0 < e q 0 * e q 1 : F → Prop) : Filter.Germ (𝓝 (D i₀ s₀)) Prop) ∧
          ∀ᶠ τ in 𝓝 (0 : ℝ), e (D i (s + D.aheadSign i s * τ)) = !₂[τ, 0] ∧
            e (D j (t + D.aheadSign j t * τ)) = !₂[0, τ] := by
  obtain ⟨e₀, he₀, hp₀, hc₀, hev₀⟩ := D.exists_isCrossingAt h₀ hne₀
  refine ⟨_, hc₀, fun i j s t hi hj hne => ?_⟩
  have hsame : ∀ {k : Fin n} {u : ℝ}, SameParam i k s u → SameParam j k t u → False := by
    rintro k u ⟨rfl, m, hm⟩ ⟨rfl, m', hm'⟩
    refine hne ⟨rfl, m - m', ?_⟩
    push_cast
    linarith
  rcases D.no_triple hi h₀ with hA | hA | hB
  · rcases D.no_triple hj h₀ with hA' | hA' | hB'
    · exact (hsame hA hA').elim
    · exact (hne₀ hA').elim
    · refine ⟨e₀, he₀, hp₀, rfl, ?_⟩
      filter_upwards [hev₀] with τ hτ
      rw [D.apply_add_aheadSign_mul_of_sameParam hA τ,
        D.apply_add_aheadSign_mul_of_sameParam hB' τ]
      exact hτ
  · exact (hne₀ hA).elim
  · rcases D.no_triple hj h₀ with hA' | hA' | hB'
    · refine ⟨e₀.transHomeomorph (swapSub 0 0), ?_, hp₀, ?_, ?_⟩
      · rw [OpenPartialHomeomorph.transHomeomorph_eq_trans]
        exact he₀.trans (contMDiffOn_iff_contDiffOn.2 (contDiff_swapSub 0 0).contDiffOn)
          (contMDiffOn_iff_contDiffOn.2 (contDiff_swapSub_symm 0 0).contDiffOn)
      · congr 1
        funext q
        show (0 < e₀ q 0 * e₀ q 1) = (0 < (e₀ q 1 - 0) * (e₀ q 0 - 0))
        rw [sub_zero, sub_zero, mul_comm]
      · filter_upwards [hev₀] with τ hτ
        rw [D.apply_add_aheadSign_mul_of_sameParam hB τ,
          D.apply_add_aheadSign_mul_of_sameParam hA' τ]
        constructor
        · show swapSub 0 0 (e₀ _) = _
          rw [hτ.2]
          ext k
          fin_cases k <;> simp [swapSub]
        · show swapSub 0 0 (e₀ _) = _
          rw [hτ.1]
          ext k
          fin_cases k <;> simp [swapSub]
    · exact (hne₀ hA').elim
    · exact (hsame hB hB').elim

/-- **The image of a marked diagram is a link diagram.**  Let `D` be a marked diagram on a
Hausdorff surface `F` and `B` a set of marked points.  Then there is a link diagram `S` on
`(F, B)`, in the sense of diagrams given by their image, whose underlying set is the union of
the curves of `D`, whose crossings are the vertices of `D`, and whose marked pair of corners at
each vertex is the corner marked by `D` with its opposite: for every way of writing the vertex
as `D i s = D j t` there are smooth local coordinates in which the marked pair of corners of `S`
is the first and the third quadrant and the positive half-axes are the half-branches of the
`i`-th and of the `j`-th curve which `D` records as bounding its marked corner. -/
theorem exists_surfaceDiagram [T2Space F] (D : MarkedDiagram (𝓡∂ 2) F n) (B : Set F) :
    ∃ S : Skein.SurfaceDiagram B,
      S.carrier = ⋃ k, range (D k) ∧
      S.crossings = {x | ∃ i j s t, D i s = x ∧ D j t = x ∧ ¬ SameParam i j s t} ∧
      ∀ i j s t, D i s = D j t → ¬ SameParam i j s t →
        ∃ e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)),
          IsSmoothChart (𝓡 2) e ∧ D i s ∈ e.source ∧
          S.mark (D i s) =
            ((fun q => 0 < e q 0 * e q 1 : F → Prop) : Filter.Germ (𝓝 (D i s)) Prop) ∧
          ∀ᶠ τ in 𝓝 (0 : ℝ), e (D i (s + D.aheadSign i s * τ)) = !₂[τ, 0] ∧
            e (D j (t + D.aheadSign j t * τ)) = !₂[0, τ] := by
  classical
  have hex : ∀ x : F, (∃ i j s t, D i s = x ∧ D j t = x ∧ ¬ SameParam i j s t) →
      ∃ m : Filter.Germ (𝓝 x) Prop, IsCrossingAt (⋃ k, range (D k)) x m ∧
        ∀ i j s t, D i s = x → D j t = x → ¬ SameParam i j s t →
          ∃ e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)),
            IsSmoothChart (𝓡 2) e ∧ x ∈ e.source ∧
            m = ((fun q => 0 < e q 0 * e q 1 : F → Prop) : Filter.Germ (𝓝 x) Prop) ∧
            ∀ᶠ τ in 𝓝 (0 : ℝ), e (D i (s + D.aheadSign i s * τ)) = !₂[τ, 0] ∧
              e (D j (t + D.aheadSign j t * τ)) = !₂[0, τ] := by
    rintro x ⟨i, j, s, t, rfl, hj, hne⟩
    exact D.exists_mark hj.symm hne
  let mark : (x : F) → Filter.Germ (𝓝 x) Prop := fun x =>
    if hx : ∃ i j s t, D i s = x ∧ D j t = x ∧ ¬ SameParam i j s t then Classical.choose (hex x hx)
    else ((fun _ => False : F → Prop) : Filter.Germ (𝓝 x) Prop)
  have hmark : ∀ x (hx : ∃ i j s t, D i s = x ∧ D j t = x ∧ ¬ SameParam i j s t),
      mark x = Classical.choose (hex x hx) := fun x hx => dif_pos hx
  have hmark' : ∀ x, ¬ (∃ i j s t, D i s = x ∧ D j t = x ∧ ¬ SameParam i j s t) →
      mark x = ((fun _ => False : F → Prop) : Filter.Germ (𝓝 x) Prop) := fun x hx => dif_neg hx
  have hcross : ∀ x, IsCrossingAt (⋃ k, range (D k)) x (mark x) ↔
      ∃ i j s t, D i s = x ∧ D j t = x ∧ ¬ SameParam i j s t := by
    intro x
    constructor
    · intro h
      by_contra hx
      rw [hmark' x hx] at h
      exact h.ne_false rfl
    · intro hx
      rw [hmark x hx]
      exact (Classical.choose_spec (hex x hx)).1
  refine ⟨{ carrier := ⋃ k, range (D k)
            mark := mark
            isCompact_carrier := D.isCompact_iUnion_range
            local_model := ?_
            mark_eq := fun p hp => hmark' p fun hx => hp ((hcross p).2 hx)
            end_mem := ?_ }, rfl, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hp
    by_cases hx : ∃ i' j s' t, D i' s' = D i s ∧ D j t = D i s ∧ ¬ SameParam i' j s' t
    · exact Or.inr (Or.inl ((hcross _).2 hx))
    · refine Or.inl (D.isArcAt_of_forall_sameParam fun j t hj => ?_)
      by_contra hne
      exact hx ⟨j, i, t, s, hj, rfl, hne⟩
  · intro p hp hb
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hp
    exact absurd (D.interior' i s)
      ((ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 hb)
  · ext x
    exact hcross x
  · intro i j s t h hne
    have hx : ∃ i' j' s' t', D i' s' = D i s ∧ D j' t' = D i s ∧ ¬ SameParam i' j' s' t' :=
      ⟨i, j, s, t, rfl, h.symm, hne⟩
    obtain ⟨e, he, hp, hm, hev⟩ := (Classical.choose_spec (hex _ hx)).2 i j s t rfl h.symm hne
    exact ⟨e, he, hp, (hmark _ hx).trans hm, hev⟩

end Image

end MarkedDiagram

end Diagram
