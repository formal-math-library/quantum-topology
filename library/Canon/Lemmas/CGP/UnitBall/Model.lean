/-
The ribbon graph of the unit ball in a model of the unit ball.
-/
import Canon.CGP.Sphere
import Canon.CGP.DecoratedCobordism
import Canon.Lemmas.CGP.UnitBall.Ball
import Canon.Lemmas.CGP.UnitBall.Diagram
import Canon.Lemmas.CGP.UnitBall.Model.Core

/-!
# The ribbon graph of the unit ball

A model of the unit ball is a bordism from the empty surface to the sphere with a map onto the
closed unit ball of space, radial on the collar.  In a model, the chart of the tube carries
the arc drawn in the cube onto the diameter of the first axis, and near the two ends of the
arc it is a product with the collar over the two marked points of the decorated sphere `Ŝ_0`.

## Main definitions and results

* `CGP.UnitBall.Model.chart`: the embedding of the tube of the cube into the ball.
* `CGP.UnitBall.Model.graph`: the ribbon graph of the unit ball, one ribbon coloured by `V_0`.
* `CGP.UnitBall.Model.mem_support_graph_iff`: its points are the points of the ball on the
  first axis.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB CategoryTheory Set Filter

noncomputable section

namespace CGP.UnitBall

variable {r : ℕ} [NeZero r]

namespace Model

variable (B : Model)

/-! ### The embedding of the tube -/

/-- The embedding of the tube of the cube into the ball. -/
def chart (p : ℝ × ℝ × ℝ) : B.W.carrier :=
  B.σ (tubeChart p)

/-- On the tube, `ι` reads the embedding of the tube as the chart of the tube. -/
theorem ι_chart {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeNhd) : B.ι (B.chart p) = tubeChart p :=
  B.ι_σ (tubeChart_mem_ball hp).le

/-- The embedding of the tube is smooth. -/
theorem contMDiffOn_chart : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ B.chart tubeNhd :=
  B.contMDiffOn_σ.comp (contMDiffOn_iff_contDiffOn.2 contDiffOn_tubeChart)
    fun _ hq => tubeChart_mem_ball hq

/-- The embedding of the tube is injective. -/
theorem injOn_chart : InjOn B.chart tubeNhd := by
  intro p hp q hq h
  have h' := congrArg B.ι h
  rw [B.ι_chart hp, B.ι_chart hq] at h'
  exact injOn_tubeChart hp hq h'

/-- The embedding of the tube preserves orientation. -/
theorem preservesAt_chart {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeNhd) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      B.W.orientation B.chart p := by
  have hball := tubeChart_mem_ball hp
  have hσ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) B.σ (tubeChart p) :=
    (B.contMDiffOn_σ.contMDiffAt (isOpen_openBall.mem_nhds hball)).mdifferentiableAt
      (by simp)
  have hc : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) tubeChart p :=
    ((contDiffOn_tubeChart.contDiffAt (isOpen_tubeNhd.mem_nhds hp)).differentiableAt
      (by simp)).mdifferentiableAt
  exact Manifold.Orientation.PreservesAt.comp (B.preservesAt_σ (tubeChart p) hball)
    (preservesAt_tubeChart hp) hσ hc

/-! ### The two ends of the ribbon -/

/-- A curve in space whose three coordinates have derivatives has the vector of these
derivatives as its derivative. -/
theorem hasDerivAt_vec3 {f₀ f₁ f₂ : ℝ → ℝ} {d₀ d₁ d₂ t : ℝ} (h₀ : HasDerivAt f₀ d₀ t)
    (h₁ : HasDerivAt f₁ d₁ t) (h₂ : HasDerivAt f₂ d₂ t) :
    HasDerivAt (fun s => (!₂[f₀ s, f₁ s, f₂ s] : EuclideanSpace ℝ (Fin 3))) !₂[d₀, d₁, d₂] t := by
  have h : HasDerivAt (fun s => ![f₀ s, f₁ s, f₂ s]) ![d₀, d₁, d₂] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i <;> simpa
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp_hasDerivAt t h

/-- The image in space of the differential of a map of a normed space into the sphere is the
derivative of the map read in space. -/
theorem spaceVector_mfderiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : V → (ClosedOrientedManifold.sphere 2).carrier} {a : V}
    (hg : MDifferentiableAt 𝓘(ℝ, V) (𝓡 2) g a) (v : V) :
    spaceVector (g a) (mfderiv 𝓘(ℝ, V) (𝓡 2) g a v) =
      fderiv ℝ (fun q => ((g q).1 : EuclideanSpace ℝ (Fin 3))) a v := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hval : MDifferentiableAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1)))
      (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 → _) (g a) :=
    (contMDiff_coe_sphere (m := 1)).mdifferentiableAt (by simp)
  have h := mfderiv_comp a hval hg
  rw [← mfderiv_eq_fderiv]
  exact (DFunLike.congr_fun h v).symm

/-- The vector `(ε √(1 - ω₁² - ω₂²), ω₁, ω₂)` of space over the point `q` of the square, with
`ω₁ = q.2 - 1/2` and `ω₂ = ε (x₀ - q.1)`: for `ε = ±1` and `q` near `(x₀, 1/2)` it is a point
of the unit sphere near `(ε, 0, 0)`. -/
def endVector (ε x₀ : ℝ) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[ε * Real.sqrt (1 - (q.2 - 1 / 2) ^ 2 - (x₀ - q.1) ^ 2), q.2 - 1 / 2, ε * (x₀ - q.1)]

/-- For `ε = ±1` the vector `endVector ε x₀ q` has norm `1` when `ω₁² + ω₂² ≤ 1`. -/
theorem norm_endVector {ε x₀ : ℝ} (hε : ε ^ 2 = 1) {q : ℝ × ℝ}
    (hq : (q.2 - 1 / 2) ^ 2 + (x₀ - q.1) ^ 2 ≤ 1) : ‖endVector ε x₀ q‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
  simp only [endVector, Real.norm_eq_abs, sq_abs, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  rw [mul_pow, mul_pow, hε, Real.sq_sqrt (by linarith)]
  ring

/-- The vector `endVector ε x₀ q` is a smooth function of `q` where `ω₁² + ω₂² < 1`. -/
theorem contDiffAt_endVector (ε x₀ : ℝ) {a : ℝ × ℝ}
    (ha : (a.2 - 1 / 2) ^ 2 + (x₀ - a.1) ^ 2 < 1) : ContDiffAt ℝ ∞ (endVector ε x₀) a := by
  rw [contDiffAt_euclidean]
  intro i
  fin_cases i
  · have h : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => ε * Real.sqrt (1 - (q.2 - 1 / 2) ^ 2 -
        (x₀ - q.1) ^ 2)) a :=
      contDiffAt_const.mul (ContDiffAt.sqrt (by fun_prop) (by linarith))
    simpa [endVector] using h
  · have h : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => q.2 - 1 / 2) a := by fun_prop
    simpa [endVector] using h
  · have h : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => ε * (x₀ - q.1)) a := by fun_prop
    simpa [endVector] using h

open Classical in
/-- The map of the square to the sphere near the end `(x₀, 1/2)` of the arc: the point
`endVector ε x₀ q` of the sphere, projected radially when it is not on the sphere. -/
def endMap (ε x₀ : ℝ) (q : ℝ × ℝ) : (ClosedOrientedManifold.sphere 2).carrier :=
  if h : endVector ε x₀ q = 0 then rightPole
  else (⟨‖endVector ε x₀ q‖⁻¹ • endVector ε x₀ q, mem_sphere_zero_iff_norm.2 (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)])⟩ :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- For `ε = ±1` the point `endMap ε x₀ q` of the sphere is `endVector ε x₀ q` when
`ω₁² + ω₂² ≤ 1`. -/
theorem coe_endMap {ε x₀ : ℝ} (hε : ε ^ 2 = 1) {q : ℝ × ℝ}
    (hq : (q.2 - 1 / 2) ^ 2 + (x₀ - q.1) ^ 2 ≤ 1) :
    ((endMap ε x₀ q).1 : EuclideanSpace ℝ (Fin 3)) = endVector ε x₀ q := by
  have h := norm_endVector hε hq
  have hne : endVector ε x₀ q ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at h
    exact zero_ne_one h
  have h2 : endMap ε x₀ q = _ := dif_neg hne
  have h1 : ((endMap ε x₀ q).1 : EuclideanSpace ℝ (Fin 3)) =
      ‖endVector ε x₀ q‖⁻¹ • endVector ε x₀ q :=
    congrArg (fun x : (ClosedOrientedManifold.sphere 2).carrier =>
      (x.1 : EuclideanSpace ℝ (Fin 3))) h2
  rw [h, inv_one, one_smul] at h1
  exact h1

/-- For `ε = ±1` the map `endMap ε x₀` is differentiable where `ω₁² + ω₂² < 1`. -/
theorem mdifferentiableAt_endMap {ε x₀ : ℝ} (hε : ε ^ 2 = 1) {a : ℝ × ℝ}
    (ha : (a.2 - 1 / 2) ^ 2 + (x₀ - a.1) ^ 2 < 1) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (endMap ε x₀) a := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let U : TopologicalSpace.Opens (ℝ × ℝ) :=
    ⟨{q | (q.2 - 1 / 2) ^ 2 + (x₀ - q.1) ^ 2 < 1}, isOpen_lt (by fun_prop) continuous_const⟩
  let g : ℝ × ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 := endMap ε x₀
  have hU : ∀ q : U, (q.1.2 - 1 / 2) ^ 2 + (x₀ - q.1.1) ^ 2 < 1 := fun q => q.2
  have hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) ∞
      (fun q : U => endVector ε x₀ q.1) := fun q =>
    contMDiffAt_subtype_iff.2 (contDiffAt_endVector ε x₀ (hU q)).contMDiffAt
  have hs : ∀ q : U,
      endVector ε x₀ q.1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 :=
    fun q => mem_sphere_zero_iff_norm.2 (norm_endVector hε (hU q).le)
  have he : Set.codRestrict (fun q : U => endVector ε x₀ q.1)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1) hs = fun q : U => g q.1 :=
    funext fun q => Subtype.ext (coe_endMap hε (hU q).le).symm
  have hr : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (fun q : U => g q.1) := by
    rw [← he]
    exact hv.codRestrict_sphere hs
  have hg : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g a :=
    (contMDiffAt_subtype_iff (U := U) (f := g) (x := ⟨a, ha⟩)).1 (hr ⟨a, ha⟩)
  exact hg.mdifferentiableAt (by simp)

/-- The derivative of `endVector ε x₀` at `(x₀, 1/2)` in the direction `(0, -1)` is the vector
`(0, -1, 0)` of space. -/
theorem fderiv_endVector (ε x₀ : ℝ) :
    fderiv ℝ (endVector ε x₀) (x₀, 1 / 2) (0, -1) = -EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
  have hd : DifferentiableAt ℝ (endVector ε x₀) (x₀, 1 / 2) :=
    (contDiffAt_endVector ε x₀ (by simp)).differentiableAt (by simp)
  have hl : HasDerivAt (fun t : ℝ => ((x₀, 1 / 2) : ℝ × ℝ) + t • ((0 : ℝ), (-1 : ℝ)))
      ((0 : ℝ), (-1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : ℝ), (-1 : ℝ))).const_add
      ((x₀, 1 / 2) : ℝ × ℝ)
  have h1 : HasDerivAt (fun t : ℝ => endVector ε x₀ ((x₀, 1 / 2) + t • ((0 : ℝ), (-1 : ℝ))))
      (fderiv ℝ (endVector ε x₀) (x₀, 1 / 2) (0, -1)) 0 :=
    hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  have h3 : HasDerivAt (fun t : ℝ => ε * Real.sqrt (1 - t ^ 2)) 0 0 := by
    have h4 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) 0 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).const_sub 1
    simpa using (h4.sqrt (by simp)).const_mul ε
  have h2 : HasDerivAt (fun t : ℝ => endVector ε x₀ ((x₀, 1 / 2) + t • ((0 : ℝ), (-1 : ℝ))))
      (-EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 0 := by
    have h5 := hasDerivAt_vec3 h3 (hasDerivAt_id (0 : ℝ)).neg (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    convert h5 using 1
    · funext t
      simp [endVector]
    · ext i
      fin_cases i <;> simp
  exact h1.unique h2

omit [NeZero r] in
/-- At the end of the arc over `(x₀, 1/2)`, with `x₀ = 1/2 - ε/4` and `ε = ±1`, the embedding of
the tube is a product with the collar over a marked point at `(ε, 0, 0)` framed by the vector
`(0, 1, 0)`. -/
theorem isProductEnd_of_sign {ε x₀ : ℝ} (hε : ε = 1 ∨ ε = -1) (hx : x₀ = 1 / 2 - ε / 4)
    (d : Bool) (p : MarkedPoint r (ClosedOrientedManifold.sphere 2))
    (hc : typicalModule r 0 = p.colour) (hd : d = p.positive)
    (hpt : (p.pt.1 : EuclideanSpace ℝ (Fin 3)) = EuclideanSpace.single 0 ε)
    (hvec : spaceVector p.pt p.vec = EuclideanSpace.single 1 1) :
    IsProductEnd B.W.outCollar tubeNhd B.chart true
      ((x₀, 1 / 2), (0, -1), typicalModule r 0, d) p := by
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hU : IsOpen {q : ℝ × ℝ | (q.2 - 1 / 2) ^ 2 + (x₀ - q.1) ^ 2 < (1 / 8) ^ 2} :=
    isOpen_lt (by fun_prop) continuous_const
  have haU : ((x₀, 1 / 2) : ℝ × ℝ) ∈
      {q : ℝ × ℝ | (q.2 - 1 / 2) ^ 2 + (x₀ - q.1) ^ 2 < (1 / 8) ^ 2} := by
    simp
  have hga : endMap ε x₀ (x₀, 1 / 2) = p.pt := by
    apply Subtype.ext
    rw [coe_endMap hε2 (by simp), hpt]
    ext i
    fin_cases i <;> simp [endVector]
  refine ⟨hc, hd, endMap ε x₀, fun u => 1 / 2 + (1 - u) ^ 2 / 2,
    {q | (q.2 - 1 / 2) ^ 2 + (x₀ - q.1) ^ 2 < (1 / 8) ^ 2}, 1 / 8, hU, haU, by norm_num,
    Continuous.continuousOn (by fun_prop), ?_, ?_, hga, ?_, ?_⟩
  · rintro u ⟨h0, h1⟩
    constructor <;> nlinarith
  · have hk : ContinuousAt (fun u : ℝ => 1 / 2 + (1 - u) ^ 2 / 2) 0 := by fun_prop
    have hk' := hk.tendsto
    have h1 : (1 : ℝ) / 2 + (1 - 0) ^ 2 / 2 = level true := by
      norm_num [level]
    rw [h1] at hk'
    exact tendsto_nhdsWithin_of_tendsto_nhds hk'
  · have hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (endMap ε x₀) (x₀, 1 / 2) :=
      mdifferentiableAt_endMap hε2 (by simp)
    have key := spaceVector_mfderiv hg (0, -1)
    rw [hga] at key
    have hev : (fun q => ((endMap ε x₀ q).1 : EuclideanSpace ℝ (Fin 3))) =ᶠ[𝓝 (x₀, 1 / 2)]
        endVector ε x₀ := by
      filter_upwards [hU.mem_nhds haU] with q hq
      exact coe_endMap hε2 (le_of_lt (lt_trans hq (by norm_num)))
    rw [hev.fderiv_eq, fderiv_endVector] at key
    apply spaceVector_injective p.pt
    rw [map_neg, hvec]
    exact key
  · rintro q hq u ⟨hu0, hu1⟩
    have hq' : (q.2 - 1 / 2) ^ 2 + (x₀ - q.1) ^ 2 < (1 / 8) ^ 2 := hq
    have hdom : (ε * (1 - u), q.2 - 1 / 2, ε * (x₀ - q.1)) ∈ tubeDomain := by
      refine ⟨?_, ?_⟩
      · change |ε * (1 - u)| < 1
        have h1 : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
        rw [abs_mul, h1, one_mul, abs_lt]
        constructor <;> linarith
      · change (q.2 - 1 / 2) ^ 2 + (ε * (x₀ - q.1)) ^ 2 < (1 / 8) ^ 2
        rw [mul_pow, hε2, one_mul]
        exact hq'
    have hcube : cubeTube (ε * (1 - u), q.2 - 1 / 2, ε * (x₀ - q.1)) =
        (q.1, q.2, 1 / 2 + (1 - u) ^ 2 / 2) := by
      rcases hε with rfl | rfl
      · have hs : bendSide (1 * (1 - u)) = 1 := bendSide_of_ge (by linarith)
        have hc : bendCap (1 * (1 - u)) = 0 :=
          bendCap_of_le_abs (by rw [abs_of_pos] <;> linarith)
        simp only [cubeTube, hs, hc, hx, Prod.mk.injEq]
        exact ⟨by ring, by ring, by ring⟩
      · have hs : bendSide (-1 * (1 - u)) = -1 := bendSide_of_le (by linarith)
        have hc : bendCap (-1 * (1 - u)) = 0 :=
          bendCap_of_le_abs (by rw [abs_of_neg] <;> linarith)
        simp only [cubeTube, hs, hc, hx, Prod.mk.injEq]
        exact ⟨by ring, by ring, by ring⟩
    have hball : ballTube (ε * (1 - u), q.2 - 1 / 2, ε * (x₀ - q.1)) =
        ((1 - u) * (ε * Real.sqrt (1 - (q.2 - 1 / 2) ^ 2 - (x₀ - q.1) ^ 2)),
          (1 - u) * (q.2 - 1 / 2), (1 - u) * (ε * (x₀ - q.1))) := by
      rcases hε with rfl | rfl
      · rw [ballTube_of_ge (by simp only; linarith)]
        ext <;> simp
      · have h2 : (-1 * (x₀ - q.1)) ^ 2 = (x₀ - q.1) ^ 2 := by ring
        rw [ballTube_of_le (by simp only; linarith)]
        dsimp only
        rw [h2]
        ext <;> simp
    refine ⟨⟨_, hdom, hcube⟩, ?_⟩
    have hcoord : (Manifold.halfLineMk u).1 0 = u := Manifold.halfLineCoord_mk_of_nonneg hu0.le
    have hι : B.ι (B.W.outCollar (Manifold.halfLineMk u, endMap ε x₀ q)) =
        ballTube (ε * (1 - u), q.2 - 1 / 2, ε * (x₀ - q.1)) := by
      have h : B.ι (B.W.outCollar (Manifold.halfLineMk u, endMap ε x₀ q)) =
          ((1 - (Manifold.halfLineMk u).1 0) * (endMap ε x₀ q).1 0,
            (1 - (Manifold.halfLineMk u).1 0) * (endMap ε x₀ q).1 1,
            (1 - (Manifold.halfLineMk u).1 0) * (endMap ε x₀ q).1 2) :=
        B.ι_outCollar _ (by rw [hcoord]; exact hu1) _
      rw [h, hball, hcoord, coe_endMap hε2 (le_of_lt (lt_trans hq' (by norm_num)))]
      simp [endVector]
    change B.σ (tubeChart (q.1, q.2, 1 / 2 + (1 - u) ^ 2 / 2)) = _
    rw [← hcube, tubeChart_cubeTube hdom, ← hι, B.σ_ι]

omit [NeZero r] in
/-- At the end of the arc over `(1/4, 1/2)` the embedding of the tube is a product with the
collar over the negative marked point `(1, 0, 0)` of the sphere. -/
theorem isProductEnd_right :
    IsProductEnd B.W.outCollar tubeNhd B.chart true
      ((1 / 4, 1 / 2), (0, -1), typicalModule r 0, false) (sphereRightMark r) :=
  B.isProductEnd_of_sign (Or.inl rfl) (by norm_num) false (sphereRightMark r) rfl rfl rfl
    (spaceVector_sphereTangent rightPole _ (inner_single_one rightPole_one))

omit [NeZero r] in
/-- At the end of the arc over `(3/4, 1/2)` the embedding of the tube is a product with the
collar over the positive marked point `(-1, 0, 0)` of the sphere. -/
theorem isProductEnd_left :
    IsProductEnd B.W.outCollar tubeNhd B.chart true
      ((3 / 4, 1 / 2), (0, -1), typicalModule r 0, true) (sphereLeftMark r) :=
  B.isProductEnd_of_sign (Or.inr rfl) (by norm_num) true (sphereLeftMark r) rfl rfl rfl
    (spaceVector_sphereTangent leftPole _ (inner_single_one leftPole_one))

/-! ### The graph -/

variable (r) in
/-- The ribbon graph of the unit ball: the arc of the cube, carried into the ball by the
embedding of the tube. -/
def graph : CobordismGraph (S := DecoratedSurface.empty r) (S' := sphere r 0) B.W where
  bottom := Boundary.empty
  top := topBoundary r
  diagram := diagram r
  nhd := tubeNhd
  chart _ := B.chart
  isOpen_nhd := isOpen_tubeNhd
  support_subset_nhd := support_diagram_subset
  contMDiffOn_chart _ := B.contMDiffOn_chart
  injOn_chart _ := B.injOn_chart
  preservesAt_chart _ _ hp := B.preservesAt_chart hp
  bottom_end a ha := (Set.notMem_empty a ha).elim
  marks_bottom p hp := (Set.notMem_empty p hp).elim
  top_end := by
    have hne : tubeNhd.Nonempty := ⟨_, arc_mem_tubeNhd (s := 1 / 2) (by norm_num)⟩
    rintro a (rfl | rfl)
    · exact ⟨sphereRightMark r, Or.inl (Or.inr rfl), hne, B.isProductEnd_right⟩
    · exact ⟨sphereLeftMark r, Or.inl (Or.inl rfl), hne, B.isProductEnd_left⟩
  marks_top := by
    have hne : tubeNhd.Nonempty := ⟨_, arc_mem_tubeNhd (s := 1 / 2) (by norm_num)⟩
    rintro p ((rfl | rfl) | ⟨h, -⟩)
    · exact ⟨_, Or.inr rfl, hne, B.isProductEnd_left⟩
    · exact ⟨_, Or.inl rfl, hne, B.isProductEnd_right⟩
    · exact (h rfl).elim

/-! ### The points of the graph -/

/-- The embedding of the tube carries the arc to the diameter of the ball on the first axis. -/
theorem ι_chart_arc {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    B.ι (B.chart (arc s)) = (1 - 2 * s, 0, 0) := by
  rw [B.ι_chart (arc_mem_tubeNhd hs), arc, tubeChart_cubeTube (axis_mem_tubeDomain hs),
    ballTube_axis]

/-- The right pole of the sphere is the point `(1, 0, 0)` of the ball. -/
theorem ι_outEnd_rightPole : B.ι (B.W.outEnd rightPole) = (1, 0, 0) := by
  rw [B.ι_outEnd]
  simp [rightPole]

/-- The left pole of the sphere is the point `(-1, 0, 0)` of the ball. -/
theorem ι_outEnd_leftPole : B.ι (B.W.outEnd leftPole) = (-1, 0, 0) := by
  rw [B.ι_outEnd]
  simp [leftPole]

/-- The points of the graph are the points of the ball on the first axis. -/
theorem mem_support_graph_iff (w : B.W.carrier) :
    w ∈ (B.graph r).support ↔ (B.ι w).2.1 = 0 ∧ (B.ι w).2.2 = 0 := by
  have hsupp : (B.graph r).support =
      (⋃ _ : tubeNhd.Nonempty, B.chart '' ((diagram r).support ∩ openCube)) ∪
        B.W.inEnd '' (MarkedPoint.pt '' (DecoratedSurface.empty r).marks) ∪
        B.W.outEnd '' (MarkedPoint.pt '' (sphere r 0).marks) := rfl
  rw [hsupp, support_diagram_inter_openCube]
  constructor
  · rintro ((hw | hw) | hw)
    · obtain ⟨-, ⟨-, rfl⟩, -, ⟨s, hs, rfl⟩, rfl⟩ := hw
      rw [B.ι_chart_arc hs]
      exact ⟨rfl, rfl⟩
    · obtain ⟨-, ⟨m, hm, -⟩, -⟩ := hw
      exact (Set.notMem_empty m hm).elim
    · obtain ⟨-, ⟨m, hm, rfl⟩, rfl⟩ := hw
      rcases hm with (rfl | rfl) | ⟨h, -⟩
      · change (B.ι (B.W.outEnd leftPole)).2.1 = 0 ∧ (B.ι (B.W.outEnd leftPole)).2.2 = 0
        rw [B.ι_outEnd_leftPole]
        exact ⟨rfl, rfl⟩
      · change (B.ι (B.W.outEnd rightPole)).2.1 = 0 ∧ (B.ι (B.W.outEnd rightPole)).2.2 = 0
        rw [B.ι_outEnd_rightPole]
        exact ⟨rfl, rfl⟩
      · exact (h rfl).elim
  · rintro ⟨h1, h2⟩
    have hinj : Function.Injective B.ι := B.isSpaceModel.2.1
    have hball : B.ι w ∈ {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1} := by
      rw [← B.isSpaceModel.2.2.1]
      exact mem_range_self w
    have hx : (B.ι w).1 ^ 2 ≤ 1 := by
      have h : (B.ι w).1 ^ 2 + (B.ι w).2.1 ^ 2 + (B.ι w).2.2 ^ 2 ≤ 1 := hball
      rw [h1, h2] at h
      linarith
    have hw : B.ι w = ((B.ι w).1, 0, 0) := Prod.ext rfl (Prod.ext h1 h2)
    have hx1 : (B.ι w).1 ≤ 1 := by nlinarith
    have hx2 : -1 ≤ (B.ι w).1 := by nlinarith
    rcases eq_or_lt_of_le hx1 with h3 | h3
    · refine Or.inr ⟨rightPole, rightPole_mem_sphereMarks r 0, hinj ?_⟩
      rw [B.ι_outEnd_rightPole, hw, h3]
    rcases eq_or_lt_of_le hx2 with h4 | h4
    · refine Or.inr ⟨leftPole, leftPole_mem_sphereMarks r 0, hinj ?_⟩
      rw [B.ι_outEnd_leftPole, hw, ← h4]
    · have hs : (1 - (B.ι w).1) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      refine Or.inl (Or.inl (mem_iUnion.2 ⟨⟨_, arc_mem_tubeNhd hs⟩, _, ⟨_, hs, rfl⟩, hinj ?_⟩))
      rw [B.ι_chart_arc hs, hw]
      simp only [Prod.mk.injEq, and_true]
      ring

/-- The base points of the graph are at most one. -/
theorem subsingleton_basePoints : ((B.graph r).basePoints).Subsingleton := by
  have key : ∀ y ∈ (B.graph r).basePoints, (y : B.W.carrier) = B.W.outEnd bottomPole := by
    rintro y (⟨x, -, -⟩ | ⟨x, ⟨i, hi⟩, hx⟩)
    · exact isEmptyElim x
    · rw [← hx, ← hi]
      rfl
  intro y hy y' hy'
  exact Subtype.ext ((key y hy).trans (key y' hy').symm)

end Model

end CGP.UnitBall
