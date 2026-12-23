/-
The metric of a product chart is `h(x) + dy²`.
-/
import Canon.Lemmas.FurtherTheory.Gauge.ProductChartCollar

/-!
# The metric in a product chart

A chart with coordinates `(x, y)` is a product chart of a Riemannian four-manifold with boundary
exactly when the metric is `∑ hₐᵦ(x) dxᵃ dxᵇ + dy²` in it, with a smooth Riemannian metric `h` on
the open set of the tangential coordinates `x`.

## Main result

* `ChecksProductChart.isProductChart_iff`: this equivalence.
-/

open Set Filter Module KapustinWitten
open scoped Manifold ContDiff Bundle Topology Matrix

noncomputable section

namespace ChecksProductChart

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : W => TangentSpace (𝓡∂ 4) x)}
  {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}

/-- The metric on two vectors with the coordinates `v` and `w` at the point with coordinates `z`. -/
def metricIn (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x))
    (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) (z v w : Coord) : ℝ :=
  g.inner (param φ z) (mfderivWithin 𝓘(ℝ, Coord) (𝓡∂ 4) (param φ) (domain φ) z v)
    (mfderivWithin 𝓘(ℝ, Coord) (𝓡∂ 4) (param φ) (domain φ) z w)

/-- The metric on two vectors from the Gram matrix. -/
theorem metricIn_eq_sum (z v w : Coord) :
    metricIn g φ z v w = ∑ μ, ∑ ν, gram g φ z μ ν * (v μ * w ν) := by
  let B : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := g.inner (param φ z)
  let L : Coord →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    mfderivWithin 𝓘(ℝ, Coord) (𝓡∂ 4) (param φ) (domain φ) z
  have hG : ∀ μ ν, gram g φ z μ ν = B (L (Pi.single μ 1)) (L (Pi.single ν 1)) := fun _ _ => rfl
  have hs : ∀ u : Coord, u = ∑ μ, u μ • (Pi.single μ 1 : Coord) := fun u =>
    (pi_eq_sum_univ' u).trans (Finset.sum_congr rfl fun μ _ => congrArg _
      (funext fun ν => by simp [Pi.single_apply, eq_comm]))
  show B (L v) (L w) = _
  conv_lhs => rw [hs v, hs w]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, hG,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W] in
/-- Near a tangential coordinate vector of the chart the points of one height lie in the chart. -/
theorem eventually_snoc_mem {z : Coord} (hz : z ∈ domain φ) :
    ∀ᶠ x : Fin 3 → ℝ in 𝓝 (Fin.init z), (Fin.snoc x (z 3) : Coord) ∈ domain φ := by
  obtain ⟨U, hU, hUe⟩ := exists_isOpen_domain_eq φ
  have hc : Continuous fun x : Fin 3 → ℝ => (Fin.snoc x (z 3) : Coord) :=
    continuous_pi fun μ => by
      refine Fin.lastCases ?_ (fun a => ?_) μ
      · simp only [Fin.snoc_last]
        exact continuous_const
      · simp only [Fin.snoc_castSucc]
        exact continuous_apply a
  have hzU : (Fin.snoc (Fin.init z) (z 3) : Coord) ∈ U := by
    have h : z ∈ U ∩ _ := hUe ▸ hz
    rw [show (Fin.snoc (Fin.init z) (z 3) : Coord) = z from Fin.snoc_init_self z]
    exact h.1
  filter_upwards [hc.continuousAt.preimage_mem_nhds (hU.mem_nhds hzU)] with x hx
  rw [hUe]
  exact ⟨hx, by simpa [Fin.snoc] using nonneg_of_mem_domain hz⟩

/-- **The metric of a product chart is `h(x) + dy²`**, with a smooth Riemannian metric `h` on the
open set of the tangential coordinates. -/
theorem isProductChart_iff : IsProductChart g φ ↔
    φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W ∧ IsOpen (Fin.init '' domain φ) ∧
      ∃ h : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ,
        (∀ a b, ContDiffOn ℝ ∞ (fun x => h x a b) (Fin.init '' domain φ)) ∧
        (∀ x ∈ Fin.init '' domain φ, (h x).PosDef) ∧
        ∀ z ∈ domain φ, ∀ v w : Coord, metricIn g φ z v w =
          ∑ a, ∑ b, h (Fin.init z) a b * (v a.castSucc * w b.castSucc) + v 3 * w 3 := by
  have e3 : Fin.last 3 = (3 : Fin 4) := rfl
  constructor
  · rintro ⟨hφ, h1, h2⟩
    have hopen : IsOpen (Fin.init '' domain φ) := isOpen_iff_mem_nhds.2 <| by
      rintro _ ⟨z, hz, rfl⟩
      filter_upwards [eventually_snoc_mem hz] with x hx
      exact ⟨_, hx, Fin.init_snoc _ _⟩
    let pt : (Fin 3 → ℝ) → Coord := Function.invFunOn Fin.init (domain φ)
    have hpt : ∀ x ∈ Fin.init '' domain φ, pt x ∈ domain φ ∧ Fin.init (pt x) = x := fun x hx =>
      ⟨Function.invFunOn_mem hx, Function.invFunOn_eq hx⟩
    let h : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun x a b =>
      gram g φ (pt x) a.castSucc b.castSucc
    have hh : ∀ z ∈ domain φ, ∀ a b, h (Fin.init z) a b = gram g φ z a.castSucc b.castSucc :=
      fun z hz a b => by
        obtain ⟨hm, he⟩ := hpt _ ⟨z, hz, rfl⟩
        exact congrFun (congrFun (h2 _ hm z hz he) _) _
    refine ⟨hφ, hopen, h, fun a b => ?_, fun x hx => ?_, fun z hz v w => ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      have hs : ContDiff ℝ ∞ fun x : Fin 3 → ℝ => (Fin.snoc x (z 3) : Coord) :=
        contDiff_pi.2 fun μ => by
          refine Fin.lastCases ?_ (fun a => ?_) μ
          · simp only [Fin.snoc_last]
            exact contDiff_const
          · simp only [Fin.snoc_castSucc]
            exact contDiff_apply ℝ ℝ a
      have hc : ContDiffOn ℝ ∞ (fun x => gram g φ (Fin.snoc x (z 3)) a.castSucc b.castSucc)
          {x | (Fin.snoc x (z 3) : Coord) ∈ domain φ} :=
        (contDiffOn_gram g hφ a.castSucc b.castSucc).comp hs.contDiffOn fun _ hx => hx
      refine ((hc.contDiffAt (eventually_snoc_mem hz)).congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [eventually_snoc_mem hz] with x hx
      simpa only [Fin.init_snoc] using hh _ hx a b
    · obtain ⟨hm, -⟩ := hpt x hx
      refine Matrix.PosDef.of_dotProduct_mulVec_pos
        (Matrix.ext fun _ _ => g.symm _ _ _) fun c hc => ?_
      obtain ⟨h0, h0'⟩ := FurtherTheory.NahmPole.tangential_square (g := g) hφ hm c
      refine lt_of_lt_of_eq (lt_of_le_of_ne h0 fun he => hc (h0' he.symm)) ?_
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, h, Pi.star_apply, star_trivial]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · have h3a : ∀ a : Fin 3, gram g φ z 3 a.castSucc = 0 := fun a =>
        (g.symm _ _ _).trans ((h1 z hz).2 a)
      rw [metricIn_eq_sum]
      simp only [Fin.sum_univ_castSucc (n := 3), e3, (h1 z hz).1, (h1 z hz).2, h3a, hh z hz,
        zero_mul, add_zero, one_mul, Finset.sum_const_zero, zero_add]
  · rintro ⟨hφ, -, h, -, -, hm⟩
    have hG : ∀ z ∈ domain φ, ∀ μ ν, gram g φ z μ ν =
        ∑ a, ∑ b, h (Fin.init z) a b * ((Pi.single μ 1 : Coord) a.castSucc *
          (Pi.single ν 1 : Coord) b.castSucc) +
            (Pi.single μ 1 : Coord) 3 * (Pi.single ν 1 : Coord) 3 :=
      fun z hz μ ν => hm z hz _ _
    have h3 : ∀ a : Fin 3, (Pi.single 3 1 : Coord) a.castSucc = 0 := fun a =>
      Pi.single_eq_of_ne (Fin.castSucc_lt_last a).ne _
    have h3' : ∀ a : Fin 3, (Pi.single a.castSucc 1 : Coord) 3 = 0 := fun a =>
      Pi.single_eq_of_ne (Fin.castSucc_lt_last a).ne' _
    refine ⟨hφ, fun z hz => ⟨?_, fun a => ?_⟩, fun z hz z' hz' he => ?_⟩
    · simp [hG z hz, h3]
    · simp [hG z hz, h3, h3']
    · ext μ ν
      rw [hG z hz, hG z' hz', he]

end ChecksProductChart

end
