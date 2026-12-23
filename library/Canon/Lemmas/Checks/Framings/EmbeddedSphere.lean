/-
The unit sphere of `ℝ³` is not a framed manifold.
-/
import Canon.Lemmas.Bordism.Higher.TangentSpace
import Canon.Lemmas.FactorizationHomology.FramedManifold
import Canon.Lemmas.Topology.SphereVectorField

/-!
# The unit sphere is not a framed manifold

The vector that has the first basis vector as its coordinates, at each point of a framed surface,
is a continuous tangent vector field without zeros.  The unit sphere of `ℝ³` has none.

* `Checks.Framings.exists_curve_of_mem_graph`: the vectors of a framed manifold are velocities of
  curves in it.
* `Checks.Framings.continuous_of_mem_graph`: the vectors with given coordinates form a continuous
  vector field.
* `Checks.Framings.support_ne_sphere`: no framed surface is the unit sphere of `ℝ³`.
-/

open Topology Metric
open FactorizationHomology HigherBord

namespace Checks.Framings

variable {n : ℕ}

/-- The vectors at a point of a framed manifold are velocities of curves in the manifold. -/
theorem exists_curve_of_mem_graph (M : FramedManifold n) {y u : Inf n} {v : Fin n → ℝ}
    (h : (y, u, v) ∈ M.graph) :
    ∃ γ : ℝ → Inf n, γ 0 = y ∧ (∀ᶠ t in 𝓝 0, γ t ∈ M.support) ∧
      (∀ i, HasDerivAt (fun t => (γ t).1 i) (u.1 i) 0) ∧
      ∀ i, HasDerivAt (fun t => (γ t).2 i) (u.2 i) 0 := by
  obtain ⟨r, S, φ, hS, -, hG⟩ := M.isFramingGraph
  have hsupp : ∀ q ∈ S, toInf r n q ∈ M.support := fun q hq =>
    ⟨toInf r n 0, φ ⟨q, hq⟩ 0, hG ▸ ⟨⟨q, hq⟩, 0, rfl⟩⟩
  rw [hG] at h
  obtain ⟨⟨x, hx⟩, ⟨w, hw⟩, h⟩ := h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, -⟩ := h
  obtain ⟨c, F, -, hF⟩ := hS x hx
  obtain ⟨γ, hγ, rfl, hγS⟩ :=
    hF.exists_curve hx (LinearMap.mem_ker.1 (tangentSpace_eq_ker hF hx ▸ hw))
  refine ⟨fun t => toInf r n (γ t), rfl, hγS.mono fun t ht => hsupp _ ht, fun i => ?_,
    hasDerivAt_pi.1 hγ.snd⟩
  by_cases hi : i < r
  · simpa [toInf, extendZero, hi] using hasDerivAt_pi.1 hγ.fst ⟨i, hi⟩
  · simpa [toInf, extendZero, hi] using hasDerivAt_const (0 : ℝ) (0 : ℝ)

/-- The vectors with given coordinates form a continuous vector field on a framed manifold. -/
theorem continuous_of_mem_graph (M : FramedManifold n) {X : Type*} [TopologicalSpace X]
    {y u : X → Inf n} (hy : Continuous y) {v : Fin n → ℝ} (h : ∀ x, (y x, u x, v) ∈ M.graph) :
    Continuous u := by
  obtain ⟨r, S, φ, -, hφ, hG⟩ := M.isFramingGraph
  simp only [hG] at h
  choose a b hab using h
  simp only [Prod.mk.injEq] at hab
  have ha : Continuous a := continuous_induced_rng.2
    ((isEmbedding_toInf r n).continuous_iff.2 (hy.congr fun x => (hab x).1))
  have h₁ : Continuous fun x => (hφ.homeomorph.symm (a x, v)).1.2 :=
    continuous_snd.comp (continuous_subtype_val.comp
      (hφ.homeomorph.symm.continuous.comp (ha.prodMk continuous_const)))
  refine ((continuous_toInf r n).comp h₁).congr fun x => ?_
  have h₂ : hφ.homeomorph.symm (a x, v) = ⟨(a x, b x), (b x).2⟩ :=
    hφ.homeomorph.symm_apply_eq.2 (Prod.ext rfl (hab x).2.2)
  rw [Function.comp_apply, h₂, (hab x).2.1]

/-- The zero vector has the coordinates zero. -/
theorem eq_zero_of_mem_graph (M : FramedManifold n) {y : Inf n} {v : Fin n → ℝ}
    (h : (y, 0, v) ∈ M.graph) : v = 0 := by
  obtain ⟨r, S, φ, -, -, hG⟩ := M.isFramingGraph
  rw [hG] at h
  obtain ⟨x, w, h⟩ := h
  simp only [Prod.mk.injEq] at h
  have hw : w = 0 := Subtype.ext (toInf_injective r n (h.2.1.symm.trans (toInf_map_zero r n).symm))
  rw [h.2.2, hw, map_zero]

/-- **No framed surface is the unit sphere of `ℝ³`.** -/
theorem support_ne_sphere (M : FramedManifold 2) :
    M.support ≠ {y | y.1 0 ^ 2 + y.2 0 ^ 2 + y.2 1 ^ 2 = 1 ∧ ∀ i, y.1 (i + 1) = 0} := by
  intro hM
  let q : EuclideanSpace ℝ (Fin 3) → Inf 2 := fun v => (Pi.single 0 (v 0), ![v 1, v 2])
  have hqc : Continuous q := by
    refine Continuous.prodMk ?_ ?_
    · exact (continuous_single 0).comp (by fun_prop)
    · fun_prop
  have hq (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : q v ∈ M.support := by
    have hv := mem_sphere_zero_iff_norm.1 v.2
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at hv
    rw [hM]
    simpa [q] using hv
  choose u hu using fun v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
    M.exists_mem (hq v) (Pi.single 0 1)
  have huc : Continuous u := continuous_of_mem_graph M (hqc.comp continuous_subtype_val) hu
  have hcurve (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      (q v).1 0 * (u v).1 0 + (q v).2 0 * (u v).2 0 + (q v).2 1 * (u v).2 1 = 0 ∧
        ∀ i, (u v).1 (i + 1) = 0 := by
    obtain ⟨γ, hγ0, hγM, h₁, h₂⟩ := exists_curve_of_mem_graph M (hu v)
    rw [hM] at hγM
    constructor
    · have h := (((h₁ 0).pow 2).add ((h₂ 0).pow 2)).add ((h₂ 1).pow 2)
      have h' := h.unique ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq
        (hγM.mono fun t ht => ht.1))
      rw [hγ0] at h'
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h'
      linarith
    · exact fun i => (h₁ (i + 1)).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
        (hγM.mono fun t ht => ht.2 i))
  obtain ⟨v, hv⟩ := EuclideanSpace.exists_eq_zero_of_tangent_sphere
    (w := fun v => !₂[(u v).1 0, (u v).2 0, (u v).2 1]) (by fun_prop) fun v => by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simpa [q, mul_comm] using (hcurve v).1
  have h₀ : (u v).1 0 = 0 := by simpa using congrFun (congrArg WithLp.ofLp hv) 0
  have h₁ : (u v).2 0 = 0 := by simpa using congrFun (congrArg WithLp.ofLp hv) 1
  have h₂ : (u v).2 1 = 0 := by simpa using congrFun (congrArg WithLp.ofLp hv) 2
  have huv : u v = 0 := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · cases i with
      | zero => exact h₀
      | succ i => exact (hcurve v).2 i
    · fin_cases i
      exacts [h₁, h₂]
  have h := eq_zero_of_mem_graph M (huv ▸ hu v)
  simpa using congrFun h 0

end Checks.Framings
