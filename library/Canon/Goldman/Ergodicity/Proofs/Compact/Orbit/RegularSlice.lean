/-
Regular values are dense along analytic families.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.AnalyticVelocity
import Canon.Goldman.Ergodicity.Proofs.Compact.Torus.Regular
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.LinearAlgebra.Determinant

/-!
# Regular values along an analytic family

Adding to `Ad a - 1` a projection onto the vectors fixed at a regular value gives a map whose
determinant does not vanish there, and where it does not vanish no more vectors are fixed.  So an
analytic family with one regular value on a convex open set takes regular values on an open dense
part of it.

## Main results

* `Goldman.CompactErgodicity.Orbit.exists_open_dense_regular`: the density.
-/

open Filter Function Module Set LieGroup LieGroup.ChartCalculus
open scoped Manifold ContDiff Topology

noncomputable section

namespace Goldman.CompactErgodicity.Orbit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  (Bc : E →L[ℝ] E →L[ℝ] ℝ)
  (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hsym : ∀ a b : E, Bc a b = Bc b a) (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a)
  {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] {ρ : G →* A}
  (hρ : Continuous ρ) (hinj : Injective ρ)

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  [LieGroup 𝓘(ℝ, E) ∞ G] in
include hB hpos in
/-- A fixed vector of the form `Ad a q - q` is zero. -/
theorem chartAd_sub_self_eq_zero_of_fixed {a : G} {q : E}
    (h : chartAd 𝓘(ℝ, E) a (chartAd 𝓘(ℝ, E) a q - q) = chartAd 𝓘(ℝ, E) a q - q) :
    chartAd 𝓘(ℝ, E) a q - q = 0 := by
  set x := chartAd 𝓘(ℝ, E) a q - q
  refine by_contra fun hne => (hpos x hne).ne' ?_
  have h1 := hB a q x
  rw [h] at h1
  calc Bc x x = Bc (chartAd 𝓘(ℝ, E) a q) x - Bc q x := by rw [← sub_apply, ← map_sub]
    _ = 0 := by rw [h1, sub_self]

include hB hsym hpos hρ hinj in
/-- **Regular values are dense.**  A family that is analytic in a faithful representation on a
convex open set and regular at one of its points is regular on an open dense part of the set. -/
theorem exists_open_dense_regular {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {y : X → G} {C : Set X} (hCo : IsOpen C) (hC : Convex ℝ C)
    (han : AnalyticOnNhd ℝ (fun x => ρ (y x)) C) {x₀ : X} (hx₀ : x₀ ∈ C)
    (hreg : ∀ u v, chartAd 𝓘(ℝ, E) (y x₀) u = u → chartAd 𝓘(ℝ, E) (y x₀) v = v →
      structureForm 𝓘(ℝ, E) G u v = 0) :
    ∃ O, IsOpen O ∧ O ⊆ C ∧ C ⊆ closure O ∧ ∀ x ∈ O, ∀ u v,
      chartAd 𝓘(ℝ, E) (y x) u = u → chartAd 𝓘(ℝ, E) (y x) v = v →
        structureForm 𝓘(ℝ, E) G u v = 0 := by
  obtain ⟨t, -, habel, hmax⟩ := exists_maximalAbelian (G := G) (s := (⊥ : Submodule ℝ E))
    fun x hx y _ => by simp [(Submodule.mem_bot ℝ).1 hx]
  let T : X → E →L[ℝ] E := fun x => chartAd 𝓘(ℝ, E) (y x) - ContinuousLinearMap.id ℝ E
  have hT : AnalyticOnNhd ℝ T C := fun x hx =>
    (analyticOnNhd_chartAd_of_rep hρ hinj han x hx).sub analyticAt_const
  set K := LinearMap.ker ((chartAd 𝓘(ℝ, E) (y x₀)).toLinearMap - LinearMap.id) with hK
  obtain ⟨P, hP⟩ := K.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  let L : X → E →L[ℝ] E := fun x => T x + LinearMap.toContinuousLinearMap (K.subtype ∘ₗ P)
  have hLinj : Injective (L x₀) := by
    refine (injective_iff_map_eq_zero (L x₀)).2 fun v hv => ?_
    replace hv : (chartAd 𝓘(ℝ, E) (y x₀) v - v) + (P v : E) = 0 := hv
    have hfix : ∀ u ∈ K, chartAd 𝓘(ℝ, E) (y x₀) u = u := fun u hu => by
      simpa [hK, sub_eq_zero] using hu
    have hmem : chartAd 𝓘(ℝ, E) (y x₀) v - v ∈ K := by
      rw [eq_neg_of_add_eq_zero_left hv]
      exact K.neg_mem (P v).2
    have hd := chartAd_sub_self_eq_zero_of_fixed Bc hB hpos (hfix _ hmem)
    have hvK : v ∈ K := by simpa [hK] using hd
    rw [hd, zero_add, show P v = (⟨v, hvK⟩ : K) from LinearMap.congr_fun hP ⟨v, hvK⟩] at hv
    exact hv
  classical
  let e := Module.finBasis ℝ E
  let D : X → ℝ := fun x => e.det fun i => L x (e i)
  have hD : AnalyticOnNhd ℝ D C := fun x hx => by
    simp only [D, Basis.det_apply, Matrix.det_apply, Basis.toMatrix_apply]
    refine Finset.analyticAt_fun_sum _ fun σ _ => ?_
    simp only [Units.smul_def, zsmul_eq_mul]
    exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ =>
      ((LinearMap.toContinuousLinearMap (e.coord (σ i))).analyticAt _).comp
        (((ContinuousLinearMap.apply ℝ E (e i)).analyticAt _).comp
          ((hT x hx).add analyticAt_const)))
  have hDet : ∀ x, D x = LinearMap.det (L x).toLinearMap := fun x => by
    rw [show D x = e.det ((L x).toLinearMap ∘ e) from rfl, Basis.det_comp, e.det_self, mul_one]
  have hD₀ : D x₀ ≠ 0 := by
    rw [hDet]
    exact (LinearEquiv.ofInjectiveEndo (L x₀).toLinearMap hLinj).isUnit_det'.ne_zero
  refine ⟨{x ∈ C | D x ≠ 0}, hD.continuousOn.isOpen_inter_preimage hCo isOpen_ne,
    fun x hx => hx.1, fun x hx => mem_closure_iff_nhds.2 fun N hN => ?_, fun x hx => ?_⟩
  · by_contra hne
    refine hD₀ (hD.eqOn_zero_of_preconnected_of_eventuallyEq_zero hC.isPreconnected hx ?_ hx₀)
    filter_upwards [hN, hCo.mem_nhds hx] with z hzN hzC
    exact by_contra fun h => hne ⟨z, hzN, hzC, h⟩
  · refine (regular_iff_finrank_fixed_le Bc hB hpos habel hmax hsym (y x)).2 (le_trans ?_
      ((regular_iff_finrank_fixed_le Bc hB hpos habel hmax hsym (y x₀)).1 hreg))
    have hinjx : Injective (L x).toLinearMap := by
      refine LinearMap.ker_eq_bot.1 (by_contra fun h => hx.2 ?_)
      rw [hDet]
      exact LinearMap.det_eq_zero_iff_ker_ne_bot.2 h
    refine LinearMap.finrank_le_finrank_of_injective (f := P.domRestrict _) fun u v huv => ?_
    refine Subtype.ext (hinjx ?_)
    have hu : T x (u : E) = 0 := u.2
    have hv : T x (v : E) = 0 := v.2
    replace huv : P (u : E) = P (v : E) := huv
    show T x (u : E) + (P (u : E) : E) = T x (v : E) + (P (v : E) : E)
    rw [hu, hv, huv]

end Goldman.CompactErgodicity.Orbit
