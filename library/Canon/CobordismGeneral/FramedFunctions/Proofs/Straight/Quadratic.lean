import Canon.Lemmas.CobordismGeneral.FramedFunctions.Anchors
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.FibrewiseCalculus
import Canon.Other.Proofs.Lemmas.HigherCategory.Manifold.SmoothAlongFibres
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Maps quadratic near small clusters

A map which is a polynomial of degree two has its derivative affine in the point and its second
derivative constant, both linear in the coefficients.  So convex conditions on these two are
convex conditions on the coefficients, and a selection over small clusters gives near a compact
set a map which is smooth along fibres and near each point a polynomial with prescribed first two
derivatives.

## Main definitions

* `CobordismGeneral.FramedFunctions.quadraticMap`, `quadraticDeriv`: a polynomial of degree two
  and its derivative.

## Main results

* `CobordismGeneral.FramedFunctions.quadraticMap_add_sub`: the difference of two values is the
  mean of the derivatives on the difference.
* `CobordismGeneral.FramedFunctions.exists_quadraticMap`: the selection.
-/

open Set Filter Canon.Bordism
open scoped Topology ContDiff

noncomputable section

-- The second derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.FramedFunctions

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- The polynomial with a linear and a bilinear coefficient. -/
def quadraticMap (z : (E →L[ℝ] G) × (E →L[ℝ] E →L[ℝ] G)) (e : E) : G :=
  z.1 e + z.2 e e

/-- Its derivative. -/
def quadraticDeriv (z : (E →L[ℝ] G) × (E →L[ℝ] E →L[ℝ] G)) (e : E) : E →L[ℝ] G :=
  z.1 + (z.2 e + z.2.flip e)

/-- The polynomial is smooth in coefficients and point. -/
theorem contDiff_quadraticMap :
    ContDiff ℝ ∞ fun w : E × (E →L[ℝ] G) × (E →L[ℝ] E →L[ℝ] G) ↦ quadraticMap w.2 w.1 :=
  (contDiff_snd.fst.clm_apply contDiff_fst).add
    ((contDiff_snd.snd.clm_apply contDiff_fst).clm_apply contDiff_fst)

/-- The derivative of the polynomial. -/
theorem hasFDerivAt_quadraticMap (z : (E →L[ℝ] G) × (E →L[ℝ] E →L[ℝ] G)) (e : E) :
    HasFDerivAt (quadraticMap z) (quadraticDeriv z e) e :=
  (z.1.hasFDerivAt.add ((z.2.hasFDerivAt).clm_apply (hasFDerivAt_id e))).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by simp [quadraticDeriv])

/-- The second derivative of the polynomial is the symmetrised bilinear coefficient. -/
theorem fderiv_fderiv_quadraticMap (z : (E →L[ℝ] G) × (E →L[ℝ] E →L[ℝ] G)) (e : E) :
    fderiv ℝ (fderiv ℝ (quadraticMap z)) e = z.2 + z.2.flip := by
  rw [show fderiv ℝ (quadraticMap z) = fun y ↦ z.1 + (z.2 y + z.2.flip y) from
    funext fun y ↦ (hasFDerivAt_quadraticMap z y).fderiv]
  exact ((z.2.hasFDerivAt.add z.2.flip.hasFDerivAt).const_add z.1).fderiv

/-- **The difference of two values** is the mean of the derivatives at the two points on the
difference of these. -/
theorem quadraticMap_add_sub (z : (E →L[ℝ] G) × (E →L[ℝ] E →L[ℝ] G)) (e d : E) :
    quadraticMap z (e + d) - quadraticMap z e =
      (2⁻¹ : ℝ) • (quadraticDeriv z e + quadraticDeriv z (e + d)) d := by
  simp only [quadraticMap, quadraticDeriv, map_add, add_apply, ContinuousLinearMap.flip_apply]
  module

/-- A polynomial with given derivative and symmetric second derivative at a point. -/
theorem exists_quadraticMap_jet (e : E) (A : E →L[ℝ] G) {B : E →L[ℝ] E →L[ℝ] G}
    (hB : ∀ u v, B u v = B v u) :
    ∃ z : (E →L[ℝ] G) × (E →L[ℝ] E →L[ℝ] G),
      quadraticDeriv z e = A ∧ z.2 + z.2.flip = B := by
  refine ⟨(A - B e, (2⁻¹ : ℝ) • B), ?_, ?_⟩
  · ext u
    simp only [quadraticDeriv, add_apply, sub_apply, smul_apply, ContinuousLinearMap.flip_apply,
      hB u e]
    module
  · ext u v
    simp only [add_apply, smul_apply, ContinuousLinearMap.flip_apply, hB v u]
    module

variable {E₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] {P : Type*} [TopologicalSpace P]
  [T2Space P] [CompactSpace P]

/-- **Selection of quadratic maps.** If over each parameter a compact set lies in disjoint open
sets, each with a polynomial on `E₀` whose first two derivatives at the images under `π` are in the
convex sets `J` near the points of the set in it, then near the set there is a map smooth along
fibres which near each point is such a polynomial composed with `π`. -/
theorem exists_quadraticMap (π : E →L[ℝ] E₀) {K : Set (E × P)} (hK : IsCompact K)
    {J : E × P → Set ((E₀ →L[ℝ] G) × (E₀ →L[ℝ] E₀ →L[ℝ] G))} (hJ : ∀ q, Convex ℝ (J q))
    (hclusters : ∀ p, ∃ (l : ℕ) (V : Fin l → Set E)
      (g : Fin l → (E₀ →L[ℝ] G) × (E₀ →L[ℝ] E₀ →L[ℝ] G)),
      (∀ i, IsOpen (V i)) ∧ Pairwise (Function.onFun Disjoint V) ∧
      (∀ e, (e, p) ∈ K → e ∈ ⋃ i, V i) ∧
      ∀ i, ∀ e ∈ V i, (e, p) ∈ K → ∀ᶠ y in 𝓝 (e, p),
        (quadraticDeriv (g i) (π y.1), (g i).2 + (g i).2.flip) ∈ J y) :
    ∃ (U : Set (E × P)) (z : E × P → (E₀ →L[ℝ] G) × (E₀ →L[ℝ] E₀ →L[ℝ] G)),
      IsOpen U ∧ K ⊆ U ∧ IsSmoothAlongFibres (fun q ↦ quadraticMap (z q) (π q.1)) U ∧
      ∀ q ∈ U, (quadraticDeriv (z q) (π q.1), (z q).2 + (z q).2.flip) ∈ J q ∧
        (∀ᶠ y in 𝓝 q, z y = z (q.1, y.2)) ∧
        (fun e ↦ quadraticMap (z (e, q.2)) (π e)) =ᶠ[𝓝 q.1]
          (fun e ↦ quadraticMap (z q) (π e)) ∧
        Canon.Bordism.fibreDeriv (fun q ↦ quadraticMap (z q) (π q.1)) q =
          (quadraticDeriv (z q) (π q.1)).comp π := by
  have ht : ∀ q : E × P, Convex ℝ {z : (E₀ →L[ℝ] G) × (E₀ →L[ℝ] E₀ →L[ℝ] G) |
      (quadraticDeriv z (π q.1), z.2 + z.2.flip) ∈ J q} := fun q z hz z' hz' a b ha hb hab ↦ by
    have h := hJ q hz hz' ha hb hab
    simp only [Prod.smul_mk, Prod.mk_add_mk] at h
    change (_, _) ∈ J q
    convert h using 2
    · ext v
      simp only [quadraticDeriv, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        add_apply, smul_apply, ContinuousLinearMap.flip_apply]
      module
    · ext u v
      simp only [Prod.snd_add, Prod.smul_snd, add_apply, smul_apply,
        ContinuousLinearMap.flip_apply]
      module
  obtain ⟨U, z, hU, hKU, hz, hzt, hloc⟩ := exists_clusterSelection hK ht hclusters
  have hev : ∀ q ∈ U, (fun e ↦ quadraticMap (z (e, q.2)) (π e)) =ᶠ[𝓝 q.1]
      fun e ↦ quadraticMap (z q) (π e) := fun q hq ↦
    (((Continuous.prodMk_left q.2).tendsto q.1).eventually (hloc q hq)).mono
      fun e he ↦ congrArg (quadraticMap · (π e)) he
  have hs := IsSmoothAlongFibres.of_contDiff_param
    ((contDiff_quadraticMap (E := E₀) (G := G)).comp
      ((π.contDiff.comp contDiff_fst).prodMk contDiff_snd))
    (φ := fun q : U ↦ z q) hz.domRestrict univ
  refine ⟨U, z, hU, hKU, ⟨fun q hq ↦ ?_, fun i ↦ continuousOn_iff_continuous_domRestrict.2 ?_⟩,
    fun q hq ↦ ⟨hzt q hq, hloc q hq, hev q hq, ?_⟩⟩
  · exact ((hs.1 (q.1, ⟨q, hq⟩) trivial).congr_of_eventuallyEq (hev q hq) :)
  · refine ((continuousOn_univ.1 (hs.2 i)).comp
      (continuous_fst.comp continuous_subtype_val |>.prodMk continuous_id)).congr fun q => ?_
    exact ((hev q.1 q.2).iteratedFDeriv ℝ i).eq_of_nhds.symm
  · rw [Canon.Bordism.fibreDeriv, (hev q hq).fderiv_eq]
    exact ((hasFDerivAt_quadraticMap (z q) (π q.1)).comp q.1 π.hasFDerivAt).fderiv

end CobordismGeneral.FramedFunctions
