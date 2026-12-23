/-
Endomorphisms of a bundle along a holomorphic curve, in coordinates.
-/
import Canon.Lemmas.BareCurves.Linear.Adapted
import Canon.Lemmas.BareCurves.Linear.NormalPlanes

/-!
# Bundles along a curve in coordinates

A complex bundle along a compact holomorphic curve with boundary is a summand of the trivial bundle
`ℂ ^ n` with the real form `ℝ ^ n`.  Complex endomorphisms of `ℂ ^ n` that keep the bundle give
rotations of the normal planes and automorphisms of them.

## Main definitions

* `BareCurves.IsSplitting J i u π a b`: the bundle `π` as a summand.
* `BareCurves.bundleMap a b T`: the endomorphisms of the bundle.

## Main results

* `BareCurves.exists_isSplitting`: bundles are summands.
* `BareCurves.IsSplitting.contMDiff_bundleMap`: smooth families of endomorphisms.
* `BareCurves.IsSplitting.isBoundaryRotation`: rotations of the normal planes.
* `BareCurves.IsSplitting.isPlaneAutomorphism`: automorphisms.
-/

open Manifold Module Set SkeinCount
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] {n : ℕ}

/-- The bundle `π` along the curve is a summand of the trivial bundle `ℂ ^ n` with the real form
`ℝ ^ n`: `a` embeds it, and `b` projects to it. -/
structure IsSplitting (J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (i : M → X) (u : S → X) (π : S → E →L[ℝ] E) (a : S → E →L[ℝ] (Fin n → ℂ))
    (b : S → (Fin n → ℂ) →L[ℝ] E) : Prop where
  contMDiff : ∀ w, IsSmoothAlong u w → ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ fun p => a p (w p)
  isSmoothAlong : ∀ z, ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ z → IsSmoothAlong u fun p => b p (z p)
  apply_apply : ∀ p v, b p (a p v) = π p v
  apply_proj : ∀ p v, a p (π p v) = a p v
  apply_structure : ∀ p v, a p (structureAt J (u p) v) = Complex.I • a p v
  apply_I_smul : ∀ p z, b p (Complex.I • z) = structureAt J (u p) (b p z)
  star_apply : ∀ p ∈ (𝓡∂ 2).boundary S, ∀ m, i m = u p → ∀ v,
    star (a p (threefoldDeriv i m v)) = a p (threefoldDeriv i m v)
  exists_eq : ∀ p ∈ (𝓡∂ 2).boundary S, ∀ m, i m = u p → ∀ z, star z = z →
    ∃ v, b p z = π p (threefoldDeriv i m v)

/-- The endomorphism of the bundle that is given by `T` in coordinates. -/
def bundleMap (a : S → E →L[ℝ] (Fin n → ℂ)) (b : S → (Fin n → ℂ) →L[ℝ] E)
    (T : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) (p : S) : E →L[ℝ] E :=
  (b p).comp ((T.restrictScalars ℝ).comp (a p))

variable {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}
  {π : S → E →L[ℝ] E} {a : S → E →L[ℝ] (Fin n → ℂ)} {b : S → (Fin n → ℂ) →L[ℝ] E}

/-- **Bundles along a curve are summands** of trivial bundles. -/
theorem exists_isSplitting [FiniteDimensional ℝ E] [IsManifold (𝓡∂ 2) ∞ S] [T2Space S]
    [CompactSpace S] (hu : IsBorderedCurve J i u) (hπ : IsSubbundle J i u π) :
    ∃ (n : ℕ) (a : S → E →L[ℝ] (Fin n → ℂ)) (b : S → (Fin n → ℂ) →L[ℝ] E),
      IsSplitting J i u π a b := by
  obtain ⟨n, a, b, ha, hb, hab, hbJ, hr⟩ := exists_isSummand hu hπ
  refine ⟨n, a, b, ha, hb, fun p v => (hab p v).1, fun p v => (hab p v).2.1,
    fun p v => (hab p v).2.2, fun p z => (hbJ p z).2, fun p hp m hm v => funext fun k => ?_,
    fun p hp m hm z hz => ?_⟩
  · exact Complex.conj_eq_iff_im.2 ((hr p hp m hm).1 v k)
  · obtain ⟨v, hv⟩ := (hr p hp m hm).2 fun k => (z k).re
    refine ⟨v, hv ▸ congrArg (b p) (funext fun k => ?_)⟩
    exact (Complex.conj_eq_iff_re.1 (congrFun hz k)).symm

omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- Endomorphisms that keep the bundle are composed in coordinates. -/
theorem bundleMap_bundleMap {T T' : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)} {p : S}
    (hT : ∀ v, a p (b p (T' (a p v))) = T' (a p v)) (v : E) :
    bundleMap a b T p (bundleMap a b T' p v) = b p (T (T' (a p v))) :=
  congrArg (fun x => b p (T x)) (hT v)

namespace IsSplitting

/-- The projection of `ℂ ^ n` to the bundle is complex linear. -/
theorem apply_smul (h : IsSplitting J i u π a b) (p : S) (c : ℂ) (z : Fin n → ℂ) :
    a p (b p (c • z)) = c • a p (b p z) := by
  have h1 : ∀ x : Fin n → ℂ, c • x = c.re • x + c.im • Complex.I • x := fun x => by
    conv_lhs => rw [← Complex.re_add_im c, add_smul, mul_smul]
    rfl
  rw [h1, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h.apply_I_smul,
    h.apply_structure, ← h1]

/-- The bundle is the image of `a`. -/
theorem apply_apply_apply (h : IsSplitting J i u π a b) (p : S) (v : E) :
    a p (b p (a p v)) = a p v := by
  rw [h.apply_apply, h.apply_proj]

/-- Endomorphisms of the bundle are complex linear. -/
theorem bundleMap_structure (h : IsSplitting J i u π a b)
    (T : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) (p : S) (v : E) :
    bundleMap a b T p (structureAt J (u p) v) = structureAt J (u p) (bundleMap a b T p v) := by
  show b p (T (a p _)) = structureAt J (u p) (b p (T (a p v)))
  rw [h.apply_structure, map_smul, h.apply_I_smul]

/-- Smooth functions on a manifold over the curve give smooth fields. -/
theorem contMDiff_apply (h : IsSplitting J i u π a b) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
    {G H N : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace H]
    {K : ModelWithCorners ℝ G H} [TopologicalSpace N] [ChartedSpace H N] {g : N → S}
    (hg : ContMDiff K (𝓡∂ 2) ∞ g) {z : N → Fin n → ℂ} (hz : ContMDiff K 𝓘(ℝ, Fin n → ℂ) ∞ z) :
    ContMDiff K 𝓘(ℝ, E).tangent ∞
      fun q => (⟨u (g q), b (g q) (z q)⟩ : TangentBundle 𝓘(ℝ, E) X) := by
  refine contMDiff_field_iff.2 fun q => ⟨(hu.comp hg) q, ?_⟩
  let e := finBasis ℝ (Fin n → ℂ)
  have h1 : ContMDiffAt K 𝓘(ℝ, E) ∞ (fun r => ∑ j, e.coord j (z r) •
      tangentCoordChange 𝓘(ℝ, E) (u (g r)) (u (g q)) (u (g r)) (b (g r) (e j))) q :=
    contMDiffAt_finsetSum fun j _ => ((e.coord j).toContinuousLinearMap.contDiff.contMDiff.comp
      hz q).smul (((contMDiff_field_iff.1 (h.isSmoothAlong _ (contMDiff_const (c := e j)))
        (g q)).2).comp q (hg q))
  refine h1.congr_of_eventuallyEq (.of_forall fun r => ?_)
  show tangentCoordChange 𝓘(ℝ, E) (u (g r)) (u (g q)) (u (g r)) (b (g r) (z r)) = _
  conv_lhs => rw [← e.sum_repr (z r), map_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [map_smul, map_smul]
    rfl

/-- **Smooth families of endomorphisms** of the bundle. -/
theorem contMDiff_bundleMap (h : IsSplitting J i u π a b) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
    {G H N : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace H]
    {K : ModelWithCorners ℝ G H} [TopologicalSpace N] [ChartedSpace H N] {g : N → S}
    (hg : ContMDiff K (𝓡∂ 2) ∞ g) {T : N → (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)}
    (hT : ContMDiff K 𝓘(ℝ, (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) ∞ T) {w : S → E}
    (hw : IsSmoothAlong u w) : ContMDiff K 𝓘(ℝ, E).tangent ∞
      fun q => (⟨u (g q), bundleMap a b (T q) (g q) (w (g q))⟩ : TangentBundle 𝓘(ℝ, E) X) :=
  h.contMDiff_apply hu hg (((isBoundedBilinearMap_apply (𝕜 := ℂ)).contDiff.restrict_scalars
    ℝ).contMDiff.comp (hT.prodMk_space ((h.contMDiff w hw).comp hg)))

/-- **Rotations of the normal planes** are given by endomorphisms with square `-1`. -/
theorem isBoundaryRotation {I : S → E →L[ℝ] E} (hu : IsBorderedCurve J i u)
    (hI : IsNormalRotation J u I) (h : IsSplitting J i u (fun p => -(I p).comp (I p)) a b)
    {T : S → (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)}
    (hT : ContMDiff (𝓡∂ 2) 𝓘(ℝ, (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) ∞ T)
    (hTa : ∀ p v, a p (b p (T p (a p v))) = T p (a p v))
    (hTT : ∀ p v, T p (T p (a p v)) = -a p v)
    (hTr : ∀ p ∈ (𝓡∂ 2).boundary S, ∀ m, i m = u p → ∀ v,
      star (T p (a p (threefoldDeriv i m v))) = T p (a p (threefoldDeriv i m v))) :
    IsBoundaryRotation J i u (fun p => bundleMap a b (T p) p) ∧
      ∀ p v, bundleMap a b (T p) p (bundleMap a b (T p) p v) = I p (I p v) := by
  have h1 : ∀ p v, bundleMap a b (T p) p (bundleMap a b (T p) p v) = I p (I p v) := fun p v => by
    rw [bundleMap_bundleMap (hTa p), hTT, map_neg, h.apply_apply]
    exact neg_neg _
  have h2 : ∀ p v, bundleMap a b (T p) p (I p (I p v)) = -bundleMap a b (T p) p v := fun p v => by
    rw [← neg_neg (I p (I p v)), map_neg]
    exact congrArg (fun x => -b p (T p x)) (h.apply_proj p v)
  refine ⟨⟨⟨fun w hw => h.contMDiff_bundleMap hu.contMDiff contMDiff_id hT hw, fun p v =>
    ⟨?_, ?_, h.bundleMap_structure _ p v⟩⟩, fun w hw => ⟨h.contMDiff_bundleMap hu.contMDiff
      contMDiff_id hT hw.1, fun p => ?_, fun p hp => ?_⟩⟩, h1⟩
  · rw [← (hI.2 p v).1]
    refine ⟨fun hv => ?_, fun hv => ?_⟩
    · have h3 := h1 p v
      rw [hv, map_zero] at h3
      rw [← neg_neg (I p v), ← (hI.2 p v).2.1, ← h3, map_zero, neg_zero]
    · have h3 := h2 p v
      rw [hv, map_zero, map_zero] at h3
      exact neg_eq_zero.1 h3.symm
  · show bundleMap a b (T p) p (bundleMap a b (T p) p (bundleMap a b (T p) p v)) = _
    rw [h1 p v, h2]
  · show bundleMap a b (T p) p (bundleMap a b (T p) p (bundleMap a b (T p) p (w p))) = _
    rw [h1 p (w p), h2]
  · obtain ⟨m, hm, v, hv⟩ := hw.2.2 p hp
    obtain ⟨v', hv'⟩ := h.exists_eq p hp m hm _ (hTr p hp m hm v)
    refine ⟨m, hm, v', ?_⟩
    have h3 : w p = -bundleMap a b (T p) p (bundleMap a b (T p) p (threefoldDeriv i m v)) := hv
    show bundleMap a b (T p) p (w p) = -bundleMap a b (T p) p (bundleMap a b (T p) p _)
    rw [h3, map_neg, h1 p (threefoldDeriv i m v), h2, neg_neg, h1]
    exact hv'

/-- **Automorphisms of the normal planes** that keep the boundary condition. -/
theorem isPlaneAutomorphism (hu : IsBorderedCurve J i u) (h : IsSplitting J i u π a b)
    {κ κ' : S → (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)}
    (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) ∞ κ)
    (hκ' : ContMDiff (𝓡∂ 2) 𝓘(ℝ, (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) ∞ κ')
    (hκa : ∀ p v, a p (b p (κ p (a p v))) = κ p (a p v) ∧ a p (b p (κ' p (a p v))) = κ' p (a p v))
    (hκκ : ∀ p v, κ p (κ' p (a p v)) = a p v ∧ κ' p (κ p (a p v)) = a p v)
    (hκr : ∀ p ∈ (𝓡∂ 2).boundary S, ∀ m, i m = u p → ∀ v,
      star (κ p (a p (threefoldDeriv i m v))) = κ p (a p (threefoldDeriv i m v)) ∧
        star (κ' p (a p (threefoldDeriv i m v))) = κ' p (a p (threefoldDeriv i m v))) :
    IsPlaneAutomorphism J i u π (fun p => bundleMap a b (κ p) p)
      fun p => bundleMap a b (κ' p) p where
  isSmoothAlong w hw := ⟨h.contMDiff_bundleMap hu.contMDiff contMDiff_id hκ hw,
    h.contMDiff_bundleMap hu.contMDiff contMDiff_id hκ' hw⟩
  map_structure p v := h.bundleMap_structure _ p v
  comp_eq p := by
    have h1 : ∀ T : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ), (∀ v, a p (b p (T (a p v))) = T (a p v)) →
        (π p).comp (bundleMap a b T p) = bundleMap a b T p ∧
          (bundleMap a b T p).comp (π p) = bundleMap a b T p := fun T hT =>
      ⟨ContinuousLinearMap.ext fun v => (h.apply_apply p _).symm.trans (congrArg (b p) (hT v)),
        ContinuousLinearMap.ext fun v => congrArg (fun x => b p (T x)) (h.apply_proj p v)⟩
    refine ⟨ContinuousLinearMap.ext fun v => ?_, ContinuousLinearMap.ext fun v => ?_,
      (h1 _ fun v => (hκa p v).1).1, (h1 _ fun v => (hκa p v).1).2,
      (h1 _ fun v => (hκa p v).2).1, (h1 _ fun v => (hκa p v).2).2⟩
    · exact (bundleMap_bundleMap (fun v => (hκa p v).2) v).trans
        ((congrArg (b p) (hκκ p v).1).trans (h.apply_apply p v))
    · exact (bundleMap_bundleMap (fun v => (hκa p v).1) v).trans
        ((congrArg (b p) (hκκ p v).2).trans (h.apply_apply p v))
  boundary p hp m hm v := ⟨h.exists_eq p hp m hm _ (hκr p hp m hm v).1,
    h.exists_eq p hp m hm _ (hκr p hp m hm v).2⟩

end IsSplitting

end BareCurves
