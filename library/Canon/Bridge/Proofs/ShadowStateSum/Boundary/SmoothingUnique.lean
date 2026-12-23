/-
Two oriented smoothings of one boundary differ by an orientation preserving homeomorphism.
-/
import Canon.Bridge.Proofs.Manifold.OrientedHomeomorph
import Canon.Other.Proofs.Lemmas.Manifold.OrientationAt.Sides
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.BoundarySmoothing
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Uniqueness of oriented smoothings

Inside a tetrahedron of the boundary both smoothings are smooth with invertible differentials and
give the edge vectors frames of one sign, so the comparison homeomorphism preserves orientation at
a dense set of points, and so everywhere.

## Main results

* `Geometry.SimplicialComplex.Orientation.IsBoundarySmoothing.homeomorphPreserves`
-/

noncomputable section

open Set Filter Topology Function Module
open scoped Manifold ContDiff

namespace Geometry.SimplicialComplex.Orientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The linear part of the parametrisation of a tetrahedron by space. -/
def edgeMap (u : Fin 4 → E) : EuclideanSpace ℝ (Fin 3) →L[ℝ] E :=
  ∑ i, (EuclideanSpace.proj i).smulRight (u i.succ - u 0)

/-- The point of a listed tetrahedron with given coordinates. -/
def simplexPoint (u : Fin 4 → E) (v : EuclideanSpace ℝ (Fin 3)) : E :=
  u 0 + edgeMap u v

theorem hasStrictFDerivAt_simplexPoint (u : Fin 4 → E) (v : EuclideanSpace ℝ (Fin 3)) :
    HasStrictFDerivAt (simplexPoint u) (edgeMap u) v :=
  (edgeMap u).hasStrictFDerivAt.const_add (u 0)

theorem simplexPoint_eq_sum (u : Fin 4 → E) (v : EuclideanSpace ℝ (Fin 3)) :
    simplexPoint u v = ∑ j, (Fin.cons (1 - ∑ i, v i) fun i => v i : Fin 4 → ℝ) j • u j := by
  rw [Fin.sum_univ_succ]
  simp only [simplexPoint, edgeMap, Fin.cons_zero, Fin.cons_succ,
    sub_smul, one_smul, Finset.sum_smul, sum_apply,
    ContinuousLinearMap.smulRight_apply, smul_sub, Finset.sum_sub_distrib,
    PiLp.proj_apply]
  abel

/-- Points of positive barycentric coordinates stay in the tetrahedron nearby. -/
theorem exists_simplexPoint {u : Fin 4 → E} {w : Fin 4 → ℝ} (hw : ∀ j, 0 < w j)
    (hw₁ : ∑ j, w j = 1) : ∃ v₀, simplexPoint u v₀ = ∑ j, w j • u j ∧
      ∀ᶠ v in 𝓝 v₀, simplexPoint u v ∈ convexHull ℝ (range u) := by
  let v₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun i => w i.succ
  have h0 : 1 - ∑ i, v₀ i = w 0 := by
    rw [sub_eq_iff_eq_add, ← hw₁, Fin.sum_univ_succ]
  refine ⟨v₀, ?_, ?_⟩
  · rw [simplexPoint_eq_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [Fin.cons_zero, h0]
    · rw [Fin.cons_succ]
  have hc : ∀ i : Fin 3, ∀ᶠ v in 𝓝 v₀, (0 : ℝ) < v i := fun i =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto v₀).eventually
      (eventually_gt_nhds (hw i.succ))
  have hc₀ : ∀ᶠ v in 𝓝 v₀, 0 < 1 - ∑ i, v i := by
    refine Tendsto.eventually (f := fun v : EuclideanSpace ℝ (Fin 3) => 1 - ∑ i, v i)
      ?_ (eventually_gt_nhds (show 0 < 1 - ∑ i, v₀ i by rw [h0]; exact hw 0))
    exact (continuous_const.sub (continuous_finsetSum _ fun i _ =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous)).tendsto v₀
  filter_upwards [eventually_all.2 hc, hc₀] with v hv hv₀
  rw [simplexPoint_eq_sum]
  refine (convex_convexHull ℝ _).sum_mem (fun j _ => ?_) ?_
    fun j _ => subset_convexHull ℝ _ (mem_range_self j)
  · refine Fin.cases ?_ (fun i => ?_) j
    · rw [Fin.cons_zero]; exact hv₀.le
    · rw [Fin.cons_succ]; exact (hv i).le
  · rw [Fin.sum_univ_succ]
    simp

variable [DecidableEq E] {W : SimplicialComplex ℝ E} {oW : W.Orientation 4}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M}
  {h : (W.boundary 4).space ≃ₜ M}

/-- Inside a tetrahedron a smoothing is, read in a chart, a map of space with invertible
differential that carries the standard frame to one of the sign of the listing. -/
theorem IsBoundarySmoothing.exists_read (hs : oW.IsBoundarySmoothing h o) {a : E}
    {u : Fin 4 → E} (hu : (W.boundary 4).IsOrderedFace u)
    (ha : W.IsOrderedFace (Fin.cons a u : Fin 5 → E)) {v₀ : EuclideanSpace ℝ (Fin 3)}
    (hv₀ : ∀ᶠ v in 𝓝 v₀, simplexPoint u v ∈ convexHull ℝ (range u))
    {x : (W.boundary 4).space} (hx : (x : E) = simplexPoint u v₀) :
    ∃ (G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (T : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3)),
      HasStrictFDerivAt G (T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) v₀ ∧
      (∀ᶠ v in 𝓝 v₀, ∀ y : (W.boundary 4).space, (y : E) = simplexPoint u v →
        h y ∈ (extChartAt (𝓡 3) (h x)).source ∧ G v = extChartAt (𝓡 3) (h x) (h y)) ∧
      ((((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)).map
            T.toLinearEquiv).orientation :
          _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3))
            (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))))) =
        if oW.toFun (Fin.cons a u : Fin 5 → E) = 1 then o.toFun (h x) else -o.toFun (h x) := by
  obtain ⟨hn, hs⟩ := hs
  obtain ⟨g, U, hU, hg, hgy, b, hb, hbo⟩ := hs a u hu ha x (hx ▸ hv₀.self_of_nhds)
  rw [hx] at hU hb
  set D := (fderiv ℝ g (simplexPoint u v₀)).comp (edgeMap u)
  set B := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
  have hDB : ∀ i, D (B i) = b i := fun i => by
    refine Eq.trans ?_ (hb i).symm
    simp only [D, B, Basis.reindex_apply, finCongr_symm, finCongr_apply,
      OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, ContinuousLinearMap.comp_apply]
    congr 1
    simp [edgeMap, sum_apply, ite_smul]
  let T₀ : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    B.equiv b (Equiv.refl _)
  have hT : (T₀.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      = D := ContinuousLinearMap.coe_injective (B.ext fun i => by
    show T₀ (B i) = D (B i)
    rw [hDB i]
    exact B.equiv_apply i b (Equiv.refl _))
  refine ⟨g ∘ simplexPoint u, T₀.toContinuousLinearEquiv, ?_, ?_, ?_⟩
  · rw [hT]
    exact ((hg.contDiffAt hU).hasStrictFDerivAt (by simp)).comp v₀
      (hasStrictFDerivAt_simplexPoint u v₀)
  · filter_upwards [hv₀, (hasStrictFDerivAt_simplexPoint u v₀).continuousAt.preimage_mem_nhds hU]
      with v hv hvU y hy
    have h2 := hgy y (hy ▸ ⟨hvU, hv⟩)
    rw [hy] at h2
    exact h2
  · refine Eq.trans ?_ hbo
    congr 1
    exact Basis.eq_of_apply_eq fun i => (B.map_apply _ _).trans (B.equiv_apply i b (Equiv.refl _))

variable {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
  [IsManifold (𝓡 3) 1 M'] {o' : Manifold.Orientation (𝓡 3) M'}
  {h' : (W.boundary 4).space ≃ₜ M'}

/-- Inside a tetrahedron the comparison of two smoothings preserves orientation. -/
theorem IsBoundarySmoothing.preservingAt (hs : oW.IsBoundarySmoothing h o)
    (hs' : oW.IsBoundarySmoothing h' o') {a : E} {u : Fin 4 → E}
    (hu : (W.boundary 4).IsOrderedFace u) (ha : W.IsOrderedFace (Fin.cons a u : Fin 5 → E))
    {v₀ : EuclideanSpace ℝ (Fin 3)}
    (hv₀ : ∀ᶠ v in 𝓝 v₀, simplexPoint u v ∈ convexHull ℝ (range u))
    {x : (W.boundary 4).space} (hx : (x : E) = simplexPoint u v₀) :
    Canon.IsTopologicallyOrientationPreservingAt o.toOther o'.toOther (h.symm.trans h') (h x) := by
  obtain ⟨G, T, hG, hGy, hTo⟩ := hs.exists_read hu ha hv₀ hx
  obtain ⟨G', T', hG', hGy', hTo'⟩ := hs'.exists_read hu ha hv₀ hx
  set f := h.symm.trans h'
  set φ := extChartAt (𝓡 3) (h x)
  set ψ := extChartAt (𝓡 3) (h' x)
  set inv := hG.localInverse G T v₀
  have hsub : ∀ v, simplexPoint u v ∈ convexHull ℝ (range u) →
      simplexPoint u v ∈ (W.boundary 4).space := fun v hv =>
    (W.boundary 4).convexHull_subset_space hu.2 (by simpa using hv)
  have hG₀ : G v₀ = φ (h x) := (hGy.self_of_nhds x hx).2
  have hfx : f (h x) = h' x := by simp [f]
  have hev : (fun y => ψ (f (φ.symm y))) =ᶠ[𝓝 (φ (h x))] G' ∘ inv := by
    rw [← hG₀]
    filter_upwards [hG.eventually_right_inverse,
      hG.localInverse_tendsto.eventually (hv₀.and (hGy.and hGy'))] with y hy hv
    obtain ⟨hv, hvy, hvy'⟩ := hv
    let q : (W.boundary 4).space := ⟨simplexPoint u (inv y), hsub _ hv⟩
    obtain ⟨hqs, hqv⟩ := hvy q rfl
    have hφ : φ.symm y = h q := by
      rw [← hy, show G (hG.localInverse G T v₀ y) = φ (h q) from hqv]
      exact φ.left_inv hqs
    show ψ (f (φ.symm y)) = G' (inv y)
    rw [hφ, (hvy' q rfl).2]
    simp [f]
  have hinv : inv (φ (h x)) = v₀ := hG₀ ▸ hG.localInverse_apply_image
  have hd : HasFDerivAt (fun y => ψ (f (φ.symm y)))
      ((T' : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
        (T.symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))) (φ (h x)) := by
    refine HasFDerivAt.congr_of_eventuallyEq ?_ hev
    exact (hinv.symm ▸ hG'.hasFDerivAt).comp _ (hG₀ ▸ hG.to_localInverse.hasFDerivAt)
  have hmf : HasMFDerivAt (𝓡 3) (𝓡 3) f (h x)
      ((T' : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
        (T.symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))) := by
    refine ⟨f.continuous.continuousAt, ?_⟩
    rw [show range (𝓡 3) = univ from range_id]
    refine hasFDerivWithinAt_univ.2 ?_
    simp only [writtenInExtChartAt, hfx]
    exact hd
  refine Canon.isTopologicallyOrientationPreservingAt_of_preservesOrientation isOpen_univ
    (mem_univ _) f.continuous.continuousOn f.injective.injOn hmf.mdifferentiableAt ?_
  rw [Canon.differential, hmf.mfderiv, Manifold.Orientation.toOther_orient,
    Manifold.Orientation.toOther_orient, hfx]
  refine (Canon.preservesOrientation_self_iff_exists_linearEquiv _ _ _).2
    ⟨(T.symm.trans T').toLinearEquiv, fun z => rfl, ?_⟩
  set B := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
  have hB : (B.map T.toLinearEquiv).map (T.symm.trans T').toLinearEquiv =
      B.map T'.toLinearEquiv := Basis.eq_of_apply_eq fun i => by simp
  have hmap : _root_.Orientation.map _ (T.symm.trans T').toLinearEquiv
      (B.map T.toLinearEquiv).orientation = (B.map T'.toLinearEquiv).orientation := by
    rw [← Basis.orientation_map, hB]
  rw [hTo, hTo'] at hmap
  split_ifs at hmap with hpos
  · exact hmap
  · exact neg_injective ((_root_.Orientation.map_neg _ _).symm.trans hmap)

omit [DecidableEq E] in
/-- The segment from a point of a tetrahedron to its centre runs through interior points. -/
theorem exists_simplexPoint_segment {u : Fin 4 → E} {w : Fin 4 → ℝ} (hw : ∀ j, 0 ≤ w j)
    (hw₁ : ∑ j, w j = 1) {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) 1) :
    ∃ v₀, simplexPoint u v₀ = ∑ j, ((1 - τ) * w j + τ / 4) • u j ∧
      ∀ᶠ v in 𝓝 v₀, simplexPoint u v ∈ convexHull ℝ (range u) := by
  refine exists_simplexPoint (fun j => ?_) ?_
  · have := mul_nonneg (sub_nonneg.2 hτ.2) (hw j)
    linarith [hτ.1]
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw₁]
    simp
    ring

/-- Two oriented smoothings of one oriented boundary differ by an orientation preserving
homeomorphism. -/
theorem IsBoundarySmoothing.homeomorphPreserves (hs : oW.IsBoundarySmoothing h o)
    (hs' : oW.IsBoundarySmoothing h' o') : o.HomeomorphPreserves o' (h.symm.trans h') := by
  classical
  refine (o.homeomorphPreserves_toOther_iff o' _).1
    (Canon.isTopologicallyOrientationPreserving_of_dense (h.symm.trans h').continuous
      (h.symm.trans h').injective (S := {m | Canon.IsTopologicallyOrientationPreservingAt o.toOther
        o'.toOther (h.symm.trans h') m}) (fun m => ?_) fun m hm => hm)
  obtain ⟨x, rfl⟩ := h.surjective m
  obtain ⟨s, ⟨-, t, ht, hst, htc, hfree⟩, hxs⟩ := mem_space_iff.1 x.2
  obtain ⟨t', ⟨ht', htt', htc'⟩, -⟩ := id hfree
  obtain ⟨a, hat', hat⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show t.card < t'.card by omega)
  let e := t.equivFinOfCardEq htc
  let u : Fin 4 → E := fun i => e.symm i
  have himg : Finset.univ.image u = t := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, u]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (e.symm i).2, fun hz => ⟨e ⟨z, hz⟩, by simp⟩⟩
  have hui : Injective u := Subtype.val_injective.comp e.symm.injective
  have hu : (W.boundary 4).IsOrderedFace u :=
    ⟨hui, by rw [himg]; exact ⟨ht, t, ht, subset_rfl, htc, hfree⟩⟩
  have ha : W.IsOrderedFace (Fin.cons a u : Fin 5 → E) := by
    refine ⟨Fin.cons_injective_iff.2 ⟨fun ⟨i, hi⟩ => hat (hi ▸ (e.symm i).2), hui⟩, ?_⟩
    have himg' : Finset.univ.image (Fin.cons a u : Fin 5 → E) = insert a t := by
      rw [← himg]
      ext z
      simp [Fin.exists_fin_succ, eq_comm]
    rw [himg', Finset.eq_of_subset_of_card_le (Finset.insert_subset hat' htt')
      (by rw [Finset.card_insert_of_notMem hat]; omega)]
    exact ht'
  obtain ⟨c, hc, hc₁, hcx⟩ := Finset.mem_convexHull'.1
    (convexHull_mono (Finset.coe_subset.2 hst) hxs)
  rw [← himg, Finset.sum_image hui.injOn] at hc₁ hcx
  let w : Fin 4 → ℝ := fun j => c (u j)
  have hw : ∀ j, 0 ≤ w j := fun j => hc _ (e.symm j).2
  let γ : ℝ → E := fun τ => ∑ j, ((1 - τ) * w j + τ / 4) • u j
  have hmem : ∀ᶠ τ in 𝓝[>] (0 : ℝ), γ τ ∈ (W.boundary 4).space ∧
      ∀ y : (W.boundary 4).space, (y : E) = γ τ →
        Canon.IsTopologicallyOrientationPreservingAt o.toOther o'.toOther
          (h.symm.trans h') (h y) := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with τ hτ
    obtain ⟨v₀, hv₀, hv⟩ := exists_simplexPoint_segment (u := u) hw hc₁ hτ
    refine ⟨(W.boundary 4).convexHull_subset_space hu.2 ?_, fun y hy =>
      hs.preservingAt hs' hu ha hv (hy.trans hv₀.symm)⟩
    simpa [γ, ← hv₀] using hv.self_of_nhds
  let γ' : ℝ → (W.boundary 4).space := fun τ => if hτ : γ τ ∈ _ then ⟨γ τ, hτ⟩ else x
  have hγ' : Tendsto γ' (𝓝[>] 0) (𝓝 x) := by
    rw [tendsto_subtype_rng]
    refine Tendsto.congr' (f₁ := γ) (hmem.mono fun τ hτ => (by simp [γ', hτ.1])) ?_
    have h0 : γ 0 = x := by simp [γ, w, hcx]
    exact h0 ▸ ((by fun_prop : Continuous γ).tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ((h.continuous.tendsto x).comp hγ')
    (hmem.mono fun τ hτ => hτ.2 (γ' τ) (by simp [γ', hτ.1]))

end Geometry.SimplicialComplex.Orientation
