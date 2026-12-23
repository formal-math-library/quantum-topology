/-
Smooth relative fundamental cycles of surfaces with boundary, for any model.
-/
import Canon.Lemmas.ChernSimons.BorderedCycles
import Canon.Lemmas.Manifold.FundamentalCyclePushDense
import Canon.Lemmas.Manifold.HalfSpaceStructure
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.OutwardTransfer

/-!
# Relative fundamental cycles of surfaces with boundary, for any model

A compact surface, for any model with corners, whose oriented boundary is a closed curve has a
structure modelled on the half plane for which the identity is an orientation preserving
diffeomorphism, so it has the relative fundamental cycles of a surface with boundary.

## Main results

* `Manifold.Orientation.IsBoundary.exists_halfSpaceModel`
* `Manifold.SmoothFundamentalCycle.exists_chainBoundary_eq_push_curve_of_finrank`
* `Manifold.SmoothFundamentalCycle.exists_chainBoundary_eq_relative_curve_of_finrank`
* `Manifold.exists_chainBoundary_eq_bordered_three_of_finrank`
-/

open scoped Manifold ContDiff
open AlgebraicTopology Set Function Module

noncomputable section

namespace Manifold

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ChartedSpace H Y]
  [IsManifold I ∞ Y] {o : Orientation I Y}
  {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 1)) S] [IsManifold (𝓡 1) ∞ S]
  {oS : Orientation (𝓡 1) S} {j : S → Y}

omit [T2Space Y] [CompactSpace Y] [T2Space S] [CompactSpace S] in
/-- A surface, for any model, with a closed curve as oriented boundary is, by the identity,
diffeomorphic to an oriented surface modelled on the half plane with the same oriented boundary. -/
theorem Orientation.IsBoundary.exists_halfSpaceModel (hbd : oS.IsBoundary j o)
    (hj : ContMDiff (𝓡 1) I ∞ j) :
    ∃ (cs : ChartedSpace (EuclideanHalfSpace 2) Y),
      letI := cs
      ∃ (_ : IsManifold (𝓡∂ 2) ∞ Y) (o₁ : Orientation (𝓡∂ 2) Y)
        (_ : ContMDiff (𝓡∂ 2) I ∞ (id : Y → Y)) (_ : ContMDiff I (𝓡∂ 2) ∞ (id : Y → Y)),
        o₁.Preserves o id ∧ o.Preserves o₁ id ∧ ContMDiff (𝓡 1) (𝓡∂ 2) ∞ j ∧
          oS.IsBoundary j o₁ ∧ (𝓡∂ 2).boundary Y = I.boundary Y := by
  obtain ⟨-, hje, hjr, hjd, hdim, -⟩ := id hbd
  have hm : finrank ℝ E = 1 + 1 := by simpa using hdim.symm
  obtain ⟨cs, hman, h1, h2⟩ := exists_halfSpaceStructure hm hj hje hjr hjd
  refine ⟨cs, ?_⟩
  let _ := cs
  have := hman
  have : IsManifold (𝓡∂ 2) 1 Y := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I 1 Y := IsManifold.of_le (n := ∞) (by simp)
  let Ψ : Y ≃ₘ^1⟮𝓡∂ 2, I⟯ Y :=
    { toEquiv := Equiv.refl Y
      contMDiff_toFun := h1.of_le (by simp)
      contMDiff_invFun := h2.of_le (by simp) }
  have hb1 : ∀ p, Bijective (mfderiv (𝓡∂ 2) I (id : Y → Y) p) := fun p =>
    ((Ψ.isLocalDiffeomorph p).mfderivToContinuousLinearEquiv one_ne_zero).bijective
  have hb2 : ∀ p, Bijective (mfderiv I (𝓡∂ 2) (id : Y → Y) p) := fun p =>
    ((Ψ.symm.isLocalDiffeomorph p).mfderivToContinuousLinearEquiv one_ne_zero).bijective
  set o₁ := o.comap id (h1.of_le (by simp)) hb1
  have hp1 : o₁.Preserves o id := Orientation.preserves_comap _ _ _ _
  have hp2 : o.Preserves o₁ id := by
    refine (Orientation.preserves_iff_eq_comap (h2.of_le (by simp)) hb2).2 ?_
    rw [Orientation.comap_comp o id id (h1.of_le (by simp)) hb1 (h2.of_le (by simp)) hb2
      contMDiff_id (fun p => by rw [id_comp, mfderiv_id]; exact bijective_id)]
    exact (Orientation.comap_id o _ _).symm
  refine ⟨hman, o₁, h1, h2, hp1, hp2, h2.comp hj, ?_, ?_⟩
  · exact hbd.of_diffeomorph (by simp [hm]) Ψ hp1
  · exact (Ψ.preimage_boundary one_ne_zero).symm

omit [T2Space S] [CompactSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) S]
  [IsManifold (𝓡 1) ∞ S] [CompactSpace Y] in
/-- The identity between two structures on one space with the same boundary carries fundamental
cycles to fundamental cycles when it preserves orientation. -/
theorem SmoothFundamentalCycle.exists_push_id {E' H' : Type} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    [ChartedSpace H' Y] [IsManifold J ∞ Y] [LocallyConnectedSpace Y] {o' : Orientation J Y}
    {k : ℕ} (hk : finrank ℝ E = k) (y' : SmoothFundamentalCycle o' k)
    (h : ContMDiff J I ∞ (id : Y → Y)) (ho : o'.Preserves o id)
    (hbd : J.boundary Y = I.boundary Y) :
    ∃ y : SmoothFundamentalCycle o k, y.chain = pushChain h k y'.chain := by
  refine ⟨⟨pushChain h k y'.chain, ?_⟩, rfl⟩
  have : IsManifold I 1 Y := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold J 1 Y := IsManifold.of_le (n := ∞) (by simp)
  rw [toSingularChain_pushChain]
  obtain ⟨-, hb, -⟩ := isFundamentalCycle_iff.1 y'.isFundamentalCycle
  refine y'.isFundamentalCycle.push_of_dense hk ⟨id, h.continuous⟩ ?_ (S := univ)
    (fun _ _ => subset_closure trivial) fun p _ hp => ⟨p, rfl, ?_,
      (h p).mdifferentiableAt (by simp), ho p, fun _ hx => hx⟩
  · have hid : singularSimplexMap k (⟨id, h.continuous⟩ : C(Y, Y)) = id :=
      funext fun σ => SingularSimplex.ext_toMap fun _ => rfl
    rw [singularChainPush, Finsupp.lmapDomain_apply, hid, Finsupp.mapDomain_id, ← hbd]
    exact hb
  · refine (J.isInteriorPoint_iff_not_isBoundaryPoint p).2 fun hp' => ?_
    have : p ∈ I.boundary Y := hbd ▸ hp'
    exact Set.disjoint_left.1 (I.disjoint_interior_boundary (M := Y)) hp this

/-- Every smooth fundamental cycle of the boundary curve is the boundary of one of the surface. -/
theorem SmoothFundamentalCycle.exists_chainBoundary_eq_push_curve_of_finrank
    (hj : ContMDiff (𝓡 1) I ∞ j) (hbd : oS.IsBoundary j o)
    (z : SmoothFundamentalCycle oS 1) :
    ∃ y : SmoothFundamentalCycle o 2, chainBoundary 1 y.chain = pushChain hj 1 z.chain := by
  obtain ⟨-, -, -, -, hdim, -⟩ := id hbd
  obtain ⟨cs, hman, o₁, h1, h2, hp1, -, hj₁, hbd₁, hb⟩ := hbd.exists_halfSpaceModel hj
  let _ := cs
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) Y
  obtain ⟨y₁, hy₁⟩ := exists_chainBoundary_eq_push_curve hj₁ hbd₁ z
  obtain ⟨y, hy⟩ := y₁.exists_push_id (o := o) (by simpa using hdim.symm) h1 hp1 hb
  refine ⟨y, ?_⟩
  rw [hy, chainBoundary_pushChain, hy₁, pushChain_pushChain hj₁ h1]

/-- Fundamental cycles of the surface over homologous cycles of the boundary differ, up to the
image of the homology, by a smooth boundary. -/
theorem SmoothFundamentalCycle.exists_chainBoundary_eq_relative_curve_of_finrank
    (hj : ContMDiff (𝓡 1) I ∞ j) (hbd : oS.IsBoundary j o)
    {y y' : SmoothFundamentalCycle o 2} {z z' : SmoothFundamentalCycle oS 1}
    {v : SmoothSimplex (𝓡 1) S 2 →₀ ℤ} (hv : chainBoundary 1 v = z'.chain - z.chain)
    (hy : chainBoundary 1 y.chain = pushChain hj 1 z.chain)
    (hy' : chainBoundary 1 y'.chain = pushChain hj 1 z'.chain) :
    ∃ w, chainBoundary 2 w = y'.chain - (y.chain + pushChain hj 2 v) := by
  obtain ⟨cs, hman, o₁, h1, h2, -, hp2, hj₁, hbd₁, hb⟩ := hbd.exists_halfSpaceModel hj
  let _ := cs
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) Y
  obtain ⟨y₁, hy₁⟩ := y.exists_push_id (o := o₁) (by simp) h2 hp2 hb.symm
  obtain ⟨y₁', hy₁'⟩ := y'.exists_push_id (o := o₁) (by simp) h2 hp2 hb.symm
  have hto : ∀ (k : ℕ) (c : SmoothSimplex (𝓡 1) S k →₀ ℤ),
      pushChain h2 k (pushChain hj k c) = pushChain hj₁ k c := fun k c => by
    rw [pushChain_pushChain hj h2]
  obtain ⟨w, hw⟩ := exists_chainBoundary_eq_relative_curve hj₁ hbd₁ (y := y₁) (y' := y₁') hv
    (by rw [hy₁, chainBoundary_pushChain, hy, hto])
    (by rw [hy₁', chainBoundary_pushChain, hy', hto])
  refine ⟨pushChain h1 3 w, ?_⟩
  rw [chainBoundary_pushChain, hw, hy₁, hy₁', ← hto]
  simp only [map_sub, map_add, pushChain_pushChain h2 h1]
  simp only [pushChain_eq_self _ (fun _ => rfl)]

/-- Smooth three-cycles of a compact surface with an oriented boundary curve bound. -/
theorem exists_chainBoundary_eq_bordered_three_of_finrank (hj : ContMDiff (𝓡 1) I ∞ j)
    (hbd : oS.IsBoundary j o) (u : SmoothSimplex I Y 3 →₀ ℤ) (hu : chainBoundary 2 u = 0) :
    ∃ v, chainBoundary 3 v = u := by
  obtain ⟨cs, hman, o₁, h1, h2, -, -, hj₁, hbd₁, -⟩ := hbd.exists_halfSpaceModel hj
  let _ := cs
  obtain ⟨v, hv⟩ := exists_chainBoundary_eq_bordered_three hj₁ hbd₁ (pushChain h2 3 u)
    (by rw [chainBoundary_pushChain, hu, map_zero])
  refine ⟨pushChain h1 4 v, ?_⟩
  rw [chainBoundary_pushChain, hv, pushChain_pushChain h2 h1,
    pushChain_eq_self _ (fun _ => rfl)]

end Manifold

end
