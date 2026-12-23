/-
Surfaces with boundary cut along closed curves: fundamental cycles and boundary curves.
-/
import Canon.Lemmas.ChernSimons.SurfaceCycles
import Canon.Lemmas.Manifold.FundamentalCyclePushDense
import Canon.Lemmas.Manifold.ImmersionFactor
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.OutwardTransfer
import Canon.Lemmas.Manifold.UnionDiffeomorph
import Canon.Manifold.CutAlong
import Canon.Manifold.OrientedBoundary
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Surfaces with boundary cut along closed curves

A surface `Y'` that is a surface `Y` with boundary cut along a closed curve, with an orientation
preserving gluing map `π`, has one interior point over each interior point of `Y` off the curve.
So the image of a smooth fundamental cycle of `Y'` whose boundary goes to the image of a chain of
`∂Y` is a smooth fundamental cycle of `Y` with this boundary. The boundary curve of `Y'` consists
of the boundary curve of `Y` and of two copies of the curve with opposite orientations.

## Main results

* `Manifold.IsCutAlong.exists_unique_preimage`
* `Manifold.IsCutAlong.exists_push_cycle_curve`
* `Manifold.IsCutAlong.exists_old_boundary_curve`
* `Manifold.IsCutAlong.exists_diffeomorph_boundary_curve`
-/

open scoped Manifold ContDiff
open AlgebraicTopology Set Function Module

noncomputable section

namespace Manifold.IsCutAlong

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {Y : Type} [TopologicalSpace Y] [ChartedSpace H Y]
  [IsManifold I ∞ Y] {o : Orientation I Y}
  {E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {Y' : Type} [TopologicalSpace Y'] [ChartedSpace H' Y']
  [IsManifold I' ∞ Y'] {o' : Orientation I' Y'}
  {C : Type} [TopologicalSpace C] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) C]
  {e : C → Y} {π : Y' → Y} {jp jm : C → Y'}

omit [IsManifold I ∞ Y] [IsManifold I' ∞ Y'] in
/-- An interior point off the curve of a cut has one preimage under the gluing map, and it is an
interior point. -/
theorem exists_unique_preimage (hc : IsCutAlong I I' (𝓡 1) e π jp jm) {p : Y}
    (hp : I.IsInteriorPoint p) (hpe : p ∉ range e) :
    ∃ x, π x = p ∧ I'.IsInteriorPoint x ∧ ∀ x', π x' = p → x' = x := by
  obtain ⟨-, -, -, -, -, ⟨-, -, hsurj, -⟩, ⟨-, -, hpre, hinj⟩, hbd⟩ := hc
  obtain ⟨x, rfl⟩ := hsurj p
  refine ⟨x, rfl, (I'.isInteriorPoint_or_isBoundaryPoint x).resolve_right fun hx => ?_,
    fun x' hx' => hinj (fun h => hpe ?_) hpe hx'⟩
  · have hx' : x ∈ I'.boundary Y' := hx
    rw [hbd] at hx'
    rcases hx' with h | h
    · exact Set.disjoint_left.1 (I.disjoint_interior_boundary (M := Y)) hp h
    · exact hpe (hpre.ge h)
  · rw [← hx']; exact h

variable [FiniteDimensional ℝ E] [IsManifold (𝓡 1) ∞ C]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) S]
  [IsManifold (𝓡 1) ∞ S] {oS : Orientation (𝓡 1) S} {j : S → Y}

/-- **The image of a fundamental cycle of a cut surface** is a fundamental cycle of the surface,
with the same boundary. -/
theorem exists_push_cycle_curve [T2Space Y] [CompactSpace C]
    (hc : IsCutAlong I I' (𝓡 1) e π jp jm) (hπ : ContMDiff I' I ∞ π) (ho : o'.Preserves o π)
    (hj : ContMDiff (𝓡 1) I ∞ j) (hbd : oS.IsBoundary j o) (y' : SmoothFundamentalCycle o' 2)
    {z : SmoothSimplex (𝓡 1) S 1 →₀ ℤ}
    (hy : pushChain hπ 1 (chainBoundary 1 y'.chain) = pushChain hj 1 z) :
    ∃ y : SmoothFundamentalCycle o 2, y.chain = pushChain hπ 2 y'.chain ∧
      chainBoundary 1 y.chain = pushChain hj 1 z := by
  have hb : chainBoundary 1 (pushChain hπ 2 y'.chain) = pushChain hj 1 z := by
    rw [chainBoundary_pushChain, hy]
  refine ⟨⟨pushChain hπ 2 y'.chain, ?_⟩, rfl, hb⟩
  have hdim : finrank ℝ E = 2 := hc.1.symm.trans (by simp)
  have : IsManifold I 1 Y := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I' 1 Y' := IsManifold.of_le (n := ∞) (by simp)
  have : LocallyPathConnectedSpace (range I) := I.convex_range.locallyPathConnectedSpace
  have : LocallyConnectedSpace H :=
    I.isClosedEmbedding.isEmbedding.toHomeomorph.locallyConnectedSpace
  have : LocallyConnectedSpace Y := ChartedSpace.locallyConnectedSpace H Y
  have h : singularChainBoundary Y 2
      (singularChainPush 2 ⟨π, hπ.continuous⟩ (toSingularChain 2 y'.chain)) ∈
        singularChainsIn Y (I.boundary Y) 1 := by
    rw [← toSingularChain_pushChain hπ, singularChainBoundary_toSingularChain, hb,
      toSingularChain_pushChain]
    exact singularChainPush_mem_singularChainsIn_of_forall 1 _
      (fun p => hbd.2.2.1 ▸ mem_range_self p) _
  rw [toSingularChain_pushChain]
  refine y'.isFundamentalCycle.push_of_dense (n := 2) hdim ⟨π, hπ.continuous⟩ h
    (S := (range e)ᶜ)
    (fun p hp => mem_closure_compl_range_of_finrank_lt (by omega) hc.2.1.1 hp)
    fun p hp hpi => ?_
  obtain ⟨x, hx, hxi, huniq⟩ := hc.exists_unique_preimage hpi hp
  exact ⟨x, hx, hxi, (hπ x).mdifferentiableAt (by simp), ho x, huniq⟩

omit [IsManifold (𝓡 1) ∞ C] in
/-- **The old part of the boundary of a cut surface**: the boundary curve of the surface lifts,
preserving orientation, to that of the cut surface. -/
theorem exists_old_boundary_curve [FiniteDimensional ℝ E'] [T2Space Y] [CompactSpace Y]
    [CompactSpace S] {C' : Type} [TopologicalSpace C'] [CompactSpace C']
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) C'] [IsManifold (𝓡 1) ∞ C']
    {oC' : Orientation (𝓡 1) C'} {j' : C' → Y'} (hc : IsCutAlong I I' (𝓡 1) e π jp jm)
    (hπ : ContMDiff I' I ∞ π) (ho : o'.Preserves o π) (hj : ContMDiff (𝓡 1) I ∞ j)
    (hbd : oS.IsBoundary j o) (hj' : ContMDiff (𝓡 1) I' ∞ j') (hbd' : oC'.IsBoundary j' o') :
    ∃ old : S → C', ContMDiff (𝓡 1) (𝓡 1) ∞ old ∧ oS.Preserves oC' old ∧ π ∘ j' ∘ old = j := by
  obtain ⟨-, ⟨-, -, -, hein⟩, -, -, -, ⟨-, -, hsurj, hbij⟩, ⟨-, -, -, hinj⟩, hb⟩ := hc
  have hne : ∀ y, j y ∉ range e := fun y h => Set.disjoint_left.1
    (I.disjoint_interior_boundary (M := Y)) (hein h) (hbd.2.2.1 ▸ mem_range_self y)
  set K : Set C' := (π ∘ j') ⁻¹' range j
  have hK : CompactSpace K := isCompact_iff_compactSpace.1
    ((isCompact_range hj.continuous).isClosed.preimage (hπ.comp hj').continuous).isCompact
  have hKinj : Injective fun b : K => π (j' b) := fun ⟨a, ⟨x, hx⟩⟩ ⟨b, ⟨y, hy⟩⟩ h => by
    have hne' : ∀ {c : C'} {z : S}, j z = π (j' c) → π (j' c) ∉ range e := fun hz => hz ▸ hne _
    exact Subtype.ext (hbd'.2.1.injective (hinj (hne' hx) (hne' hy) h))
  have hex : ∀ y, ∃ b : K, π (j' b) = j y := fun y => by
    obtain ⟨x, hx⟩ := hsurj (j y)
    obtain ⟨b, rfl⟩ : x ∈ range j' := by
      rw [hbd'.2.2.1, hb]
      exact .inl (show π x ∈ I.boundary Y from hx ▸ hbd.2.2.1 ▸ mem_range_self y)
    exact ⟨⟨b, y, hx.symm⟩, hx⟩
  choose old hold using hex
  have hcont : Continuous old := by
    refine ((hπ.comp hj').continuous.comp continuous_subtype_val).isClosedEmbedding
      hKinj |>.isEmbedding.continuous_iff.2 ?_
    exact hj.continuous.congr fun y => (hold y).symm
  have hdiff : ContMDiff (𝓡 1) (𝓡 1) ∞ fun y => (old y : C') := fun y => by
    obtain ⟨n, ι, hι, -, hιinj⟩ := exists_embedding_euclidean_of_compact (I := I) (M := Y)
    refine contMDiffAt_of_comp_eq_of_injective_mfderiv (hι.comp (hπ.comp hj')) (hι.comp hj)
      (continuous_subtype_val.comp hcont) (fun m => congrArg ι (hold m)) ?_
    rw [mfderiv_comp _ ((hι _).mdifferentiableAt (by simp))
        (((hπ.comp hj') _).mdifferentiableAt (by simp)),
      mfderiv_comp _ ((hπ _).mdifferentiableAt (by simp)) ((hj' _).mdifferentiableAt (by simp))]
    exact (hιinj _).comp ((hbij _).injective.comp (hbd'.2.2.2.1 _))
  refine ⟨fun y => old y, hdiff, ?_, funext hold⟩
  have : IsManifold I 1 Y := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I' 1 Y' := IsManifold.of_le (n := ∞) (by simp)
  exact hbd.preserves_of_comp_eq hbd' (fun x => (hπ x).mdifferentiableAt (by simp)) ho
    (fun y => (hdiff y).mdifferentiableAt (by simp)) (funext hold)

omit [FiniteDimensional ℝ E] in
/-- **The boundary of a cut surface**: by the three inclusions it is the disjoint union of the
boundary of the surface and of two copies of the curve with opposite orientations. -/
theorem exists_diffeomorph_boundary_curve {C' : Type} [TopologicalSpace C']
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) C'] [IsManifold (𝓡 1) ∞ C']
    {oC : Orientation (𝓡 1) C} {oC' : Orientation (𝓡 1) C'} {j' : C' → Y'} {old : S → C'}
    {plus minus : C → C'} (hc : IsCutAlong I I' (𝓡 1) e π (j' ∘ plus) (j' ∘ minus))
    (hbd : oS.IsBoundary j o) (hbd' : oC'.IsBoundary j' o')
    (hold : ContMDiff (𝓡 1) (𝓡 1) ∞ old) (holdo : oS.Preserves oC' old)
    (hglue : π ∘ j' ∘ old = j)
    (hplus : ContMDiff (𝓡 1) (𝓡 1) ∞ plus) (hpluso : oC.Preserves oC' plus)
    (hminus : ContMDiff (𝓡 1) (𝓡 1) ∞ minus) (hminuso : oC.Reverses oC' minus) :
    ∃ Φ : (S ⊕ (C ⊕ C)) ≃ₘ⟮𝓡 1, 𝓡 1⟯ C',
      ⇑Φ = Sum.elim old (Sum.elim plus minus) ∧
        (oS.sum (oC.sum (-oC))).Preserves oC' Φ := by
  obtain ⟨-, ⟨-, -, -, hein⟩, ⟨-, hjp, -⟩, ⟨-, hjm, -⟩, hdisj, -, ⟨hp, hm, -, hinj⟩, hb⟩ := hc
  have hincl : Injective j' := hbd'.2.1.injective
  have hold' : ∀ y, π (j' (old y)) = j y := congrFun hglue
  have hne : ∀ y, j y ∉ range e := fun y h => Set.disjoint_left.1
    (I.disjoint_interior_boundary (M := Y)) (hein h) (hbd.2.2.1 ▸ mem_range_self y)
  have hop : ∀ y x, old y ≠ plus x := fun y x h => hne y ⟨x, by rw [← hold' y, h, ← hp]; rfl⟩
  have hom : ∀ y x, old y ≠ minus x := fun y x h => hne y ⟨x, by rw [← hold' y, h, ← hm]; rfl⟩
  have hpm : ∀ x x', plus x ≠ minus x' := fun x x' h =>
    Set.disjoint_left.1 hdisj ⟨x, rfl⟩ ⟨x', (congrArg j' h).symm⟩
  have hminuso' : (-oC).Preserves oC' minus := by
    rw [← Orientation.preserves_neg_neg_iff, Orientation.neg_neg]
    exact hminuso
  refine Orientation.exists_diffeomorph_sum hold (hplus.sumElim hminus)
    (fun a b h => hbd.2.1.injective (by rw [← hold' a, h, hold' b]))
    (hjp.injective.of_comp.sumElim hjm.injective.of_comp hpm) holdo
    ((Orientation.preserves_sum_iff _ _ _ _).2 ⟨hpluso, hminuso'⟩) ?_
  rw [Set.Sum.elim_range]
  refine ⟨Set.disjoint_left.2 ?_, codisjoint_iff.2 (eq_univ_of_forall fun b => ?_)⟩
  · rintro _ ⟨y, rfl⟩ (⟨x, hx⟩ | ⟨x, hx⟩)
    exacts [hop y x hx.symm, hom y x hx.symm]
  have hb' : j' b ∈ I'.boundary Y' := hbd'.2.2.1 ▸ mem_range_self b
  rw [hb] at hb'
  rcases hb' with hb' | ⟨x, hx⟩ | ⟨x, hx⟩
  · rw [mem_preimage, ← hbd.2.2.1] at hb'
    obtain ⟨y, hy⟩ := hb'
    refine .inl ⟨y, hincl (hinj (fun h => hne y ?_) (fun h => hne y ?_) ((hold' y).trans hy))⟩
    · rw [← hold' y]; exact h
    · rw [hy]; exact h
  exacts [.inr (.inl ⟨x, hincl hx⟩), .inr (.inr ⟨x, hincl hx⟩)]

end Manifold.IsCutAlong

end
