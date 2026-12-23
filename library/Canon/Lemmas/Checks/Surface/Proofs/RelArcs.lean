/-
Homeomorphisms of compact surfaces made smooth relative to finitely many arcs.
-/
import Canon.Lemmas.Checks.Surface.Proofs.BorderedSmoothing
import Canon.Lemmas.Checks.Surface.Proofs.BoundarySmoothing
import Canon.Lemmas.Links2.Proofs.MarkedSurface.SmoothArc
import Canon.Lemmas.Manifold.OrientedBoundaryTransfer

/-!
# Smoothing homeomorphisms of compact surfaces relative to arcs

A homeomorphism of compact surfaces that carries finitely many smooth arcs, near inner points or
in the boundary, to smooth arcs is isotopic to a diffeomorphism through homeomorphisms that do so
too.

## Main results

* `Checks.BorderedSmoothing.exists_diffeomorph_isotopic_rel_arcs`.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Checks.BorderedSmoothing

open Canon (IsIsotopicToIdRel)
open Published2.Links.SmoothPoints

variable {W W' : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 2) W]
  [IsManifold (𝓡∂ 2) ∞ W] [TopologicalSpace W'] [ChartedSpace (EuclideanHalfSpace 2) W']
  [IsManifold (𝓡∂ 2) ∞ W']

/-- A smooth curve in the boundary of a surface is a smooth parameter of the boundary near a point
where it moves. -/
theorem eventually_isLocalDiffeomorphAt_boundary_curve {γ : ℝ → W}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ) (hv : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ 0 (1 : ℝ) ≠ 0)
    (hb : ∀ s, γ s ∈ (𝓡∂ 2).boundary W) :
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary W) :=
      Manifold.BoundaryChart.boundaryChartedSpace 2 W
    ∀ᶠ s in 𝓝 0,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun s => (⟨γ s, hb s⟩ : (𝓡∂ 2).boundary W)) s := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary W) :=
    Manifold.BoundaryChart.boundaryChartedSpace 2 W
  have : IsManifold (𝓡 1) ∞ ((𝓡∂ 2).boundary W) := Manifold.BoundaryChart.isManifold_boundary 2 W
  have hcs := Manifold.BoundaryChart.chartsRestrict_boundaryChartedSpace 2 W
  set c : ℝ → (𝓡∂ 2).boundary W := fun s => ⟨γ s, hb s⟩ with hc
  have hcm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ c := fun s =>
    (Manifold.contMDiffWithinAt_boundary_iff (m := 1) hcs).2 (hγ s)
  suffices h : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ c 0 by
    obtain ⟨Φ, h0, he⟩ := h
    exact mem_of_superset (Φ.open_source.mem_nhds h0) fun s hs => ⟨Φ, hs, he⟩
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (.of_forall hcm) ?_
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := mfderiv 𝓘(ℝ, ℝ) (𝓡 1) c 0
  have hL1 : L 1 ≠ 0 := fun h => hv <| by
    have h1 := congrArg (fun L => L (1 : ℝ)) (mfderiv_comp (0 : ℝ)
      ((Manifold.BoundaryChart.contMDiff_subtypeVal _ hcs (c 0)).mdifferentiableAt (by simp))
      ((hcm 0).mdifferentiableAt (by simp)))
    exact h1.trans ((congrArg (mfderiv (𝓡 1) (𝓡∂ 2) Subtype.val (c 0)) h).trans
      (ContinuousLinearMap.map_zero _))
  have hLi : Injective L := (injective_iff_map_eq_zero L).2 fun t ht => by
    rw [← mul_one t, ← smul_eq_mul, map_smul] at ht
    exact (smul_eq_zero.1 ht).resolve_right hL1
  exact ⟨hLi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap)
    (by simp)).1 hLi⟩

variable [T2Space W] [CompactSpace W] [T2Space W'] [CompactSpace W'] {ι κ : Type*} [Finite ι]
  [Finite κ] {α : ι → ℝ → W} {β : ι → ℝ → W'} {γ : κ → ℝ → W} {δ : κ → ℝ → W'}

/-- **Smoothing relative to arcs.**  A homeomorphism of compact surfaces that carries finitely many
smooth arcs, near inner points or in the boundary, to smooth arcs becomes a local diffeomorphism
after an isotopy which fixes the arcs near their centres. -/
theorem exists_isotopic_isLocalDiffeomorph_rel_arcs (b : W ≃ₜ W')
    (hα : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (α i)) (hβ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (β i))
    (hγ : ∀ j, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ j)) (hδ : ∀ j, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (δ j))
    (hα1 : ∀ i, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (α i) 0 (1 : ℝ) ≠ 0)
    (hβ1 : ∀ i, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (β i) 0 (1 : ℝ) ≠ 0)
    (hγ1 : ∀ j, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ j) 0 (1 : ℝ) ≠ 0)
    (hδ1 : ∀ j, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (δ j) 0 (1 : ℝ) ≠ 0)
    (hαi : ∀ i, (𝓡∂ 2).IsInteriorPoint (α i 0)) (hinj : Injective fun i => α i 0)
    (hγb : ∀ j s, γ j s ∈ (𝓡∂ 2).boundary W) (hδb : ∀ j s, δ j s ∈ (𝓡∂ 2).boundary W')
    (hbα : ∀ i, ∀ᶠ s in 𝓝 0, b (α i s) = β i s) (hbγ : ∀ j, ∀ᶠ s in 𝓝 0, b (γ j s) = δ j s) :
    ∃ (e : W ≃ₜ W) (A : Set W), (∀ i, ∀ᶠ s in 𝓝 0, α i s ∈ A) ∧ (∀ j, ∀ᶠ s in 𝓝 0, γ j s ∈ A) ∧
      IsIsotopicToIdRel A e ∧ IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ (b ∘ e) := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary W) :=
    Manifold.BoundaryChart.boundaryChartedSpace 2 W
  let : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary W') :=
    Manifold.BoundaryChart.boundaryChartedSpace 2 W'
  have hbb : ∀ x ∈ (𝓡∂ 2).boundary W, b x ∈ (𝓡∂ 2).boundary W' := fun x hx =>
    ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).2 fun h =>
      ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint x).1 hx
        ((Brouwer.isInteriorPoint_iff_of_isOpenEmbedding _ _ b.isOpenEmbedding _).1 h)
  let bC : (𝓡∂ 2).boundary W → (𝓡∂ 2).boundary W' := fun y => ⟨b y, hbb y y.2⟩
  let c : κ → ℝ → (𝓡∂ 2).boundary W := fun j s => ⟨γ j s, hγb j s⟩
  have hc : ∀ j, Continuous (c j) := fun j => (hγ j).continuous.subtype_mk _
  -- the homeomorphism of the boundaries is smooth at the arcs
  have hbC : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ j, IsLocalDiffeomorphAt (𝓡 1) (𝓡 1) ∞ bC (c j s) :=
    eventually_all.2 fun j => by
      filter_upwards [eventually_isLocalDiffeomorphAt_boundary_curve (hγ j) (hγ1 j) (hγb j),
        eventually_isLocalDiffeomorphAt_boundary_curve (hδ j) (hδ1 j) (hδb j),
        (hbγ j).eventually_nhds] with s h1 h2 h3
      exact IsLocalDiffeomorphAt.of_comp_right h1 (h2.congr_of_eventuallyEq
        (h3.mono fun t ht => Subtype.ext ht))
  obtain ⟨ε, hε, hεC⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hbC
  obtain ⟨η, hη, hηi⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    (eventually_all.2 fun i => (hα i).continuous.continuousAt.eventually
      (((𝓡∂ 2).isOpen_interior (n := ∞) (by simp)).mem_nhds (hαi i)))
  have hcl : ∀ i, IsClosed (α i '' Metric.closedBall 0 η) := fun i =>
    ((isCompact_closedBall 0 η).image (hα i).continuous).isClosed
  obtain ⟨e₁, he₁, h₁⟩ := exists_isotopic_isLocalDiffeomorphAt_near_boundary b (bC := bC)
    (fun y => rfl) (K := ⋃ j, c j '' Metric.closedBall 0 ε)
    (isClosed_iUnion_of_finite fun j => ((isCompact_closedBall 0 ε).image (hc j)).isClosed)
    (fun y hy => by
      obtain ⟨j, s, hs, rfl⟩ := mem_iUnion.1 hy
      exact hεC hs j)
    (N := ⋃ i, α i '' Metric.closedBall 0 η) (isClosed_iUnion_of_finite hcl)
    (disjoint_left.2 fun x hx hxb => by
      obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hx
      exact ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).1 hxb (hηi hs i))
  -- the inner arcs
  have hbd : IsClosed ((𝓡∂ 2).boundary W) := ModelWithCorners.isClosed_boundary (n := ∞) (by simp)
  have hfin : IsClosed (range fun i => α i 0) := (finite_range _).isClosed
  obtain ⟨V, hV, hbV, hVα⟩ := normal_exists_closure_subset hbd hfin.isOpen_compl fun x hx => by
    rintro ⟨i, rfl⟩
    exact ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).1 hx (hαi i)
  have hα₁ : ∀ i, ∀ᶠ s in 𝓝 0, α i s ∈ ⋃ i, α i '' Metric.closedBall 0 η := fun i =>
    eventually_of_mem (Metric.closedBall_mem_nhds 0 hη) fun s hs =>
      mem_iUnion.2 ⟨i, mem_image_of_mem _ hs⟩
  obtain ⟨e₂, ζ, hζ, he₂, h₂⟩ := exists_isotopic_forall_isLocalDiffeomorphAt_arc (e₁.trans b) hα hβ
    hα1 hβ1 hαi hinj (fun i => by
      filter_upwards [hbα i, hα₁ i] with s h1 h2
      rw [← h1]
      exact congrArg b (apply_eq_of_isIsotopicToIdRel he₁ (.inr h2))) (N := closure V)
    isClosed_closure fun i h => hVα h ⟨i, rfl⟩
  -- the rest
  obtain ⟨e₃, O, hO, hAO, he₃, h₃⟩ := exists_isotopic_isLocalDiffeomorphAt_union
    ((e₂.trans e₁).trans b) (A := (𝓡∂ 2).boundary W ∪ range fun i => α i 0) (K := univ)
    (hbd.union hfin) isClosed_univ (fun x _ => .inl) (by
      rintro x (hx | ⟨i, rfl⟩)
      · refine (h₁ x hx).congr_of_eventuallyEq ?_
        filter_upwards [hV.mem_nhds (hbV hx)] with y hy
        exact congrArg (b ∘ e₁) (apply_eq_of_isIsotopicToIdRel he₂ (.inr (subset_closure hy)))
      · exact h₂ i)
  refine ⟨e₃.trans (e₂.trans e₁), O ∩ (((⋃ i, α i '' Icc (-ζ) ζ) ∪ closure V) ∩
    (Subtype.val '' (⋃ j, c j '' Metric.closedBall 0 ε) ∪ ⋃ i, α i '' Metric.closedBall 0 η)),
    fun i => ?_, fun j => ?_, (he₃.mono inter_subset_left).trans
      ((he₂.mono fun x hx => hx.2.1).trans (he₁.mono fun x hx => hx.2.2)),
    fun x => h₃ x (.inr trivial)⟩
  · filter_upwards [(hα i).continuous.continuousAt.eventually (hO.mem_nhds (hAO (.inr ⟨i, rfl⟩))),
      Icc_mem_nhds (neg_lt_zero.2 hζ) hζ, hα₁ i] with s h1 h2 h3
    exact ⟨h1, .inl (mem_iUnion.2 ⟨i, mem_image_of_mem _ h2⟩), .inr h3⟩
  · filter_upwards [Metric.closedBall_mem_nhds 0 hε] with s hs
    exact ⟨hAO (.inl (hγb j s)), .inr (subset_closure (hbV (hγb j s))),
      .inl ⟨c j s, mem_iUnion.2 ⟨j, mem_image_of_mem _ hs⟩, rfl⟩⟩

/-- **Diffeomorphisms relative to arcs.**  A homeomorphism of compact surfaces that carries finitely
many smooth arcs, near inner points or in the boundary, to smooth arcs is isotopic to a
diffeomorphism through homeomorphisms that carry the arcs, near their centres, to the same arcs. -/
theorem exists_diffeomorph_isotopic_rel_arcs (b : W ≃ₜ W')
    (hα : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (α i)) (hβ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (β i))
    (hγ : ∀ j, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ j)) (hδ : ∀ j, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (δ j))
    (hα1 : ∀ i, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (α i) 0 (1 : ℝ) ≠ 0)
    (hβ1 : ∀ i, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (β i) 0 (1 : ℝ) ≠ 0)
    (hγ1 : ∀ j, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ j) 0 (1 : ℝ) ≠ 0)
    (hδ1 : ∀ j, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (δ j) 0 (1 : ℝ) ≠ 0)
    (hαi : ∀ i, (𝓡∂ 2).IsInteriorPoint (α i 0)) (hinj : Injective fun i => α i 0)
    (hγb : ∀ j s, γ j s ∈ (𝓡∂ 2).boundary W) (hδb : ∀ j s, δ j s ∈ (𝓡∂ 2).boundary W')
    (hbα : ∀ i, ∀ᶠ s in 𝓝 0, b (α i s) = β i s) (hbγ : ∀ j, ∀ᶠ s in 𝓝 0, b (γ j s) = δ j s) :
    ∃ (f : W ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ W') (F : I → W ≃ₜ W'), Continuous (fun p : I × W => F p.1 p.2) ∧
      (∀ x, F 0 x = b x) ∧ (∀ x, F 1 x = f x) ∧
      ∀ᶠ s in 𝓝 0, ∀ t, (∀ i, F t (α i s) = β i s) ∧ ∀ j, F t (γ j s) = δ j s := by
  obtain ⟨e, A, hαA, hγA, he, hl⟩ := exists_isotopic_isLocalDiffeomorph_rel_arcs b hα hβ hγ hδ hα1
    hβ1 hγ1 hδ1 hαi hinj hγb hδb hbα hbγ
  obtain ⟨K, hK, hKA⟩ := he.exists_homotopy
  refine ⟨hl.diffeomorphOfBijective (b.bijective.comp e.bijective), fun t =>
    ((show Continuous fun x => K (t, x) from K.continuous.comp
      (by fun_prop)).homeoOfEquivCompactToT2 (f := .ofBijective _ (hK t))).trans b,
    b.continuous.comp K.continuous, fun x => congrArg b (K.apply_zero x),
    fun x => congrArg b (K.apply_one x), ?_⟩
  filter_upwards [eventually_all.2 hαA, eventually_all.2 hγA, eventually_all.2 hbα,
    eventually_all.2 hbγ] with s h1 h2 h3 h4 t
  exact ⟨fun i => (congrArg b (hKA t _ (h1 i))).trans (h3 i),
    fun j => (congrArg b (hKA t _ (h2 j))).trans (h4 j)⟩

end Checks.BorderedSmoothing

end
