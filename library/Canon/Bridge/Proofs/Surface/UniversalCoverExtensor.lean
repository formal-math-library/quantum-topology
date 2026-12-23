/-
Universal covers of surfaces are absolute extensors.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.Surface.FirstHomology
import Canon.Lemmas.Surface.TypeBoundary
import Canon.Lemmas.Surface.TypeCompact
import Canon.Other.Proofs.Lemmas.Topology.BallExhaustion.SurfaceCover
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Topology.TietzeExtension

/-!
# Universal covers of surfaces are absolute extensors

A simply connected surface without boundary which is not compact is a plane, and a simply
connected surface with boundary is a retract of such a plane, the open surface got by attaching an
open collar. So each of them is an absolute extensor: a continuous map into it from a closed
subset of a normal space extends to the whole space, by the Tietze theorem.

## Main results

* `Canon.IsTopologicalManifoldWithBoundary.tietzeExtension_of_simplyConnected`: a simply connected
  surface with non-empty boundary, or not compact, is an absolute extensor.
* `IsCoveringMap.not_compactSpace_of_infinite`: a simply connected covering space of a space with
  infinite fundamental group is not compact.
* `Surface.IsOfType.tietzeExtension_of_isCoveringMap`: so is every simply connected covering
  space of a surface of type `(g, n, 0)` with `g` or `n` positive.
* `Surface.IsOfType.exists_isCoveringMap_tietzeExtension`: such a surface has such a covering.
-/

noncomputable section

open Set Topology

universe u v w

namespace Canon

/-- **A simply connected surface with boundary, or open, is an absolute extensor.** -/
theorem IsTopologicalManifoldWithBoundary.tietzeExtension_of_simplyConnected {V : Type v}
    [TopologicalSpace V] [SimplyConnectedSpace V] (h : IsTopologicalManifoldWithBoundary 2 V)
    (hV : (manifoldBoundary 2 V).Nonempty ∨ ¬ CompactSpace V) :
    TietzeExtension.{u, v} V := by
  have := h.t2Space
  have := h.secondCountable
  rcases (manifoldBoundary 2 V).eq_empty_or_nonempty with hb | hb
  · have := h.locallyCompactSpace
    have hP : HasPlaneCharts V :=
      hasPlaneCharts_of_manifoldInterior_eq_univ (manifoldBoundary_eq_empty_iff.1 hb)
    obtain ⟨e⟩ := hP.nonempty_homeomorph_complex
      (hV.resolve_left fun hne => hne.ne_empty hb)
    exact .of_homeo e.symm
  · let := OpenCollarExtension.chartedSpace h
    have hP : HasPlaneCharts (OpenCollarExtension 2 V) :=
      hasPlaneCharts_of_manifoldInterior_eq_univ manifoldInterior_eq_univ_of_chartedSpace
    have := OpenCollarExtension.simplyConnectedSpace (n := 2) (M := V)
    have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 2)) (OpenCollarExtension 2 V)
    have : SecondCountableTopology (OpenCollarExtension 2 V) :=
      IsEmbedding.subtypeVal.isInducing.secondCountableTopology
    obtain ⟨e⟩ := hP.nonempty_homeomorph_complex
      (not_compactSpace_iff.2 (OpenCollarExtension.noncompactSpace hb))
    have : TietzeExtension.{u, v} (OpenCollarExtension 2 V) := .of_homeo e.symm
    exact .of_retract (OpenCollarExtension.incl 2 V)
      (OpenCollarExtension.homotopyEquiv 2 V).toFun (ContinuousMap.ext fun _ => rfl)

/-- A simply connected covering space of a manifold with boundary is one too. -/
theorem IsTopologicalManifoldWithBoundary.of_isCoveringMap {n : ℕ} [NeZero n] {S : Type w}
    {V : Type v} [TopologicalSpace S] [TopologicalSpace V] [SimplyConnectedSpace V]
    (h : IsTopologicalManifoldWithBoundary n S) {q : V → S} (hq : IsCoveringMap q) :
    IsTopologicalManifoldWithBoundary n V := by
  have := h.t2Space
  have := h.secondCountable
  refine ⟨t2Space_of_isCoveringMap hq, secondCountableTopology_of_isCoveringMap hq, fun v => ?_⟩
  obtain ⟨φ, hv, hφ⟩ := hq.isLocalHomeomorph v
  obtain ⟨e, he⟩ := h.exists_chart (q v)
  refine ⟨φ.trans e, hv, ?_⟩
  show φ v ∈ e.source
  rwa [← hφ]

end Canon

/-- **A simply connected covering space of a space with infinite fundamental group is not
compact**: the fibre is discrete and in bijection with the group. -/
theorem IsCoveringMap.not_compactSpace_of_infinite {S : Type w} {V : Type v} [TopologicalSpace S]
    [T1Space S] [TopologicalSpace V] [SimplyConnectedSpace V] {q : V → S} (hq : IsCoveringMap q)
    (v : V) [Infinite (FundamentalGroup S (q v))] : ¬ CompactSpace V := by
  intro
  let lift : FundamentalGroup S (q v) → ↥(q ⁻¹' {q v}) := fun γ =>
    hq.monodromy γ.toPath ⟨v, rfl⟩
  have hinj : Function.Injective lift := fun γ δ hγδ => by
    let x₀ : ↥(q ⁻¹' {q v}) := ⟨v, rfl⟩
    have hmap : ∀ (w w' : ↥(q ⁻¹' {q v})) (a : Path.Homotopic.Quotient x₀.1 w.1)
        (b : Path.Homotopic.Quotient x₀.1 w'.1), w = w' →
        a.map ⟨q, hq.continuous⟩ ≍ b.map ⟨q, hq.continuous⟩ := by
      rintro w _ a b rfl
      rw [Subsingleton.elim a b]
    have key := hmap _ _ (hq.liftPathQuotient γ.toPath x₀)
      (hq.liftPathQuotient δ.toPath x₀) hγδ
    rw [hq.map_liftPathQuotient, hq.map_liftPathQuotient] at key
    exact eq_of_heq (((Path.Homotopic.Quotient.cast_heq _ _).symm.trans key).trans
      (Path.Homotopic.Quotient.cast_heq _ _))
  have : DiscreteTopology ↥(q ⁻¹' {q v}) := (hq (q v)).1
  have : CompactSpace ↥(q ⁻¹' {q v}) :=
    isCompact_iff_compactSpace.1 (isClosed_singleton.preimage hq.continuous).isCompact
  exact (Infinite.of_injective lift hinj).not_finite finite_of_compact_of_discrete

namespace Surface

variable {S : Type w} [TopologicalSpace S] {g n : ℕ}

/-- The fundamental group of a closed surface of positive genus is infinite. -/
theorem IsOfType.infinite_fundamentalGroup_of_closed (hS : IsOfType S g 0 0) (hg : 0 < g)
    (x : S) : Infinite (FundamentalGroup S x) := by
  obtain ⟨e⟩ := hS.nonempty_addEquiv_abelianization_of_closed x
  have : Nonempty (Fin (2 * g)) := ⟨⟨0, by omega⟩⟩
  have : Infinite (Additive (Abelianization (FundamentalGroup S x))) :=
    Infinite.of_injective e.symm e.symm.injective
  exact Infinite.of_surjective (fun γ => Additive.ofMul (Abelianization.of γ))
    (Additive.ofMul.surjective.comp QuotientGroup.mk_surjective)

/-- **A simply connected covering space of a surface other than the sphere is an absolute
extensor.** -/
theorem IsOfType.tietzeExtension_of_isCoveringMap (hS : IsOfType S g n 0) (hgn : 0 < g ∨ 0 < n)
    {V : Type v} [TopologicalSpace V] [SimplyConnectedSpace V] {q : V → S}
    (hq : IsCoveringMap q) : TietzeExtension.{u, v} V := by
  have := hS.connectedSpace
  have hM := hS.isTopologicalManifold
  have := hM.toOther.t2Space
  refine (hM.toOther.of_isCoveringMap hq).tietzeExtension_of_simplyConnected ?_
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · right
    have hg : 0 < g := hgn.resolve_right (lt_irrefl 0)
    obtain ⟨v⟩ : Nonempty V := inferInstance
    have := hS.infinite_fundamentalGroup_of_closed hg (q v)
    exact hq.not_compactSpace_of_infinite v
  · left
    obtain ⟨s, hs⟩ : (Canon.manifoldBoundary 2 S).Nonempty := by
      rw [← hM.boundary_eq_other, nonempty_iff_ne_empty, Ne,
        hS.topManifold_boundary_eq_empty_iff]
      exact hn.ne'
    have := hS.connectedSpace
    have := hM.pathConnectedSpace
    obtain ⟨v₀⟩ : Nonempty V := inferInstance
    let γ := PathConnectedSpace.somePath (q v₀) s
    obtain ⟨Γ, hΓ, -⟩ := hq.exists_path_lifts γ v₀ γ.source
    obtain ⟨v, rfl⟩ : ∃ v, q v = s := ⟨Γ 1, (congrFun hΓ 1).trans γ.target⟩
    obtain ⟨φ, hv, hφ⟩ := hq.isLocalHomeomorph v
    refine ⟨v, (Canon.OpenPartialHomeomorph.mem_manifoldBoundary_iff φ hv).2 ?_⟩
    rwa [← hφ]

/-- **A surface other than the sphere has a simply connected covering space which is an absolute
extensor.** -/
theorem IsOfType.exists_isCoveringMap_tietzeExtension (hS : IsOfType S g n 0)
    (hgn : 0 < g ∨ 0 < n) :
    ∃ (V : Type w) (_ : TopologicalSpace V) (q : V → S), IsCoveringMap q ∧
      Function.Surjective q ∧ SimplyConnectedSpace V ∧ LocallyPathConnectedSpace V ∧
      TietzeExtension.{u, w} V := by
  have := hS.connectedSpace
  obtain ⟨V, _, q, hq⟩ := hS.isTopologicalManifold.toOther.exists_isUniversalCover
  have := hq.simplyConnectedSpace
  exact ⟨V, inferInstance, q, hq.isCoveringMap, hq.surjective, inferInstance,
    (hS.isTopologicalManifold.toOther.of_isCoveringMap hq.isCoveringMap).locallyPathConnectedSpace,
    hS.tietzeExtension_of_isCoveringMap hgn hq.isCoveringMap⟩

end Surface

end
