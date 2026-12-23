/-
Covering spaces of irreducible three-manifolds with infinite group are irreducible.
-/
import Canon.Bridge.Proofs.EquivariantSphere.Compression
import Canon.Bridge.Proofs.EquivariantSphere.Exchange
import Canon.Bridge.Proofs.EquivariantSphere.NoBadPattern
import Canon.Bridge.Proofs.EquivariantSphere.ReturnArc
import Canon.Bridge.Proofs.EquivariantSphere.Start
import Canon.Bridge.Proofs.EquivariantSphere.TracePattern
import Canon.Bridge.Proofs.Manifold.Orientable
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Lemmas.Manifold3.EquivariantSphere.Covers
import Canon.Lemmas.Manifold.SmallCompact
import Canon.Lemmas.TopManifold.Basic
import Canon.Manifold.Orientation
import Canon.Manifold3.TopologicalHaken.Proofs.TorsionFree.Involution
import Canon.Other.Proofs.Lemmas.Topology.UniversalCover

/-!
# Irreducible coverings

A compact orientable irreducible three-manifold with infinite fundamental group has no involutions
in it, and a simply connected covering space is not compact.  A bad sphere there gives a bad
pattern of a lifted triangulation, and there is none, as bad patterns have exchanges and lose
returning arcs.

## Main results

* `Manifold3.isIrreducible_of_isCoveringMap_of_infinite`
* `Manifold3.eq_one_of_mul_self_of_infinite`, `EquivariantSphere.noncompactSpace_cover`
* `EquivariantSphere.exists_fillData`: every trace has fill data.
-/

open Set Topology Geometry
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

/-- A compact orientable irreducible three-manifold with infinite group has no involutions in its
fundamental groups. -/
theorem eq_one_of_mul_self_of_infinite {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] (hor : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : IsIrreducible M)
    {x₀ : M} (hinf : Infinite (FundamentalGroup M x₀)) (x : M) (a : FundamentalGroup M x)
    (ha : a * a = 1) : a = 1 := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : Infinite (FundamentalGroup M x) := Infinite.of_injective _
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x₀ x).injective
  exact NormalSurfaces.Haken.eq_one_of_mul_self
    (Bridge.isOrientableManifold_of_isOrientableB_halfSpace hor)
    (hirr.toOther
      (TopManifold.isTopologicalManifold_iff_nonempty_chartedSpace.2 ⟨‹_›, ‹_›, ⟨‹_›⟩⟩)) ha

end Manifold3

namespace EquivariantSphere

/-- A simply connected covering space of a space with infinite group is not compact. -/
theorem noncompactSpace_cover {M X : Type*} [TopologicalSpace M] [T1Space M] [TopologicalSpace X]
    [SimplyConnectedSpace X] {p : X → M} (hp : IsCoveringMap p) (hps : Function.Surjective p)
    {x : M} [Infinite (FundamentalGroup M x)] : NoncompactSpace X := by
  obtain ⟨e, he⟩ := hps x
  have := NormalSurfaces.Haken.infinite_fibre hp ⟨e, he⟩
  refine ⟨fun hc => ?_⟩
  have : CompactSpace X := ⟨hc⟩
  have hfin : (p ⁻¹' {x}).Finite :=
    (isClosed_singleton.preimage hp.continuous).isCompact.finite
      ⟨(hp x).1⟩
  exact Set.infinite_coe_iff.1 ‹Infinite (p ⁻¹' {x})› hfin

/-- Every trace has fill data. -/
theorem exists_fillData {V : Type*} {T : Set (Finset V)} {τ : Set (V → ℝ)}
    (hT : IsManifoldComplex T) (hτ : IsTrace T τ) : ∃ q r, IsFillData T τ q r := by
  obtain ⟨q, r, h, -⟩ := exists_fillData_translate (G := ⊥) hT hτ
    (fun g hg s hs => by rwa [Subgroup.mem_bot.1 hg, finsetCongr_one])
    (fun g hg hne => absurd (Subgroup.mem_bot.1 hg) hne)
    (fun g hg => Or.inl (by simp [Subgroup.mem_bot.1 hg, translate_one]))
  exact ⟨q, r, h⟩

/-- A simply connected, non-compact covering space of an irreducible manifold without involutions in
its groups is irreducible. -/
theorem isIrreducible_cover {M X : Type} [TopologicalSpace M] [CompactSpace M]
    (hM : TopManifold.IsTopologicalManifold 3 M)
    [TopologicalSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    [NoncompactSpace X] {p : X → M} (hp : IsCoveringMap p) (hirr : Manifold3.IsIrreducible M)
    (h2 : ∀ (x : M) (a : FundamentalGroup M x), a * a = 1 → a = 1) :
    Manifold3.IsIrreducible X := by
  by_contra hX
  have := hM.t2Space
  obtain ⟨n, K, φ, -, V, _, L, S, τ, hS, hrad, hτ⟩ := exists_radialSphere_start hM hp hX
  obtain ⟨q, r, hd⟩ := exists_fillData L.isManifoldComplex hτ
  obtain ⟨τ', hsub, -, hcl, hcl', hb⟩ :=
    exists_isBadSphere_fill_of_isRadialNear L.isManifoldComplex hS hrad hτ hd
  have hall : ∀ σ, IsTrace L.tets σ → HasBadFill L.tets σ → ∀ q r, IsFillData L.tets σ q r →
      IsBadSphere L.tets (fill L.tets σ q r) := fun _ hσ hbσ _ _ hdσ =>
    isBadSphere_fill L.isManifoldComplex hσ hbσ hdσ
  have hτ' := hτ.isTrace_part hsub hcl hcl'
  have hb' : HasBadFill L.tets τ' := ⟨q, r, IsTrace.isFillData_part hd hsub hcl hcl', hb⟩
  obtain ⟨K', P, -, hP, -⟩ :=
    exists_isBadPattern_of_hasBadFill L.isManifoldComplex hτ' hb'
  exact L.not_isBadPattern hp hirr h2 hall (hasExchange_isBadPattern L.isManifoldComplex)
    (fun _ _ hQ hret => exists_lighter_of_return L.isManifoldComplex hQ hret) hP

end EquivariantSphere

namespace Manifold3

/-- A covering space of a manifold has a simply connected covering of its own. -/
theorem exists_simplyConnected_covering_of_isCoveringMap {M N : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [TopologicalSpace N] [ConnectedSpace N] {q : N → M}
    (hq : IsCoveringMap q) :
    ∃ (E : Type) (_ : TopologicalSpace E) (r : E → N), IsCoveringMap r ∧ Function.Surjective r ∧
      SimplyConnectedSpace E ∧ LocallyPathConnectedSpace E := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have : LocallyPathConnectedSpace N := hq.locallyPathConnectedSpace
  have : PathConnectedSpace N := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  refine Canon.exists_simplyConnected_covering fun y => ?_
  obtain ⟨U, hU, hl⟩ :=
    Canon.exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 3) (M := M) (q y)
  refine ⟨q ⁻¹' U, hq.continuous.continuousAt.preimage_mem_nhds hU, fun a l hla => ?_⟩
  have h := hl (q a) (l.map hq.continuous)
    (by
      rw [Path.map_coe, range_comp]
      exact (image_mono hla).trans (image_preimage_subset _ _))
  exact (hq.homotopicRel_iff_comp (f₀ := l.toContinuousMap) (f₁ := (Path.refl a).toContinuousMap)
    ⟨0, Or.inl rfl, l.source⟩).2 h

/-- **Irreducible coverings**: every covering space of a compact orientable irreducible
three-manifold with infinite fundamental group is irreducible. -/
theorem isIrreducible_of_isCoveringMap_of_infinite {M : Type} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (o : Manifold.Orientation (𝓡∂ 3) M) (hirr : IsIrreducible M) {x₀ : M}
    (hinf : Infinite (FundamentalGroup M x₀))
    {N : Type} [TopologicalSpace N] [T2Space N] [ConnectedSpace N] {q : N → M}
    (hq : IsCoveringMap q) : IsIrreducible N := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨X, _, p, hp, hps, _, _⟩ := Canon.exists_simplyConnected_covering
    (Canon.exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 3) (M := M))
  obtain ⟨E, _, r, hr, hrs, _, _⟩ := exists_simplyConnected_covering_of_isCoveringMap hq
  have := NormalSurfaces.Haken.t2Space_of_isCoveringMap hp
  have := hinf
  have := EquivariantSphere.noncompactSpace_cover hp hps (x := x₀)
  refine isIrreducible_covering_of_simplyConnected hp hps ?_ hq hr hrs
  exact EquivariantSphere.isIrreducible_cover
    (TopManifold.isTopologicalManifold_iff_nonempty_chartedSpace.2 ⟨‹_›, ‹_›, ⟨‹_›⟩⟩) hp hirr
    (eq_one_of_mul_self_of_infinite ⟨o⟩ hirr hinf)

end Manifold3

end
