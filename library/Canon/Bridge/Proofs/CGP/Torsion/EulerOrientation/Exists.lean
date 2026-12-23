/-
Every closed connected oriented 3-manifold has a canonical homology orientation.
-/
import Canon.Bridge.Proofs.CGP.Torsion.EulerOrientation
import Canon.Bridge.Proofs.CGP.PresentationTriple.SmallModel
import Canon.Lemmas.HomologyOrientation.Degreewise
import Canon.Lemmas.Manifold.FundamentalCycleClosed

/-!
# Existence of the canonical homology orientation

The graded basis with Poincaré dual halves carried from a copy of the lowest universe determines
an orientation; any other such basis differs from it in degrees zero and three, and in degrees one
and two, by contragredient changes, so the orientation does not depend on the choice.

## Main results

* `Manifold.IsFundamentalCycle.exists_boundary_eq_sub_of_copy`: fundamental cycles are homologous.
* `Manifold.exists_isCanonicalHomologyOrientation`: the canonical homology orientation exists.
-/

noncomputable section

universe u

open Module AlgebraicTopology Set
open scoped Manifold ContDiff

namespace Manifold

section Cycles

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The fundamental cycles of a closed manifold of any universe with a copy in the lowest one
differ by boundaries. -/
theorem IsFundamentalCycle.exists_boundary_eq_sub_of_copy {N : Type} [TopologicalSpace N]
    [T2Space N] [CompactSpace N] {o : Orientation I M} {n : ℕ} {z z' : singularChain M n}
    (hz : IsFundamentalCycle o z) (hz' : IsFundamentalCycle o z') (e : N ≃ₜ M) :
    ∃ w : singularChain M (n + 1), singularChainBoundary M (n + 1) w = z' - z := by
  let e' : ULift.{0} N ≃ₜ M := Homeomorph.ulift.trans e
  let := e'.chartedSpacePullback (H := H)
  have := e'.isManifold_pullback I 1
  obtain ⟨w, hw⟩ := (hz.to_pullback (e := e')).exists_boundary_eq_sub (hz'.to_pullback (e := e'))
  have hid : ∀ a : singularChain M n,
      singularChainMapHomeomorph e' n (singularChainMapHomeomorph e'.symm n a) = a := fun a => by
    simp only [singularChainMapHomeomorph, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
    refine (Finsupp.mapDomain_congr fun σ _ => ?_).trans Finsupp.mapDomain_id
    apply (TopCat.toSSetObjEquiv (TopCat.of M) _).injective
    ext t
    simp [singularSimplexCongr]
  refine ⟨singularChainMapHomeomorph e' (n + 1) w, ?_⟩
  rw [singularChainBoundary_mapHomeomorph]
  show singularChainMapHomeomorph e' n (singularChainBoundary _ (n + 1) w) = _
  rw [hw, map_sub, hid, hid]

end Cycles

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

omit [ConnectedSpace M] in
open IsCanonicalHomologyOrientation in
/-- A manifold with an oriented copy in the lowest universe has a canonical homology
orientation. -/
theorem exists_isCanonicalHomologyOrientation_of_copy {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
    [CompactSpace N] [ConnectedSpace N] {oN : Canon.ManifoldOrientation (𝓡 3) N}
    {o : Orientation (𝓡 3) M} (e : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M)
    (he : Canon.IsOrientationPreserving oN o.toOther e) :
    ∃ ωM : AlgebraicTopology.HomologyOrientation M,
      IsCanonicalHomologyOrientation o ωM := by
  classical
  obtain ⟨k, hk, g, -, -, -, -, hdual⟩ := exists_selfDualBasis_copy e he
  let h := fun i => (g i).map (homologyCopy ℝ e.toHomeomorph i)
  have hfin : {i | k i ≠ 0}.Finite :=
    (Set.finite_le_nat 3).subset fun i hi => not_lt.1 fun hlt => hi (hk i hlt)
  obtain ⟨ωM, hω⟩ := HomologyOrientation.exists_isPositive h hfin
  refine ⟨ωM, ‹_›, ‹_›, inferInstance, ⟨k, h, hdual⟩, fun k' h' hdual' => ?_⟩
  obtain rfl : k = k' := HomologyOrientation.card_eq_of_bases h h'
  obtain ⟨h₃, h₂, ⟨μ₀, β₀, hμ₀, hy₀, hδ₀⟩, ⟨μ₁, β₁, hμ₁, hy₁, hδ₁⟩⟩ := hdual
  obtain ⟨_, _, ⟨μ₀', β₀', hμ₀', hy₀', hδ₀'⟩, ⟨μ₁', β₁', hμ₁', hy₁', hδ₁'⟩⟩ := hdual'
  have hclosed : ∀ {z : singularChain M 3}, IsFundamentalCycle o z →
      singularChainBoundary M 3 z = 0 := fun {z} hz => by
    have := hz.2.1
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at this
    exact eq_zero_of_mem_singularChainsIn_of_disjoint (by simp) this this
  have e03 := det_mul_det_eq_one_of_dual (p := 2) (q := 0) (h 0) (h' 0)
    ((h 3).reindex (finCongr h₃)) ((h' 3).reindex (finCongr h₃)) (μ := μ₀) (μ' := μ₀')
    (hμ₀.exists_boundary_eq_sub_of_copy hμ₀' e.toHomeomorph) (hclosed hμ₀) hδ₀ hδ₀'
    (fun i => by rw [Basis.reindex_apply]; exact hy₀ i)
    (fun i => by rw [Basis.reindex_apply]; exact hy₀' i)
  have e12 := det_mul_det_eq_one_of_dual (p := 1) (q := 1) (h 1) (h' 1)
    ((h 2).reindex (finCongr h₂)) ((h' 2).reindex (finCongr h₂)) (μ := μ₁) (μ' := μ₁')
    (hμ₁.exists_boundary_eq_sub_of_copy hμ₁' e.toHomeomorph) (hclosed hμ₁) hδ₁ hδ₁'
    (fun i => by rw [Basis.reindex_apply]; exact hy₁ i)
    (fun i => by rw [Basis.reindex_apply]; exact hy₁' i)
  have hre : ∀ {a b : ℕ} (hab : k a = k b)
      (x x' : Basis (Fin (k a)) ℝ ((singularChainComplexB ℝ M).homology a)),
      (x.reindex (finCongr hab)).det (x'.reindex (finCongr hab)) = x.det x' :=
    fun hab x x' => by
      rw [Basis.det_reindex, Basis.coe_reindex, Function.comp_assoc, Equiv.symm_comp_self,
        Function.comp_id]
  rw [hre h₃ (h 3) (h' 3)] at e03
  rw [hre h₂ (h 2) (h' 2)] at e12
  refine hω.of_det_four (fun i hi => hk i (by omega)) ?_
  have key : (h 0).det (h' 0) * (h 1).det (h' 1) * (h 2).det (h' 2) * (h 3).det (h' 3) = 1 := by
    linear_combination ((h 1).det (h' 1) * (h 2).det (h' 2)) * e03 + e12
  exact one_pos.trans_eq key.symm

/-- **Existence.**  Every closed connected oriented smooth 3-manifold, in any universe, has a
canonical homology orientation. -/
theorem exists_isCanonicalHomologyOrientation (o : Orientation (𝓡 3) M) :
    ∃ ωM : AlgebraicTopology.HomologyOrientation M, IsCanonicalHomologyOrientation o ωM := by
  obtain ⟨X, e, he⟩ := CGP.exists_smallModel o
  have : ConnectedSpace X.carrier := e.symm.surjective.connectedSpace e.symm.continuous
  exact exists_isCanonicalHomologyOrientation_of_copy e he

end Manifold
