/-
The state sum invariant of a manifold and its copies in other universes.
-/
import Canon.Lemmas.Manifold.HomeomorphPullback
import Canon.Lemmas.SingularHomology.UniverseCongr
import Canon.StateSum.ManifoldInvariant
import Mathlib.Topology.Metrizable.Urysohn

/-!
# The state sum invariant across universes

A homeomorphism onto a manifold gives its source the same charts and tangent spaces, in any
universe.  It carries singular chains, fundamental cycles and oriented triangulations along, so
the state sum invariants agree.

## Main results

* `Manifold.Orientation.pullbackHomeomorph`: the orientation of the source.
* `Manifold.Orientation.preserves_pullbackHomeomorph_symm`.
* `Manifold.IsFundamentalCycle.of_pullback`, `Manifold.IsFundamentalCycle.to_pullback`.
* `StateSum.isManifoldInvariant_pullback_iff`.
-/

noncomputable section

open CategoryTheory MonoidalCategory Simplicial Opposite Module Set Filter AlgebraicTopology
open scoped Manifold Topology ContDiff

universe u v

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y] (e : X ≃ₜ Y)

/-- The image of a chain under a homeomorphism onto a space of any universe. -/
def singularChainMapHomeomorph (n : ℕ) : singularChain X n →ₗ[ℤ] singularChain Y n :=
  Finsupp.lmapDomain ℤ ℤ (singularSimplexCongr e n)

/-- The image of a simplex with a coefficient. -/
theorem singularChainMapHomeomorph_single (n : ℕ)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (c : ℤ) :
    singularChainMapHomeomorph e n (Finsupp.single σ c) =
      Finsupp.single (singularSimplexCongr e n σ) c :=
  Finsupp.mapDomain_single

/-- Moving along a homeomorphism commutes with the boundary. -/
theorem singularChainBoundary_mapHomeomorph (n : ℕ) (z : singularChain X n) :
    singularChainBoundary Y n (singularChainMapHomeomorph e n z) =
      singularChainMapHomeomorph e (n - 1) (singularChainBoundary X n z) := by
  cases n with
  | zero => simp [singularChainBoundary]
  | succ m =>
    simp only [singularChainBoundary, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    simp only [singularChainMapHomeomorph, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
    exact Finsupp.mapDomain_congr fun σ _ => (singularSimplexCongr_δ e i σ).symm

/-- The image of a chain carried by a set is carried by the image of the set. -/
theorem singularChainMapHomeomorph_mem_singularChainsIn {n : ℕ} {S : Set X} {T : Set Y}
    (h : MapsTo e S T) {z : singularChain X n} (hz : z ∈ singularChainsIn X S n) :
    singularChainMapHomeomorph e n z ∈ singularChainsIn Y T n := by
  obtain ⟨y, rfl⟩ := hz
  let g : C(↥S, ↥T) := ⟨h.restrict, (e.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let G : (TopCat.toSSet.obj (TopCat.of ↥S)) _⦋n⦌ → (TopCat.toSSet.obj (TopCat.of ↥T)) _⦋n⦌ :=
    fun σ => (TopCat.toSSetObjEquiv (TopCat.of ↥T) (op ⦋n⦌)).symm
      (g.comp (TopCat.toSSetObjEquiv (TopCat.of ↥S) (op ⦋n⦌) σ))
  refine ⟨Finsupp.mapDomain G y, ?_⟩
  simp only [singularChainMapHomeomorph, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
  refine Finsupp.mapDomain_congr fun σ _ => ?_
  apply (TopCat.toSSetObjEquiv (TopCat.of Y) (op ⦋n⦌)).injective
  rfl

end AlgebraicTopology

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type v} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {M' : Type u} [TopologicalSpace M'] (e : M' ≃ₜ M)

omit [IsManifold I 1 M] in
/-- The inverse of a pulled-back chart. -/
theorem extChartAt_pullback_symm (x : M') (z : E) :
    letI := e.chartedSpacePullback (H := H)
    (extChartAt I x).symm z = e.symm ((extChartAt I (e x)).symm z) := by
  rfl

omit [IsManifold I 1 M] in
/-- A pulled-back chart has the same target. -/
theorem extChartAt_pullback_target (x : M') :
    letI := e.chartedSpacePullback (H := H)
    (extChartAt I x).target = (extChartAt I (e x)).target := by
  let _ := e.chartedSpacePullback (H := H)
  rw [extChartAt_target, extChartAt_target]
  show I.symm ⁻¹' (e.toOpenPartialHomeomorph.trans (chartAt H (e x))).target ∩ range I = _
  simp

/-- The changes of tangent coordinates are those of the target. -/
theorem tangentCoordChange_pullback (x₀ x : M') (v : E) :
    letI := e.chartedSpacePullback (H := H)
    haveI := e.isManifold_pullback I 1
    tangentCoordChange I x x₀ x v = tangentCoordChange I (e x) (e x₀) (e x) v := by
  let _ := e.chartedSpacePullback (H := H)
  have := e.isManifold_pullback I 1
  rw [tangentCoordChange_def, tangentCoordChange_def]
  have hfun : (extChartAt I x₀ ∘ (extChartAt I x).symm) =
      (extChartAt I (e x₀) ∘ (extChartAt I (e x)).symm) := by
    funext z
    show extChartAt I (e x₀) (e (e.symm ((extChartAt I (e x)).symm z))) = _
    rw [e.apply_symm_apply]
    rfl
  rw [hfun]
  rfl

/-- The orientation of the source of a homeomorphism onto an oriented manifold. -/
def Orientation.pullbackHomeomorph (o : Orientation I M) :
    letI := e.chartedSpacePullback (H := H)
    haveI := e.isManifold_pullback I 1
    Orientation I M' :=
  letI := e.chartedSpacePullback (H := H)
  haveI := e.isManifold_pullback I 1
  { toFun := fun x => o.toFun (e x)
    locally_const := fun x₀ => by
      filter_upwards [e.continuous.continuousAt.eventually (o.locally_const (e x₀))] with x hx
      obtain ⟨A, hA, h⟩ := hx
      exact ⟨A, fun v => (hA v).trans (tangentCoordChange_pullback e x₀ x (show E from v)).symm, h⟩ }

variable {e} in
/-- The inverse of the homeomorphism preserves orientation. -/
theorem Orientation.preserves_pullbackHomeomorph_symm (o : Orientation I M) :
    letI := e.chartedSpacePullback (H := H)
    haveI := e.isManifold_pullback I 1
    o.Preserves (o.pullbackHomeomorph e) e.symm := by
  let _ := e.chartedSpacePullback (H := H)
  have := e.isManifold_pullback I 1
  intro y
  have hd : HasMFDerivAt I I e.symm y (ContinuousLinearMap.id ℝ E) := by
    refine hasMFDerivWithinAt_univ.1 ((Homeomorph.hasMFDerivWithinAt_pullback_iff I I e).2 ?_)
    rw [show e ∘ e.symm = id from funext e.apply_symm_apply]
    exact (hasMFDerivAt_id y).hasMFDerivWithinAt
  refine ⟨LinearEquiv.refl ℝ E, fun v => ?_, ?_⟩
  · rw [hd.mfderiv]
    rfl
  · show _root_.Orientation.reindex ℝ E _ (_root_.Orientation.map _ (LinearEquiv.refl ℝ E)
      (o.toFun y)) = o.toFun (e (e.symm y))
    rw [e.apply_symm_apply, _root_.Orientation.map_refl]
    exact DFunLike.congr_fun (_root_.Orientation.reindex_refl ℝ E) _

/-- The image of a fundamental cycle of the source is a fundamental cycle. -/
theorem IsFundamentalCycle.of_pullback {o : Orientation I M} {n : ℕ} {z : singularChain M' n}
    (h : letI := e.chartedSpacePullback (H := H)
      haveI := e.isManifold_pullback I 1
      IsFundamentalCycle (o.pullbackHomeomorph e) z) :
    IsFundamentalCycle o (singularChainMapHomeomorph e n z) := by
  let _ := e.chartedSpacePullback (H := H)
  have := e.isManifold_pullback I 1
  obtain ⟨hn, hb, hloc⟩ := h
  refine ⟨hn, ?_, fun y hy => ?_⟩
  · rw [singularChainBoundary_mapHomeomorph]
    exact singularChainMapHomeomorph_mem_singularChainsIn e (fun x hx => hx) hb
  obtain ⟨x, rfl⟩ := e.surjective y
  obtain ⟨a, b, t₀, τ, w, u, c, h1, h2, h3, h4, h5, h6, h7⟩ := hloc x hy
  refine ⟨a, b, t₀, singularSimplexCongr e n τ, singularChainMapHomeomorph e (n + 1) w,
    singularChainMapHomeomorph e n u, c, h1, h2, h3, h4, fun t => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [← extChartAt_pullback_target e x]
    exact (h5 t).1
  · show (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋n⦌))
      ((TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋n⦌)).symm _) t = _
    rw [Equiv.apply_symm_apply]
    refine (congrArg e (h5 t).2).trans ?_
    rw [extChartAt_pullback_symm e x, e.apply_symm_apply]
  · exact singularChainMapHomeomorph_mem_singularChainsIn e (S := {x}ᶜ) (T := {e x}ᶜ)
      (fun x' hx' h => hx' (e.injective h)) h6
  · show singularChainBoundary M (n + 1) _ = _
    rw [singularChainBoundary_mapHomeomorph]
    show singularChainMapHomeomorph e n (singularChainBoundary M' (n + 1) w) = _
    rw [h7, map_sub, map_sub, singularChainMapHomeomorph_single]

/-- The image of a fundamental cycle in the source is a fundamental cycle. -/
theorem IsFundamentalCycle.to_pullback {o : Orientation I M} {n : ℕ} {z : singularChain M n}
    (h : IsFundamentalCycle o z) :
    letI := e.chartedSpacePullback (H := H)
    haveI := e.isManifold_pullback I 1
    IsFundamentalCycle (o.pullbackHomeomorph e) (singularChainMapHomeomorph e.symm n z) := by
  let _ := e.chartedSpacePullback (H := H)
  have := e.isManifold_pullback I 1
  obtain ⟨hn, hb, hloc⟩ := h
  refine ⟨hn, ?_, fun x hx => ?_⟩
  · rw [singularChainBoundary_mapHomeomorph]
    refine singularChainMapHomeomorph_mem_singularChainsIn e.symm (fun y hy => ?_) hb
    show I.IsBoundaryPoint (e (e.symm y))
    rwa [e.apply_symm_apply]
  obtain ⟨a, b, t₀, τ, w, u, c, h1, h2, h3, h4, h5, h6, h7⟩ := hloc (e x) hx
  refine ⟨a, b, t₀, singularSimplexCongr e.symm n τ, singularChainMapHomeomorph e.symm (n + 1) w,
    singularChainMapHomeomorph e.symm n u, c, h1, h2, h3, h4, fun t => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [extChartAt_pullback_target e x]
    exact (h5 t).1
  · show (TopCat.toSSetObjEquiv (TopCat.of M') (op ⦋n⦌))
      ((TopCat.toSSetObjEquiv (TopCat.of M') (op ⦋n⦌)).symm _) t = _
    rw [Equiv.apply_symm_apply, extChartAt_pullback_symm e x]
    exact congrArg e.symm (h5 t).2
  · exact singularChainMapHomeomorph_mem_singularChainsIn e.symm (S := {e x}ᶜ) (T := {x}ᶜ)
      (fun y hy h => hy (by
        rw [mem_singleton_iff] at h ⊢
        rw [← h, e.apply_symm_apply])) h6
  · show singularChainBoundary M' (n + 1) _ = _
    rw [singularChainBoundary_mapHomeomorph]
    show singularChainMapHomeomorph e.symm n (singularChainBoundary M (n + 1) w) = _
    rw [h7, map_sub, map_sub, singularChainMapHomeomorph_single]

end Manifold

namespace TriangulationB.Orientation

variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y] {d : ℕ}

/-- The chain of an oriented triangulation moved along a homeomorphism is the image of the
chain, whatever the universes. -/
theorem singularChain_ofHomeomorph {T : TriangulationB X} (oT : T.Orientation d) (e : X ≃ₜ Y) :
    (⟨oT.sign, oT.boundary_eq_zero⟩ :
        (TriangulationB.ofHomeomorph T.complex (T.toHomeomorph.trans e)).Orientation d).singularChain
      = singularChainMapHomeomorph e d oT.singularChain := by
  rw [TriangulationB.Orientation.singularChain, TriangulationB.Orientation.singularChain, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [singularChainMapHomeomorph_single]
  congr 1

end TriangulationB.Orientation

namespace StateSum

universe w u₁ v₁

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type v} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {M' : Type u} [TopologicalSpace M'] (e : M' ≃ₜ M)

/-- The state sum invariants of the source of a homeomorphism onto an oriented manifold, with
the charts and orientation pulled back, are those of the manifold. -/
theorem isManifoldInvariant_pullback_iff (o : Manifold.Orientation I M) (z : k) :
    letI := e.chartedSpacePullback (H := H)
    haveI := e.isManifold_pullback I 1
    IsManifoldInvariant k C M' (o.pullbackHomeomorph e) z ↔ IsManifoldInvariant k C M o z := by
  let _ := e.chartedSpacePullback (H := H)
  have := e.isManifold_pullback I 1
  refine forall_congr' fun _ => iff_congr ?_ Iff.rfl
  constructor
  · rintro ⟨T, oT, hc, hz⟩
    refine ⟨.ofHomeomorph T.complex (T.toHomeomorph.trans e), ⟨oT.sign, oT.boundary_eq_zero⟩,
      ?_, hz⟩
    rw [oT.singularChain_ofHomeomorph]
    exact hc.of_pullback e
  · rintro ⟨T, oT, hc, hz⟩
    refine ⟨.ofHomeomorph T.complex (T.toHomeomorph.trans e.symm),
      ⟨oT.sign, oT.boundary_eq_zero⟩, ?_, hz⟩
    rw [oT.singularChain_ofHomeomorph]
    exact hc.to_pullback e

end StateSum

end
