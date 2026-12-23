/-
A homology sphere without a point has the homology of a point.
-/
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Basic
import Canon.Lemmas.Checks.Manifold3.HomologySphere
import Canon.Lemmas.DiscEmbedding.Grope.RemovePoints

/-!
# Homology spheres without a point

A closed connected 3-manifold without first homology becomes acyclic when a point is removed.

## Main results

* `KirbySiebenmann.acyclic_compl_singleton`: an integral homology sphere without a point.
* `KirbySiebenmann.IsPuncturedPoincareSphere.acyclic`: the punctured Poincaré sphere.
-/

open AlgebraicTopology CategoryTheory Set Topology TopManifold
open scoped Manifold

namespace KirbySiebenmann

/-- An integral homology sphere of dimension three without a point is path connected and has no
homology in positive degrees. -/
theorem acyclic_compl_singleton {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (y : M) : PathConnectedSpace ↥({y}ᶜ : Set M) ∧ ∀ n ≠ 0,
      Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of ↥({y}ᶜ : Set M))) := by
  have hS := Checks.HomologySphere.hasHomologyOfSphere hM
  obtain ⟨-, _, _, -, _, h1⟩ := hM
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hT : IsTopologicalManifold 3 M := .of_chartedSpace_euclideanSpace
  let A := ModuleCat.of ℤ (ULift.{0} ℤ)
  obtain ⟨Φ, hy, hΦ⟩ := exists_chart_target_eq_univ (chartAt (EuclideanSpace ℝ (Fin 3)) y)
    (mem_chart_source _ y)
  obtain ⟨hc, hπ⟩ := DiscEmbedding.isPathConnected_and_bijective_map_compl_singleton
    (by simp) (Φ.symm.isOpenEmbedding hΦ) (Φ y)
  rw [Φ.left_inv hy] at hc hπ
  have := isPathConnected_iff_pathConnectedSpace.1 hc
  have hB := hT.of_isOpen isOpen_compl_singleton (U := {y}ᶜ)
  have hY : ∀ x : ↥({y}ᶜ : Set M), ∃ (U : Set ↥({y}ᶜ : Set M)) (φ : U → EuclideanHalfSpace 3),
      IsOpen U ∧ x ∈ U ∧ IsOpenEmbedding φ := fun x => by
    obtain ⟨Ψ, hΨ⟩ := hB.exists_halfSpace_chart x
    exact ⟨Ψ.source, fun z => Ψ z, Ψ.open_source, hΨ, Ψ.isOpenEmbedding_restrict⟩
  refine ⟨inferInstance, fun n hn => ?_⟩
  match n with
  | 1 =>
    obtain ⟨x⟩ : Nonempty ↥({y}ᶜ : Set M) := inferInstance
    let e := (MulEquiv.ofBijective _ (hπ x)).abelianizationCongr
    exact ((Hurewicz.hurewiczAddEquiv (B₀ := A) ULift.moduleEquiv x).symm.toEquiv.trans
      ((MulEquiv.toAdditive e).toEquiv.trans
        (Hurewicz.hurewiczAddEquiv (B₀ := A) ULift.moduleEquiv x.1).toEquiv)).subsingleton
  | 2 =>
    have h2 : Subsingleton ((singularChainComplexB ℤ (univ : Set M)).homology 2) :=
      @Function.Injective.subsingleton _ _ _
        ((singularHomologyLinearEquivOfHomeomorph A 2 (Homeomorph.Set.univ M)).trans
          (hS 2).some).injective
        (subsingleton_singularHomology_sphere (M := A) two_ne_zero (by norm_num))
    obtain ⟨ν, hν, hνc⟩ := Checks.HomologySphere.exists_isLocallyConsistent (n := 3) h1
    obtain ⟨μ, hμ⟩ := ROrientation.exists_of_isLocallyConsistent ν hν hνc
    let f : (singularChainComplexB ℤ (univ : Set M)).homology 3 →ₗ[ℤ]
        homologyAlong ℤ ({y} : Set M) 3 :=
      (relativeHomology.fromAbsolute ℤ (univ : Set M) {y}ᶜ (subset_univ _) 3).hom
    obtain ⟨z, hz⟩ : ∃ z, f z = (μ.toFun y).val :=
      (exists_homology_fromAbsolute_eq hT μ).imp fun z hz => hz y
    have hf : Function.Surjective f := fun r => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1
        ((μ.toFun y).span_eq_top.ge (Submodule.mem_top (x := r)))
      exact ⟨_, (f.map_smul c z).trans (by rw [hz])⟩
    refine subsingleton_of_forall_eq 0 fun w => ?_
    obtain ⟨r, rfl⟩ := (relativeHomology.inclusionHomologyMap_eq_zero_iff ℤ univ {y}ᶜ
      (subset_univ _) 2 w).1 (Subsingleton.elim _ _)
    exact (relativeHomology.boundary_eq_zero_iff ℤ univ {y}ᶜ (subset_univ _) 2 r).2 (hf r)
  | 3 =>
    have : NoncompactSpace ↥({y}ᶜ : Set M) := ⟨fun hc => by
      have h := (isCompact_iff_compactSpace.2 ⟨hc⟩).isClosed
      rcases isClopen_iff.1 ⟨h, isOpen_compl_singleton⟩ with h | h
      · exact (inferInstance : Nonempty ↥({y}ᶜ : Set M)).elim fun x => h.le x.2
      · exact h.ge (mem_univ y) rfl⟩
    exact subsingleton_singularHomology_of_noncompactSpace (R := ℤ) hY A ULift.moduleEquiv
  | n + 4 => exact subsingleton_singularHomology_of_lt (R := ℤ) hY (by omega) A ULift.moduleEquiv

/-- A homology sphere of Rokhlin invariant one without a point is path connected and has no
homology in positive degrees. -/
theorem IsPuncturedPoincareSphere.acyclic {P : Type} [TopologicalSpace P]
    (h : IsPuncturedPoincareSphere P) : PathConnectedSpace P ∧ ∀ n ≠ 0,
      Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of P)) := by
  obtain ⟨M, _, _, _, o, y, hM, ⟨e⟩⟩ := h
  obtain ⟨hc, hn⟩ := acyclic_compl_singleton hM.1 y
  refine ⟨e.symm.surjective.pathConnectedSpace e.symm.continuous, fun n h0 => ?_⟩
  have := hn n h0
  exact (singularHomologyLinearEquivOfHomeomorph _ n e).toEquiv.subsingleton

end KirbySiebenmann
