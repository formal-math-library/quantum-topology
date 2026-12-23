/-
A circle around the only end of a non-compact oriented surface bounds.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.ReductionTorsion
import Canon.Lemmas.SingularHomology.ClassAlongCompact
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.SingularHomology.NoncompactVanishing
import Canon.Lemmas.TopManifold.CollarInterior
import Canon.TopManifold.ROrientation

/-!
# A circle around the only end

Let `K` be a compact part of a connected non-compact oriented surface whose complement has the
homology of a circle.  The boundary of the orientation along `K` is not zero and bounds `K`, so some
multiple of the circle bounds; as the homology of a non-compact surface has no torsion, the circle
bounds.

## Main results

* `Checks.CurveSides.homologyMap_eq_zero_of_end`
-/

open AlgebraicTopology CategoryTheory Set Topology TopManifold

namespace Checks.CurveSides

variable {X : Type} [TopologicalSpace X]

/-- **A circle around the only end.**  Let the complement of a compact part of a connected
non-compact oriented surface have the homology of a circle.  Then the circle bounds. -/
theorem homologyMap_eq_zero_of_end [PreconnectedSpace X] [NoncompactSpace X]
    (hX : IsTopologicalManifold 2 X) (hb : boundary 2 X = ∅) (μ : ROrientation ℤ 2 X) {K : Set X}
    (hK : IsCompact K) (hne : K.Nonempty) (c : C(Circle, ↥Kᶜ))
    (hc : QuasiIso (singularChainMap ℤ c)) (x : (singularChainComplexB ℤ Circle).homology 1) :
    (inclusionHomologyMap ℤ univ Kᶜ (subset_univ _) 1).hom
      ((HomologicalComplex.homologyMap (singularChainMap ℤ c) 1).hom x) = 0 := by
  have := hX.t2Space
  have hch := exists_halfSpace_embedding hX
  -- the orientation along the compact part
  obtain ⟨α, hα⟩ := homologyAlong.exists_restrict_eq_of_isCompact (R := ℤ) (i := 1)
    (fun A hA => (vanishesAlongAbove_and_isDetectedAlong_of_isCompact_of_charts ℤ hch hA).2) hK
    (fun x _ => (μ.toFun x).val) fun x _ => by
      have : RegularSpace X := by
        have := weaklyLocallyCompactSpace_of_charts hch
        infer_instance
      obtain ⟨U, hU, hxU, z, -, hz⟩ := μ.locally_consistent x
      obtain ⟨A, hA, hAc, hAU⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds hxU)
      refine ⟨A, hA, hAc, (homologyAlong.restrict ℤ hAU 2).hom z, fun y hy _ => ?_⟩
      rw [homologyAlong.restrict_restrict, hz y (hAU hy)]
  have hα0 : α ≠ 0 := by
    rintro rfl
    obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 2)), x₀ ∈ Ψ.source := by
      by_contra h
      exact notMem_empty x₀ (hb ▸ (hX.mem_boundary_iff x₀).2 h)
    obtain ⟨ν, hν⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source ℤ Ψ hΨ
      finrank_euclideanSpace_fin
    have h0 : (μ.toFun x₀).val = 0 := (hα x₀ hx₀).symm.trans (map_zero _)
    have h1 := (μ.toFun x₀).span_eq_top
    rw [h0, Submodule.span_zero_singleton] at h1
    have h2 : ν = 0 := (Submodule.mem_bot ℤ).1 (h1 ▸ Submodule.mem_top)
    have h3 := hν.1 (a₁ := (1 : ℤ)) (a₂ := 0) (by simp [h2])
    exact one_ne_zero h3
  -- its boundary is not zero
  have htop : ∀ (R : Type) [CommRing R],
      Subsingleton ((singularChainComplexB R (univ : Set X)).homology 2) := fun R _ =>
    subsingleton_homology_univ_of_noncompactSpace R hch
  set β := (relativeHomology.boundary ℤ univ Kᶜ (subset_univ _) 1).hom α with hβ
  have hβ0 : β ≠ 0 := fun h => by
    obtain ⟨y, hy⟩ := (relativeHomology.boundary_eq_zero_iff ℤ univ Kᶜ (subset_univ _) 1 α).1 h
    exact hα0 (by rw [← hy, (htop ℤ).elim y 0, map_zero])
  have hβi : (inclusionHomologyMap ℤ univ Kᶜ (subset_univ _) 1).hom β = 0 :=
    (relativeHomology.inclusionHomologyMap_eq_zero_iff ℤ univ Kᶜ (subset_univ _) 1 β).2 ⟨α, rfl⟩
  -- so some multiple of the circle bounds
  have hiso : IsIso (HomologicalComplex.homologyMap (singularChainMap ℤ c) 1) :=
    (quasiIsoAt_iff_isIso_homologyMap _ 1).1 inferInstance
  obtain ⟨g, hg⟩ := (ConcreteCategory.bijective_of_isIso
    (HomologicalComplex.homologyMap (singularChainMap ℤ c) 1)).2 β
  let ψ : (singularChainComplexB ℤ Circle).homology 1 ≃ₗ[ℤ] ℤ :=
    Hurewicz.circleHomologyOneEquiv (R := ℤ) (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv
  have hψ0 : ψ g ≠ 0 := fun h => hβ0 (by
    have : g = 0 := ψ.injective (h.trans (map_zero ψ).symm)
    rw [← hg, this]
    exact map_zero _)
  have hrel : ψ g • x = ψ x • g := ψ.injective (by
    rw [map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul, mul_comm])
  set f := (HomologicalComplex.homologyMap (singularChainMap ℤ c) 1 ≫
    inclusionHomologyMap ℤ univ Kᶜ (subset_univ _) 1).hom with hfdef
  have hfg : f g = 0 :=
    (congrArg (inclusionHomologyMap ℤ univ Kᶜ (subset_univ _) 1).hom hg).trans hβi
  have hf : ψ g • f x = 0 := by
    rw [← map_zsmul, hrel, map_zsmul, hfg, zsmul_zero]
  -- and the homology has no torsion
  refine FiniteTypeFoundations.eq_zero_of_nsmul_eq_zero_of_subsingleton_homology
    (X := ↥(univ : Set X)) (m := (ψ g).natAbs) (n := 1) (Int.natAbs_ne_zero.2 hψ0) (htop _) (f x) ?_
  rcases Int.natAbs_eq (ψ g) with h | h
  · rwa [← h]
  · rw [h, neg_zsmul, neg_eq_zero] at hf
    exact hf

end Checks.CurveSides
