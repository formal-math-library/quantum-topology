/-
The Lagrangian subspace of a product with the circle, in homology.
-/
import Canon.Lemmas.Bordism.CircleChart
import Canon.Lemmas.Bordism.IntersectionFormDiffeomorph
import Canon.Lemmas.Checks.BordismB.HomologyLagrangian

/-!
# The Lagrangian subspace of a product with the circle, in homology

The surface `M × S¹` carries the subspace of the first cohomology of the classes that vanish on
`M × {1}`.  It is Lagrangian, and under Poincaré duality it is the subspace of the first homology
that consists of the classes of `M × {1}`.

## Main results

* `BordismB.ClosedOrientedManifold.IsCircleProduct.isLagrangianB`
* `BordismB.ClosedOrientedManifold.IsCircleProduct.map_duality`
-/

open AlgebraicTopology Module
open scoped Manifold ContDiff

noncomputable section

namespace BordismB.ClosedOrientedManifold.IsCircleProduct

variable {S : ClosedOrientedManifold 2} {M : ClosedOrientedManifold 1}
  {L : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1)}
  {e : S.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ M.carrier × Circle}

/-- The subspace of a product with the circle is Lagrangian. -/
theorem isLagrangianB (h : S.IsCircleProduct L M e) : S.IsLagrangianB L := by
  obtain ⟨a⟩ := nonempty_circleChart M
  obtain ⟨β, hβ, hL⟩ := a.surface.isLagrangian
  obtain ⟨β', hβ'⟩ := FarTopology.ConformalBlocks.exists_isCupPairing_real_one S
  let f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ a.surface.surface.carrier := e.trans a.prod.symm
  let F : C(S.carrier, a.surface.surface.carrier) := ⟨f, f.continuous⟩
  have hf : S.orientation.Preserves a.surface.surface.orientation f :=
    h.1.diffeomorph_trans a.isProd.1.diffeomorph_symm
  have hF : F.comp ⟨fun x => e.symm (x, 1), e.symm.continuous.comp
      (continuous_id.prodMk continuous_const)⟩ = ⟨fun x => a.prod.symm (x, 1),
        a.prod.symm.continuous.comp (continuous_id.prodMk continuous_const)⟩ :=
    ContinuousMap.ext fun x => congrArg a.prod.symm (e.apply_symm_apply (x, 1))
  have hid : ContinuousMap.comp ⟨f.symm, f.symm.continuous⟩ F = .id S.carrier :=
    ContinuousMap.ext f.symm_apply_apply
  have hmem (c) : singularCohomologyB.map ℝ ℝ 1 F c ∈ L ↔ c ∈ a.surface.lagrangian := by
    rw [h.2, a.isProd.2, LinearMap.mem_ker, LinearMap.mem_ker, ← LinearMap.comp_apply,
      ← singularCohomologyB.map_comp, hF]
  have hsurj : Function.Surjective (singularCohomologyB.map ℝ ℝ 1 F) := fun c =>
    ⟨singularCohomologyB.map ℝ ℝ 1 ⟨f.symm, f.symm.continuous⟩ c, by
      rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, hid, singularCohomologyB.map_id,
        LinearMap.id_apply]⟩
  have hmap : a.surface.lagrangian.map (singularCohomologyB.map ℝ ℝ 1 F) = L := by
    refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun c => (hmem c).2) fun c hc => ?_
    obtain ⟨c, rfl⟩ := hsurj c
    exact Submodule.mem_map_of_mem ((hmem c).1 hc)
  exact ⟨β', hβ', hmap ▸ hL.map_of_surjective (hβ'.apply_map_map (k := 1) hβ f hf) hsurj⟩

/-- **The Lagrangian subspace of a product with the circle, in homology**: under Poincaré duality
it consists of the classes of `M × {1}`. -/
theorem map_duality (h : S.IsCircleProduct L M e)
    {D : singularCohomologyB ℝ S.carrier ℝ 1 ≃ₗ[ℝ] Checks.HomologyOne S.carrier}
    (hD : Checks.IsDuality S D) :
    L.map D.toLinearMap = LinearMap.range (Checks.HomologyOne.map
      (⟨fun x => e.symm (x, 1), e.symm.continuous.comp (continuous_id.prodMk continuous_const)⟩ :
        C(M.carrier, S.carrier))) := by
  obtain ⟨β, hβ, hDβ⟩ := hD
  obtain ⟨β', hβ', hL⟩ := h.isLagrangianB
  obtain rfl := hβ'.eq hβ
  set i : C(M.carrier, S.carrier) := ⟨fun x => e.symm (x, 1), _⟩
  have hker (d) : d ∈ L ↔ ∀ x, singularCohomologyB.kronecker ℝ S.carrier ℝ 1 d
      (Checks.HomologyOne.map i x) = 0 := by
    rw [h.2, LinearMap.mem_ker, ← (singularCohomologyB.kronecker_bijective_of_field ℝ M.carrier ℝ
      1).1.eq_iff, map_zero, LinearMap.ext_iff]
    exact forall_congr' fun x => by
      rw [singularCohomologyB.kronecker_map]
      rfl
  refine le_antisymm ?_ ?_
  · rintro _ ⟨c, hc, rfl⟩
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun φ hφ => ?_
    obtain ⟨d, rfl⟩ := (singularCohomologyB.kronecker_bijective_of_field ℝ S.carrier ℝ 1).2 φ
    exact (hDβ d c).trans (hL.1 d ((hker d).2 fun x =>
      (Submodule.mem_dualAnnihilator _).1 hφ _ ⟨x, rfl⟩) c hc)
  · rintro _ ⟨x, rfl⟩
    obtain ⟨c, hc⟩ := D.surjective (Checks.HomologyOne.map i x)
    refine ⟨c, (hL.mem_iff hβ.isAlt c).2 fun d hd => ?_, hc⟩
    exact (hβ.isAlt.neg_eq d c).symm.trans (neg_eq_zero.2
      ((hDβ d c).symm.trans ((congrArg _ hc).trans ((hker d).1 hd x))))

end BordismB.ClosedOrientedManifold.IsCircleProduct
