/-
The Lagrangian subspace of a disjoint union of surfaces, in the first homology.
-/
import Canon.Lemmas.Bordism.MaslovSum
import Canon.Lemmas.Checks.BordismB.HomologyLagrangian

/-!
# Direct sums of Lagrangian subspaces in homology

The disjoint union of two extended surfaces carries the classes of the first cohomology whose
restrictions lie in the two Lagrangian subspaces.  Sources take the direct sum `L ⊕ L'` in the first
homology.  Poincaré duality identifies the two.

## Main results

* `BordismB.map_sumLagrangian_eq_sup`: under Poincaré duality, `BordismB.sumLagrangian` is the
  direct sum of the two subspaces of the first homology.
* `BordismB.ExtendedSurface.mem_map_lagrangian_sum_iff`: the disjoint union of two extended surfaces
  carries this direct sum.
-/

open AlgebraicTopology Checks

namespace BordismB

variable {M N : ClosedOrientedManifold 2}
  {DM : singularCohomologyB ℝ M.carrier ℝ 1 ≃ₗ[ℝ] HomologyOne M.carrier}
  {DN : singularCohomologyB ℝ N.carrier ℝ 1 ≃ₗ[ℝ] HomologyOne N.carrier}
  {D : singularCohomologyB ℝ (M.sum N).carrier ℝ 1 ≃ₗ[ℝ] HomologyOne (M.sum N).carrier}

/-- Poincaré duality on a disjoint union is Poincaré duality on the two pieces. -/
theorem _root_.Checks.IsDuality.sum_apply (hM : IsDuality M DM) (hN : IsDuality N DN)
    (hD : IsDuality (M.sum N) D) (a : singularCohomologyB ℝ (M.sum N).carrier ℝ 1) :
    D a = HomologyOne.map (⟨Sum.inl, continuous_inl⟩ : C(M.carrier, (M.sum N).carrier))
        (DM (singularCohomologyB.map ℝ ℝ 1 ⟨Sum.inl, continuous_inl⟩ a)) +
      HomologyOne.map (⟨Sum.inr, continuous_inr⟩ : C(N.carrier, (M.sum N).carrier))
        (DN (singularCohomologyB.map ℝ ℝ 1 ⟨Sum.inr, continuous_inr⟩ a)) := by
  obtain ⟨βM, hβM, hDM⟩ := hM
  obtain ⟨βN, hβN, hDN⟩ := hN
  obtain ⟨β, hβ, hD⟩ := hD
  refine HomologyOne.ext fun c => (hD c a).trans ?_
  rw [map_add, hβ.eq (hβM.sum hβN)]
  exact (singularCohomologyB.sumForm_apply βM βN c a).trans (congrArg₂ (· + ·)
    ((hDM _ _).symm.trans (singularCohomologyB.kronecker_map ℝ _ c _))
    ((hDN _ _).symm.trans (singularCohomologyB.kronecker_map ℝ _ c _)))

/-- **The direct sum of two Lagrangian subspaces, in homology**: Poincaré duality carries the
subspace of the disjoint union to the sum of the images of the two subspaces of the first homology
of the pieces. -/
theorem map_sumLagrangian_eq_sup (hM : IsDuality M DM) (hN : IsDuality N DN)
    (hD : IsDuality (M.sum N) D) (L : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1))
    (L' : Submodule ℝ (singularCohomologyB ℝ N.carrier ℝ 1)) :
    (sumLagrangian L L').map D.toLinearMap =
      (L.map DM.toLinearMap).map
          (HomologyOne.map (⟨Sum.inl, continuous_inl⟩ : C(M.carrier, (M.sum N).carrier))) ⊔
        (L'.map DN.toLinearMap).map
          (HomologyOne.map (⟨Sum.inr, continuous_inr⟩ : C(N.carrier, (M.sum N).carrier))) := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rintro _ ⟨a, ha, rfl⟩
    rw [LinearEquiv.coe_coe, hM.sum_apply hN hD a]
    exact Submodule.add_mem_sup ⟨_, ⟨_, ha.1, rfl⟩, rfl⟩ ⟨_, ⟨_, ha.2, rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    obtain ⟨a, rfl, ha⟩ := singularCohomologyB.exists_map_inl_eq_and_map_inr_eq ℝ ℝ 1 b
      (0 : singularCohomologyB ℝ N.carrier ℝ 1)
    refine ⟨a, ⟨hb, (congrArg (· ∈ L') ha).mpr L'.zero_mem⟩, (hM.sum_apply hN hD a).trans ?_⟩
    exact (congrArg (fun x => _ + HomologyOne.map _ (DN x)) ha).trans (by simp; rfl)
  · rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    obtain ⟨a, ha, rfl⟩ := singularCohomologyB.exists_map_inl_eq_and_map_inr_eq ℝ ℝ 1
      (0 : singularCohomologyB ℝ M.carrier ℝ 1) b
    refine ⟨a, ⟨(congrArg (· ∈ L) ha).mpr L.zero_mem, hb⟩, (hM.sum_apply hN hD a).trans ?_⟩
    exact (congrArg (fun x => HomologyOne.map _ (DM x) + _) ha).trans (by simp; rfl)

/-- **The disjoint union of two extended surfaces** carries the direct sum of their Lagrangian
subspaces: in the first homology, its subspace consists of the sums of a class of the one subspace
and a class of the other, each in one way. -/
theorem ExtendedSurface.mem_map_lagrangian_sum_iff {S S' : ExtendedSurface}
    {DS : singularCohomologyB ℝ S.surface.carrier ℝ 1 ≃ₗ[ℝ] HomologyOne S.surface.carrier}
    {DS' : singularCohomologyB ℝ S'.surface.carrier ℝ 1 ≃ₗ[ℝ] HomologyOne S'.surface.carrier}
    {D : singularCohomologyB ℝ (S.sum S').surface.carrier ℝ 1 ≃ₗ[ℝ]
      HomologyOne (S.sum S').surface.carrier}
    (hS : IsDuality S.surface DS) (hS' : IsDuality S'.surface DS')
    (hD : IsDuality (S.sum S').surface D) {x : HomologyOne (S.sum S').surface.carrier} :
    x ∈ (S.sum S').lagrangian.map D.toLinearMap ↔
      ∃! p : S.lagrangian.map DS.toLinearMap × S'.lagrangian.map DS'.toLinearMap,
        HomologyOne.map ⟨Sum.inl, continuous_inl⟩ p.1.1 +
          HomologyOne.map ⟨Sum.inr, continuous_inr⟩ p.2.1 = x := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨(⟨_, _, ha.1, rfl⟩, ⟨_, _, ha.2, rfl⟩), (hS.sum_apply hS' hD a).symm, ?_⟩
    rintro ⟨⟨_, b, hb, rfl⟩, ⟨_, b', hb', rfl⟩⟩ h
    obtain ⟨c, rfl, rfl⟩ := singularCohomologyB.exists_map_inl_eq_and_map_inr_eq ℝ ℝ 1 b b'
    obtain rfl : c = a := D.injective ((hS.sum_apply hS' hD c).trans h)
    rfl
  · rintro ⟨⟨⟨_, b, hb, rfl⟩, ⟨_, b', hb', rfl⟩⟩, h, -⟩
    obtain ⟨c, rfl, rfl⟩ := singularCohomologyB.exists_map_inl_eq_and_map_inr_eq ℝ ℝ 1 b b'
    exact ⟨c, ⟨hb, hb'⟩, (hS.sum_apply hS' hD c).trans h⟩

end BordismB
