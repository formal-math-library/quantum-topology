/-
The Lagrangian subspace of a glued surface, in the first homology.
-/
import Canon.Bordism.ParametrizedGluing
import Canon.Lemmas.Checks.BordismB.HomologyLagrangian

/-!
# The Lagrangian subspace of a glued surface, in homology

The surfaces with parametrised boundary keep their Lagrangian subspace in the first real cohomology
of the capped surface.  When two circles of a surface are glued, Poincaré duality turns the subspace
of the result into the one of the literature: the preimage, in the first homology, of the image of
the given one in the surface with the two caps collapsed to a point.

## Main results

* `BordismB.ParametrizedSurface.Gluing.map_lagrangian_eq_comap_map`
-/

open AlgebraicTopology Checks Module

namespace BordismB.ParametrizedSurface

variable {S T : ParametrizedSurface} {a b : S.index}

/-- **The Lagrangian subspace of a glued surface, in homology.**  Let `T` be obtained from `S` by
gluing two circles.  In terms of the Poincaré duals the Lagrangian subspace of `T` consists of the
classes whose image under the collapse onto the pinched surface comes from the Lagrangian subspace
of `S`. -/
theorem Gluing.map_lagrangian_eq_comap_map (G : S.Gluing a b T)
    {D : singularCohomologyB ℝ S.surface.carrier ℝ 1 ≃ₗ[ℝ] HomologyOne S.surface.carrier}
    {E : singularCohomologyB ℝ T.surface.carrier ℝ 1 ≃ₗ[ℝ] HomologyOne T.surface.carrier}
    (hD : IsDuality S.surface D) (hE : IsDuality T.surface E) :
    T.lagrangian.map E.toLinearMap =
      ((S.lagrangian.map D.toLinearMap).map (HomologyOne.map (S.pinch a b))).comap
        (HomologyOne.map G.collapse) := by
  obtain ⟨β, hβ, hDβ⟩ := hD
  obtain ⟨γ, hγ, hEγ⟩ := hE
  obtain ⟨β', hβ', hS⟩ := S.isLagrangian
  obtain ⟨γ', hγ', hT⟩ := T.isLagrangian
  obtain rfl := hβ'.eq hβ
  obtain rfl := hγ'.eq hγ
  have hpinch (e) (l) : singularCohomologyB.kronecker ℝ (S.Pinched a b) ℝ 1 e
      (HomologyOne.map (S.pinch a b) (D l)) =
        β' (singularCohomologyB.map ℝ ℝ 1 (S.pinch a b) e) l :=
    (singularCohomologyB.kronecker_map ℝ (S.pinch a b) e (D l)).symm.trans (hDβ _ l)
  have hcollapse (e) (c) : singularCohomologyB.kronecker ℝ (S.Pinched a b) ℝ 1 e
      (HomologyOne.map G.collapse (E c)) = γ' (singularCohomologyB.map ℝ ℝ 1 G.collapse e) c :=
    (singularCohomologyB.kronecker_map ℝ G.collapse e (E c)).symm.trans (hEγ _ c)
  ext y
  obtain ⟨c, rfl⟩ := E.surjective y
  rw [Submodule.mem_comap]
  refine Iff.trans ?_ (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _)
  constructor
  · rintro ⟨c', hc', hcc'⟩ f hf
    obtain rfl := E.injective hcc'
    obtain ⟨e, rfl⟩ :=
      (singularCohomologyB.kronecker_bijective_of_field ℝ (S.Pinched a b) ℝ 1).2 f
    refine (hcollapse e c').trans (hT.1 _ ?_ _ hc')
    rw [G.lagrangian_eq]
    exact ⟨e, hS.mem_of_forall_apply_eq_zero hβ.isAlt fun l hl => (hpinch e l).symm.trans
      ((Submodule.mem_dualAnnihilator _).1 hf _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩), rfl⟩
  · intro h
    refine ⟨c, hT.mem_of_forall_apply_eq_zero hγ.isAlt fun l hl => ?_, rfl⟩
    rw [G.lagrangian_eq] at hl
    obtain ⟨e, he, rfl⟩ := hl
    rw [← hγ.isAlt.neg_eq, neg_eq_zero, ← hcollapse]
    refine h _ ((Submodule.mem_dualAnnihilator _).2 ?_)
    rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩
    exact (hpinch e l).trans (hS.1 _ he _ hl)

end BordismB.ParametrizedSurface
