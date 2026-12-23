import Canon.FactorizationHomology.Models.MemberTransformationEdge
import Canon.Lemmas.InfinityCat.CylinderNerve

/-!
# The transformation to the members lies over the edge `ρ^i`

The transformation from the families with `m` members to their members of index `i`, followed
by the structure map of `MfldOp n`, is the edge `ρ^i` of the nerve of pointed finite sets on the
`Δ[1]` factor.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory Opposite

namespace FactorizationHomology

namespace MfldOp

variable {n : ℕ}

open MonoidalCategory CartesianMonoidalCategory InfinityCat

/-- The structure map of `MfldOp n` sends the edge of the morphism from a family with `m`
members to the one-member family of its member of index `i` to the edge `ρ^i` of the nerve of
pointed finite sets. -/
theorem proj_app_memberHom (x : MfldOp.Fam.{u} n) {m : ℕ} (h : x.1 = m) (i : Fin m) :
    (proj n).app (op ⦋1⦌) ((CoherentNerve.ofNerve (MfldOp.Fam.{u} n)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (Fam.memberHom x (Fin.cast h.symm i)))) =
      (NFin.rho.{u + 1} m i).edge := by
  subst h
  refine (CoherentNerve.toNerveApp_ofOrderFunctor (MfldOp.Fam.isConstantOnEdges_indexFunctor n) 1
    (ComposableArrows.mk₁ (Fam.memberHom x (Fin.cast rfl i)))).trans ?_
  refine ComposableArrows.ext₁ rfl rfl ?_
  change (Fam.indexFunctor n).map (Fam.memberHom x (Fin.cast rfl i)) =
    𝟙 _ ≫ FinPtd.rho.{u + 1} x.1 i ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  rfl

/-- The transformation to the members of index `i` lies over the edge `ρ^i` of the nerve of
pointed finite sets. -/
theorem memberTransformation_comp_proj (m : ℕ) (i : Fin m) :
    memberTransformation.{u} (n := n) m i ≫ proj n =
      snd _ _ ≫ SSet.yonedaEquiv.symm (NFin.rho.{u + 1} m i).edge := by
  have : (NFin.{u + 1}).IsStrictSegal :=
    inferInstanceAs (nerve FinPtd.{u + 1}).IsStrictSegal
  refine cylinder_hom_ext ?_ ?_ fun k => ?_
  · rw [← Category.assoc, ι₀_comp_memberTransformation, fibre_ι_comp, ι₀_snd_yonedaEquiv_symm,
      (NFin.rho m i).src_eq]
  · ext d x
    refine eq_of_mem_ofSimplex_vertex (NFin.pt 1) ?_ ?_
    · have h := ι₁_comp_memberTransformation_app (n := n) m i x
      change (proj n).app d ((SSet.ι₁ ≫ memberTransformation m i).app d x) ∈ _
      rw [h]
      exact mem_ofSimplex_of_isOver (isOver_memberSimplex _ i)
    · rw [ι₁_snd_yonedaEquiv_symm, (NFin.rho m i).tgt_eq]
      exact (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.const _ _ 0, rfl⟩
  · rw [← component_eq_app_σ, ← component_eq_app_σ, component_comp,
      memberTransformation_component, component_snd_yonedaEquiv_symm]
    exact proj_app_memberHom _ ((isOver_of_mem_ofSimplex k.2).card ⟨0⟩) i

end MfldOp

end FactorizationHomology
