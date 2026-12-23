/-
The split component does not depend on the realisation of the group by matrices.
-/
import Canon.NumberTheory.Automorphic.LocallySymmetric.Neat

/-!
# The split component under isomorphisms

* `map_splitComponent`: an isomorphism of groups over a number field carries the split component
  onto the split component.
* `map_splitComponent_linear`: the same for the real points of two groups of matrices over `ℚ`, of
  any sizes.
-/

open CategoryTheory AlgebraicGroup
open scoped TensorProduct

namespace ComplementaryLemmas.SplitCentre

section Functor

variable {F : Type} [Field F] [NumberField F] {G H : CommAlgCat.{0} F ⥤ GrpCat.{0}}

/-- An isomorphism of groups carries central cocharacters to central cocharacters. -/
theorem exists_centralCocharacter (e : G ≅ H) (c : CentralCocharacter G) :
    ∃ d : CentralCocharacter H, ∀ (R : CommAlgCat.{0} ℚ) (t : Rˣ),
      d.app R t = (e.hom.app (.of F (F ⊗[ℚ] R))).hom (c.app R t) := by
  refine ⟨⟨fun R => (e.hom.app (.of F (F ⊗[ℚ] R))).hom.comp (c.app R), fun f t => ?_,
    fun R t => ⟨trivial, fun S f h _ => ?_⟩⟩, fun R t => rfl⟩
  · rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ← c.naturality f t]
    exact (DFunLike.congr_fun (congrArg GrpCat.Hom.hom (e.hom.naturality _)) _).symm
  · have := ((c.app_mem_center R t).2 S f ((e.inv.app S).hom h) trivial).map (e.hom.app S).hom
    have h1 : (e.hom.app S).hom ((e.inv.app S).hom h) = h :=
      DFunLike.congr_fun (congrArg GrpCat.Hom.hom (e.inv_hom_id_app S)) h
    rw [h1] at this
    convert this using 1
    exact (DFunLike.congr_fun (congrArg GrpCat.Hom.hom (e.hom.naturality f)) _).symm

/-- **The split component does not depend on the realisation.** An isomorphism of groups over a
number field carries the split component of the first onto that of the second. -/
theorem map_splitComponent (e : G ≅ H) :
    (AlgebraicGroup.splitComponent G).map (e.hom.app (.of F (F ⊗[ℚ] ℝ))).hom =
      AlgebraicGroup.splitComponent H := by
  have key {G H : CommAlgCat.{0} F ⥤ GrpCat.{0}} (e : G ≅ H) : AlgebraicGroup.splitComponent G ≤
      (AlgebraicGroup.splitComponent H).comap (e.hom.app (.of F (F ⊗[ℚ] ℝ))).hom := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨c, t, ht, rfl⟩
    obtain ⟨d, hd⟩ := exists_centralCocharacter e c
    exact Subgroup.subset_closure ⟨d, t, ht, hd _ _⟩
  refine le_antisymm (Subgroup.map_le_iff_le_comap.2 (key e)) fun x hx => ⟨_, key e.symm hx, ?_⟩
  exact DFunLike.congr_fun (congrArg GrpCat.Hom.hom (e.inv_hom_id_app _)) x

end Functor

/-- An isomorphism between two linear groups over `ℚ`, of any sizes, carries the split component in
the real points of the first onto that of the second. -/
theorem map_splitComponent_linear {M N : ℕ} {G : LinearAlgebraicGroup M}
    {H : LinearAlgebraicGroup N} (e : G.toGroupFunctor ≅ H.toGroupFunctor) :
    G.splitComponent.map ((e.hom.app (.of ℚ ℝ)).hom : G.points ℝ →* H.points ℝ) =
      H.splitComponent := by
  let S := AlgebraicGroup.splitComponent (F := ℚ) G.toGroupFunctor
  let f := CommAlgCat.ofHom (Algebra.TensorProduct.lid ℚ ℝ).toAlgHom
  refine Eq.trans ?_ (congrArg (Subgroup.map (H.toGroupFunctor.map f).hom) (map_splitComponent e))
  refine (Subgroup.map_map S _ (G.toGroupFunctor.map f).hom).trans
    (Eq.trans ?_ (Subgroup.map_map S _ _).symm)
  exact congrArg (fun g => S.map g) (congrArg GrpCat.Hom.hom (e.hom.naturality f))

end ComplementaryLemmas.SplitCentre
