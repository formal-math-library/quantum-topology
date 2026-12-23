/-
The maps of weighted mapping cylinders in a theory on extended surfaces.
-/
import Canon.Bordism.ExtendedSurfaceMappingClassGroup
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.Bordism.ExtendedDuality
import Canon.Lemmas.Bordism.MappingCylinderIsotopy
import Canon.Lemmas.LinearAlgebra.MaslovEquiv
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

/-!
# The action of the extended mapping class group in a theory on extended surfaces

In a theory on extended surfaces the maps of the weighted mapping cylinders form an action of the
extended mapping class group: the correction of the weight of a gluing of two mapping cylinders is
Wall's triple index in the composition of extended morphisms.

## Main results

* `BordismB.ExtendedTQFTB.map_mappingCylinder_trans`: the composite of two mapping cylinders.
* `BordismB.ExtendedTQFTB.exists_monoidHom_mappingCylinder`: the action.
-/

open scoped Manifold ContDiff
open AlgebraicTopology

noncomputable section

namespace BordismB

open ClosedOrientedManifold

/-- The correction of the weight of a gluing of two mapping cylinders is minus Wall's triple
index of the composition of extended morphisms. -/
theorem maslovIndexB_mappingCylinder (S : ExtendedSurface)
    (f g : OrientedDiffeo S.surface S.surface) :
    S.intersectionForm.maslovIndexB
        (((cylinder S.surface).relabelIn f.1 f.2).pushLagrangian S.lagrangian) S.lagrangian
        (((cylinder S.surface).relabelIn g.1 g.2).pullLagrangian S.lagrangian) =
      -S.wallIndex ((IsotopyClass.mk (f.trans g)).push S.lagrangian)
        ((IsotopyClass.mk g).push S.lagrangian) S.lagrangian
        (S.intersectionForm_push_apply_eq_zero _) (S.intersectionForm_push_apply_eq_zero _)
        S.intersectionForm_apply_eq_zero := by
  have : FiniteDimensional ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) S.surface.carrier
  set e := singularCohomologyB.map ℝ ℝ 1
    (⟨g.1, g.1.continuous⟩ : C(S.surface.carrier, S.surface.carrier))
  have he : Function.Bijective e := OrientedDiffeo.map_bijective g
  have hβ := S.isIntersectionForm_intersectionForm
  have heβ : S.intersectionForm.compl₁₂ e e = S.intersectionForm :=
    LinearMap.ext fun a => LinearMap.ext fun b => hβ.apply_map_map hβ g.1 g.2 a b
  set L₁ := (IsotopyClass.mk (f.trans g)).push S.lagrangian
  set L₂ := (IsotopyClass.mk g).push S.lagrangian
  have h₁ : L₁.map e =
      ((cylinder S.surface).relabelIn f.1 f.2).pushLagrangian S.lagrangian := by
    refine Eq.trans ?_ (map_comap_map_inEnd_relabelIn_cylinder f.1 f.2 S.lagrangian).symm
    have h : L₁ = (IsotopyClass.mk g).push ((IsotopyClass.mk f).push S.lagrangian) :=
      IsotopyClass.comp_push (IsotopyClass.mk g) (IsotopyClass.mk f) S.lagrangian
    rw [h]
    exact Submodule.map_comap_eq_of_surjective he.2 _
  have h₂ : L₂.map e = S.lagrangian := Submodule.map_comap_eq_of_surjective he.2 _
  have h₃ : S.lagrangian.map e =
      ((cylinder S.surface).relabelIn g.1 g.2).pullLagrangian S.lagrangian :=
    (map_comap_map_outEnd_relabelIn_cylinder g.1 g.2 S.lagrangian).symm
  have hL₁ := S.isLagrangianB_intersectionForm_push (IsotopyClass.mk (f.trans g))
  have hL₂ := S.isLagrangianB_intersectionForm_push (IsotopyClass.mk g)
  have hm := LinearMap.BilinForm.maslovIndexB_compl₁₂ S.intersectionForm e he L₁ L₂ S.lagrangian
  rw [h₁, h₂, h₃, heβ] at hm
  rw [← hm]
  have hc := LinearMap.BilinForm.maslovIndexB_cocycle hβ.isAlt hL₁ hL₂ hL₁
    S.isLagrangianB_intersectionForm
  rw [LinearMap.BilinForm.maslovIndexB_eq_wallTripleIndex hL₂.1 hL₁.1 hL₁.1,
    LinearMap.BilinForm.wallTripleIndex_self_right,
    LinearMap.BilinForm.maslovIndexB_eq_wallTripleIndex hL₁.1 hL₁.1
      S.intersectionForm_apply_eq_zero,
    LinearMap.BilinForm.wallTripleIndex_self_left,
    LinearMap.BilinForm.maslovIndexB_eq_wallTripleIndex hL₁.1 hL₂.1
      S.intersectionForm_apply_eq_zero] at hc
  rw [ExtendedSurface.wallIndex]
  simp only [L₁, L₂]
  omega

namespace ExtendedTQFTB

variable {V : ExtendedSurface → Type*} [∀ S, AddCommGroup (V S)] [∀ S, Module ℂ (V S)]
  (Z : ExtendedTQFTB V) (S : ExtendedSurface)

/-- The map of the mapping cylinder of a composite, with the weight of the composite extended
morphism, is the composite of the maps of the two weighted mapping cylinders. -/
theorem map_mappingCylinder_trans (f g : OrientedDiffeo S.surface S.surface) (n k : ℤ) :
    Z.map { ExtendedBordismB.mappingCylinder (f.trans g).1 (f.trans g).2 with
        weight := (ExtendedMorphism.comp (Y₁ := S) (Y₂ := S) (Y₃ := S)
          (IsotopyClass.mk g, k) (IsotopyClass.mk f, n)).2 } =
      Z.map { ExtendedBordismB.mappingCylinder g.1 g.2 with weight := k } ∘ₗ
        Z.map { ExtendedBordismB.mappingCylinder f.1 f.2 with weight := n } := by
  obtain ⟨X, j₁, j₂, h⟩ := BordismB.exists_isGluing ((cylinder S.surface).relabelIn f.1 f.2)
    ((cylinder S.surface).relabelIn g.1 g.2)
  have hw := maslovIndexB_mappingCylinder S f g
  rw [← Z.map_gluing { ExtendedBordismB.mappingCylinder f.1 f.2 with weight := n }
    { ExtendedBordismB.mappingCylinder g.1 g.2 with weight := k }
    ⟨X, n + k - S.intersectionForm.maslovIndexB
      (((cylinder S.surface).relabelIn f.1 f.2).pushLagrangian S.lagrangian) S.lagrangian
      (((cylinder S.surface).relabelIn g.1 g.2).pullLagrangian S.lagrangian)⟩ j₁ j₂
    ⟨h, _, S.isIntersectionForm_intersectionForm, rfl⟩]
  refine Z.map_eq_of_mk_eq ?_ ?_
  · refine (mk_mappingCylinder_toBordismB (f.trans g).2).trans ?_
    refine Eq.trans ?_ (Hom.mk_comp_mk_eq_of_isGluing h)
    rw [← Hom.mk_eq_mk (ofDiffeo_equiv_relabelIn_cylinder f.1 f.2),
      ← Hom.mk_eq_mk (ofDiffeo_equiv_relabelIn_cylinder g.1 g.2)]
    exact (Hom.ofDiffeo_comp_ofDiffeo f.1 f.2 g.1 g.2).symm
  · show k + n + _ = n + k - _
    rw [hw, sub_neg_eq_add, add_comm n k]
    rfl

/-- The maps of the weighted mapping cylinders form an action of the extended mapping class
group. -/
theorem exists_monoidHom_mappingCylinder :
    ∃ ρ : S.extendedMappingClassGroup →* (V S ≃ₗ[ℂ] V S),
      ∀ (f : OrientedDiffeo S.surface S.surface) (n : ℤ),
        (ρ (IsotopyClass.mk f, n)).toLinearMap =
          Z.map { ExtendedBordismB.mappingCylinder f.1 f.2 with weight := n } := by
  let T : S.extendedMappingClassGroup → Module.End ℂ (V S) := fun φ =>
    Quot.lift (fun f : OrientedDiffeo S.surface S.surface =>
      Z.map { ExtendedBordismB.mappingCylinder f.1 f.2 with weight := φ.2 })
      (fun f g h => Z.map_eq_of_mk_eq ((mk_mappingCylinder_toBordismB f.2).trans
        ((OrientedDiffeo.Isotopic.ofDiffeo_eq h).trans
          (mk_mappingCylinder_toBordismB g.2).symm)) rfl) φ.1
  let m : S.extendedMappingClassGroup →* Module.End ℂ (V S) :=
    { toFun := T
      map_one' := Z.map_cylinder S
      map_mul' := by
        rintro ⟨c, k⟩ ⟨d, n⟩
        induction c using Quot.ind with | mk g => ?_
        induction d using Quot.ind with | mk f => ?_
        exact Z.map_mappingCylinder_trans S f g n k }
  exact ⟨(LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ (V S)).toMonoidHom.comp m.toHomUnits,
    fun f n => LinearMap.ext fun v => rfl⟩

end ExtendedTQFTB

end BordismB
