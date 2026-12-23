/-
Mapping cylinders of isotopic diffeomorphisms of a surface without marked points.
-/
import Canon.DGGPR.Proofs.StateSpace.Cylinder.Basic
import Canon.Surface.MappingClassGroup

/-!
# Mapping cylinders and isotopies

The members of the group of orientation-preserving diffeomorphisms of a surface without marked
points, as diffeomorphisms.  A mapping cylinder of one of them is a mapping cylinder of every
isotopic one, so a mapping class has mapping cylinders.

## Main definitions

* `DGGPR.surfaceDiffeo f`: the diffeomorphism given by a member of the group.

## Main results

* `DGGPR.isMappingCylinder_of_isotopic`: isotopic diffeomorphisms have the same cylinders.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory BordismB Set

noncomputable section

universe v u

namespace DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : DecoratedSurface C}

/-- A member of the group of diffeomorphisms of a surface, as a diffeomorphism. -/
def surfaceDiffeo (f : Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier)) :
    Diffeomorph (𝓡 2) (𝓡 2) S.surface.carrier S.surface.carrier ∞ where
  toEquiv := (f : S.surface.carrier ≃ₜ S.surface.carrier).toEquiv
  contMDiff_toFun := Surface.contMDiff_of_mem_diffeoGroup f.2
  contMDiff_invFun := Surface.contMDiff_symm_of_mem_diffeoGroup f.2

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A member of the group of diffeomorphisms of a surface preserves the orientation. -/
theorem preserves_surfaceDiffeo
    (f : Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier)) :
    S.surface.orientation.Preserves S.surface.orientation (surfaceDiffeo f) :=
  f.2.1.1.2.2

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A product is the composite, the right factor acting first. -/
theorem surfaceDiffeo_mul
    (f g : Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier)) :
    surfaceDiffeo (f * g) = (surfaceDiffeo g).trans (surfaceDiffeo f) :=
  Diffeomorph.ext fun _ => rfl

/-- A mapping cylinder of a diffeomorphism is one of every isotopic diffeomorphism. -/
theorem isMappingCylinder_of_isotopic (hS : S.marks = ∅)
    {f g : Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier)}
    (h : Surface.SmoothIsotopicThrough (𝓡 2)
      (Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier))
      (f : S.surface.carrier ≃ₜ S.surface.carrier) g)
    {M : DecoratedCobordism S S} (hM : M.IsMappingCylinder (surfaceDiffeo f)) :
    M.IsMappingCylinder (surfaceDiffeo g) := by
  obtain ⟨F, hF, hs, h0, h1⟩ := h
  let H : ℝ → Diffeomorph (𝓡 2) (𝓡 2) S.surface.carrier S.surface.carrier ∞ :=
    fun t => surfaceDiffeo (⟨F t, hF t⟩ * f⁻¹)
  have hH0 : ∀ x, H 0 x = x := fun x => by
    change F 0 ((f : S.surface.carrier ≃ₜ S.surface.carrier).symm x) = x
    rw [h0, Homeomorph.apply_symm_apply]
  have hH1 : (surfaceDiffeo f).trans (H 1) = surfaceDiffeo g := Diffeomorph.ext fun x => by
    change F 1 ((f : S.surface.carrier ≃ₜ S.surface.carrier).symm
      ((f : S.surface.carrier ≃ₜ S.surface.carrier) x)) = _
    rw [h1, Homeomorph.symm_apply_apply]
    rfl
  exact hH1 ▸ hM.trans_isotopy hS H (hs.comp (contMDiff_fst.prodMk
    ((Surface.contMDiff_symm_of_mem_diffeoGroup f.2).comp contMDiff_snd))) hH0

end DGGPR

end
