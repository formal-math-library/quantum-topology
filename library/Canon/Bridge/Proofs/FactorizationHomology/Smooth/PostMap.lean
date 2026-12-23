/-
Tame planes followed by a map of surfaces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Smooth.SmoothStraightening

/-!
# Tame planes along maps of surfaces

A map of surfaces sends tame families of planes to tame families, compatibly with configurations
of smaller discs.

## Main definitions

* `FactorizationHomology.Bridge.DiscSystem.smoothPostMap`: the map of systems.

## Main results

* `FactorizationHomology.Bridge.planeTangent_comp`: the tangent map of a plane after a morphism.
-/

open Set CategoryTheory Topology
open scoped Manifold ContDiff

noncomputable section

namespace FactorizationHomology.Bridge

universe u

open Disk2Op

variable {U M : Surface.{u} false} {r s : ℕ}

/-- Embedded planes followed by a map of surfaces. -/
def PlanesInto.postcomp (g : PlanesInto U r) (a : U ⟶ M) : PlanesInto M r :=
  ⟨fun i => g.1 i ≫ a, fun i j hij => by
    simp only [Function.onFun, Surface.Hom.toContinuousMap_comp, ContinuousMap.coe_comp,
      range_comp]
    exact disjoint_image_of_injective (Surface.Hom.injective a) (g.2 hij)⟩

theorem unionGlue_postcomp (g : PlanesInto U r) (a : U ⟶ M) :
    unionGlue (g.postcomp a) = unionGlue g ≫ a :=
  (isCover_unionIncl r).hom_ext fun i => (unionIncl_comp_unionGlue _ i).trans
    ((congrArg (· ≫ a) (unionIncl_comp_unionGlue g i).symm).trans (Category.assoc _ _ _))

theorem PlanesInto.precomp_postcomp (g : PlanesInto U r) (f : PlanesEmbedding s r) (a : U ⟶ M) :
    (g.postcomp a).precomp f = (g.precomp f).postcomp a :=
  Subtype.ext (funext fun _ => (Category.assoc _ _ _).symm)

/-- The tangent map of a plane after a morphism is that of the morphism after that of the plane. -/
theorem planeTangent_comp (f : Surface.plane.{u} false ⟶ U) (a : U ⟶ M) (q : ℂ × ℂ) :
    planeTangent (f ≫ a) q =
      tangentMap U.corners M.corners (Surface.Hom.toContinuousMap a) (planeTangent f q) := by
  have e : embeddedPlane (f ≫ a) = Surface.Hom.toContinuousMap a ∘ embeddedPlane f :=
    funext (embeddedPlane_comp f a)
  change tangentMap 𝓘(ℝ, ℂ) M.corners (embeddedPlane (f ≫ a)) _ = _
  rw [e]
  exact tangentMap_comp_at _
    (((Surface.Hom.isEmbedding a).2.contMDiff _).mdifferentiableAt (by simp))
    ((contMDiff_embeddedPlane f _).mdifferentiableAt (by simp))

/-- Tame planes followed by a map of surfaces. -/
def TamePlanes.postcomp (g : TamePlanes U r) (a : U ⟶ M) : TamePlanes M r :=
  ⟨g.planes.postcomp a⟩

theorem TamePlanes.continuous_postcomp (a : U ⟶ M) :
    Continuous fun g : TamePlanes U r => g.postcomp a := by
  refine continuous_induced_rng.2 (((continuous_pi fun i => ?_).subtype_mk _).prodMk
    (continuous_pi fun i => ?_))
  · exact (Surface.continuous_comp false _ U M).comp
      (((continuous_apply i).comp (continuous_subtype_val.comp
        TamePlanes.continuous_planes)).prodMk continuous_const)
  · let T : C(TangentBundle U.corners U, TangentBundle M.corners M) :=
      ⟨tangentMap U.corners M.corners (Surface.Hom.toContinuousMap a),
        (Surface.Hom.isEmbedding a).2.contMDiff.continuous_tangentMap (by simp)⟩
    exact ((ContinuousMap.continuous_postcomp T).comp
      (TamePlanes.continuous_planeTangent i)).congr fun g =>
        ContinuousMap.ext fun q => (planeTangent_comp (g.planes.1 i) a q).symm

/-- A map of surfaces, as a map of the systems of tame planes. -/
def DiscSystem.smoothPostMap (a : U ⟶ M) :
    DiscSystem.Map (DiscSystem.smooth U) (DiscSystem.smooth M) where
  toMap _ := ⟨fun g => g.postcomp a, TamePlanes.continuous_postcomp a⟩
  toMap_pre c g := TamePlanes.ext (g.planes.precomp_postcomp (spreadConfig c) a).symm

theorem smoothUnionModel_map_postcomp (a : U ⟶ M) (g : TamePlanes U r) :
    (smoothUnionModel M).map r (g.postcomp a) = (smoothUnionModel U).map r g ≫ a :=
  unionGlue_postcomp g.planes a

end FactorizationHomology.Bridge

end
