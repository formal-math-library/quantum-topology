/-
The operations on the values of points at families of planes.
-/
import Canon.Bridge.Proofs.SkeinHomology.Points.ConfigIso
import Canon.Bridge.Proofs.SkeinHomology.Points.OpsPlanes

/-!
# Operations on points

The values of points at families of planes carry the operations of a cocone: renumbering the
planes is an equality, two planes in the first one fuse and an empty first plane takes the unit
colour. Each is the image, inside the planes of the family, of the operation in copies of the
plane.

## Main definitions

* `RibbonGraphB.pointsOps`: the operations.

## Main statements

* `RibbonGraphB.arrow_mk_pointsOps_relabelAt`, `arrow_mk_pointsOps_fuseAt`,
  `arrow_mk_pointsOps_unitAt`: their components.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open FactorizationHomology FactorizationHomology.Bridge
open scoped Manifold ContDiff

noncomputable section

namespace RibbonGraphB

universe w zM uS

section Tuples

variable {A : Type*} [Category A]

/-- Renumbering and back. -/
theorem relabel_comp_relabel_inv {r : ℕ} (τ : Equiv.Perm (Fin r)) :
    Canon.DiscTuple.relabel A τ ⋙ Canon.DiscTuple.relabel A τ⁻¹ = 𝟭 (Fin r → A) := by
  refine Functor.hext (fun X => funext fun i => congrArg X (τ.apply_symm_apply i))
    fun X Y f => ?_
  refine Function.hfunext rfl fun i j hij => ?_
  cases eq_of_heq hij
  exact congr_arg_heq (fun l => f l) (τ.apply_symm_apply i)

/-- Precomposing with renumbering and back. -/
theorem whiskeringLeft_relabel_inv_comp (E : Type*) [Category E] {r : ℕ}
    (τ : Equiv.Perm (Fin r)) :
    (Functor.whiskeringLeft _ _ E).obj (Canon.DiscTuple.relabel A τ⁻¹) ⋙
        (Functor.whiskeringLeft _ _ E).obj (Canon.DiscTuple.relabel A τ) = 𝟭 _ := by
  refine (Functor.whiskeringLeft_obj_comp _ _).symm.trans ?_
  rw [relabel_comp_relabel_inv]
  exact Functor.whiskeringLeft_obj_id

variable {B E P : Type*} [Category B] [Category E] [Category P]

/-- An isomorphism moved along a pair of functors inverse on one side. -/
def relabelIso {V' : P ⥤ B ⥤ E} {σ : A ⥤ B} {σ' : B ⥤ A}
    (h : (Functor.whiskeringLeft _ _ E).obj σ' ⋙ (Functor.whiskeringLeft _ _ E).obj σ = 𝟭 (A ⥤ E))
    {W : P ⥤ A ⥤ E} (i : V' ≅ W ⋙ (Functor.whiskeringLeft _ _ E).obj σ') :
    V' ⋙ (Functor.whiskeringLeft _ _ E).obj σ ≅ W :=
  Functor.isoWhiskerRight i _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft W (eqToIso h) ≪≫ Functor.rightUnitor _

theorem arrow_mk_relabelIso_hom_app {V' : P ⥤ B ⥤ E} {σ : A ⥤ B} {σ' : B ⥤ A}
    (h : (Functor.whiskeringLeft _ _ E).obj σ' ⋙ (Functor.whiskeringLeft _ _ E).obj σ = 𝟭 (A ⥤ E))
    {W : P ⥤ A ⥤ E} (i : V' ≅ W ⋙ (Functor.whiskeringLeft _ _ E).obj σ') (x : P) (X : A) :
    Arrow.mk ((((relabelIso h i)).hom.app x).app X) =
      Arrow.mk ((i.hom.app x).app (σ.obj X)) := by
  simp [relabelIso, eqToHom_app]

end Tuples

variable {C : Type w} [SmallCategory C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C) (hθ : TensorCat.IsRibbon θ)
  {M : Type zM} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
  [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
  {U : Opens M} {S : Surface.{max uS zM} false} {ι : S ⟶ orientedSurface.{uS} M}
  (hι : ∀ x, surfacePoint (Surface.Hom.toContinuousMap ι x) ∈ U)

/-- **The operations on points.** -/
def pointsOps : DiscSystem.Ops (pointsValue k θ hθ hι) where
  relabel {_} τ :=
    relabelIso (whiskeringLeft_relabel_inv_comp (SkeinCat k θ U) τ)
      (configIso k θ hθ (relabelPlanes k θ hθ τ) hι)
  fuse r := configIso k θ hθ (fusePlanes k θ hθ r) hι
  unit r := configIso k θ hθ (unitPlanes k θ hθ r) hι

/-- Renumbering is an identity. -/
theorem arrow_mk_pointsOps_relabelAt {r : ℕ} (τ : Equiv.Perm (Fin r)) (e : TamePlanes S r)
    (X : Fin r → C) :
    Arrow.mk (((pointsOps k θ hθ hι).relabelAt τ e X).hom) =
      Arrow.mk (𝟙 ((pointsValue k θ hθ hι).obj e X)) := by
  have h : ((pointsOps k θ hθ hι).relabelAt τ e X).hom =
      ((relabelIso (whiskeringLeft_relabel_inv_comp (SkeinCat k θ U) τ)
        (configIso k θ hθ (relabelPlanes k θ hθ τ) hι)).hom.app ⟨e⟩).app X := rfl
  rw [h]
  refine (arrow_mk_relabelIso_hom_app (whiskeringLeft_relabel_inv_comp (SkeinCat k θ U) τ)
    (configIso k θ hθ (relabelPlanes k θ hθ τ) hι) ⟨e⟩ X).trans ?_
  refine (arrow_mk_configIso_hom_app k θ hθ (relabelPlanes k θ hθ τ) hι e
    ((Canon.DiscTuple.relabel C τ).obj X)).trans ?_
  refine (congrArg (SkeinCat.inPlanes k θ (pairwiseDisjoint_planeFamily (e.postcomp ι))
    (planesWithin_postcomp hι e)).mapArrow.obj
      (arrow_mk_relabelPlanes_hom_app k θ hθ τ ((Canon.DiscTuple.relabel C τ).obj X))).trans ?_
  refine (congrArg Arrow.mk (CategoryTheory.Functor.map_id _ _)).trans ?_
  have e' : (Canon.DiscTuple.relabel C τ⁻¹).obj ((Canon.DiscTuple.relabel C τ).obj X) = X :=
    funext fun i => congrArg X (τ.apply_symm_apply i)
  rw [e']
  rfl

/-- Fusing is the image of fusing in copies of the plane. -/
theorem arrow_mk_pointsOps_fuseAt {r : ℕ} (e : TamePlanes S (r + 1)) (X : Fin (r + 2) → C) :
    Arrow.mk (((pointsOps k θ hθ hι).fuseAt e X).hom) =
      Arrow.mk ((SkeinCat.inPlanes k θ (pairwiseDisjoint_planeFamily (e.postcomp ι))
        (planesWithin_postcomp hι e)).map ((fusePlanes k θ hθ r).hom.app X)) := by
  have h : ((pointsOps k θ hθ hι).fuseAt e X).hom =
      ((configIso k θ hθ (fusePlanes k θ hθ r) hι).hom.app ⟨e⟩).app X := rfl
  rw [h]
  exact arrow_mk_configIso_hom_app k θ hθ (fusePlanes k θ hθ r) hι e X

/-- Adding the unit is the image of adding it in copies of the plane. -/
theorem arrow_mk_pointsOps_unitAt {r : ℕ} (e : TamePlanes S (r + 1)) (X : Fin r → C) :
    Arrow.mk (((pointsOps k θ hθ hι).unitAt e X).hom) =
      Arrow.mk ((SkeinCat.inPlanes k θ (pairwiseDisjoint_planeFamily (e.postcomp ι))
        (planesWithin_postcomp hι e)).map ((unitPlanes k θ hθ r).hom.app X)) := by
  have h : ((pointsOps k θ hθ hι).unitAt e X).hom =
      ((configIso k θ hθ (unitPlanes k θ hθ r) hι).hom.app ⟨e⟩).app X := rfl
  rw [h]
  exact arrow_mk_configIso_hom_app k θ hθ (unitPlanes k θ hθ r) hι e X

end RibbonGraphB

end
