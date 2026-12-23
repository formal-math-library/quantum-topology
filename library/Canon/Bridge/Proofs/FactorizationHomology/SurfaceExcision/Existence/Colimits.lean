/-
Colimits over the disks over a family of surfaces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Existence.SmallSlices
import Canon.Bridge.Proofs.InfinityCat.GoodBridge.Straightened
import Canon.Bridge.Proofs.InfinityCat.Rectification.ExtensionAlong
import Canon.Bridge.Proofs.InfinityCat.SiftedColimits
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FinalExtension

/-!
# Colimits over the disks over a family

In a symmetric monoidal infinity-category compatible with small colimits the diagrams on the
disks over a family of surfaces have colimits in the straightened values, kept by all maps of
finite pointed sets, when the disks over every surface are sifted: the disks over the identity of
the index set are right anodyne, sifted, and have a small right anodyne part.

## Main results

* `InfinityCat.Rectification.exists_isColimitCylinder_of_rightAnodyne`
* `FactorizationHomology.Mfld2Op.exists_isColimitCylinder_disksSlice`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite InfinityCat
open Canon (SegalGamma)

noncomputable section

namespace InfinityCat.Rectification

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}

open SSet in
/-- Diagrams on a shape with a sifted right anodyne part with which the infinity-category is
compatible have colimits kept by all maps of the straightened diagram. -/
theorem exists_isColimitCylinder_of_rightAnodyne (hq : IsSymmetricMonoidal q)
    {K L : SSet.{u + 1}} (i : K ⟶ L) (hi : rightAnodyne i) (hK : IsSifted_o K)
    (hcomp : IsCompatibleWithColimitsOfShape K (𝟙 _) q) (a : SegalGamma)
    (d : L ⟶ (straighten q).obj (FinPtd.ofSegal.obj a)) :
    ∃ k z, ι₀ ≫ k = d ∧ ∀ (c : SegalGamma) (h : a ⟶ c),
      IsColimitCylinder (k ≫ (straighten q).map (FinPtd.ofSegal.map h))
        (((straighten q).map (FinPtd.ofSegal.map h)).app _ z) := by
  have := (symmetricMonoidal hq).isQuasicategory
  have : ∀ b, Quasicategory ((straighten q).obj b) := fun _ =>
    quasicategory_straightenObj hq.isCoCartesianFibration _
  have : Mono i := rightAnodyne_le_monomorphisms _ hi
  obtain ⟨k', z, h₀, hk'⟩ := exists_isColimitCylinder_straighten hq hcomp (m := a.card) (i ≫ d)
  obtain ⟨H, hH, -⟩ := hk'.exists_homotopy
  obtain ⟨k, hk₀, hk₁, hk⟩ := exists_cylinder_extension_rightAnodyne i hi d h₀ (hH ▸ H.h₁)
  refine ⟨k, z, hk₀, fun c h => ?_⟩
  have hc := preservesColimitOf_straighten_map hq hcomp hK h (i ≫ d) k' z h₀ hk'
  refine (IsColimitCylinder.precomp_iff_rightAnodyne ?_ i hi).1 ?_
  · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hk₁)).trans (const_comp _ _)
  · exact (congrArg (fun f => IsColimitCylinder f _) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (straighten q).map (FinPtd.ofSegal.map h)) hk))).mpr hc

end InfinityCat.Rectification

namespace FactorizationHomology.Mfld2Op

open InfinityCat.Rectification
open Canon.RelativeExtension (sliceDiagram vertexObj)

variable {s : Bool} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}

/-- A symmetric monoidal infinity-category compatible with small colimits has, at every family
of surfaces, colimits of diagrams on the disks over it, kept by all maps of finite pointed
sets. -/
theorem exists_isColimitCylinder_disksSlice (hq : IsSymmetricMonoidal q)
    (hV : ∀ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) →
      IsCompatibleWithColimitsOfShape K (𝟙 _) q)
    (hS : ∀ M : Surface.{u} s, SSet.IsSifted_o (memberSlice M : SSet.{u + 1}))
    (l : ((Mfld2Op.{u} s).1.fullSubcomplex_o (IsDisksVertex s) : SSet.{u + 1}) ⟶ elements q)
    (hl : l ≫ elementsBase q =
      ((Mfld2Op.{u} s).1.fullSubcomplex_o (IsDisksVertex s)).ι ≫ (Mfld2Op.{u} s).2)
    (x : (Mfld2Op.{u} s).1 _⦋0⦌) :
    ∃ k z, SSet.ι₀ ≫ k =
        sliceDiagram _ (liftPartialSection (Mfld2Op.{u} s).2 l hl) x (𝟙 _) ∧
      ∀ (c : SegalGamma) (h : vertexObj ((Mfld2Op.{u} s).2 ≫ toSegalNerve) x ⟶ c),
        SSet.IsColimitCylinder (k ≫ (straighten q).map (FinPtd.ofSegal.map h))
          (((straighten q).map (FinPtd.ofSegal.map h)).app _ z) := by
  obtain ⟨K', i, hsmall, hi⟩ := exists_small_rightAnodyne_disksFibre x
  have := hq.isCoCartesianFibration.1
  exact exists_isColimitCylinder_of_rightAnodyne hq _ (rightAnodyne_fibre_disksSlice s x)
    (isSifted_disksFibre x hS) (.of_rightAnodyne hi (hV K' hsmall)) _ _

end FactorizationHomology.Mfld2Op
