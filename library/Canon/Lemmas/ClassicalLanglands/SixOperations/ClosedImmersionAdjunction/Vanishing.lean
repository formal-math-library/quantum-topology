import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.Adjunction
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenRestriction

/-!
# The right adjoint of a closed direct image kills direct images from the complement

Let `f : X ⟶ Y` be a closed embedding and `D` an open missing its image.  As `f_* (T ⊗ -)` has
no sections near `D`, its right adjoint on derived categories kills the right adjoint of
restriction to `D`.

## Main results

* `ClassicalLanglands.isZero_restrictModules_inverseImagePushforward`
* `ClassicalLanglands.RelativeBimodule.isZero_kInjectiveDerived_embeddingRestriction_obj`
-/

noncomputable section

universe w w' w'' u

open CategoryTheory Limits TopologicalSpace Opposite SheafOfModules

namespace ClassicalLanglands

variable {X Y : TopCat.{u}} (f : X ⟶ Y) (R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u})
  {D : Opens Y}

/-- A direct image vanishes on an open missing the image. -/
theorem isZero_restrictModules_inverseImagePushforward (hD : (Opens.map f).obj D = ⊥)
    (N : SheafOfModules.{u} (inverseImageRing f R.obj)) :
    IsZero ((restrictModules D R).obj ((inverseImagePushforward f R).obj N)) := by
  refine (IsZero.iff_id_eq_zero _).2 (SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun W =>
    ModuleCat.hom_ext <| LinearMap.ext fun s => ?_)
  let V : Opens X := (Opens.map f).obj ((openImage D).obj W.unop)
  have hV : V ≤ ⊥ := fun x hx => by
    obtain ⟨y, -, hy⟩ := hx
    exact hD.le (show f x ∈ D from hy ▸ y.2)
  exact TopCat.Sheaf.eq_of_locally_eq' ⟨N.val.presheaf, N.isSheaf⟩
    (fun i : Empty => i.elim) V (fun i => i.elim) (hV.trans bot_le) s 0 fun i => i.elim

namespace RelativeBimodule

variable {f R} {R' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  (T : RelativeBimodule (𝟙 X) (inverseImageRing f R.obj).obj R'.obj)
  (hf : Topology.IsClosedEmbedding f)
  (hT : ∀ N : SheafOfModules.{u} R', IsAnnihilated (T.sheafTensorOnSheaves.obj N))
  [HasDerivedCategory.{w'} (SheafOfModules.{u} R')]
  [HasDerivedCategory.{w} (SheafOfModules.{u} R)]
  [HasDerivedCategory.{w''} (SheafOfModules.{u} (restrictSheafRing D R))]
  [PreservesFiniteLimits T.embeddingImage] [PreservesFiniteColimits T.embeddingImage]
  [(DerivedCategory.Qh (C := SheafOfModules.{u} R)).IsLeftAdjoint]

include hf hT in
/-- **The derived functor of `M ↦ Hom(T, f⁻¹M)` kills direct images from the complement.** -/
theorem isZero_kInjectiveDerived_embeddingRestriction_obj (hD : (Opens.map f).obj D = ⊥)
    {J : DerivedCategory (SheafOfModules.{u} (restrictSheafRing D R)) ⥤
      DerivedCategory (SheafOfModules.{u} R)}
    (adj : (restrictModules D R).mapDerivedCategory ⊣ J)
    (B : DerivedCategory (SheafOfModules.{u} (restrictSheafRing D R))) :
    IsZero ((DerivedCategory.kInjectiveDerived T.embeddingRestriction).obj (J.obj B)) := by
  let G := DerivedCategory.kInjectiveDerived T.embeddingRestriction
  have h0 : ∀ A, IsZero ((restrictModules D R).mapDerivedCategory.obj
      (T.embeddingImage.mapDerivedCategory.obj A)) := fun A => by
    let K := DerivedCategory.Q.objPreimage A
    refine IsZero.of_iso ?_ ((restrictModules D R).mapDerivedCategory.mapIso
      (T.embeddingImage.mapDerivedCategory.mapIso (DerivedCategory.Q.objObjPreimageIso A)).symm ≪≫
      (restrictModules D R).mapDerivedCategory.mapIso (T.embeddingImage.mapDerivedCategoryFactors.app
        K) ≪≫ (restrictModules D R).mapDerivedCategoryFactors.app _)
    refine DerivedCategory.Q.map_isZero ((IsZero.iff_id_eq_zero _).2 (HomologicalComplex.hom_ext _ _
      fun n => (isZero_restrictModules_inverseImagePushforward f R hD _).eq_of_src _ _))
  rw [IsZero.iff_id_eq_zero]
  refine ((T.derivedEmbeddingAdjunction hf hT).homEquiv _ _).symm.injective
    ((adj.homEquiv _ _).symm.injective ((h0 (G.obj (J.obj B))).eq_of_src _ _))

end RelativeBimodule

end ClassicalLanglands

end
