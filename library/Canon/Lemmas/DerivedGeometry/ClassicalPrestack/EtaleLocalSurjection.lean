import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.EtaleConerve
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.Slices

/-!
# Fully faithful étale local surjections are local for étale descent

Let `F : X ⟶ Y` be a fully faithful morphism of prestacks in groupoids such that every point of
`Y` comes from `X` after an étale covering of its algebra.  A left fibration over the nerve of
algebras with étale descent takes the same values on `X` as on `Y`: its sections on the essential
image extend to the points under each point of `Y` along the conerve of a covering.

## Main results

* `DerivedGeometry.ClassicalPrestack.isLocalOver_pointsMap`.
-/

universe u

open CategoryTheory Limits Simplicial InfinityCat SSet

noncomputable section

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {X Y : ClassicalPrestack k}

/-- **Fully faithful étale local surjections are local for étale descent.** -/
theorem isLocalOver_pointsMap (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory)
    [F.toFunctor.Full] [F.toFunctor.Faithful]
    (hF : ∀ y : Y.obj, ∃ (x : X.obj) (m : y ⟶ F.obj x),
      (Y.p.map m).hom.toRingHom.Etale ∧ (Y.p.map m).hom.toRingHom.FaithfullyFlat)
    {W : Over (nerve (CommAlgCat.{u} k))} (hW : leftFibrations W.hom)
    (hdesc : HasClassicalEtaleDescent W) :
    IsLocalOver W (pointsMap F) Y.pointsProjection := by
  let P : ObjectProperty Y.obj := F.toFunctor.essImage
  let F' : X.obj ⥤ P.FullSubcategory := P.lift F.toFunctor fun x => F.toFunctor.obj_mem_essImage x
  have : F'.EssSurj := ⟨fun ⟨y, x, ⟨e⟩⟩ => ⟨x, ⟨P.isoMk e⟩⟩⟩
  have : F'.IsEquivalence := { }
  refine isLocalOver_nerveMap_comp (show F' ⋙ P.ι = F.toFunctor from rfl)
    (isLocalOver_nerveMap_of_isEquivalence F' _ hW) ?_
  refine isLocalAlong_nerveMap_ι_of_forall_structuredArrow.{u, u + 1} (𝟭 Y.obj) P
    (nerveMap Y.p) hW fun t => ?_
  let S := StructuredArrow t (𝟭 Y.obj)
  let PS : ObjectProperty S := P.inverseImage (StructuredArrow.proj t (𝟭 Y.obj))
  let U := AsSmall.{u + 1} (Under (Y.p.obj t))
  let Ψ : S ⥤ U := Y.slice t ⋙ AsSmall.up
  have : (AsSmall.up : Under (Y.p.obj t) ⥤ U).IsEquivalence :=
    (AsSmall.equiv (C := Under (Y.p.obj t))).isEquivalence_functor
  let PU : ObjectProperty U := fun b => ∃ a : S, PS a ∧ Nonempty (Ψ.obj a ≅ b)
  let G : AsSmall.{u + 1} PS.FullSubcategory ⥤ PU.FullSubcategory :=
    PU.lift (AsSmall.down ⋙ PS.ι ⋙ Ψ) fun a =>
      ⟨(AsSmall.down.obj a).obj, (AsSmall.down.obj a).property, ⟨Iso.refl _⟩⟩
  have : (AsSmall.down : AsSmall.{u + 1} PS.FullSubcategory ⥤ _).IsEquivalence :=
    (AsSmall.equiv (C := PS.FullSubcategory)).isEquivalence_inverse
  have : G.Faithful := ⟨fun h => (AsSmall.down ⋙ PS.ι ⋙ Ψ).map_injective (congrArg (·.hom) h :)⟩
  have : G.Full := ⟨fun f => ⟨(AsSmall.down ⋙ PS.ι ⋙ Ψ).preimage f.hom,
    PU.hom_ext ((AsSmall.down ⋙ PS.ι ⋙ Ψ).map_preimage f.hom)⟩⟩
  have : G.EssSurj := ⟨fun ⟨b, a, ha, ⟨e⟩⟩ => ⟨AsSmall.up.obj ⟨a, ha⟩, ⟨PU.isoMk e⟩⟩⟩
  have : G.IsEquivalence := { }
  -- the nerve of the slice, over algebras, as that of the algebras under the base
  let v : nerve U ⟶ nerve (CommAlgCat.{u} k) :=
    nerveMap (AsSmall.down ⋙ Under.forget (Y.p.obj t) ⋙
        (AsSmall.up : CommAlgCat.{u} k ⥤ AsSmall.{u + 1} (CommAlgCat.{u} k))) ≫
      nerveOfAsSmall (CommAlgCat.{u} k)
  let ν : nerve S ⟶ nerve U :=
    nerveToAsSmall S ≫ nerveMap (AsSmall.down ⋙ Y.slice t ⋙ AsSmall.up)
  have : (AsSmall.down : AsSmall.{u + 1} S ⥤ _).IsEquivalence :=
    (AsSmall.equiv (C := S)).isEquivalence_inverse
  have hν : ν ≫ v = nerveMap (StructuredArrow.proj t (𝟭 Y.obj)) ≫ nerveMap Y.p := rfl
  have hsq : nerveMap PS.ι ≫ ν =
      (nerveToAsSmall PS.FullSubcategory ≫ nerveMap G) ≫ nerveMap PU.ι := rfl
  -- descent along the covering that trivialises `t`
  obtain ⟨x, m, he, hff⟩ := hF t
  let a₀ : S := StructuredArrow.mk (S := t) (T := 𝟭 Y.obj) m
  have ha₀ : PS a₀ := F.toFunctor.obj_mem_essImage x
  let s : U := Ψ.obj a₀
  have hPU : ∀ ⦃b b' : U⦄, (b ⟶ b') → PU b → PU b' := fun b b' f ⟨a, ha, ⟨e⟩⟩ => by
    let a' := Ψ.objPreimage b'
    let e' : Ψ.obj a' ≅ b' := Ψ.objObjPreimageIso b'
    exact ⟨a', mem_essImage_of_hom F (Ψ.preimage (e.hom ≫ f ≫ e'.inv)).right ha, ⟨e'⟩⟩
  have hU : IsLocalOver W (nerveMap PU.ι) v :=
    isLocalOver_nerveMap_ι_of_translates (coproductPowers s) PU v hW hPU
      (fun n => hPU (Sigma.ι (fun _ : Fin (n.len + 1) => s) 0) ⟨a₀, ha₀, ⟨Iso.refl _⟩⟩)
      fun y => hdesc (translateAlgebras s y) (isEtaleConerve_translates s y he hff)
  have hν' : IsLocalOver W ν v := by
    exact (IsLocalOver.of_isIso hW (nerveToAsSmall S) _).comp
      (isLocalOver_nerveMap_of_isEquivalence _ _ hW)
  have h : IsLocalOver W (nerveMap PS.ι ≫ ν) v := by
    rw [hsq]
    exact ((IsLocalOver.of_isIso hW (nerveToAsSmall PS.FullSubcategory) _).comp
      (isLocalOver_nerveMap_of_isEquivalence G _ hW)).comp hU
  have := IsLocalOver.of_comp_right hν' h
  rw [hν] at this
  exact this

end DerivedGeometry.ClassicalPrestack
