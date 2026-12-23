import Canon.Lemmas.ComplementaryLemmas.TensorComplexes.DerivedComp

/-!
# Coherence of derived inverse images

The isomorphisms of the derived inverse images along compositions of ring maps are associative, and
unital with respect to the isomorphisms for the identities.
-/

universe w w₁ w₂ w₃ u

open CategoryTheory Limits HomologicalComplex

noncomputable section

namespace ComplementaryLemmas.TensorComplexes

variable {R S T U : Type u} [CommRing R] [CommRing S] [CommRing T] [CommRing U] (φ : R →+* S)
  (ψ : S →+* T) (χ : T →+* U)

/-- Extension of scalars along the identity and then along `φ` is extension of scalars along `φ`. -/
lemma kFlatExtendComp_id_left (K : (kFlat R).FullSubcategory) :
    (kFlatExtendComp (RingHom.id R) φ).hom.app K ≫
      (kFlatExtend φ).map ((kFlatExtendId R).hom.app K) = 𝟙 _ :=
  (kFlat S).ι.map_injective <| HomologicalComplex.hom_ext _ _ fun i =>
    NatTrans.congr_app (ModuleCat.extendScalars_id_comp φ) (K.obj.X i)

/-- Extension of scalars along `φ` and then along the identity is extension of scalars along `φ`. -/
lemma kFlatExtendComp_id_right (K : (kFlat R).FullSubcategory) :
    (kFlatExtendComp φ (RingHom.id S)).hom.app K ≫
      (kFlatExtendId S).hom.app ((kFlatExtend φ).obj K) = 𝟙 _ :=
  (kFlat S).ι.map_injective <| HomologicalComplex.hom_ext _ _ fun i =>
    NatTrans.congr_app (ModuleCat.extendScalars_comp_id φ) (K.obj.X i)

/-- The isomorphisms for extensions of scalars along compositions are associative. -/
lemma kFlatExtendComp_assoc (K : (kFlat R).FullSubcategory) :
    (kFlatExtendComp (ψ.comp φ) χ).hom.app K ≫
        (kFlatExtend χ).map ((kFlatExtendComp φ ψ).hom.app K) =
      (kFlatExtendComp φ (χ.comp ψ)).hom.app K ≫
        (kFlatExtendComp ψ χ).hom.app ((kFlatExtend φ).obj K) :=
  (kFlat U).ι.map_injective <| HomologicalComplex.hom_ext _ _ fun i =>
    NatTrans.congr_app (ModuleCat.extendScalars_assoc φ ψ χ) (K.obj.X i)

variable [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{w₁} (ModuleCat.{u} S)]
  [HasDerivedCategory.{w₂} (ModuleCat.{u} T)] [HasDerivedCategory.{w₃} (ModuleCat.{u} U)]

/-- The derived inverse image of a K-flat complex is its extension of scalars. -/
def derivedPullIso (K : (kFlat R).FullSubcategory) :
    (derivedPull φ).obj ((kFlatQ R).obj K) ≅ (kFlatQ S).obj ((kFlatExtend φ).obj K) :=
  (Localization.Lifting.iso (kFlatQ R) (kFlatQuasiIso R) (kFlatExtend φ ⋙ kFlatQ S)
    (derivedPull φ)).app K

/-- The isomorphism between the derived inverse image and the extension of scalars is natural. -/
lemma derivedPullIso_inv_naturality {K L : (kFlat R).FullSubcategory} (f : K ⟶ L) :
    (derivedPullIso φ K).inv ≫ (derivedPull φ).map ((kFlatQ R).map f) =
      (kFlatQ S).map ((kFlatExtend φ).map f) ≫ (derivedPullIso φ L).inv :=
  ((Localization.Lifting.iso (kFlatQ R) (kFlatQuasiIso R) (kFlatExtend φ ⋙ kFlatQ S)
    (derivedPull φ)).inv.naturality f).symm

/-- The composition of two derived inverse images on a K-flat complex, in terms of extension of
scalars. -/
lemma kFlatPullComp_inv_app (K : (kFlat R).FullSubcategory) :
    (kFlatPullComp φ ψ).inv.app K = (derivedPullIso ψ ((kFlatExtend φ).obj K)).inv ≫
      (derivedPull ψ).map (derivedPullIso φ K).inv := by
  simp [kFlatPullComp, derivedPullIso]

/-- The isomorphism for a composition on a K-flat complex, in terms of extension of scalars. -/
lemma derivedPullComp_app (K : (kFlat R).FullSubcategory) :
    (derivedPullComp φ ψ).hom.app ((kFlatQ R).obj K) =
      (derivedPullIso (ψ.comp φ) K).hom ≫ (kFlatQ T).map ((kFlatExtendComp φ ψ).hom.app K) ≫
        (derivedPullIso ψ ((kFlatExtend φ).obj K)).inv ≫
          (derivedPull ψ).map (derivedPullIso φ K).inv := by
  rw [← kFlatPullComp_inv_app]
  exact Localization.liftNatTrans_app _ _ _ _ _ _ _ K

/-- The isomorphism for the identity on a K-flat complex, in terms of extension of scalars. -/
lemma derivedPullId_app (K : (kFlat R).FullSubcategory) :
    (derivedPullId R).hom.app ((kFlatQ R).obj K) =
      (derivedPullIso (RingHom.id R) K).hom ≫ (kFlatQ R).map ((kFlatExtendId R).hom.app K) := by
  refine (Localization.liftNatTrans_app _ _ _ _ _ _ _ K).trans ?_
  simp [derivedPullIso]

/-- The left unit law of derived inverse images. -/
lemma derivedPullComp_id_left (A : DerivedCategory (ModuleCat.{u} R)) :
    (derivedPullComp (RingHom.id R) φ).hom.app A ≫
      (derivedPull φ).map ((derivedPullId R).hom.app A) = 𝟙 _ := by
  refine NatTrans.congr_app (Localization.natTrans_ext (kFlatQ R) (kFlatQuasiIso R)
    (τ := (derivedPullComp (RingHom.id R) φ).hom ≫
      Functor.whiskerRight (derivedPullId R).hom (derivedPull φ))
    (τ' := (Functor.leftUnitor _).inv) fun K => ?_) A
  change (derivedPullComp (RingHom.id R) φ).hom.app ((kFlatQ R).obj K) ≫
    (derivedPull φ).map ((derivedPullId R).hom.app ((kFlatQ R).obj K)) = 𝟙 _
  rw [derivedPullComp_app, derivedPullId_app]
  simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_assoc,
    derivedPullIso_inv_naturality]
  rw [← Functor.map_comp_assoc, kFlatExtendComp_id_left, CategoryTheory.Functor.map_id]
  exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans (Iso.hom_inv_id _)

/-- The right unit law of derived inverse images. -/
lemma derivedPullComp_id_right (A : DerivedCategory (ModuleCat.{u} R)) :
    (derivedPullComp φ (RingHom.id S)).hom.app A ≫
      (derivedPullId S).hom.app ((derivedPull φ).obj A) = 𝟙 _ := by
  refine NatTrans.congr_app (Localization.natTrans_ext (kFlatQ R) (kFlatQuasiIso R)
    (τ := (derivedPullComp φ (RingHom.id S)).hom ≫
      Functor.whiskerLeft (derivedPull φ) (derivedPullId S).hom)
    (τ' := (Functor.rightUnitor _).inv) fun K => ?_) A
  change (derivedPullComp φ (RingHom.id S)).hom.app ((kFlatQ R).obj K) ≫
    (derivedPullId S).hom.app ((derivedPull φ).obj ((kFlatQ R).obj K)) = 𝟙 _
  rw [derivedPullComp_app]
  have h := (derivedPullId S).hom.naturality (derivedPullIso φ K).inv
  rw [derivedPullId_app] at h
  simp only [Category.assoc, h]
  rw [Iso.inv_hom_id_assoc, ← Functor.map_comp_assoc, kFlatExtendComp_id_right,
    CategoryTheory.Functor.map_id]
  exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans (Iso.hom_inv_id _)

/-- The isomorphisms for derived inverse images along compositions are associative. -/
lemma derivedPullComp_assoc (A : DerivedCategory (ModuleCat.{u} R)) :
    (derivedPullComp (ψ.comp φ) χ).hom.app A ≫
        (derivedPull χ).map ((derivedPullComp φ ψ).hom.app A) =
      (derivedPullComp φ (χ.comp ψ)).hom.app A ≫
        (derivedPullComp ψ χ).hom.app ((derivedPull φ).obj A) := by
  refine NatTrans.congr_app (Localization.natTrans_ext (kFlatQ R) (kFlatQuasiIso R)
    (τ := (derivedPullComp (ψ.comp φ) χ).hom ≫
      Functor.whiskerRight (derivedPullComp φ ψ).hom (derivedPull χ))
    (τ' := (derivedPullComp φ (χ.comp ψ)).hom ≫
      Functor.whiskerLeft (derivedPull φ) (derivedPullComp ψ χ).hom) fun K => ?_) A
  change (derivedPullComp (ψ.comp φ) χ).hom.app ((kFlatQ R).obj K) ≫
      (derivedPull χ).map ((derivedPullComp φ ψ).hom.app ((kFlatQ R).obj K)) =
    (derivedPullComp φ (χ.comp ψ)).hom.app ((kFlatQ R).obj K) ≫
      (derivedPullComp ψ χ).hom.app ((derivedPull φ).obj ((kFlatQ R).obj K))
  rw [derivedPullComp_app, derivedPullComp_app, derivedPullComp_app]
  have h := (derivedPullComp ψ χ).hom.naturality (derivedPullIso φ K).inv
  rw [derivedPullComp_app] at h
  simp only [Category.assoc, h]
  rw [Iso.inv_hom_id_assoc, ← Functor.map_comp, Iso.inv_hom_id_assoc, Functor.map_comp,
    ← Category.assoc (derivedPullIso χ _).inv, derivedPullIso_inv_naturality, Category.assoc,
    ← Functor.map_comp_assoc, kFlatExtendComp_assoc, Functor.map_comp_assoc]
  simp only [Functor.map_comp]
  rfl

end ComplementaryLemmas.TensorComplexes
