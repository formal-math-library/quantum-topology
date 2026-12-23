import Canon.Lemmas.EtaleDuality.Engine.FlasqueSheaf

/-!
# Direct images along morphisms of affine schemes

Let `C` be an algebra over `A`. The base change of an affine étale scheme `V` over `Spec A` to
`Spec C` is the spectrum of `𝒪(V) ⊗ C`. This describes the direct image of étale sheaves from
`Spec C` to `Spec A` on the affine étale sites.

## Main definitions

* `EtaleDuality.affineBaseChange`: the base change of affine étale schemes.
* `EtaleDuality.functionsIso`: the functions on it.
* `EtaleDuality.affinePushIso`: the direct image of sheaves on the affine étale sites.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry TensorProduct MonoidalCategory

noncomputable section

namespace EtaleDuality

open AffineEtale

variable (A C : Type u) [CommRing A] [CommRing C] [Algebra A C]

/-- The morphism of spectra of an algebra. -/
abbrev specMap : Spec (.of C) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom (algebraMap A C))

section Ring

variable {A} (V : (Spec (.of A)).AffineEtale)

theorem specMap_algebraMap : letI := functionAlgebra (𝟙 _) V
    Spec.map (CommRingCat.ofHom (algebraMap A (ring V))) = V.hom :=
  (Spec.map_preimage _).trans (Category.comp_id _)

/-- The functions on an affine étale scheme over `Spec A` are an étale algebra. -/
theorem etale_functionAlgebra : letI := functionAlgebra (𝟙 _) V
    Algebra.Etale A (ring V) := by
  let := functionAlgebra (𝟙 _) V
  have : Etale (Spec.map (CommRingCat.ofHom (algebraMap A (ring V)))) := by
    rw [specMap_algebraMap]
    infer_instance
  exact RingHom.etale_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Etale)).1 this)

/-- The functions on the base change of an affine étale scheme. -/
abbrev tensorRing : Type u := letI := functionAlgebra (𝟙 _) V; ring V ⊗[A] C

/-- The first projection of the base change of an affine étale scheme. -/
def tensorFst : Spec (.of (tensorRing C V)) ⟶ Spec (ring V) :=
  letI := functionAlgebra (𝟙 _) V
  Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom)

/-- The second projection of the base change of an affine étale scheme. -/
def tensorSnd : Spec (.of (tensorRing C V)) ⟶ Spec (.of C) :=
  letI := functionAlgebra (𝟙 _) V
  Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := A) (A := ring V)).toRingHom)

theorem isPullback_tensorRing :
    IsPullback (tensorFst C V) (tensorSnd C V) V.hom (specMap A C) := by
  let := functionAlgebra (𝟙 _) V
  have := isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct A (ring V) C)
  rwa [specMap_algebraMap V] at this

instance : Etale (tensorSnd C V) :=
  MorphismProperty.of_isPullback (isPullback_tensorRing C V) inferInstance

theorem preimage_tensorSnd : letI := functionAlgebra (𝟙 _) V
    Spec.preimage (tensorSnd C V ≫ specMap A C) =
      CommRingCat.ofHom (algebraMap A (ring V ⊗[A] C)) := by
  let := functionAlgebra (𝟙 _) V
  refine Spec.map_injective ((Spec.map_preimage _).trans ((Spec.map_comp _ _).symm.trans
    (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ ?_)))))
  exact (Algebra.TensorProduct.tmul_one_eq_one_tmul a).symm

end Ring

/-- The base change of affine étale schemes. -/
def affineBaseChange : (Spec (.of A)).AffineEtale ⥤ (Spec (.of C)).AffineEtale where
  obj V := .mk (tensorSnd C V)
  map {V W} f := letI := functionAlgebra (𝟙 _) V; letI := functionAlgebra (𝟙 _) W
    homMk (CommRingCat.ofHom (Algebra.TensorProduct.map (functionMap (𝟙 _) f) (.id A C)).toRingHom)
      ((Spec.map_comp _ _).symm.trans (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c ↦
        (Algebra.TensorProduct.map_tmul _ _ _ _).trans (congrArg (· ⊗ₜ[A] c) (map_one _))))))
  map_id V := letI := functionAlgebra (𝟙 _) V
    hom_ext (CommRingCat.hom_ext (congrArg AlgHom.toRingHom
      (Algebra.TensorProduct.map_id (R := A) (S := A) (A := ring V) (B := C))))
  map_comp {U V W} f g := letI := functionAlgebra (𝟙 _) U; letI := functionAlgebra (𝟙 _) V
    letI := functionAlgebra (𝟙 _) W
    hom_ext (CommRingCat.hom_ext (congrArg AlgHom.toRingHom (Algebra.TensorProduct.map_comp (S := A)
      (functionMap (𝟙 _) f) (functionMap (𝟙 _) g) (.id A C) (.id A C))))

/-- The projections of the base change are natural. -/
theorem specMap_affineBaseChange_comp_fst {V W : (Spec (.of A)).AffineEtale} (f : V ⟶ W) :
    Spec.map (ringMap ((affineBaseChange A C).map f)) ≫ tensorFst C W =
      tensorFst C V ≫ Spec.map (ringMap f) := by
  let := functionAlgebra (𝟙 _) V
  let := functionAlgebra (𝟙 _) W
  refine (Spec.map_comp _ _).symm.trans ((congrArg Spec.map (CommRingCat.hom_ext
    (RingHom.ext fun c ↦ ?_))).trans (Spec.map_comp _ _))
  exact (Algebra.TensorProduct.map_tmul _ _ _ _).trans (congrArg (_ ⊗ₜ[A] ·) (map_one _))

/-- The base change of affine étale schemes is the one of étale schemes. -/
def affineBaseChangeIso : affineBaseChange A C ⋙ Scheme.AffineEtale.Spec _ ≅
    Scheme.AffineEtale.Spec _ ⋙ (specMap A C).etaleBaseChange :=
  NatIso.ofComponents (fun V ↦ MorphismProperty.Over.isoMk (isPullback_tensorRing C V).isoPullback
    (isPullback_tensorRing C V).isoPullback_hom_snd) fun {V W} f ↦ by
      refine MorphismProperty.Over.Hom.ext (pullback.hom_ext ?_ ?_)
      · have h₁ := (isPullback_tensorRing C W).isoPullback_hom_fst
        have h₂ := (isPullback_tensorRing C V).isoPullback_hom_fst
        refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans ?_)
        refine (specMap_affineBaseChange_comp_fst A C f).trans ?_
        refine Eq.trans ?_ ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).symm.trans
          (Category.assoc _ _ _).symm)
        exact (congrArg (· ≫ _) h₂.symm).trans (Category.assoc _ _ _)
      · have h₁ := (isPullback_tensorRing C W).isoPullback_hom_snd
        have h₂ := (isPullback_tensorRing C V).isoPullback_hom_snd
        refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans ?_)
        refine (specMap_ringMap ((affineBaseChange A C).map f)).trans ?_
        refine h₂.symm.trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
        exact congrArg (_ ≫ ·) (pullback.lift_snd _ _ _).symm

/-- The functions on the base change of affine étale schemes, as algebras over `A`. -/
def functionsIso : (affineBaseChange A C).op ⋙ functions (specMap A C) ≅
    functions (𝟙 (Spec (.of A))) ⋙ tensorRight (.of A C) :=
  NatIso.ofComponents (fun V ↦
    let R := (functions (specMap A C)).obj (op ((affineBaseChange A C).obj V.unop))
    let S := (functions (𝟙 (Spec (.of A)))).obj V ⊗ .of A C
    let e : R ≃ₐ[A] S :=
      { RingEquiv.refl R with commutes' a := congr($(preimage_tensorSnd C V.unop) a) }
    { hom := CommAlgCat.ofHom (X := R) (Y := S) e.toAlgHom
      inv := CommAlgCat.ofHom (X := S) (Y := R) e.symm.toAlgHom }) fun _ ↦ rfl

section Sheaf

variable (κ : Type u) [CommRing κ]

/-- The sections of a direct image over affine étale schemes. -/
def pushAffineIso : EtaleSheaf.push κ (specMap A C) ⋙ (Scheme.AffineEtale.sheafEquiv _ _).inverse ⋙
    sheafToPresheaf _ _ ≅ (Scheme.AffineEtale.sheafEquiv _ _).inverse ⋙ sheafToPresheaf _ _ ⋙
      (Functor.whiskeringLeft _ _ _).obj (affineBaseChange A C).op :=
  NatIso.ofComponents (fun F ↦ Functor.isoWhiskerRight (NatIso.op (affineBaseChangeIso A C)) F.obj)
    fun φ ↦ NatTrans.ext (funext fun _ ↦ (φ.hom.naturality _).symm)

/-- The direct image of a sheaf on the affine étale site. -/
def affinePushIso : (Scheme.AffineEtale.sheafEquiv _ _).functor ⋙ EtaleSheaf.push κ (specMap A C) ⋙
    (Scheme.AffineEtale.sheafEquiv _ _).inverse ⋙ sheafToPresheaf _ _ ≅
      sheafToPresheaf _ _ ⋙ (Functor.whiskeringLeft _ _ _).obj (affineBaseChange A C).op :=
  Functor.isoWhiskerLeft _ (pushAffineIso A C κ) ≪≫ Functor.isoWhiskerRight
    (Scheme.AffineEtale.sheafEquiv (Spec (.of C)) (ModuleCat.{u} κ)).unitIso.symm
    (sheafToPresheaf _ _ ⋙ (Functor.whiskeringLeft _ _ _).obj (affineBaseChange A C).op)

end Sheaf

end EtaleDuality
