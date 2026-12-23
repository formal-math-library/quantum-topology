import Canon.Algebra.Homology.MapsQuasiIsos
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Functors on complexes that descend to derived categories

A functor between categories of cochain complexes that preserves quasi-isomorphisms induces a
functor between derived categories.  If it commutes with shifts and carries the triangle of a
map to the triangle of the image, the induced functor is triangulated.  Natural transformations,
identities and composites descend as well, compatibly with the shifts.

## Main definitions

* `CochainComplex.MapsConeTriangles`: triangles of maps go to triangles of the images.
* `CochainComplex.descend`: the functor between derived categories, with `descendFactors`.
* `CochainComplex.descendNatTrans`, `descendNatIso`, `descendIsoOfQuasiIso`, `descendId`,
  `descendComp`.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Limits Pretriangulated

noncomputable section

namespace CochainComplex

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] {D : Type u₂} [Category.{v₂} D] [Abelian D]
  {E : Type u₃} [Category.{v₃} E] [Abelian E]

/-- A functor of complexes that commutes with shifts carries the triangle of every map to the
triangle of the image. -/
class MapsConeTriangles (F : CochainComplex C ℤ ⥤ CochainComplex D ℤ) [F.CommShift ℤ] : Prop where
  nonempty_iso {K L : CochainComplex C ℤ} (φ : K ⟶ L) :
    Nonempty (F.mapTriangle.obj (mappingCone.triangle φ) ≅ mappingCone.triangle (F.map φ))

variable (F : CochainComplex C ℤ ⥤ CochainComplex D ℤ)
  (G : CochainComplex D ℤ ⥤ CochainComplex E ℤ)

instance : MapsQuasiIsos (𝟭 (CochainComplex C ℤ)) := ⟨fun _ h ↦ h⟩

instance [MapsQuasiIsos F] [MapsQuasiIsos G] : MapsQuasiIsos (F ⋙ G) :=
  ⟨fun f _ ↦ by
    have := MapsQuasiIsos.quasiIso_map (F := F) f
    exact MapsQuasiIsos.quasiIso_map (F := G) (F.map f)⟩

instance : MapsConeTriangles (𝟭 (CochainComplex C ℤ)) :=
  ⟨fun _ ↦ ⟨(Functor.mapTriangleIdIso _).app _⟩⟩

instance [F.CommShift ℤ] [G.CommShift ℤ] [MapsConeTriangles F] [MapsConeTriangles G] :
    MapsConeTriangles (F ⋙ G) :=
  ⟨fun φ ↦ ⟨(Functor.mapTriangleCompIso F G).app _ ≪≫
    G.mapTriangle.mapIso (MapsConeTriangles.nonempty_iso φ).some ≪≫
    (MapsConeTriangles.nonempty_iso (F := G) (F.map φ)).some⟩⟩

lemma inverts_comp_Q [HasDerivedCategory.{w₂} D] [MapsQuasiIsos F] :
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)).IsInvertedBy
      (F ⋙ DerivedCategory.Q) := fun K L f hf ↦ by
  have : QuasiIso f := (HomologicalComplex.mem_quasiIso_iff f).1 hf
  have := MapsQuasiIsos.quasiIso_map (F := F) f
  exact inferInstanceAs (IsIso (DerivedCategory.Q.map (F.map f)))

instance (H : C ⥤ D) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H] :
    MapsQuasiIsos (H.mapHomologicalComplex (ComplexShape.up ℤ)) :=
  ⟨fun f _ ↦ inferInstanceAs (QuasiIso ((H.mapHomologicalComplex (ComplexShape.up ℤ)).map f))⟩

instance (H : C ⥤ D) [H.Additive] :
    MapsConeTriangles (H.mapHomologicalComplex (ComplexShape.up ℤ)) :=
  ⟨fun φ ↦ ⟨mappingCone.mapTriangleIso φ H⟩⟩

variable [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} D] [HasDerivedCategory.{w₃} E]
  [MapsQuasiIsos F] [MapsQuasiIsos G]

/-- **The functor between derived categories induced by a functor of complexes.** -/
def descend : DerivedCategory C ⥤ DerivedCategory D :=
  Localization.lift (F ⋙ DerivedCategory.Q) (inverts_comp_Q F) DerivedCategory.Q

/-- The induced functor is induced by the functor of complexes. -/
def descendFactors : DerivedCategory.Q ⋙ descend F ≅ F ⋙ DerivedCategory.Q :=
  Localization.fac _ _ _

instance : Localization.Lifting DerivedCategory.Q
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
    (F ⋙ DerivedCategory.Q) (descend F) :=
  ⟨descendFactors F⟩

section CommShift

variable [F.CommShift ℤ] [G.CommShift ℤ]

instance : (descend F).CommShift ℤ :=
  Functor.commShiftOfLocalization DerivedCategory.Q
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) ℤ (F ⋙ DerivedCategory.Q) (descend F)

instance : NatTrans.CommShift (descendFactors F).hom ℤ :=
  inferInstanceAs (NatTrans.CommShift (Localization.Lifting.iso DerivedCategory.Q
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) (F ⋙ DerivedCategory.Q)
    (descend F)).hom ℤ)

/-- **The induced functor is triangulated.** -/
instance [MapsConeTriangles F] : (descend F).IsTriangulated where
  map_distinguished T hT := by
    obtain ⟨X, Y, f, ⟨e⟩⟩ := (DerivedCategory.mem_distTriang_iff T).1 hT
    refine isomorphic_distinguished _
      (DerivedCategory.mappingCone_triangle_distinguished (F.map f)) _ ?_
    exact (descend F).mapTriangle.mapIso e ≪≫
      (Functor.mapTriangleCompIso DerivedCategory.Q (descend F)).symm.app _ ≪≫
      (Functor.mapTriangleIso (descendFactors F)).app _ ≪≫
      (Functor.mapTriangleCompIso F DerivedCategory.Q).app _ ≪≫
      DerivedCategory.Q.mapTriangle.mapIso (MapsConeTriangles.nonempty_iso f).some

omit [MapsQuasiIsos F] [MapsQuasiIsos G] [F.CommShift ℤ] [G.CommShift ℤ] in
/-- A transformation out of a derived category commutes with shifts if it does on complexes. -/
lemma commShift_of_whiskerLeft_Q {A : Type*} [Category A] [HasShift A ℤ]
    {F₁ F₂ : DerivedCategory C ⥤ A} [F₁.CommShift ℤ] [F₂.CommShift ℤ] (τ : F₁ ⟶ F₂)
    (h : NatTrans.CommShift (Functor.whiskerLeft DerivedCategory.Q τ) ℤ) :
    NatTrans.CommShift τ ℤ := by
  refine ⟨fun a ↦ ?_⟩
  apply Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
  intro X
  have h' := NatTrans.shift_app_comm (Functor.whiskerLeft DerivedCategory.Q τ) a X
  rw [← cancel_epi (F₁.map ((DerivedCategory.Q.commShiftIso a).hom.app X))]
  simpa [Functor.commShiftIso_comp_hom_app] using h'

end CommShift

/-- The transformation of derived functors induced by a transformation of functors of complexes. -/
def descendNatTrans {F F' : CochainComplex C ℤ ⥤ CochainComplex D ℤ} [MapsQuasiIsos F]
    [MapsQuasiIsos F'] (τ : F ⟶ F') : descend F ⟶ descend F' :=
  Localization.liftNatTrans DerivedCategory.Q (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
    (F ⋙ DerivedCategory.Q) (F' ⋙ DerivedCategory.Q) _ _ (Functor.whiskerRight τ _)

lemma descendNatTrans_app {F F' : CochainComplex C ℤ ⥤ CochainComplex D ℤ} [MapsQuasiIsos F]
    [MapsQuasiIsos F'] (τ : F ⟶ F') (K : CochainComplex C ℤ) :
    (descendNatTrans τ).app (DerivedCategory.Q.obj K) =
      (descendFactors F).hom.app K ≫ DerivedCategory.Q.map (τ.app K) ≫
        (descendFactors F').inv.app K :=
  Localization.liftNatTrans_app ..

/-- Isomorphic functors of complexes induce isomorphic derived functors. -/
def descendNatIso {F F' : CochainComplex C ℤ ⥤ CochainComplex D ℤ} [MapsQuasiIsos F]
    [MapsQuasiIsos F'] (e : F ≅ F') : descend F ≅ descend F' :=
  Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
    (F ⋙ DerivedCategory.Q) (F' ⋙ DerivedCategory.Q) _ _ (Functor.isoWhiskerRight e _)

instance {F F' : CochainComplex C ℤ ⥤ CochainComplex D ℤ} [F.CommShift ℤ] [F'.CommShift ℤ]
    [MapsQuasiIsos F] [MapsQuasiIsos F'] (τ : F ⟶ F') [NatTrans.CommShift τ ℤ] :
    NatTrans.CommShift (descendNatTrans τ) ℤ := by
  apply commShift_of_whiskerLeft_Q
  rw [show Functor.whiskerLeft DerivedCategory.Q (descendNatTrans τ) =
    (descendFactors F).hom ≫ Functor.whiskerRight τ DerivedCategory.Q ≫
      (descendFactors F').inv from by ext K; exact descendNatTrans_app τ K]
  infer_instance

instance {F F' : CochainComplex C ℤ ⥤ CochainComplex D ℤ} [F.CommShift ℤ] [F'.CommShift ℤ]
    [MapsQuasiIsos F] [MapsQuasiIsos F'] (e : F ≅ F') [NatTrans.CommShift e.hom ℤ] :
    NatTrans.CommShift (descendNatIso e).hom ℤ :=
  inferInstanceAs (NatTrans.CommShift (descendNatTrans e.hom) ℤ)

/-- A transformation that is a quasi-isomorphism on every complex induces an isomorphism. -/
lemma isIso_descendNatTrans {F F' : CochainComplex C ℤ ⥤ CochainComplex D ℤ} [MapsQuasiIsos F]
    [MapsQuasiIsos F'] (τ : F ⟶ F') (h : ∀ K, QuasiIso (τ.app K)) : IsIso (descendNatTrans τ) := by
  have : ∀ X, IsIso ((descendNatTrans τ).app X) := fun X ↦ by
    have h' : IsIso ((descendNatTrans τ).app
        (DerivedCategory.Q.obj (DerivedCategory.Q.objPreimage X))) := by
      have := h (DerivedCategory.Q.objPreimage X)
      rw [descendNatTrans_app]
      infer_instance
    exact (NatTrans.isIso_app_iff_of_iso (descendNatTrans τ)
      (DerivedCategory.Q.objObjPreimageIso X)).1 h'
  exact NatIso.isIso_of_isIso_app _

/-- Functors of complexes related by a natural quasi-isomorphism induce isomorphic functors. -/
def descendIsoOfQuasiIso {F F' : CochainComplex C ℤ ⥤ CochainComplex D ℤ} [MapsQuasiIsos F]
    [MapsQuasiIsos F'] (τ : F ⟶ F') (h : ∀ K, QuasiIso (τ.app K)) : descend F ≅ descend F' :=
  have := isIso_descendNatTrans τ h
  asIso (descendNatTrans τ)

instance {F F' : CochainComplex C ℤ ⥤ CochainComplex D ℤ} [F.CommShift ℤ] [F'.CommShift ℤ]
    [MapsQuasiIsos F] [MapsQuasiIsos F'] (τ : F ⟶ F') [NatTrans.CommShift τ ℤ]
    (h : ∀ K, QuasiIso (τ.app K)) : NatTrans.CommShift (descendIsoOfQuasiIso τ h).hom ℤ :=
  inferInstanceAs (NatTrans.CommShift (descendNatTrans τ) ℤ)

/-- The identity induces the identity. -/
def descendId : descend (𝟭 (CochainComplex C ℤ)) ≅ 𝟭 (DerivedCategory C) :=
  letI : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
      (𝟭 (CochainComplex C ℤ) ⋙ DerivedCategory.Q) (𝟭 (DerivedCategory C)) :=
    ⟨Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm⟩
  Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
    (𝟭 (CochainComplex C ℤ) ⋙ DerivedCategory.Q) (𝟭 (CochainComplex C ℤ) ⋙ DerivedCategory.Q)
    _ _ (Iso.refl _)

lemma descendId_hom_app (K : CochainComplex C ℤ) :
    (descendId (C := C)).hom.app (DerivedCategory.Q.obj K) =
      (descendFactors (𝟭 (CochainComplex C ℤ))).hom.app K := by
  simp [descendId, Localization.Lifting.iso]

instance : NatTrans.CommShift (descendId (C := C)).hom ℤ := by
  apply commShift_of_whiskerLeft_Q
  rw [show Functor.whiskerLeft DerivedCategory.Q (descendId (C := C)).hom =
    (descendFactors (𝟭 (CochainComplex C ℤ))).hom ≫ (Functor.leftUnitor _).hom ≫
      (Functor.rightUnitor _).inv from by ext K; simp [descendId_hom_app]]
  infer_instance

/-- The composite of two functors induces the composite. -/
def descendComp : descend (F ⋙ G) ≅ descend F ⋙ descend G :=
  letI : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
      ((F ⋙ G) ⋙ DerivedCategory.Q) (descend F ⋙ descend G) :=
    ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (descendFactors F) _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (descendFactors G) ≪≫
      (Functor.associator _ _ _).symm⟩
  Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
    ((F ⋙ G) ⋙ DerivedCategory.Q) ((F ⋙ G) ⋙ DerivedCategory.Q) _ _ (Iso.refl _)

lemma descendComp_hom_app (K : CochainComplex C ℤ) :
    (descendComp F G).hom.app (DerivedCategory.Q.obj K) =
      (descendFactors (F ⋙ G)).hom.app K ≫ (descendFactors G).inv.app (F.obj K) ≫
        (descend G).map ((descendFactors F).inv.app K) := by
  simp [descendComp, Localization.Lifting.iso]

instance [F.CommShift ℤ] [G.CommShift ℤ] : NatTrans.CommShift (descendComp F G).hom ℤ := by
  apply commShift_of_whiskerLeft_Q
  rw [show Functor.whiskerLeft DerivedCategory.Q (descendComp F G).hom =
    (descendFactors (F ⋙ G)).hom ≫ (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft F (descendFactors G).inv ≫ (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (descendFactors F).inv (descend G) ≫ (Functor.associator _ _ _).hom
    from by ext K; simp [descendComp_hom_app]]
  infer_instance

end CochainComplex
