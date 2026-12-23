import Canon.AlgebraicGeometry.Spectral.PDivisibleGroup.Deformation
import Canon.Lemmas.ComplementaryLemmas.Spectral.OrdinaryPDivisible

/-!
# Deformations over an ordinary ring

A deformation of a p-divisible group over a ring spectrum `A` has an ordinary deformation over
`π₀A`. Over an ordinary ring the infinity-category of deformations is the category of ordinary
deformations.

## Main results

* `ComplementaryLemmas.isLocalization_ordinaryDeformation`: p-divisible groups with an identification of
  their restriction along a map of rings.
-/

universe u

open CategoryTheory EInfinityRingSpace Opposite SSet InfinityCat

noncomputable section

namespace ComplementaryLemmas

variable {P : Operad.EInfinityPair.{u}} {p : ℕ} [Fact p.Prime]

section AlongMap

variable {A : EInfinityRingSpace P} (A₀ : A.Pi0Ring) {R₀ : Type u} [CommRing R₀]
  (G₀ : PDivisibleGroupCat (discretePi0 P R₀) p) (ρ : A₀.ring →+* R₀)

/-- Identifications of the restriction to `R₀` of the ordinary p-divisible group with `G₀` are the
same as identifications of the torsion. -/
private def identification (F : (ObjectProperty.FullSubcategory (IsPDivisibleGroup A₀ p))ᵒᵖ) :
    (G₀.obj ≅ CommAlgCat.restrictScalars ρ ⋙ ((ordinaryPart A₀ p).obj F).obj) ≃
      (torsionPresheaf p G₀.obj ≅
        CommAlgCat.restrictScalars ρ ⋙ (familyPoints A₀ p).obj (op F.unop.obj)) :=
  Equiv.ofBijective _ (bijective_torsionIso G₀.property.1
    (fun B => ((ordinaryPart A₀ p).obj F).property.1 ((CommAlgCat.restrictScalars ρ).obj B))
      (Functor.isoWhiskerLeft (CommAlgCat.restrictScalars ρ) ((ordinaryPartIso A₀ p).app F)))

private theorem identification_comp_eq_iff
    {F F' : (ObjectProperty.FullSubcategory (IsPDivisibleGroup A₀ p))ᵒᵖ} (f : F ⟶ F') (a b) :
    (identification A₀ G₀ ρ F a).hom ≫ Functor.whiskerLeft (CommAlgCat.restrictScalars ρ)
        ((familyPoints A₀ p).map f.unop.hom.op) = (identification A₀ G₀ ρ F' b).hom ↔
      a.hom ≫ Functor.whiskerLeft (CommAlgCat.restrictScalars ρ)
        ((ordinaryPart A₀ p).map f).hom = b.hom := by
  refine torsionIso_comp_eq_iff G₀.property.1 ?_ a b
  exact congrArg (Functor.whiskerLeft (CommAlgCat.restrictScalars ρ))
    ((ordinaryPartIso A₀ p).hom.naturality f)

/-- The ordinary deformation over `π₀A` of a deformation over `A`. -/
def ordinaryDeformation :
    DeformationPair ((ObjectProperty.ι (IsPDivisibleGroup A₀ p)).op ⋙ familyPoints A₀ p)
      (torsionPresheaf p G₀.obj) ρ ⥤
        DeformationPair (ObjectProperty.ι (IsClassicalPDivisibleGroup A₀ p)) G₀.obj ρ where
  obj X :=
    let e := (identification A₀ G₀ ρ X.obj.right).symm (@asIso _ _ _ _ X.obj.hom X.property)
    ⟨StructuredArrow.mk (Y := (ordinaryPart A₀ p).obj X.obj.right) e.hom, e.isIso_hom⟩
  map f := ObjectProperty.homMk (StructuredArrow.homMk ((ordinaryPart A₀ p).map f.hom.right)
    ((identification_comp_eq_iff A₀ G₀ ρ _ _ _).1 (by
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact StructuredArrow.w f.hom)))
  map_id _ := ObjectProperty.hom_ext _ (StructuredArrow.hom_ext _ _ ((ordinaryPart A₀ p).map_id _))
  map_comp _ _ := ObjectProperty.hom_ext _
    (StructuredArrow.hom_ext _ _ ((ordinaryPart A₀ p).map_comp _ _))

variable {A₀ G₀ ρ} in
/-- The ordinary deformation is an isomorphism if and only if the map is an equivalence. -/
theorem isIso_map_ordinaryDeformation_iff {X Y} (f : X ⟶ Y) :
    IsIso ((ordinaryDeformation A₀ G₀ ρ).map f) ↔ deformationEquivalences p A₀ G₀ ρ f := by
  refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ (isIso_map_ordinaryPart_iff A₀ p f.hom.right)
  · exact inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ StructuredArrow.proj _ _).map
      ((ordinaryDeformation A₀ G₀ ρ).map f)))
  · have : IsIso ((ObjectProperty.ι _ ⋙ StructuredArrow.proj _ _).map
      ((ordinaryDeformation A₀ G₀ ρ).map f)) := h
    exact isIso_of_reflects_iso _ (ObjectProperty.ι _ ⋙ StructuredArrow.proj _ _)

/-- The functor has a section if this holds without deformations. -/
theorem hasZigzagSection_ordinaryDeformation (h : HasZigzagSection (ordinaryPart A₀ p)) :
    HasZigzagSection (ordinaryDeformation A₀ G₀ ρ) := by
  refine HasZigzagSection.of_isPullback (U := ObjectProperty.ι _ ⋙ StructuredArrow.proj _ _)
    (U' := ObjectProperty.ι _ ⋙ StructuredArrow.proj _ _) (Iso.refl _) h ?_ ?_
  · intro X Y (f : X.obj.right ⟶ Y.obj.right) g e
    have e' : (ordinaryPart A₀ p).map f = g.hom.right :=
      (Category.comp_id _).symm.trans (e.trans (Category.id_comp _))
    have h := (identification_comp_eq_iff A₀ G₀ ρ f _ _).2 (e' ▸ StructuredArrow.w g.hom)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    exact ⟨ObjectProperty.homMk (StructuredArrow.homMk f h),
      ⟨rfl, ObjectProperty.hom_ext _ (StructuredArrow.hom_ext _ _ e')⟩,
      fun k hk => ObjectProperty.hom_ext _ (StructuredArrow.hom_ext _ _ hk.1)⟩
  · intro F Y i
    have := Y.property
    let j : ((ordinaryPart A₀ p).obj F).obj ≅ Y.obj.right.obj := (ObjectProperty.ι _).mapIso i
    let w := Functor.isoWhiskerLeft (CommAlgCat.restrictScalars ρ) j
    let c := identification A₀ G₀ ρ F (asIso Y.obj.hom ≪≫ w.symm)
    let Z : DeformationPair ((ObjectProperty.ι (IsPDivisibleGroup A₀ p)).op ⋙ familyPoints A₀ p)
      (torsionPresheaf p G₀.obj) ρ := ⟨StructuredArrow.mk (Y := F) c.hom, c.isIso_hom⟩
    refine ⟨Z, Iso.refl _, ObjectProperty.isoMk _ (StructuredArrow.isoMk i ?_),
      congrArg (· ≫ i.hom) ((ordinaryPart A₀ p).map_id F)⟩
    have hc : (identification A₀ G₀ ρ F).symm (asIso c.hom) = asIso Y.obj.hom ≪≫ w.symm :=
      (Equiv.symm_apply_eq _).2 (Iso.ext rfl)
    exact (congrArg (fun e => e.hom ≫ w.hom) hc).trans ((Iso.eq_comp_inv w).1 rfl)

end AlongMap

/-- **Over an ordinary ring the infinity-category of deformations is the category of ordinary
deformations.** -/
theorem isLocalization_ordinaryDeformation {k R₀ : Type u} [CommRing k] [CommRing R₀]
    (G₀ : PDivisibleGroupCat (discretePi0 P R₀) p) (ρ : k →+* R₀) :
    IsLocalization (nerveMap (ordinaryDeformation (discretePi0 P k) G₀ ρ))
      {e | deformationEquivalences p (discretePi0 P k) G₀ ρ (e : ComposableArrows _ 1).hom} :=
  (congrArg (IsLocalization _) (Set.ext fun _ => isIso_map_ordinaryDeformation_iff _)).mp
    (hasZigzagSection_ordinaryDeformation (discretePi0 P k) G₀ ρ
      (hasZigzagSection_ordinaryPart P p k)).isLocalization

end ComplementaryLemmas
