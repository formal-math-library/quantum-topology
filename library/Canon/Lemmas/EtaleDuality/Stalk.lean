import Canon.Lemmas.EtaleDuality.Basic

/-!
# Stalks of étale sheaves

The stalks of an inverse image `f^* F` are stalks of `F`. So a morphism of étale sheaves is an
isomorphism if its inverse images along jointly surjective morphisms are isomorphisms.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme ComplementaryLemmas

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace EtaleDuality

variable (κ : Type u) [CommRing κ] {X Y : Scheme.{u}}

namespace EtaleSheaf

section Stalk

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- The stalk of an étale sheaf at a geometric point. -/
abbrev stalk (s : Spec (.of Ω) ⟶ X) : EtaleSheaf κ X ⥤ ModuleCat.{u} κ :=
  (pointSmallEtale s).sheafFiber

/-- The stalk of an inverse image at a geometric point is the stalk at the image of this point. -/
def pullStalkIso (f : Y ⟶ X) (s : Spec (.of Ω) ⟶ Y) :
    pull κ f ⋙ stalk κ s ≅ stalk κ (s ≫ f) :=
  have := initiallySmall_elements_fiber f s
  let Φ := (pointSmallEtale s).comap f.etaleBaseChange (coverPreserving_etaleBaseChange f)
  let a : pointSmallEtale (s ≫ f) ⟶ Φ := ⟨(fiberPointSmallEtaleIso f s).inv⟩
  let b : Φ ⟶ pointSmallEtale (s ≫ f) := ⟨(fiberPointSmallEtaleIso f s).hom⟩
  have hab : a ≫ b = 𝟙 _ := GrothendieckTopology.Point.hom_ext (Iso.hom_inv_id _)
  have hba : b ≫ a = 𝟙 _ := GrothendieckTopology.Point.hom_ext (Iso.inv_hom_id _)
  ((pointSmallEtale s).sheafFiberComapIso f.etaleBaseChange (coverPreserving_etaleBaseChange f)
    (ModuleCat.{u} κ)).symm ≪≫
    { hom := a.sheafFiber
      inv := b.sheafFiber
      hom_inv_id := by
        rw [← GrothendieckTopology.Point.Hom.sheafFiber_comp, hba]
        exact GrothendieckTopology.Point.Hom.sheafFiber_id _
      inv_hom_id := by
        rw [← GrothendieckTopology.Point.Hom.sheafFiber_comp, hab]
        exact GrothendieckTopology.Point.Hom.sheafFiber_id _ }

end Stalk

/-- A morphism of étale sheaves is an isomorphism if it is one on the stalks. -/
theorem isIso_of_isIso_stalk {F G : EtaleSheaf κ X} (φ : F ⟶ G)
    (h : ∀ {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X),
      IsIso ((stalk κ s).map φ)) : IsIso φ := by
  rw [((isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyReflectIsomorphisms
    (ModuleCat.{u} κ)).isIso_iff]
  rintro ⟨_, ⟨s⟩⟩
  exact h _

/-- If morphisms `Y i ⟶ X` are jointly surjective, then inverse images along them detect
isomorphisms of étale sheaves. -/
theorem jointlyReflectIsomorphisms_pull {I : Type*} {Y : I → Scheme.{u}} (f : ∀ i, Y i ⟶ X)
    (hf : ∀ x, ∃ i, x ∈ Set.range (f i)) :
    JointlyReflectIsomorphisms fun i ↦ pull κ (f i) := by
  choose i y hy using hf
  let s (x : X) : Spec (.of (SeparableClosure ((Y (i x)).residueField (y x)))) ⟶ Y (i x) :=
    (SpecToEquivOfField _ _).2
      ⟨y x, CommRingCat.ofHom (algebraMap ((Y (i x)).residueField (y x)) _)⟩
  have h := (isConservative_pointSmallEtale (fun x ↦ s x ≫ f (i x)) (by
    refine Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 ⟨x, default, ?_⟩
    have h : s x default = y x := by simp [s, SpecToEquivOfField]
    exact congr(f (i x) $h).trans (hy x))).jointlyReflectIsomorphisms (ModuleCat.{u} κ)
  refine ⟨fun {F G} φ _ ↦ ?_⟩
  rw [h.isIso_iff]
  rintro ⟨_, ⟨x⟩⟩
  exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
    (((Functor.mapArrowFunctor _ _).mapIso (pullStalkIso κ (f (i x)) (s x))).app
      (Arrow.mk φ))).1 (inferInstanceAs (IsIso ((stalk κ (s x)).map ((pull κ (f (i x))).map φ))))

end EtaleSheaf

end EtaleDuality
