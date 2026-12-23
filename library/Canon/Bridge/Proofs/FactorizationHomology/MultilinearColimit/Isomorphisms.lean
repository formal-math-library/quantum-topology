/-
What a bicolimit of presentable linear categories classifies, in components.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Bicolimit.Cocone

/-!
# Functors out of a bicolimit and their isomorphisms

For a bicolimit cocone on a diagram of presentable linear categories: every cocone factors
through it, and the isomorphisms between two functors out of the apex are the compatible families
of isomorphisms of their restrictions.

* `FactorizationHomology.Bridge.exists_factor`
* `FactorizationHomology.Bridge.existsUnique_iso_of_restrictions`
-/

open CategoryTheory Limits Bicategory
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open Canon Canon.PresentableLinearCategory

variable {k : Type w} [CommRing k] {J : Type w} [SmallCategory J]
  {F : LocallyDiscrete J ⥤ᵖ PresentableLinearCategory.{w, w, w + 1} k}
  {D E : PresentableLinearCategory.{w, w, w + 1} k} {σ : F ⟶ constPseudofunctor _ D}

/-- A cocone factors through a bicolimit cocone, with isomorphisms that commute with the
isomorphisms at the arrows. -/
theorem exists_factor (hσ : Canon.IsBicolimit σ) (τ : F ⟶ constPseudofunctor _ E) :
    ∃ (φ : D ⟶ E) (e : ∀ i : J, (σ.app ⟨i⟩).functor ⋙ φ.functor ≅ (τ.app ⟨i⟩).functor),
      ∀ {i j : J} (f : i ⟶ j) (X : (F.obj ⟨i⟩).carrier),
        (e j).hom.app ((push F f).obj X) ≫ (natIso τ f).hom.app X =
          φ.functor.map ((natIso σ f).hom.app X) ≫ (e i).hom.app X := by
  have := hσ E
  let e := (coconePostcomp σ E).objObjPreimageIso τ
  refine ⟨_, fun i => (e.hom.as.app ⟨i⟩).iso, fun {i j} f X => ?_⟩
  exact (modification_natIso e.hom f X).trans (congrArg (· ≫ _) (natIso_postcomp σ _ f X))

/-- The components of the modification that an isomorphism of functors out of the apex gives. -/
theorem coconePostcomp_map_app {φ ψ : D ⟶ E} (η : φ ⟶ ψ) (i : J) (X : (F.obj ⟨i⟩).carrier) :
    (((coconePostcomp σ E).map η).as.app ⟨i⟩).iso.hom.app X =
      η.iso.hom.app ((σ.app ⟨i⟩).functor.obj X) :=
  rfl

/-- A compatible family of isomorphisms between the restrictions of two functors out of the
apex of a bicolimit comes from exactly one isomorphism. -/
theorem existsUnique_iso_of_restrictions (hσ : Canon.IsBicolimit σ) {φ ψ : D ⟶ E}
    (c : ∀ i : J, (σ.app ⟨i⟩).functor ⋙ φ.functor ≅ (σ.app ⟨i⟩).functor ⋙ ψ.functor)
    (hc : ∀ {i j : J} (f : i ⟶ j) (X : (F.obj ⟨i⟩).carrier),
      (c j).hom.app ((push F f).obj X) ≫ ψ.functor.map ((natIso σ f).hom.app X) =
        φ.functor.map ((natIso σ f).hom.app X) ≫ (c i).hom.app X) :
    ∃! θ : φ.functor ≅ ψ.functor,
      ∀ (i : J) (X : (F.obj ⟨i⟩).carrier),
        θ.hom.app ((σ.app ⟨i⟩).functor.obj X) = (c i).hom.app X := by
  have := hσ E
  let m : (coconePostcomp σ E).obj φ ≅ (coconePostcomp σ E).obj ψ :=
    coconeIsoOfComponents (σ := σ ≫ constPseudofunctorMap φ) (τ := σ ≫ constPseudofunctorMap ψ) c
      fun {i j} f X => by
        rw [natIso_postcomp, natIso_postcomp]
        exact hc f X
  refine ⟨((coconePostcomp σ E).preimage m.hom).iso, fun i X => ?_, fun θ hθ => ?_⟩
  · rw [← coconePostcomp_map_app, Functor.map_preimage]
    rfl
  · have h : (coconePostcomp σ E).map (isoMk θ).hom = m.hom := by
      ext i X
      exact hθ i.as X
    rw [← h, Functor.preimage_map]
    rfl

end FactorizationHomology.Bridge

end
