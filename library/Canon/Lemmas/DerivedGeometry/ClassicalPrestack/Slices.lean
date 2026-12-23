import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.LeftFibration
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Mathlib.CategoryTheory.EssentialImage

/-!
# Slices of prestacks in groupoids

The morphisms out of a point of a prestack in groupoids are the maps of algebras out of its
algebra.

## Main definitions and results

* `DerivedGeometry.ClassicalPrestack.slice X t`: the equivalence of the two slices.
* `DerivedGeometry.ClassicalPrestack.mem_essImage_of_hom`: the image of a morphism of prestacks
  is closed under pushforward.
-/

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] (X : ClassicalPrestack k)

/-- A morphism out of a point goes to its map of algebras. -/
def slice (t : X.obj) : StructuredArrow t (𝟭 X.obj) ⥤ Under (X.p.obj t) where
  obj s := Under.mk (Y := X.p.obj s.right) (X.p.map (Y := s.right) s.hom)
  map f := Under.homMk (X.p.map f.right)
    ((X.p.map_comp _ _).symm.trans (congrArg X.p.map (StructuredArrow.w f)))
  map_id _ := Under.UnderMorphism.ext (X.p.map_id _)
  map_comp _ _ := Under.UnderMorphism.ext (X.p.map_comp _ _)

/-- The slices of a prestack in groupoids are those of algebras. -/
instance isEquivalence_slice (t : X.obj) : (X.slice t).IsEquivalence where
  faithful := ⟨fun {s s'} f g h => StructuredArrow.ext _ _ <| by
    obtain ⟨χ, -, hu⟩ := existsUnique_factor X (b := s.right) s.hom (c := s'.right) s'.hom
      (X.p.map f.right) ((X.p.map_comp _ _).symm.trans (congrArg X.p.map (StructuredArrow.w f)))
    exact (hu _ ⟨rfl, StructuredArrow.w f⟩).trans (hu _
      ⟨(congrArg (fun m => m.right) h :).symm, StructuredArrow.w g⟩).symm⟩
  full := ⟨fun {s s'} g => by
    obtain ⟨χ, ⟨hχ, hc⟩, -⟩ := existsUnique_factor X (b := s.right) s.hom (c := s'.right) s'.hom
      g.right (Under.w g)
    exact ⟨StructuredArrow.homMk χ hc, Under.UnderMorphism.ext hχ⟩⟩
  essSurj := ⟨fun b => by
    obtain ⟨a, φ, hφ⟩ := X.exists_lift t b.hom
    have ha : X.p.obj a = b.right := IsHomLift.codomain_eq X.p b.hom φ
    refine ⟨StructuredArrow.mk (S := t) (T := 𝟭 X.obj) φ, ⟨Under.isoMk (eqToIso ha) ?_⟩⟩
    change X.p.map φ ≫ eqToHom ha = b.hom
    rw [IsHomLift.fac' X.p b.hom φ]
    simp⟩

variable {X} {Y : ClassicalPrestack k} (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory)

/-- The image of a morphism of prestacks is closed under pushforward. -/
theorem mem_essImage_of_hom {y y' : Y.obj} (m : y ⟶ y') (hy : F.toFunctor.essImage y) :
    F.toFunctor.essImage y' := by
  obtain ⟨x, ⟨e⟩⟩ := hy
  let h : F.obj x ⟶ y' := e.hom ≫ m
  obtain ⟨x', φ, hφ⟩ := X.exists_lift x (eqToHom (F.w_obj x).symm ≫ Y.p.map h)
  have hx' : X.p.obj x' = Y.p.obj y' :=
    IsHomLift.codomain_eq X.p (eqToHom (F.w_obj x).symm ≫ Y.p.map h) φ
  have hF : Y.p.map (F.map φ) ≫ eqToHom ((F.w_obj x').trans hx') = Y.p.map h := by
    have e₁ : Y.p.map (F.map φ) =
        eqToHom (F.w_obj x) ≫ X.p.map φ ≫ eqToHom (F.w_obj x').symm :=
      Functor.congr_hom F.w φ
    rw [e₁, IsHomLift.fac' X.p (eqToHom (F.w_obj x).symm ≫ Y.p.map h) φ]
    simp
  obtain ⟨χ, ⟨hχ, -⟩, -⟩ := existsUnique_factor Y (F.map φ) h
    (eqToHom ((F.w_obj x').trans hx')) hF
  have : IsIso (Y.p.map χ) := hχ ▸ inferInstance
  have := Y.isStronglyCocartesian χ
  have : IsIso χ := Functor.IsStronglyCocartesian.isIso_of_base_isIso Y.p (Y.p.map χ) χ
  exact ⟨x', ⟨asIso χ⟩⟩

end DerivedGeometry.ClassicalPrestack
