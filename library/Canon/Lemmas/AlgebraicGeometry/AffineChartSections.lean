import Canon.DerivedGeometry.DifferentialOperatorSheaf
import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# Functions on affine charts

An open immersion of the spectrum of a ring identifies the ring with the functions on its image;
a map of schemes lying over a map of rings between two charts is that map of rings on functions.

## Main definitions

* `AlgebraicGeometry.chartSections`: the ring of a chart is the ring of functions on its image.
* `AlgebraicGeometry.chartSectionsAlgEquiv`: the same over a base ring.
-/

open CategoryTheory Opposite TopologicalSpace

universe u

noncomputable section

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}} {P Q : CommRingCat.{u}} (c : Spec P ⟶ X) [IsOpenImmersion c]

/-- The ring of a chart is the ring of functions on its image. -/
def chartSections : P ≅ Γ(X, c.opensRange) :=
  (Scheme.ΓSpecIso P).symm ≪≫ IsOpenImmersion.ΓIsoTop c

theorem le_preimage_opensRange : ⊤ ≤ c ⁻¹ᵁ c.opensRange :=
  fun x _ => ⟨x, rfl⟩

theorem chartSections_appLE :
    (chartSections c).hom ≫ c.appLE c.opensRange ⊤ (le_preimage_opensRange c) =
      (Scheme.ΓSpecIso P).inv := by
  have h : (IsOpenImmersion.ΓIsoTop c).hom ≫ c.appLE c.opensRange ⊤ (le_preimage_opensRange c) =
      𝟙 _ := by
    simp only [IsOpenImmersion.ΓIsoTop, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
      Category.assoc, Scheme.Hom.map_appLE]
    exact (c.appIso_inv_appLE _).trans (CategoryTheory.Functor.map_id _ _)
  rw [chartSections, Iso.trans_hom, Category.assoc, h, Category.comp_id, Iso.symm_hom]

/-- A map that takes one chart into another by a map of rings maps its image into the other's. -/
theorem opensRange_le_preimage {c' : Spec Q ⟶ Y} [IsOpenImmersion c'] {f : Y ⟶ X} {θ : P ⟶ Q}
    (h : c' ≫ f = Spec.map θ ≫ c) : c'.opensRange ≤ f ⁻¹ᵁ c.opensRange := by
  rintro _ ⟨x, rfl⟩
  exact ⟨Spec.map θ x, congrArg (fun g : Spec Q ⟶ X => g x) h.symm⟩

/-- A map lying over a map of rings between two charts is that map on functions. -/
theorem chartSections_naturality {c' : Spec Q ⟶ Y} [IsOpenImmersion c'] {f : Y ⟶ X} {θ : P ⟶ Q}
    (h : c' ≫ f = Spec.map θ ≫ c) :
    (chartSections c).hom ≫ f.appLE c.opensRange c'.opensRange (opensRange_le_preimage c h) =
      θ ≫ (chartSections c').hom := by
  have : IsIso (c'.appLE c'.opensRange ⊤ (le_preimage_opensRange c')) := by
    rw [← (Iso.inv_comp_eq _).2 (chartSections_appLE c').symm]
    infer_instance
  rw [← cancel_mono (c'.appLE c'.opensRange ⊤ (le_preimage_opensRange c')), Category.assoc,
    Category.assoc, chartSections_appLE, Scheme.Hom.appLE_comp_appLE,
    Scheme.ΓSpecIso_inv_naturality, ← chartSections_appLE c, Category.assoc]
  congr 1
  simp only [h]
  rw [← Scheme.Hom.appLE_comp_appLE (Spec.map θ) c c.opensRange ⊤ ⊤ (le_preimage_opensRange c)
    le_top]
  congr 1

section Algebra

variable {K : Type u} [CommRing K] {X : Over (Spec (CommRingCat.of K))} {A : Type u} [CommRing A]
  [Algebra K A] (c : Spec (CommRingCat.of A) ⟶ X.left) [IsOpenImmersion c]
  (hc : c ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap K A)))

attribute [local instance] DerivedGeometry.sectionsAlgebra

/-- The algebra of a chart over a base is the algebra of functions on its image. -/
def chartSectionsAlgEquiv : A ≃ₐ[K] Γ(X.left, c.opensRange) :=
  AlgEquiv.ofRingEquiv (f := (chartSections c).commRingCatIsoToRingEquiv) fun a => by
    show ((chartSections c).hom.hom) (algebraMap K A a) = algebraMap K Γ(X.left, c.opensRange) a
    have : IsIso (c.appLE c.opensRange ⊤ (le_preimage_opensRange c)) := by
      rw [← (Iso.inv_comp_eq _).2 (chartSections_appLE c).symm]
      infer_instance
    refine congrFun (congrArg DFunLike.coe (congrArg CommRingCat.Hom.hom ((?_ :
      CommRingCat.ofHom (algebraMap K A) ≫ (chartSections c).hom =
        (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
          X.hom.appLE ⊤ c.opensRange (le_top.trans_eq X.hom.preimage_top.symm))))) a
    rw [← cancel_mono (c.appLE c.opensRange ⊤ (le_preimage_opensRange c)), Category.assoc,
      Category.assoc, chartSections_appLE, Scheme.Hom.appLE_comp_appLE,
      Scheme.ΓSpecIso_inv_naturality]
    congr 1
    simp only [hc]
    exact Scheme.Hom.app_eq_appLE _

theorem chartSectionsAlgEquiv_apply (a : A) :
    chartSectionsAlgEquiv c hc a = (chartSections c).hom a :=
  rfl

end Algebra

end AlgebraicGeometry
