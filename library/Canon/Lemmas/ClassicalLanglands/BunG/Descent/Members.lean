/-
The sieve on `C × S` of a sieve on a test scheme `S`.
-/
import Canon.Lemmas.AlgebraicGeometry.EffectiveDescent.Morphisms
import Mathlib.AlgebraicGeometry.Sites.Etale

/-!
# Covering sieves of products with a test scheme

A sieve `R` on a test scheme `S` gives the sieve on `C × S` of the maps whose composite to `S`
lies in `R`; it is covering for the fppf topology when `R` is.

## Main results

* `ClassicalLanglands.Bun.productSieve`, `ClassicalLanglands.Bun.productSieve_mem`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry
open AlgebraicGeometry.SieveDescent

namespace ClassicalLanglands.Bun

variable {B : Scheme.{u}} (C : Over B) {S : Over B} (R : Sieve S)

/-- The sieve on `C × S` of the maps whose composite to `S` lies in `R`. -/
def productSieve : Sieve (C ⊗ S).left :=
  Sieve.overEquiv (C ⊗ S) (R.pullback (snd C S))

/-- The étale topology is coarser than the fppf topology. -/
theorem etaleTopology_le_fppfTopology :
    Scheme.etaleTopology.{u} ≤ Scheme.fppfTopology.{u} :=
  Precoverage.toGrothendieck_mono (Scheme.precoverage_mono fun _ _ f (_ : Etale f) ↦
    ⟨(inferInstance : Flat f), (inferInstance : LocallyOfFinitePresentation f)⟩)

variable {R}

/-- The sieve on `C × S` of a covering sieve is covering. -/
theorem productSieve_mem (hR : R ∈ (Scheme.fppfTopology.over B) S) :
    productSieve C R ∈ Scheme.fppfTopology (C ⊗ S).left :=
  (Scheme.fppfTopology.over B).pullback_stable (snd C S) hR

variable {C}

/-- The member of `R` below a member of its sieve on `C × S`. -/
theorem memberι_snd_mem (i : (productSieve C R).arrows.category) :
    R (memberι i ≫ snd C S) :=
  (Sieve.overEquiv_iff _ _).1 i.property

/-- A member of the sieve of `R` on `C × S`, mapped to `C` times itself. -/
def memberSection (i : (productSieve C R).arrows.category) : member i ⟶ C ⊗ member i :=
  lift (memberι i ≫ fst C S) (𝟙 _)

/-- The section followed by the map to `C × S` is the inclusion of the member. -/
@[reassoc]
theorem memberSection_memberι (i : (productSieve C R).arrows.category) :
    memberSection i ≫ C ◁ (memberι i ≫ snd C S) = memberι i := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [memberSection]

/-- The sections are compatible with maps of members. -/
@[reassoc]
theorem memberMap_memberSection {i j : (productSieve C R).arrows.category} (u : i ⟶ j) :
    memberMap u ≫ memberSection j = memberSection i ≫ C ◁ memberMap u := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [memberSection, reassoc_of% memberMap_memberι u]

/-- A map `f : U ⟶ S` of `R` gives the member `C × U` of the sieve on `C × S`. -/
theorem whiskerLeft_mem {U : Over B} {f : U ⟶ S} (hf : R f) :
    productSieve C R (C ◁ f).left := by
  refine (Sieve.overEquiv_iff _ _).2 ?_
  let e : Over.mk ((C ◁ f).left ≫ (C ⊗ S).hom) ⟶ C ⊗ U :=
    Over.homMk (𝟙 _) ((Category.id_comp _).trans (Over.w (C ◁ f)).symm)
  have he : (Over.homMk (C ◁ f).left : Over.mk ((C ◁ f).left ≫ (C ⊗ S).hom) ⟶ C ⊗ S) =
      e ≫ C ◁ f := Over.OverMorphism.ext (Category.id_comp _).symm
  show R (_ ≫ snd C S)
  rw [he, Category.assoc, whiskerLeft_snd, ← Category.assoc]
  exact R.downward_closed hf _

/-- The member `C × U` as a scheme over the base. -/
def productIso {U : Over B} {f : U ⟶ S} (hf : R f) :
    C ⊗ U ≅ member (obj (R := productSieve C R) (C ◁ f).left (whiskerLeft_mem hf)) :=
  Over.isoMk (Iso.refl _) ((Category.id_comp _).trans (Over.w (C ◁ f)))

/-- The identification is compatible with the maps to `C × S`. -/
@[reassoc]
theorem productIso_hom_memberι {U : Over B} {f : U ⟶ S} (hf : R f) :
    (productIso (C := C) hf).hom ≫ memberι _ = C ◁ f :=
  Over.OverMorphism.ext (Category.id_comp _)

/-- The section of the member `C × U`, projected to `C × U`, is the identification. -/
@[reassoc]
theorem memberSection_productIso_inv_snd {U : Over B} {f : U ⟶ S} (hf : R f) :
    memberSection (obj (R := productSieve C R) (C ◁ f).left (whiskerLeft_mem hf)) ≫
      C ◁ ((productIso (C := C) hf).inv ≫ snd C U) = (productIso hf).inv := by
  rw [← cancel_epi (productIso (C := C) hf).hom, Iso.hom_inv_id]
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, whiskerLeft_fst, memberSection, lift_fst, Category.id_comp]
    rw [productIso_hom_memberι_assoc, whiskerLeft_fst]
  · simp [memberSection]

end ClassicalLanglands.Bun
