import Canon.DerivedGeometry.CrystalComparison
import Canon.DerivedGeometry.SmoothVarieties
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.InverseImageTensor.CoCartesianMaps

/-!
# Inverse images and tensor products of complexes of D-modules

On smooth schemes over a field of characteristic zero the complexes of D-modules have inverse images
and tensor products.

## Main results

* `DerivedGeometry.hasInverseImagesAndTensors`.
-/

universe u

noncomputable section

namespace CategoryTheory

variable {T S : Type*} [Category T] [Category S] (p : T ⥤ S) {Q : ObjectProperty T}

/-- Maps of a full subcategory lie over the maps over which they lie in the whole category. -/
theorem ObjectProperty.isHomLift_ι_comp_iff {A B : Q.FullSubcategory} {a b : S} (f : a ⟶ b)
    (φ : A ⟶ B) : (Q.ι ⋙ p).IsHomLift f φ ↔ p.IsHomLift f φ.hom := by
  constructor <;> intro h
  · obtain rfl := IsHomLift.domain_eq (Q.ι ⋙ p) f φ
    obtain rfl := IsHomLift.codomain_eq (Q.ι ⋙ p) f φ
    obtain rfl := IsHomLift.eq_of_isHomLift (Q.ι ⋙ p) f φ
    exact IsHomLift.map p φ.hom
  · obtain rfl := IsHomLift.domain_eq p f φ.hom
    obtain rfl := IsHomLift.codomain_eq p f φ.hom
    obtain rfl := IsHomLift.eq_of_isHomLift p f φ.hom
    exact IsHomLift.map (Q.ι ⋙ p) φ

/-- Strongly coCartesian maps between objects of a full subcategory are so in it. -/
theorem ObjectProperty.isStronglyCocartesian_ι_comp {A B : Q.FullSubcategory} {a b : S} (f : a ⟶ b)
    (φ : A ⟶ B) (hφ : p.IsStronglyCocartesian f φ.hom) :
    (Q.ι ⋙ p).IsStronglyCocartesian f φ where
  toIsHomLift := (isHomLift_ι_comp_iff p f φ).2 hφ.toIsHomLift
  universal_property' {C} g ψ hψ := by
    have := (isHomLift_ι_comp_iff p (f ≫ g) ψ).1 hψ
    obtain ⟨χ, ⟨h₁, h₂⟩, hu⟩ := hφ.universal_property' g ψ.hom
    exact ⟨homMk χ, ⟨(isHomLift_ι_comp_iff p g _).2 h₁, hom_ext _ h₂⟩, fun χ' h =>
      hom_ext _ (hu _ ⟨(isHomLift_ι_comp_iff p g χ').1 h.1, congrArg (·.hom) h.2⟩)⟩

/-- In the full subcategory of all objects no others are strongly coCartesian. -/
theorem ObjectProperty.isStronglyCocartesian_top_ι_comp_iff
    {A B : (⊤ : ObjectProperty T).FullSubcategory} {a b : S} (f : a ⟶ b) (φ : A ⟶ B) :
    ((⊤ : ObjectProperty T).ι ⋙ p).IsStronglyCocartesian f φ ↔
      p.IsStronglyCocartesian f φ.hom := by
  refine ⟨fun hφ => ?_, isStronglyCocartesian_ι_comp p f φ⟩
  refine { toIsHomLift := (isHomLift_ι_comp_iff p f φ).1 hφ.toIsHomLift
           universal_property' := fun {C} g ψ hψ => ?_ }
  let ψ' : A ⟶ ⟨C, trivial⟩ := homMk ψ
  have := (isHomLift_ι_comp_iff p (f ≫ g) ψ').2 hψ
  obtain ⟨χ, ⟨h₁, h₂⟩, hu⟩ := hφ.universal_property' (b' := ⟨C, trivial⟩) g ψ'
  exact ⟨χ.hom, ⟨(isHomLift_ι_comp_iff p g χ).1 h₁, congrArg (·.hom) h₂⟩, fun χ' h =>
    congrArg (·.hom) (hu (homMk χ') ⟨(isHomLift_ι_comp_iff p g _).2 h.1, hom_ext _ h.2⟩)⟩

end CategoryTheory

namespace DerivedGeometry

open AlgebraicGeometry CategoryTheory

/-- The class of all tuples has inverse images and tensor products if the category of tuples has
coCartesian lifts. -/
theorem hasInverseImagesAndTensors_iff {k : Type u} [CommRing k]
    {P : ObjectProperty (Over (Spec (CommRingCat.of k)))} :
    HasInverseImagesAndTensors P ↔ HasCoCartesianLifts (DModuleTuple.proj (P := P)) := by
  refine ⟨fun h A b g => ?_, fun h A b g => ?_⟩
  · obtain ⟨B, φ, hφ⟩ := h ⟨A, trivial⟩ g
    exact ⟨B.obj, φ.hom, (ObjectProperty.isStronglyCocartesian_top_ι_comp_iff _ g φ).1 hφ⟩
  · obtain ⟨B, φ, hφ⟩ := h A.obj g
    exact ⟨⟨B, trivial⟩, ObjectProperty.homMk φ,
      ObjectProperty.isStronglyCocartesian_ι_comp _ g _ hφ⟩

variable {k : Type u} [Field k] [CharZero k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}

/-- Tuples of complexes of D-modules on smooth schemes have coCartesian lifts. -/
theorem DModuleTuple.hasCoCartesianLifts_of_smooth (hP : ∀ X, P X → Smooth X.hom) :
    HasCoCartesianLifts (DModuleTuple.proj (P := P)) := by
  intro A b g
  obtain ⟨L, φ, rfl, hu⟩ := DModuleTuple.exists_lift_isUniversal hP A g
  exact ⟨_, φ, DModuleTuple.isStronglyCocartesian_of_isUniversal hP φ hu⟩

/-- Complexes of D-modules on smooth schemes have inverse images and tensor products. -/
theorem hasInverseImagesAndTensors_of_smooth (hP : ∀ X, P X → Smooth X.hom) :
    HasInverseImagesAndTensors P :=
  hasInverseImagesAndTensors_iff.2 (DModuleTuple.hasCoCartesianLifts_of_smooth hP)

/-- Complexes of D-modules on smooth separated schemes of finite type have inverse images and
tensor products. -/
theorem hasInverseImagesAndTensors :
    HasInverseImagesAndTensors (smoothSeparatedFiniteType k) :=
  hasInverseImagesAndTensors_of_smooth fun _ h => h.1

end DerivedGeometry
