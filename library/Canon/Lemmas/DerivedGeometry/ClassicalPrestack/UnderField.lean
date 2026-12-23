import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.RestrictFieldMap
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Inverses

/-!
# Prestacks over an algebra, seen over the base ring

Let `K` be an algebra over `k`.  A prestack in groupoids on `K`-algebras gives one on `k`-algebras,
its composite with the spectrum of `K`: a point of it over a `k`-algebra is a structure of a
`K`-algebra and a point over this `K`-algebra.

## Main definitions

* `DerivedGeometry.ClassicalPrestack.underField k Y`: the prestack `Y` seen over `k`.
* `DerivedGeometry.ClassicalPrestack.underFieldMap k F`: the same for a morphism.
-/

universe u

open CategoryTheory CommAlgCat
open SatakeTheory (IsPointEquivalence)

noncomputable section

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {K : Type u} [CommRing K] [Algebra k K]

/-- A map of `k`-algebras out of a `K`-algebra is one of `K`-algebras for the scalars that it
transports. -/
def homOfScalars {A : CommAlgCat.{u} K} {S : CommAlgCat.{u} k}
    (f : (restrictScalarsAlgebraMap k K).obj A ⟶ S) : A ⟶ ofScalars (f.hom.comp (scalarsOf k A)) :=
  letI := (f.hom.comp (scalarsOf k A)).toRingHom.toAlgebra
  CommAlgCat.ofHom { f.hom.toRingHom with commutes' := fun _ => rfl }

theorem map_homOfScalars {A : CommAlgCat.{u} K} {S : CommAlgCat.{u} k}
    (f : (restrictScalarsAlgebraMap k K).obj A ⟶ S) :
    (restrictScalarsAlgebraMap k K).map (homOfScalars f) =
      f ≫ eqToHom (eq_restrictScalars_ofScalars (f.hom.comp (scalarsOf k A))) := by
  ext x
  exact (eqToHom_restrictScalars_ofScalars_apply (f.hom.comp (scalarsOf k A)) (f.hom x)).symm

/-- A map of `k`-algebras between `K`-algebras that respects the scalars. -/
theorem exists_restrictScalars_map_eq {A B : CommAlgCat.{u} K}
    (g : (restrictScalarsAlgebraMap k K).obj A ⟶ (restrictScalarsAlgebraMap k K).obj B)
    (h : g.hom.comp (scalarsOf k A) = scalarsOf k B) :
    ∃ g' : A ⟶ B, (restrictScalarsAlgebraMap k K).map g' = g :=
  ⟨CommAlgCat.ofHom { g.hom.toRingHom with commutes' := fun x => DFunLike.congr_fun h x }, rfl⟩

instance : (restrictScalarsAlgebraMap k K).Faithful where
  map_injective h := by
    ext x
    exact DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom h) x

variable {Y Y' : ClassicalPrestack K}

/-- A morphism over an identity of `K`-algebras lies over one of `k`-algebras. -/
theorem isHomLift_id_restrictScalars {a b : Y.obj} {φ : a ⟶ b} {A : CommAlgCat.{u} K}
    (h : Y.p.IsHomLift (𝟙 A) φ) : (Y.p ⋙ restrictScalarsAlgebraMap k K).IsHomLift
      (𝟙 ((restrictScalarsAlgebraMap k K).obj A)) φ := by
  refine IsHomLift.of_fac' _ _ _
    (congrArg (restrictScalarsAlgebraMap k K).obj (IsHomLift.domain_eq Y.p (𝟙 A) φ))
    (congrArg (restrictScalarsAlgebraMap k K).obj (IsHomLift.codomain_eq Y.p (𝟙 A) φ)) ?_
  rw [Functor.comp_map, IsHomLift.fac' Y.p (𝟙 A) φ]
  simp [eqToHom_map]

theorem exists_isHomLift_restrictScalars (a : Y.obj) {S : CommAlgCat.{u} k}
    (f : (restrictScalarsAlgebraMap k K).obj (Y.p.obj a) ⟶ S) :
    ∃ (b : Y.obj) (φ : a ⟶ b), (Y.p ⋙ restrictScalarsAlgebraMap k K).IsHomLift f φ := by
  obtain ⟨b, φ, hφ⟩ := Y.exists_lift a (homOfScalars f)
  have hb := IsHomLift.codomain_eq Y.p (homOfScalars f) φ
  refine ⟨b, φ, IsHomLift.of_fac' _ _ _ rfl ((congrArg _ hb).trans
    (eq_restrictScalars_ofScalars (f.hom.comp (scalarsOf k _))).symm) ?_⟩
  rw [Functor.comp_map, IsHomLift.fac' Y.p (homOfScalars f) φ]
  simp [eqToHom_map, map_homOfScalars]

theorem existsUnique_hom_restrictScalars {a b c : Y.obj} (φ : a ⟶ b)
    (g : (restrictScalarsAlgebraMap k K).obj (Y.p.obj b) ⟶
      (restrictScalarsAlgebraMap k K).obj (Y.p.obj c)) (φ' : a ⟶ c)
    (h : (restrictScalarsAlgebraMap k K).map (Y.p.map φ') =
      (restrictScalarsAlgebraMap k K).map (Y.p.map φ) ≫ g) :
    ∃! χ : b ⟶ c, (restrictScalarsAlgebraMap k K).map (Y.p.map χ) = g ∧ φ ≫ χ = φ' := by
  obtain ⟨g, rfl⟩ := exists_restrictScalars_map_eq g (by
    rw [← map_comp_scalarsOf (Y.p.map φ), ← map_comp_scalarsOf (Y.p.map φ'), h]
    rfl)
  rw [← Functor.map_comp] at h
  have h' := (restrictScalarsAlgebraMap k K).map_injective h
  have : Y.p.IsHomLift (Y.p.map φ ≫ g) φ' := h' ▸ IsHomLift.map Y.p φ'
  have := Y.isStronglyCocartesian φ
  obtain ⟨χ, ⟨hχ, hc⟩, hu⟩ := Functor.IsStronglyCocartesian.universal_property Y.p
    (Y.p.map φ) φ g _ rfl φ'
  refine ⟨χ, ⟨congrArg _ (IsHomLift.eq_of_isHomLift Y.p g χ).symm, hc⟩, fun χ' ⟨hχ', hc'⟩ =>
    hu χ' ⟨?_, hc'⟩⟩
  exact (restrictScalarsAlgebraMap k K).map_injective hχ' ▸ IsHomLift.map Y.p χ'

variable (k) in
/-- **A prestack on `K`-algebras, seen over `k`**. -/
def underField (Y : ClassicalPrestack K) : ClassicalPrestack k where
  toBasedCategory := BasedCategory.ofFunctor (Y.p ⋙ restrictScalarsAlgebraMap k K)
  exists_lift a _ f := exists_isHomLift_restrictScalars a f
  isStronglyCocartesian φ := isStronglyCocartesian_of_unique _ φ fun g φ' h =>
    existsUnique_hom_restrictScalars φ g φ' h

variable (k) in
/-- A morphism of prestacks on `K`-algebras, seen over `k`. -/
def underFieldMap (F : Y.toBasedCategory ⥤ᵇ Y'.toBasedCategory) :
    (Y.underField k).toBasedCategory ⥤ᵇ (Y'.underField k).toBasedCategory where
  toFunctor := F.toFunctor
  w := congrArg (· ⋙ restrictScalarsAlgebraMap k K) F.w

/-- An equivalence of prestacks on `K`-algebras is one over `k`. -/
theorem isPointEquivalence_underFieldMap {F : Y.toBasedCategory ⥤ᵇ Y'.toBasedCategory}
    (h : IsPointEquivalence F) : IsPointEquivalence (underFieldMap k F) :=
  ⟨h.1, fun y => by
    obtain ⟨x, φ, hφ⟩ := h.2 y
    exact ⟨x, φ, isHomLift_id_restrictScalars hφ⟩⟩

end DerivedGeometry.ClassicalPrestack

end
