import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.DualityTransport
import Canon.FusionFieldTheory.Proofs.LaxCoslice.LabelCoslice
import Canon.Lemmas.FusionFieldTheory.LaxCoslice.Pairing

/-!
# Objects under a compatible family of units

For objects `U m` over all finite pointed sets, compatible with the maps of labels, the objects
under them are carried along maps of labels.  Over no labels every arrow is tight, and over a
pair of labels objects and arrows are the pairs of their components.

## Main results

* `FusionFieldTheory.UnderUnits.isTight_noLabel`, `isInvertible_hom_noLabel`.
* `FusionFieldTheory.UnderUnits.bijective_pushPair`, `exists_obj_components`.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge MonoidalCategory
  CartesianMonoidalCategory
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.UnderUnits

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}
  {U : ∀ m : SegalGamma, LabelBicat hC m}
  (hU : ∀ {m m' : SegalGamma} (g : m ⟶ m'), (labelMap hC g).obj (U m) = U m')

/-- The functor of a map of labels on the objects under the units. -/
abbrev push {m m' : SegalGamma} (g : m ⟶ m') : BicatCoslice (U m) ⥤ BicatCoslice (U m') :=
  BicatCoslice.map (labelMap hC g) (hU g)

/-- The identity of the unit, as an object under it. -/
abbrev base (m : SegalGamma) : BicatCoslice (U m) :=
  ⟨U m, 𝟙 (U m)⟩

/-- The images of objects compose as the maps of labels do. -/
theorem push_obj_push {m m' m'' : SegalGamma} {g : m ⟶ m'} {g' : m' ⟶ m''} {h : m ⟶ m''}
    (e : g ≫ g' = h) (X : BicatCoslice (U m)) :
    (push hU g').obj ((push hU g).obj X) = (push hU h).obj X :=
  Functor.congr_obj (labelCoslice_map_comp hC e (hU g) (hU g') (hU h)) X

/-- The images of arrows compose as the maps of labels do. -/
theorem push_map_push {m m' m'' : SegalGamma} {g : m ⟶ m'} {g' : m' ⟶ m''} {h : m ⟶ m''}
    (e : g ≫ g' = h) {X Y : BicatCoslice (U m)} (f : X ⟶ Y) :
    (push hU g').map ((push hU g).map f) =
      eqToHom (push_obj_push hU e X) ≫ (push hU h).map f ≫
        eqToHom (push_obj_push hU e Y).symm :=
  labelCoslice_map_map_map hC e (hU g) (hU g') (hU h) f

/-- The identity of labels keeps objects. -/
theorem push_obj_id {m : SegalGamma} (X : BicatCoslice (U m)) : (push hU (𝟙 m)).obj X = X :=
  Functor.congr_obj (labelCoslice_map_id hC (hU (𝟙 m))) X

/-- The identity of labels keeps arrows. -/
theorem push_map_id {m : SegalGamma} {X Y : BicatCoslice (U m)} (f : X ⟶ Y) :
    (push hU (𝟙 m)).map f =
      eqToHom (push_obj_id hU X) ≫ f ≫ eqToHom (push_obj_id hU Y).symm :=
  Functor.congr_hom (labelCoslice_map_id hC (hU (𝟙 m))) f

/-- Over no labels every arrow is tight. -/
theorem isTight_noLabel {X Y : BicatCoslice (U noLabel)} (r : X ⟶ Y) : BicatCoslice.IsTight r := by
  obtain ⟨g, a, rfl⟩ := BicatCoslice.exists_homMk r
  obtain ⟨⟨i⟩, _⟩ := unique_cell_gammaZero hC (X.hom ≫ g) Y.hom
  have ha : a = i.hom := Subsingleton.elim _ _
  exact ⟨g, a, rfl, ha ▸ i.isIso_hom⟩

/-- Over no labels every object has an invertible 1-morphism from the unit. -/
theorem isInvertible_hom_noLabel (X : BicatCoslice (U noLabel)) : IsInvertible X.hom := by
  obtain ⟨f, hf⟩ := exists_invertible_of_π₀_eq (a := U noLabel) (b := X.obj)
    (π₀_eq_of_noLabel _ _)
  exact hf.of_iso (unique_cell_gammaZero hC f X.hom).1.some

/-- An image along a map of labels through none has an invertible 1-morphism from the unit. -/
theorem isInvertible_hom_push {m m' : SegalGamma} {g : m ⟶ m'} {g₁ : m ⟶ noLabel}
    {g₂ : noLabel ⟶ m'} (e : g₁ ≫ g₂ = g) (X : BicatCoslice (U m)) :
    IsInvertible ((push hU g).obj X).hom := by
  rw [← push_obj_push hU e X]
  have h := isInvertible_hom_noLabel ((push hU g₁).obj X)
  generalize (push hU g₁).obj X = Y at h
  have key : ∀ (o : LabelBicat hC m') (ho : (labelMap hC g₂).obj (U noLabel) = o),
      IsInvertible ((BicatCoslice.map (labelMap hC g₂) ho).obj Y).hom := by
    rintro o rfl
    exact BicatCoslice.isInvertible_map (labelMap hC g₂) h
  exact key _ (hU g₂)

/-- Images along a map of labels through none are tight. -/
theorem isTight_push {m m' : SegalGamma} {g : m ⟶ m'} {g₁ : m ⟶ noLabel}
    {g₂ : noLabel ⟶ m'} (e : g₁ ≫ g₂ = g) {X Y : BicatCoslice (U m)} (r : X ⟶ Y) :
    BicatCoslice.IsTight ((push hU g).map r) := by
  have h : (push hU g).map r = eqToHom (push_obj_push hU e X).symm ≫
      (push hU g₂).map ((push hU g₁).map r) ≫ eqToHom (push_obj_push hU e Y) := by
    rw [push_map_push hU e r]
    simp
  rw [h]
  exact (BicatCoslice.isTight_eqToHom _).comp
    (((isTight_noLabel _).map _ _).comp (BicatCoslice.isTight_eqToHom _))

variable {k k₁ k₂ : SegalGamma} {g₁ : k ⟶ k₁} {g₂ : k ⟶ k₂}
  (hg : ∀ a b, IsWeakEquivalence (lift (((cellsMap 1 (C.map g₁)).app a).app b)
    (((cellsMap 1 (C.map g₂)).app a).app b)))

include hg in
/-- Two maps of labels exhibiting pairs are an equivalence on 1-morphisms. -/
theorem isEquivalence_pairMapFunctor (x y : LabelBicat hC k) :
    (BicatCoslice.pairMapFunctor (labelMap hC g₁) (labelMap hC g₂) x y).IsEquivalence :=
  isEquivalence_mapFunctor_pairing hC g₁ g₂ hg x y

include hg in
/-- The arrows between objects over a pair of labels are the pairs of their components. -/
theorem bijective_pushPair (X Y : BicatCoslice (U k)) : Function.Bijective fun r : X ⟶ Y ↦
    ((push hU g₁).map r, (push hU g₂).map r) :=
  BicatCoslice.bijective_map_pair _ _ (isEquivalence_pairMapFunctor hg) (hU g₁) (hU g₂)

include hg in
/-- An arrow over a pair of labels with tight components is tight. -/
theorem isTight_of_components {X Y : BicatCoslice (U k)} {r : X ⟶ Y}
    (h₁ : BicatCoslice.IsTight ((push hU g₁).map r))
    (h₂ : BicatCoslice.IsTight ((push hU g₂).map r)) : BicatCoslice.IsTight r :=
  BicatCoslice.isTight_of_isTight_map _ _ (isEquivalence_pairMapFunctor hg) (hU g₁) (hU g₂) h₁ h₂

include hg in
/-- There is an object over a pair of labels with components joined to any two objects by strong
arrows. -/
theorem exists_obj_components (X₁ : BicatCoslice (U k₁)) (X₂ : BicatCoslice (U k₂)) :
    ∃ (P : BicatCoslice (U k)) (r₁ : (push hU g₁).obj P ⟶ X₁) (r₂ : (push hU g₂).obj P ⟶ X₂),
      BicatCoslice.IsStrong r₁ ∧ BicatCoslice.IsStrong r₂ := by
  obtain ⟨p, hp₁, hp₂⟩ := exists_components (cellsMap 1 (C.map g₁)) (cellsMap 1 (C.map g₂)) hg
    X₁.obj.mark X₂.obj.mark
  obtain ⟨j₁, h₁⟩ := exists_invertible_of_π₀_eq (a := (labelMap hC g₁).obj ⟨p⟩) (b := X₁.obj) hp₁
  obtain ⟨j₂, h₂⟩ := exists_invertible_of_π₀_eq (a := (labelMap hC g₂).obj ⟨p⟩) (b := X₂.obj) hp₂
  obtain ⟨P, -, r₁, r₂, hr⟩ := BicatCoslice.exists_obj_pair (labelMap hC g₁) (labelMap hC g₂)
    (isEquivalence_pairMapFunctor hg) (hU g₁) (hU g₂) X₁ X₂ h₁ h₂
  exact ⟨P, r₁, r₂, hr⟩

end FusionFieldTheory.UnderUnits
