import Canon.DerivedGeometry.DeRham
import Canon.Lemmas.InfinityCat.ColimitSkeleta.Gluing
import Canon.Lemmas.InfinityCat.PresentableTensor.InitialPullback
import Canon.Lemmas.InfinityCat.Slice

/-!
# Calculus of affine morphisms

A map is affine exactly when every left fibration with a strongly initial vertex over its target
pulls back along it to one with a strongly initial vertex.  So affine morphisms compose, are
stable under base change along left fibrations, and are detected after such a base change.

## Main results

* `DerivedGeometry.exists_isStronglyInitial_pullback_iff`: initial vertices of base changes.
* `DerivedGeometry.IsAffineMorphism.comp`: composition.
* `DerivedGeometry.IsAffineMorphism.of_isPullback`: base change along left fibrations.
* `DerivedGeometry.isAffineMorphism_of_forall_lift`: descent along left fibrations.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

variable {C D : SSet.{u}}

/-- Isomorphic simplicial sets have strongly initial vertices at the same time. -/
theorem exists_isStronglyInitial_iff_of_iso (e : C ≅ D) :
    (∃ x : C _⦋0⦌, IsStronglyInitial x) ↔ ∃ y : D _⦋0⦌, IsStronglyInitial y :=
  ⟨fun ⟨x, hx⟩ ↦ ⟨_, (isStronglyInitial_app_iff_of_isIso e.hom x).2 hx⟩,
    fun ⟨y, hy⟩ ↦ ⟨_, (isStronglyInitial_app_iff_of_isIso e.inv y).2 hy⟩⟩

end InfinityCat

namespace DerivedGeometry

open InfinityCat underObjects

variable {W X Y Z S : SSet.{u}}

/-- **Initial vertices of base changes.**  A left fibration with a strongly initial vertex pulls
back to one with such a vertex exactly when the objects under the image of that vertex have
one. -/
theorem exists_isStronglyInitial_pullback_iff {π : S ⟶ Y} (hπ : leftFibrations π) {s : S _⦋0⦌}
    (hs : IsStronglyInitial s) (f : X ⟶ Y) :
    (∃ v : (pullback π f : SSet.{u}) _⦋0⦌, IsStronglyInitial v) ↔
      ∃ c : (underObjects f (π.app _ s)) _⦋0⦌, IsStronglyInitial c :=
  (exists_isStronglyInitial_iff_of_trivialFibration
      (trivialFibrations_base_along (pullback.fst π f) hs)).symm.trans
    (exists_isStronglyInitial_iff_of_trivialFibration (trivialFibrations_toBaseObjects hπ f s))

/-- The slice under a vertex is a left fibration with a strongly initial vertex over it. -/
theorem exists_slice_vertex [Quasicategory Y] (y : Y _⦋0⦌) :
    ∃ s : (altSlice (SSet.const y : Δ[0] ⟶ Y)) _⦋0⦌, IsStronglyInitial s ∧
      (altSlice.forget (SSet.const y : Δ[0] ⟶ Y)).app _ s = y :=
  ⟨_, HomInitial.isStronglyInitial_identity y, SSet.yonedaEquiv_const y⟩

/-- The fibre product with an affine point has a strongly initial vertex exactly when the objects
under that point do. -/
theorem exists_isStronglyInitial_pointFibreProduct_iff_underObjects [Quasicategory Y] (f : X ⟶ Y)
    (y : Y _⦋0⦌) :
    (∃ c : (pointFibreProduct f y : SSet.{u}) _⦋0⦌, IsStronglyInitial c) ↔
      ∃ c : (underObjects f y) _⦋0⦌, IsStronglyInitial c := by
  obtain ⟨s, hs, hsy⟩ := exists_slice_vertex y
  have h := exists_isStronglyInitial_pullback_iff
    (altSlice.leftFibrations_forget (SSet.const y : Δ[0] ⟶ Y)) hs f
  rw [hsy] at h
  exact (exists_isStronglyInitial_iff_of_iso
    (isPullback_fibreProduct f _).flip.isoPullback).trans h

/-- A map is affine exactly when the objects under every vertex along it have a strongly initial
vertex, a universal arrow. -/
theorem isAffineMorphism_iff_forall_underObjects [Quasicategory Y] {f : X ⟶ Y} :
    IsAffineMorphism f ↔
      ∀ y : Y _⦋0⦌, ∃ c : (underObjects f y) _⦋0⦌, IsStronglyInitial c :=
  forall_congr' fun y ↦ exists_isStronglyInitial_pointFibreProduct_iff_underObjects f y

/-- Left fibrations with a strongly initial vertex pull back along affine morphisms to ones with
a strongly initial vertex. -/
theorem IsAffineMorphism.exists_isStronglyInitial_pullback [Quasicategory Y] {f : X ⟶ Y}
    (hf : IsAffineMorphism f) {π : S ⟶ Y} (hπ : leftFibrations π) {s : S _⦋0⦌}
    (hs : IsStronglyInitial s) :
    ∃ v : (pullback π f : SSet.{u}) _⦋0⦌, IsStronglyInitial v :=
  (exists_isStronglyInitial_pullback_iff hπ hs f).2
    (isAffineMorphism_iff_forall_underObjects.1 hf _)

/-- An isomorphism is an affine morphism. -/
theorem isAffineMorphism_of_iso [Quasicategory Y] (e : X ≅ Y) : IsAffineMorphism e.hom := by
  refine isAffineMorphism_iff_forall_underObjects.2 fun y ↦ ?_
  obtain ⟨s, hs, hsy⟩ := exists_slice_vertex y
  rw [← hsy, ← exists_isStronglyInitial_pullback_iff (altSlice.leftFibrations_forget _) hs]
  exact (exists_isStronglyInitial_iff_of_iso
    (asIso (pullback.fst (altSlice.forget (SSet.const y : Δ[0] ⟶ Y)) e.hom))).2 ⟨s, hs⟩

/-- **Composites of affine morphisms** are affine. -/
theorem IsAffineMorphism.comp [Quasicategory Y] [Quasicategory Z] {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsAffineMorphism f) (hg : IsAffineMorphism g) : IsAffineMorphism (f ≫ g) := by
  refine isAffineMorphism_iff_forall_underObjects.2 fun z ↦ ?_
  obtain ⟨s, hs, hsz⟩ := exists_slice_vertex z
  have hl := altSlice.leftFibrations_forget (SSet.const z : Δ[0] ⟶ Z)
  obtain ⟨t, ht⟩ := hg.exists_isStronglyInitial_pullback hl hs
  rw [← hsz, ← exists_isStronglyInitial_pullback_iff hl hs]
  exact (exists_isStronglyInitial_iff_of_iso (pullbackLeftPullbackSndIso _ g f)).1
    (hf.exists_isStronglyInitial_pullback
      (MorphismProperty.pullback_snd (P := leftHornInclusions.{u}.rlp) _ g hl) ht)

/-- Under a base change along a left fibration, the objects under a vertex and under its image
have strongly initial vertices at the same time. -/
theorem exists_isStronglyInitial_underObjects_iff_of_isPullback [Quasicategory Z]
    {l' : W ⟶ X} {f' : W ⟶ Z} {f : X ⟶ Y} {l : Z ⟶ Y} (h : IsPullback l' f' f l)
    (hl : leftFibrations l) (z : Z _⦋0⦌) :
    (∃ c : (underObjects f' z) _⦋0⦌, IsStronglyInitial c) ↔
      ∃ c : (underObjects f (l.app _ z)) _⦋0⦌, IsStronglyInitial c := by
  obtain ⟨s, hs, hsz⟩ := exists_slice_vertex z
  have key : ∀ {T : SSet.{u}} {p : T ⟶ Z}, leftFibrations p → ∀ {t : T _⦋0⦌},
      IsStronglyInitial t → ((∃ c : (underObjects f' (p.app _ t)) _⦋0⦌, IsStronglyInitial c) ↔
        ∃ c : (underObjects f (l.app _ (p.app _ t))) _⦋0⦌, IsStronglyInitial c) :=
    fun {T p} hp {t} ht ↦ by
      have hpl : leftFibrations (p ≫ l) :=
        MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _ hp hl
      rw [← exists_isStronglyInitial_pullback_iff hp ht]
      refine (exists_isStronglyInitial_iff_of_iso
        (((IsPullback.of_hasPullback p f').flip.paste_horiz h).flip.isoPullback)).trans ?_
      exact exists_isStronglyInitial_pullback_iff hpl ht f
  exact hsz ▸ key (altSlice.leftFibrations_forget _) hs

/-- **Base change along a left fibration** keeps affine morphisms. -/
theorem IsAffineMorphism.of_isPullback [Quasicategory Y] [Quasicategory Z] {l' : W ⟶ X}
    {f' : W ⟶ Z} {f : X ⟶ Y} {l : Z ⟶ Y} (hf : IsAffineMorphism f)
    (h : IsPullback l' f' f l) (hl : leftFibrations l) : IsAffineMorphism f' :=
  isAffineMorphism_iff_forall_underObjects.2 fun z ↦
    (exists_isStronglyInitial_underObjects_iff_of_isPullback h hl z).2
      (isAffineMorphism_iff_forall_underObjects.1 hf _)

/-- A morphism is affine if around each vertex some base change along a left fibration is. -/
theorem isAffineMorphism_of_forall_lift [Quasicategory Y] {f : X ⟶ Y}
    (h : ∀ y : Y _⦋0⦌, ∃ (W Z : SSet.{u}) (_ : Quasicategory Z) (l' : W ⟶ X) (f' : W ⟶ Z)
      (l : Z ⟶ Y) (_ : IsPullback l' f' f l) (_ : leftFibrations l) (z : Z _⦋0⦌),
        l.app _ z = y ∧ ∃ c : (underObjects f' z) _⦋0⦌, IsStronglyInitial c) :
    IsAffineMorphism f :=
  isAffineMorphism_iff_forall_underObjects.2 fun y ↦ by
    obtain ⟨W, Z, _, l', f', l, hsq, hl, z, rfl, hc⟩ := h y
    exact (exists_isStronglyInitial_underObjects_iff_of_isPullback hsq hl z).1 hc

end DerivedGeometry
