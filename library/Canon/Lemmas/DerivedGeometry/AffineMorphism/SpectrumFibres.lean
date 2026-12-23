import Canon.Lemmas.DerivedGeometry.AffineMorphism.LeftFibration
import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.PathReplacementFibration

/-!
# Affine morphisms and fibre products with affine schemes

A map of prestacks is affine exactly when its fibre product with every affine scheme over the
target is an affine scheme.

## Main results

* `DerivedGeometry.Prestack.exists_isEquivalence_spec_iff`: affine schemes among prestacks.
* `DerivedGeometry.Prestack.isAffineMorphism_points_iff`
-/

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {X Y : Prestack k}

/-- A prestack is equivalent to the spectrum of an animated algebra exactly when it has a strongly
initial point. -/
theorem exists_isEquivalence_spec_iff :
    (∃ (B : (animatedAlgebras k) _⦋0⦌) (e : Spec B ⟶ Y), InfinityCat.IsEquivalence (Hom.points e)) ↔
      ∃ y : Y.points _⦋0⦌, IsStronglyInitial y := by
  have := animatedAlgebras.quasicategory k
  refine ⟨fun ⟨B, e, he⟩ => ⟨_, he.isStronglyInitial_app (HomInitial.isStronglyInitial_identity B)⟩,
    fun ⟨y, hy⟩ => ?_⟩
  have hB := HomInitial.isStronglyInitial_identity (Y.proj.app _ y)
  obtain ⟨e, he, hey⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial Y.property
    (Spec (Y.proj.app _ y)).proj hB y (Spec.proj_identityPoint _).symm
  exact ⟨_, ObjectProperty.homMk (Over.homMk e he),
    SSet.leftFibrations.isEquivalence_of_isStronglyInitial (Spec _).property Y.property e he hB
      (hey.symm ▸ hy)⟩

/-- **Affine morphisms.** A map `f : X ⟶ Y` of prestacks is affine exactly when for every map to
`Y` from the spectrum of an animated algebra its fibre product with `f` is equivalent to such a
spectrum. -/
theorem isAffineMorphism_points_iff (f : X ⟶ Y) :
    IsAffineMorphism (Hom.points f) ↔ ∀ (A : (animatedAlgebras k) _⦋0⦌) (g : Spec A ⟶ Y),
      ∃ (B : (animatedAlgebras k) _⦋0⦌) (e : Spec B ⟶ fibreProduct f g),
        InfinityCat.IsEquivalence (Hom.points e) := by
  have := animatedAlgebras.quasicategory k
  have := SSet.leftFibrations.innerFibration Y.property
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  have key {A : (animatedAlgebras k) _⦋0⦌} (g : Spec A ⟶ Y) :
      (∃ (B : (animatedAlgebras k) _⦋0⦌) (e : Spec B ⟶ fibreProduct f g),
        InfinityCat.IsEquivalence (Hom.points e)) ↔
      ∃ c : (underObjects (Hom.points f) ((Hom.points g).app _ (Spec.identityPoint A))) _⦋0⦌,
        IsStronglyInitial c := by
    have hs : IsStronglyInitial
        ((Hom.points (pathReplacement.incl g)).app (op ⦋0⦌) (Spec.identityPoint A)) :=
      (isStronglyInitial_app_iff_of_trivialFibration
        (φ := Hom.points (fibreProduct.snd (𝟙 Y) g))
        (pathFibreProduct.trivialFibrations_snd_id g.hom Y.property) _).1
        ((congrArg (fun m : Spec A ⟶ Spec A => (Hom.points m).app (op ⦋0⦌) (Spec.identityPoint A))
          (pathReplacement.incl_snd g)).symm ▸ HomInitial.isStronglyInitial_identity A)
    have hg : (Hom.points (pathReplacement.proj g)).app (op ⦋0⦌)
        ((Hom.points (pathReplacement.incl g)).app _ (Spec.identityPoint A)) =
          (Hom.points g).app _ (Spec.identityPoint A) :=
      congrArg (fun m : Spec A ⟶ Y => (Hom.points m).app (op ⦋0⦌) (Spec.identityPoint A))
        (pathReplacement.incl_proj g)
    rw [exists_isEquivalence_spec_iff, exists_isStronglyInitial_iff_of_iso
      (isPullback_points_toPathReplacement f g).isoPullback,
      exists_isStronglyInitial_pullback_iff (pathReplacement.leftFibrations_points g) hs, hg]
  refine isAffineMorphism_iff_forall_underObjects.trans
    ⟨fun h A g => (key g).2 (h _), fun h y => ?_⟩
  obtain ⟨g, hg, hgy⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial Y.property
    (Spec (Y.proj.app _ y)).proj (HomInitial.isStronglyInitial_identity _) y
    (Spec.proj_identityPoint _).symm
  exact hgy ▸ (key (ObjectProperty.homMk (Over.homMk g hg))).1 (h _ _)

end DerivedGeometry.Prestack
