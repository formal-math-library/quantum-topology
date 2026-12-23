import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.Smooth
import Mathlib.RingTheory.RingHom.Locally
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent

/-!
# Coordinates on affine opens of a smooth scheme of dimension `d`

An affine open of a scheme smooth of relative dimension `d` has generators of the unit ideal on
whose localisations the differentials of `d` functions form a basis of all differentials.

## Main results

* `Algebra.exists_basis_D_of_locally`: coordinates of locally standard smooth algebras.
* `DerivedGeometry.Prestack.locally_standardSmooth_of_isAffineOpenPoint`: the affine opens.
-/

universe u

open CategoryTheory Simplicial Opposite AlgebraicGeometry

noncomputable section

namespace Algebra

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A] {d : ℕ}

/-- An algebra standard smooth of relative dimension `d` has `d` functions whose differentials
form a basis. -/
theorem exists_basis_D [h : IsStandardSmoothOfRelativeDimension d k A] :
    ∃ (r : Fin d → A) (b : Module.Basis (Fin d) A Ω[A⁄k]),
      ∀ j, b j = KaehlerDifferential.D k A (r j) := by
  classical
  obtain ⟨ι, σ, _, _, P, hP⟩ := h.out
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite σ
  have hcard : Nat.card ((Set.range P.map)ᶜ : Set ι) = d := by
    rw [Nat.card_eq_fintype_card, Fintype.card_compl_set, Set.card_range_of_injective P.map_inj,
      ← hP]
    simp [Algebra.Presentation.dimension, Nat.card_eq_fintype_card]
  let e := Finite.equivFinOfCardEq hcard
  exact ⟨fun i => P.val (e.symm i), P.basisKaehler.reindex e, fun i => by
    rw [Module.Basis.reindex_apply, SubmersivePresentation.basisKaehler_apply]⟩

/-- An algebra locally standard smooth of relative dimension `d` has generators of the unit ideal
on whose localisations the differentials of `d` functions form a basis. -/
theorem exists_basis_D_of_locally
    (h : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d) (algebraMap k A)) :
    ∃ (m : ℕ) (g : Fin m → A), Ideal.span (Set.range g) = ⊤ ∧
      ∀ (j : Fin m) (B : Type u) [CommRing B] [Algebra A B] [Algebra k B] [IsScalarTower k A B]
        [IsLocalization.Away (g j) B], ∃ (r : Fin d → B) (b : Module.Basis (Fin d) B Ω[B⁄k]),
          ∀ i, b i = KaehlerDifferential.D k B (r i) := by
  obtain ⟨s, hs, hloc⟩ := (RingHom.locally_iff_isLocalization
    RingHom.isStandardSmoothOfRelativeDimension_respectsIso _).1 h
  refine ⟨s.card, fun j => s.equivFin.symm j, ?_, fun j B _ _ _ _ _ => ?_⟩
  · rw [show (fun j => (s.equivFin.symm j : A)) = Subtype.val ∘ s.equivFin.symm from rfl,
      Set.range_comp, Equiv.range_eq_univ, Set.image_univ, Subtype.range_coe_subtype]
    exact hs
  · have hB := hloc _ (s.equivFin.symm j).2 B
    rw [← IsScalarTower.algebraMap_eq k A B] at hB
    have := (RingHom.isStandardSmoothOfRelativeDimension_algebraMap d).1 hB
    exact exists_basis_D

end Algebra

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {Z : Prestack k}
  {X₀ : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
  {e : (classicalPoints Z.obj).left ⟶ schemePointsNerve X₀}

/-- The rings of the affine opens of a prestack with underlying scheme smooth of relative
dimension `d` are locally standard smooth of that dimension. -/
theorem locally_standardSmooth_of_isAffineOpenPoint (he : IsUnderlyingScheme Z.obj X₀ e) {d : ℕ}
    (hd : SmoothOfRelativeDimension d X₀.hom) {y : Z.points _⦋0⦌} (hy : IsAffineOpenPoint Z y) :
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d)
      (algebraMap k (pointRing (animatedAlgebras.piZero k) Z.proj y)) := by
  obtain ⟨F, hF⟩ := exists_openImmersion_of_isAffineOpenPoint he y hy
  have : SmoothOfRelativeDimension 0 F.left := inferInstance
  have h : SmoothOfRelativeDimension (0 + d) (F.left ≫ X₀.hom) := inferInstance
  rw [Over.w F, zero_add] at h
  exact (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension d)
    (φ := CommRingCat.ofHom (algebraMap k (pointRing (animatedAlgebras.piZero k) Z.proj y)))).1 h

end DerivedGeometry.Prestack

end
