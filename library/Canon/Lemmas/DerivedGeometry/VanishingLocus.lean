import Canon.Lemmas.DerivedGeometry.AlgebraLocus
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# The loci where an element vanishes and where it is invertible

For `c : k` the algebras in which `c` is zero and those in which it is a unit cut out prestacks,
with underlying schemes `Spec (k ⧸ c)` and `Spec k[1/c]`, inside the prestack of all algebras,
with underlying scheme `Spec k`.

## Main definitions and results

* `DerivedGeometry.everywhereLocus k`, `DerivedGeometry.vanishingLocus c`,
  `DerivedGeometry.invertingLocus c`, with their inclusions in the first.
* `DerivedGeometry.exists_underlying_vanishing_inverting`: the underlying schemes and maps.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry

noncomputable section

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- The prestack of all animated algebras. -/
abbrev everywhereLocus : Prestack k :=
  algebraLocus (fun _ => True) fun _ _ _ h => h

variable {k} (c : k)

/-- The prestack of the animated algebras in which `c` is zero. -/
abbrev vanishingLocus : Prestack k :=
  algebraLocus (fun R => algebraMap k R c = 0) fun _ _ g h => by
    rw [← g.hom.commutes, h, map_zero]

/-- The prestack of the animated algebras in which `c` is a unit. -/
abbrev invertingLocus : Prestack k :=
  algebraLocus (fun R => IsUnit (algebraMap k R c)) fun _ _ g h => by
    rw [← g.hom.commutes]
    exact h.map g.hom

/-- The inclusion of the vanishing locus. -/
abbrev vanishingInclusion : vanishingLocus c ⟶ everywhereLocus k :=
  algebraLocusMap _ _ fun _ _ => trivial

/-- The inclusion of the locus where `c` is a unit. -/
abbrev invertingInclusion : invertingLocus c ⟶ everywhereLocus k :=
  algebraLocusMap _ _ fun _ _ => trivial

/-- The scheme `Spec k` over itself. -/
abbrev baseScheme (k : Type u) [CommRing k] : Over (Spec (CommRingCat.of k)) :=
  Over.mk (𝟙 _)

/-- The scheme `Spec (k ⧸ c)`. -/
abbrev vanishingScheme : Over (Spec (CommRingCat.of k)) :=
  (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k (k ⧸ Ideal.span {c})))

/-- The scheme `Spec k[1/c]`. -/
abbrev invertingScheme : Over (Spec (CommRingCat.of k)) :=
  (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k (Localization.Away c)))

/-- `Spec k` has one point over each algebra. -/
theorem subsingleton_points_baseScheme (R : CommAlgCat.{u} k) :
    Subsingleton (((Scheme.schemePoints (CommRingCat.of k)).obj (baseScheme k)).obj R) :=
  ⟨fun a b => Over.mkIdTerminal.hom_ext a b⟩

/-- `Spec k` has a point over each algebra. -/
theorem nonempty_points_baseScheme (R : CommAlgCat.{u} k) :
    Nonempty (((Scheme.schemePoints (CommRingCat.of k)).obj (baseScheme k)).obj R) ↔ True :=
  iff_of_true ⟨Over.mkIdTerminal.from _⟩ trivial

/-- `Spec (k ⧸ c)` has at most one point over each algebra. -/
theorem subsingleton_points_vanishingScheme (R : CommAlgCat.{u} k) :
    Subsingleton (((Scheme.schemePoints (CommRingCat.of k)).obj (vanishingScheme c)).obj R) :=
  have : Subsingleton (CommAlgCat.of k (k ⧸ Ideal.span {c}) ⟶ R) :=
    ⟨fun φ ψ => CommAlgCat.hom_ext (AlgHom.ext fun x => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact (φ.hom.commutes x).trans (ψ.hom.commutes x).symm)⟩
  (affinePointsEquiv _ R).symm.subsingleton

/-- It has a point over the algebras in which `c` is zero, and those alone. -/
theorem nonempty_points_vanishingScheme (R : CommAlgCat.{u} k) :
    Nonempty (((Scheme.schemePoints (CommRingCat.of k)).obj (vanishingScheme c)).obj R) ↔
      algebraMap k R c = 0 := by
  rw [← (affinePointsEquiv _ R).nonempty_congr]
  refine ⟨fun ⟨φ⟩ => ?_, fun h => ⟨CommAlgCat.ofHom (Ideal.Quotient.liftₐ _ (Algebra.ofId k R)
    fun a ha => ?_)⟩⟩
  · rw [← φ.hom.commutes c]
    exact (congrArg φ.hom (Ideal.Quotient.eq_zero_iff_mem.2
      (Ideal.mem_span_singleton_self c))).trans (map_zero _)
  · obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    change algebraMap k R (b * c) = 0
    rw [map_mul, h, mul_zero]

/-- `Spec k[1/c]` has at most one point over each algebra. -/
theorem subsingleton_points_invertingScheme (R : CommAlgCat.{u} k) :
    Subsingleton (((Scheme.schemePoints (CommRingCat.of k)).obj (invertingScheme c)).obj R) :=
  have := IsLocalization.algHom_subsingleton (R := k) (Submonoid.powers c)
    (S := Localization.Away c) (P := R)
  have : Subsingleton (CommAlgCat.of k (Localization.Away c) ⟶ R) :=
    ⟨fun _ _ => CommAlgCat.hom_ext (Subsingleton.elim _ _)⟩
  (affinePointsEquiv _ R).symm.subsingleton

/-- It has a point over the algebras in which `c` is a unit, and those alone. -/
theorem nonempty_points_invertingScheme (R : CommAlgCat.{u} k) :
    Nonempty (((Scheme.schemePoints (CommRingCat.of k)).obj (invertingScheme c)).obj R) ↔
      IsUnit (algebraMap k R c) := by
  rw [← (affinePointsEquiv _ R).nonempty_congr]
  refine ⟨fun ⟨φ⟩ => ?_, fun h => ⟨CommAlgCat.ofHom
    (AlgHom.mk (IsLocalization.Away.lift (S := Localization.Away c) c h)
      (IsLocalization.Away.lift_eq c h))⟩⟩
  have h := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away c) c).map φ.hom
  rwa [φ.hom.commutes] at h

/-- A map of affine schemes over the base to the base is `Spec` of the structure map. -/
theorem left_from_baseScheme (A : CommAlgCat.{u} k) :
    (Over.mkIdTerminal.from ((algSpec (CommRingCat.of k)).obj (op A))).left =
      Spec.map (CommRingCat.ofHom (algebraMap k A)) :=
  (Category.comp_id _).symm.trans
    (Over.w (Over.mkIdTerminal.from ((algSpec (CommRingCat.of k)).obj (op A))))

/-- The inclusion of the vanishing locus is a closed immersion of schemes and that of the locus
where `c` is a unit an open immersion onto the complement. -/
theorem exists_underlying_vanishing_inverting :
    ∃ (X₀ Z₀ W₀ : Over (Spec (CommRingCat.of k)))
      (eX : (classicalPoints (everywhereLocus k).obj).left ⟶ schemePointsNerve X₀)
      (eZ : (classicalPoints (vanishingLocus c).obj).left ⟶ schemePointsNerve Z₀)
      (eW : (classicalPoints (invertingLocus c).obj).left ⟶ schemePointsNerve W₀)
      (i₀ : Z₀ ⟶ X₀) (j₀ : W₀ ⟶ X₀),
      IsUnderlyingScheme (everywhereLocus k).obj X₀ eX ∧
        IsUnderlyingScheme (vanishingLocus c).obj Z₀ eZ ∧
        IsUnderlyingScheme (invertingLocus c).obj W₀ eW ∧
        IsUnderlyingMap (vanishingInclusion c).hom eZ eX i₀ ∧
        IsUnderlyingMap (invertingInclusion c).hom eW eX j₀ ∧ IsSeparated X₀.hom ∧
        LocallyOfFiniteType X₀.hom ∧ QuasiCompact X₀.hom ∧ IsClosedImmersion i₀.left ∧
        IsOpenImmersion j₀.left ∧ Set.range j₀.left = (Set.range i₀.left)ᶜ := by
  refine ⟨baseScheme k, vanishingScheme c, invertingScheme c,
    algebraLocusPoints _ nonempty_points_baseScheme subsingleton_points_baseScheme,
    algebraLocusPoints _ (nonempty_points_vanishingScheme c) (subsingleton_points_vanishingScheme c),
    algebraLocusPoints _ (nonempty_points_invertingScheme c) (subsingleton_points_invertingScheme c),
    Over.mkIdTerminal.from _, Over.mkIdTerminal.from _,
    isUnderlyingScheme_algebraLocus _ _ _, isUnderlyingScheme_algebraLocus _ _ _,
    isUnderlyingScheme_algebraLocus _ _ _, isUnderlyingMap_algebraLocus _ _ _ _ _ _ _ _,
    isUnderlyingMap_algebraLocus _ _ _ _ _ _ _ _, inferInstanceAs (IsSeparated (𝟙 _)),
    inferInstanceAs (LocallyOfFiniteType (𝟙 _)), inferInstanceAs (QuasiCompact (𝟙 _)), ?_, ?_, ?_⟩
  · rw [left_from_baseScheme]
    exact IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  · rw [left_from_baseScheme]
    exact IsOpenImmersion.of_isLocalization c
  · rw [left_from_baseScheme, left_from_baseScheme]
    change Set.range (PrimeSpectrum.comap (algebraMap k (Localization.Away c))) =
      (Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (Ideal.span {c}))))ᶜ
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away c) c,
      range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
      PrimeSpectrum.zeroLocus_span, PrimeSpectrum.basicOpen_eq_zeroLocus_compl]

end DerivedGeometry

end
