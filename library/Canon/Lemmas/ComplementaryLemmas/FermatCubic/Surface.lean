import Canon.Lemmas.AlgebraicGeometry.SmoothDimension
import Canon.Lemmas.ComplementaryLemmas.FermatCubic.Extension
import Canon.Lemmas.ComplementaryLemmas.FermatCubic.RationalMap

/-!
# Rational maps to the product of the Fermat cubic with itself

Over a field in which `3` is invertible, every rational map from a regular surface to the product of
the elliptic curve `x³ + y³ + z³ = 0` with itself is a morphism.

## Main definitions

* `ComplementaryLemmas.fermatSurface`, `ComplementaryLemmas.fermatSurfaceMap`: the product and its structure
  morphism.

## Main results

* `ComplementaryLemmas.exists_hom_fermatSurface`: rational maps to the product are morphisms.
* `ComplementaryLemmas.isRegularLocalRing_stalk_of_smooth`: schemes smooth over a field are regular.
-/

open CategoryTheory hiding Projective
open Limits AlgebraicGeometry IsLocalRing
open WeierstrassCurve (Projective)
open FurtherNotions.WeierstrassScheme

universe u

noncomputable section

namespace ComplementaryLemmas

/-- The local rings of a scheme smooth over a field are regular. -/
theorem isRegularLocalRing_stalk_of_smooth {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [Smooth f] (x : X) : IsRegularLocalRing (X.presheaf.stalk x) := by
  obtain ⟨_, ⟨V, hV : IsAffineOpen V, rfl⟩, hxV, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (hV.fromSpec ≫ f)
  have hs : Smooth (Spec.map φ) := hφ ▸ inferInstance
  let := φ.hom.toAlgebra
  have : Algebra.Smooth k Γ(X, V) := HasRingHomProperty.Spec_iff.1 hs
  have := Algebra.Smooth.isRegularRing k Γ(X, V)
  let p := (hV.primeIdealOf ⟨x, hxV⟩).asIdeal
  let := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hxV⟩ : V)
  have : IsLocalization.AtPrime (X.presheaf.stalk x) p := hV.isLocalization_stalk ⟨x, hxV⟩
  have : IsRegularLocalRing (Localization.AtPrime p) := inferInstance
  exact .of_ringEquiv (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p)
    (X.presheaf.stalk x)).toRingEquiv

/-- The product of the Fermat cubic with itself. -/
abbrev fermatSurface (k : Type u) [Field k] : Scheme.{u} :=
  pullback (structureMap (fermatCubic k)) (structureMap (fermatCubic k))

/-- The structure morphism of the product of the Fermat cubic with itself. -/
abbrev fermatSurfaceMap (k : Type u) [Field k] : fermatSurface k ⟶ Spec (.of k) :=
  pullback.fst _ _ ≫ structureMap (fermatCubic k)

variable {k : Type u} [Field k]

theorem smoothOfRelativeDimension_fermatSurfaceMap (h3 : (3 : k) ≠ 0) :
    SmoothOfRelativeDimension 2 (fermatSurfaceMap k) := by
  have := isElliptic_fermatCubic h3.isUnit
  have : SmoothOfRelativeDimension 1
      (pullback.fst (structureMap (fermatCubic k)) (structureMap (fermatCubic k))) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
      (IsPullback.of_hasPullback _ _).flip inferInstance
  exact smoothOfRelativeDimension_comp 1 1 _ _

theorem isIntegral_fermatSurface (h3 : (3 : k) ≠ 0) : IsIntegral (fermatSurface k) := by
  have := isElliptic_fermatCubic h3.isUnit
  have := LocallyOfFiniteType.isLocallyNoetherian (structureMap (fermatCubic k))
  infer_instance

/-- The points of the product with values in the field of fractions of a regular local ring of
dimension at most two have values in the ring. -/
theorem exists_extension_fermatSurface (h3 : (3 : k) ≠ 0) {O K : Type u} [CommRing O]
    [IsRegularLocalRing O] [Field K] [Algebra O K] [IsFractionRing O K] [Algebra k O] [Algebra k K]
    [IsScalarTower k O K] (hdim : ringKrullDim O ≤ 2) (p : Spec (.of K) ⟶ fermatSurface k)
    (hp : p ≫ fermatSurfaceMap k = Spec.map (CommRingCat.ofHom (algebraMap k K))) :
    ∃ l : Spec (.of O) ⟶ fermatSurface k,
      Spec.map (CommRingCat.ofHom (algebraMap O K)) ≫ l = p ∧
      l ≫ fermatSurfaceMap k = Spec.map (CommRingCat.ofHom (algebraMap k O)) := by
  obtain ⟨l₁, h₁, h₁'⟩ := exists_extension_fermatCubic (O := O) h3.isUnit hdim
    (p ≫ pullback.fst _ _) (by rw [Category.assoc, hp])
  obtain ⟨l₂, h₂, h₂'⟩ := exists_extension_fermatCubic (O := O) h3.isUnit hdim
    (p ≫ pullback.snd _ _) (by rw [Category.assoc, ← pullback.condition, hp])
  refine ⟨pullback.lift l₁ l₂ (h₁'.trans h₂'.symm), pullback.hom_ext ?_ ?_, ?_⟩
  · rw [Category.assoc, pullback.lift_fst, h₁]
  · rw [Category.assoc, pullback.lift_snd, h₂]
  · rw [pullback.lift_fst_assoc, h₁']

open Order in
/-- The dimension of a local ring of a scheme is at most the dimension of the scheme. -/
theorem ringKrullDim_stalk_le_topologicalKrullDim {Y : Scheme.{u}} (y : Y) :
    ringKrullDim (Y.presheaf.stalk y) ≤ topologicalKrullDim Y := by
  rw [ringKrullDim_stalk_eq_coheight, topologicalKrullDim,
    krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Y))]
  exact coheight_le_krullDim y

/-- **Rational maps to the product of the Fermat cubic with itself are morphisms.** Let `Y` be a
regular integral scheme of dimension at most two over a field in which `3` is invertible. Then every
rational map over the field from `Y` to the product is a morphism. -/
theorem exists_hom_fermatSurface (h3 : (3 : k) ≠ 0) {Y : Scheme.{u}} [IsIntegral Y]
    (hreg : ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y)) (hdim : topologicalKrullDim Y ≤ 2)
    (t : Y ⟶ Spec (.of k)) (e : Y.PartialMap (fermatSurface k))
    (he : e.hom ≫ fermatSurfaceMap k = e.domain.ι ≫ t) :
    ∃ g : Y ⟶ fermatSurface k, g ≫ fermatSurfaceMap k = t ∧ e.domain.ι ≫ g = e.hom := by
  have : (fermatSurface k).IsSeparated :=
    ⟨by rw [← terminal.comp_from (fermatSurfaceMap k)]; infer_instance⟩
  refine exists_hom_of_forall_stalk t (fermatSurfaceMap k) e he fun y => ?_
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (Y.fromSpecStalk y ≫ t)
  let : Algebra k (Y.presheaf.stalk y) := φ.hom.toAlgebra
  let : Algebra k Y.functionField :=
    ((algebraMap (Y.presheaf.stalk y) Y.functionField).comp φ.hom).toAlgebra
  have : IsScalarTower k (Y.presheaf.stalk y) Y.functionField := .of_algebraMap_eq' rfl
  have := hreg y
  rw [← hφ]
  refine exists_extension_fermatSurface (O := Y.presheaf.stalk y) (K := Y.functionField) h3
    ((ringKrullDim_stalk_le_topologicalKrullDim y).trans hdim) e.fromFunctionField ?_
  rw [Scheme.PartialMap.fromFunctionField, Scheme.PartialMap.fromSpecStalkOfMem, Category.assoc, he,
    ← Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι,
    ← Scheme.SpecMap_stalkSpecializes_fromSpecStalk ((genericPoint_spec Y).specializes
      (Set.mem_univ y)), Category.assoc, ← hφ, ← Spec.map_comp]
  rfl

end ComplementaryLemmas
