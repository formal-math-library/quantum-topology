import Canon.Lemmas.Algebra.Homology.DerivedCategory.JointlyReflect
import Canon.Lemmas.EtaleDuality.Detection
import Canon.Lemmas.EtaleDuality.Noetherian.Functors

/-!
# Constructible complexes in the unbounded derived category

The constructible complexes of étale sheaves form a thick triangulated subcategory of the unbounded
derived category. A complex is constructible if its inverse images along finitely many jointly
surjective morphisms are.

## Main definitions

* `EtaleDuality.isConstructible`: the constructible complexes.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Pretriangulated DerivedCategory
open ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] EtaleDuality.hasDerivedCategory

namespace EtaleDuality

variable {κ : Type u} [CommRing κ] {X : Scheme.{u}}

/-- The constructible complexes of étale sheaves, in the unbounded derived category. -/
abbrev isConstructible : ObjectProperty (DerivedCategory (EtaleSheaf κ X)) :=
  EtaleComplex.IsConstructible.map Plus.ι

theorem isConstructible_ι_iff {K : EtaleComplex κ X} :
    isConstructible (Plus.ι.obj K) ↔ K.IsConstructible :=
  ⟨fun ⟨_, hL, ⟨e⟩⟩ ↦ EtaleComplex.IsConstructible.prop_of_iso (Plus.ι.preimageIso e) hL,
    ObjectProperty.prop_map_obj _ _⟩

/-- A constructible complex is bounded below. -/
theorem plus_of_isConstructible {K : DerivedCategory (EtaleSheaf κ X)} (hK : isConstructible K) :
    TStructure.t.plus K := by
  obtain ⟨L, -, ⟨e⟩⟩ := hK
  exact TStructure.t.plus.prop_of_iso e L.2

instance : (isConstructible (κ := κ) (X := X)).IsStableUnderRetracts where
  of_retract {K K'} r := by
    rintro ⟨L, ⟨⟨b, hb⟩, hL⟩, ⟨e⟩⟩
    obtain ⟨a, ha⟩ := L.2
    let r' := r.trans (.ofIso e.symm)
    let K₀ : EtaleComplex κ X := ⟨K, a, (isGE_iff _ _).2 fun n hn ↦
      ((isGE_iff _ _).1 ha n hn).of_mono (r'.map (homologyFunctor _ n)).i⟩
    let r₀ : Retract K₀ L := ⟨ObjectProperty.homMk r'.i, ObjectProperty.homMk r'.r,
      ObjectProperty.hom_ext _ r'.retract⟩
    exact ⟨K₀, ⟨⟨b, (plus_isLE_iff _ _).2 fun n hn ↦
      ((plus_isLE_iff _ _).1 hb n hn).of_mono (r₀.map (Plus.homologyFunctor _ n)).i⟩, fun n ↦
        isNoetherianObject.prop_of_mono (r₀.map (Plus.homologyFunctor _ n)).i (hL n)⟩,
          ⟨Iso.refl _⟩⟩

/-- The inverse image of a constructible complex on a noetherian scheme is constructible. -/
theorem isConstructible_pull [Finite κ] [IsLocallyNoetherian X] {Y : Scheme.{u}} [IsNoetherian Y]
    (f : Y ⟶ X) {K : DerivedCategory (EtaleSheaf κ X)} (hK : isConstructible K) :
    isConstructible ((EtaleSheaf.pull κ f).mapDerivedCategory.obj K) := by
  obtain ⟨L, hL, ⟨e⟩⟩ := hK
  exact ⟨_, hL.pull f, ⟨(EtaleSheaf.pull κ f).mapDerivedCategory.mapIso e⟩⟩

/-- A complex is constructible if its inverse images along finitely many jointly surjective
morphisms are. -/
theorem isConstructible_of_pull {I : Type*} [Finite I] {Y : I → Scheme.{u}} (f : ∀ i, Y i ⟶ X)
    (hf : ∀ x, ∃ i, x ∈ Set.range (f i)) {K : DerivedCategory (EtaleSheaf κ X)}
    (hK : ∀ i, isConstructible ((EtaleSheaf.pull κ (f i)).mapDerivedCategory.obj K)) :
    isConstructible K := by
  choose n hn using fun i ↦ plus_of_isConstructible (hK i)
  obtain ⟨a, ha⟩ := Finite.exists_ge n
  have hp : TStructure.t.plus K := ⟨a, (isGE_iff _ _).2 fun i hi ↦
    (EtaleSheaf.jointlyReflectIsomorphisms_pull κ f hf).isZero_iff.2 fun j ↦
      ((isGE_iff _ _).1 (hn j) i (hi.trans_le (ha j))).of_iso
        ((mapDerivedCategoryHomologyIso (EtaleSheaf.pull κ (f j)) i).symm.app K)⟩
  exact (isConstructible_ι_iff (K := ⟨K, hp⟩)).2
    (EtaleComplex.isConstructible_of_pull f hf fun i ↦ isConstructible_ι_iff.1 (hK i))

end EtaleDuality
