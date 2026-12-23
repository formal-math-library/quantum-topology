import Canon.Lemmas.AlgebraicGeometry.OpenDenseDimension
import Canon.Lemmas.RingTheory.RegularLocal.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.Smooth.Locus

/-!
# Rings of functions of affine opens of a smooth variety

On an integral scheme smooth over a field of dimension `g`, the localisation of the ring of an
affine open at a maximal ideal is a regular local ring of dimension `g`.

## Main results

* `AlgebraicGeometry.finiteType_affineOpenStructureMap`
* `AlgebraicGeometry.ringKrullDim_localization_atPrime_eq`
-/

universe u

open CategoryTheory TopologicalSpace Opposite

noncomputable section

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) {W : X.Opens}
  (hW : IsAffineOpen W)

/-- The structure map of the ring of an affine open of a scheme over a field. -/
abbrev affineOpenStructureMap (W : X.Opens) : CommRingCat.of k ⟶ Γ(X, W) :=
  (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ f.appLE ⊤ W le_top

include hW in
/-- The inclusion of an affine open lies over the structure map of its ring. -/
lemma fromSpec_comp_eq_specMap :
    hW.fromSpec ≫ f = Spec.map (affineOpenStructureMap f W) := by
  rw [Spec.map_comp, ← (isAffineOpen_top (Spec (CommRingCat.of k))).SpecMap_appLE_fromSpec f hW
    le_top, IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv]

include hW in
/-- The ring of an affine open of a scheme locally of finite type over a field is of finite
type. -/
theorem finiteType_affineOpenStructureMap [LocallyOfFiniteType f] :
    (affineOpenStructureMap f W).hom.FiniteType :=
  (f.finiteType_appLE (isAffineOpen_top _) hW le_top).comp
    (RingHom.FiniteType.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv).2)

include f hW in
/-- The local ring of a smooth scheme at a maximal ideal of an affine open is regular. -/
theorem isRegularLocalRing_localization_atPrime [Smooth f] (m : Ideal Γ(X, W)) [m.IsMaximal] :
    IsRegularLocalRing (Localization.AtPrime m) := by
  let φ := (affineOpenStructureMap f W).hom
  let := φ.toAlgebra
  have hφ : φ.Smooth := RingHom.Smooth.propertyIsLocal.respectsIso.2 (f.appLE ⊤ W le_top).hom
    (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv
    (HasRingHomProperty.appLE @Smooth f inferInstance ⟨⊤, isAffineOpen_top _⟩ ⟨W, hW⟩ le_top)
  have : Algebra.Smooth k Γ(X, W) := hφ
  exact Algebra.isRegularLocalRing_of_mem_smoothLocus k ⟨m, inferInstance⟩
    (by rw [Algebra.smoothLocus_eq_univ_iff.mpr inferInstance]; trivial)

include f hW in
/-- The local ring at a maximal ideal of an affine open of an integral scheme of finite type has
the dimension of the scheme. -/
theorem ringKrullDim_localization_atPrime_eq [IsIntegral X] [LocallyOfFiniteType f]
    (m : Ideal Γ(X, W)) [m.IsMaximal] :
    ringKrullDim (Localization.AtPrime m) = topologicalKrullDim X := by
  let := (affineOpenStructureMap f W).hom.toAlgebra
  have : Algebra.FiniteType k Γ(X, W) := finiteType_affineOpenStructureMap f hW
  have hne : Nonempty W := by
    have : Nonempty (Spec Γ(X, W)) := ⟨⟨m, inferInstance⟩⟩
    exact Nonempty.map hW.isoSpec.inv.base inferInstance
  have : IsDomain Γ(X, W) := IsIntegral.component_integral W
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height m,
    Algebra.FiniteType.height_eq_ringKrullDim_of_isMaximal k m,
    ← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  refine (hW.isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq).symm.trans ?_
  refine le_antisymm Topology.IsInducing.subtypeVal.topologicalKrullDim_le ?_
  obtain ⟨x⟩ := hne
  calc topologicalKrullDim X = topologicalKrullDim (Set.univ : Set X) :=
        ((Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq).symm
    _ ≤ topologicalKrullDim ↑(Set.univ ∩ (W : Set X)) :=
        topologicalKrullDim_le_inter_of_isOpen f isClosed_univ
          (IrreducibleSpace.isIrreducible_univ X) W.2 ⟨x.1, trivial, x.2⟩
    _ = _ := (Homeomorph.setCongr (Set.univ_inter _)).isHomeomorph.topologicalKrullDim_eq

end AlgebraicGeometry
