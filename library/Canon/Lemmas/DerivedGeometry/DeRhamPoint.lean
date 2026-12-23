import Canon.DerivedGeometry.DeRham
import Canon.DerivedGeometry.DGCategory
import Canon.DerivedGeometry.PointPrestack
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan
import Canon.Lemmas.DerivedGeometry.GroundAlgebra.Initial
import Canon.Lemmas.DerivedGeometry.QCohInitialPoint
import Canon.Lemmas.InfinityCat.Operators.Pointwise

/-!
# Quasi-coherent sheaves on prestacks with contractible spaces of points

The ground ring is strongly initial among semifree algebras.  So if the spaces of points of a
prestack are contractible, then it has a strongly initial dg point over the ground ring and its
quasi-coherent sheaves are `Vect`.  The de Rham prestack of such a prestack again has contractible
spaces of points, so `D-mod(Spec k) ≃ Vect`.

The module family is assumed to be a coCartesian fibration.

## Main results

* `DerivedGeometry.Prestack.trivialFibrations_deRham`: contractibility passes to de Rham prestacks.
* `DerivedGeometry.Prestack.exists_isEquivalence_vect`: the sheaves are `Vect`.
* `DerivedGeometry.Prestack.exists_isEquivalence_dmod_point`: D-modules on the point are `Vect`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  MorphismProperty

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- The ground ring is strongly initial among semifree algebras. -/
theorem isStronglyInitial_groundSemifree :
    InfinityCat.IsStronglyInitial (algebraVertex (groundSemifree k)) :=
  isStronglyInitial_of_scalars (R := groundAlgebra k) Function.bijective_id rfl

namespace Prestack

variable {k}

/-- If the spaces of points of a prestack are contractible, so are those of its de Rham
prestack. -/
theorem trivialFibrations_deRham (Y : Prestack k) (hY : SSet.trivialFibrations Y.proj) :
    SSet.trivialFibrations (deRham Y).proj :=
  MorphismProperty.of_isPullback (P := (monomorphisms SSet.{u + 1}).rlp)
    (isPullback_fibreProduct Y.proj (animatedAlgebras.reducedPoints k)) hY

/-- The spaces of points of the point are contractible. -/
theorem trivialFibrations_point : SSet.trivialFibrations (point k).proj :=
  MorphismProperty.rlp_of_isIso _ (𝟙 _)

variable [Algebra ℚ k] (hq : InfinityCat.IsCoCartesianFibration (moduleFamilyProj k))
include hq

/-- If the spaces of points of a prestack are contractible, evaluation at a dg point over the
ground ring is an equivalence from its quasi-coherent sheaves to `Vect`. -/
theorem exists_isEquivalence_vect (Y : Prestack k) (hY : SSet.trivialFibrations Y.proj) :
    ∃ y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌,
      (dgPoints.algebra Y).app _ y = algebraVertex (groundSemifree k) ∧
      ∃ e : (QCoh Y : SSet.{u + 1}) ⟶ InfinityCat.underlying (vectProj k),
        InfinityCat.IsEquivalence e ∧
          e ≫ (InfinityCat.underlying (vectProj k)).ι ≫ (Mod (algebraVertex (groundSemifree k))).ι =
            (QCoh Y).ι ≫ evaluation Y y ≫ (Mod _).ι := by
  obtain ⟨σ, hσ⟩ := exists_section_of_trivialFibrations hY
  let a := algebraVertex (groundSemifree k)
  let y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌ := ⟨(σ.app _ ((toAnimated k).app _ a), a),
    ConcreteCategory.congr_hom (NatTrans.congr_app hσ _) _⟩
  have := quasicategory_dgAlgebra k
  have := hq.1
  have : InnerFibration (modProj a) :=
    ⟨MorphismProperty.of_isPullback (P := innerFibrations) (isPullback_mod a)
      (mem_innerFibrations _)⟩
  have : Quasicategory (DGAlgebra k ⊗ InfinityCat.NFin.{u + 1}) := ⟨fun n i σ h0 hn => by
    obtain ⟨l₁, h₁⟩ := Quasicategory.hornFilling h0 hn (σ ≫ fst _ _)
    obtain ⟨l₂, h₂⟩ := Quasicategory.hornFilling h0 hn (σ ≫ snd _ _)
    exact ⟨lift l₁ l₂, CartesianMonoidalCategory.hom_ext _ _ (by simpa using h₁)
      (by simpa using h₂)⟩⟩
  have : Quasicategory (InfinityCat.underlying (modProj ((dgPoints.algebra Y).app _ y)) :
      SSet.{u + 1}) :=
    InfinityCat.quasicategory_fibre (modProj a) _
  obtain ⟨e, he, h⟩ := exists_isEquivalence_of_isStronglyInitial hq Y
    ((isStronglyInitial_dgPoint_iff Y hY y).1 (isStronglyInitial_groundSemifree k))
  exact ⟨y, rfl, e, he, congrArg (· ≫ (Mod a).ι) h⟩

/-- **D-modules on the point are `Vect`.** -/
theorem exists_isEquivalence_dmod_point :
    ∃ y : (dgPoints (deRham (point k)) : SSet.{u + 1}) _⦋0⦌,
      (dgPoints.algebra (deRham (point k))).app _ y = algebraVertex (groundSemifree k) ∧
      ∃ e : (DMod (point k) : SSet.{u + 1}) ⟶ InfinityCat.underlying (vectProj k),
        InfinityCat.IsEquivalence e ∧
          e ≫ (InfinityCat.underlying (vectProj k)).ι ≫ (Mod (algebraVertex (groundSemifree k))).ι =
            (DMod (point k)).ι ≫ evaluation (deRham (point k)) y ≫ (Mod _).ι :=
  exists_isEquivalence_vect hq _ (trivialFibrations_deRham _ trivialFibrations_point)

end Prestack

end DerivedGeometry
