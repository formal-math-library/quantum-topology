import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.DualisableDetecting
import Canon.Lemmas.InfinityCat.TStructureOfHomotopy

/-!
# Compact generation by the shifts of the unit

A cocomplete stable tensor category whose compact unit has shifts detecting zero objects, with
small sets of homotopy classes of maps, is compactly generated, and its compact objects are the
dualisable ones.

See more: Ben-Zvi–Francis–Nadler, Proposition 3.9.

## Main results

* `InfinityCat.Operators.compactlyGenerated_of_unit_shifts_detecting`
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated MonoidalCategory
  Simplicial SSet InfinityFoundations
open scoped Cardinal

namespace InfinityCat.Operators

variable {C : SymmetricMonoidalInfinityCategory.{u + 1}}

/-- **The shifts of the unit generate.**  If the shifts of a compact unit detect zero objects, a
cocomplete stable tensor category with small sets of maps is compactly generated, and its compact
objects are the dualisable ones. -/
theorem compactlyGenerated_of_unit_shifts_detecting
    (hst : SSet.IsStableCategory (underlyingSSet C))
    (hco : SSet.IsCocomplete.{u} (underlyingSSet C))
    (hT : ∀ T, C.IsTensorProduct T → PreservesColimitsInEachVariable.{u} T)
    {z : (underlyingSSet C) _⦋0⦌} (hz : C.IsUnitObject z)
    (hu : ∀ z, C.IsUnitObject z → SSet.IsCardinalCompact.{u} ℵ₀ z)
    (hsmall : LocallySmall.{u} (hoFunctor.obj (underlyingSSet C)))
    (hdet : ∀ X : hoFunctor.obj (underlyingSSet C),
      (∀ (n : ℤ) (y : (underlyingSSet C) _⦋0⦌), IsShift (underlyingSSet C) n z y →
        Subsingleton ((hoObj y : hoFunctor.obj (underlyingSSet C)) ⟶ X)) → IsZero X) :
    IsCompactlyGenerated.{u} (underlyingSSet C) ∧
      ∀ x, SSet.IsCardinalCompact.{u} ℵ₀ x ↔ IsDualisable C.proj x := by
  have := hst.quasicategory
  let _ : HasShift (hoFunctor.obj (underlyingSSet C)) ℤ := suspensionHasShift hst
  let _ : Preadditive (hoFunctor.obj (underlyingSSet C)) := hoPreadditive hst
  have := hasZeroObject_hoFunctor hst.exists_zero
  have : ∀ n : ℤ, (shiftFunctor (hoFunctor.obj (underlyingSSet C)) n).Additive :=
    fun n => additive_shiftFunctor_hoFunctor hst n
  let φ := suspensionShiftIso hst
  let _ : Pretriangulated (hoFunctor.obj (underlyingSSet C)) := cofiberPretriangulated hst φ
  obtain ⟨_, _, _, _, _, _, _, L, _, hL, hLt, -⟩ :=
    exists_triangulated_monoidal_of_cocomplete hco hT hst.exists_zero φ fun _ => Iff.rfl
  have : L.IsEquivalence := hL ▸ isEquivalence_underlyingToColours C
  obtain ⟨j⟩ := nonempty_objColour_iso_unit hz
  let j' : L.obj (hoObj z) ≅ 𝟙_ (Colours (isOperatorCategory_homotopyIndex C)) :=
    eqToIso (congrArg (fun F => F.obj (hoObj z)) hL) ≪≫ j
  let G : ULift.{u} ℤ → Colours (isOperatorCategory_homotopyIndex C) :=
    fun n => (L.obj (hoObj z))⟦n.down⟧
  refine compactlyGenerated_of_dualisable_detecting hst hco hT hu G (fun n => ?_) (fun n X => ?_)
    fun Z hZ => ?_
  · let _ : ExactPairing (L.obj (hoObj z)) (𝟙_ (Colours (isOperatorCategory_homotopyIndex C))) :=
      exactPairingCongrLeft j'
    exact exists_exactPairing_shift
      (W' := 𝟙_ (Colours (isOperatorCategory_homotopyIndex C))) n.down
  · have := hsmall.hom_small ((hoObj z : hoFunctor.obj (underlyingSSet C))⟦n.down⟧)
      (L.objPreimage X)
    exact small_map ((((L.commShiftIso n.down).app _).symm.homCongr
      (L.objObjPreimageIso X).symm).trans
        (Functor.FullyFaithful.ofFullyFaithful L).homEquiv.symm)
  · let W := L.objPreimage Z
    refine (L.map_isZero (hdet W fun n y hy => ?_)).of_iso (L.objObjPreimageIso Z).symm
    obtain ⟨e⟩ := (isShift_iff φ hst n z y).1 hy
    have : Subsingleton ((L ⋙ shiftFunctor _ n).obj (hoObj z) ⟶ Z) := hZ ⟨n⟩
    exact ((Functor.FullyFaithful.ofFullyFaithful L).homEquiv.trans
      ((L.mapIso e.symm ≪≫ (L.commShiftIso n).app _).homCongr
        (L.objObjPreimageIso Z))).injective.subsingleton

end InfinityCat.Operators
