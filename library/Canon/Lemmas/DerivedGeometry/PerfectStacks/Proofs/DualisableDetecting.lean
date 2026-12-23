import Canon.Lemmas.DerivedGeometry.PerfectStacks.DualisableGenerators
import Canon.Lemmas.InfinityCat.Proofs.ClosurePresentable
import Canon.Lemmas.InfinityCat.Proofs.LocallySmallOfDetecting
import Canon.Lemmas.InfinityCat.HomotopyLocallySmall
import Canon.Lemmas.InfinityCat.Operators.Dualisable
import Canon.Lemmas.InfinityCat.Operators.DualisableCompact
import Canon.Lemmas.InfinityCat.Operators.TensorExact
import Canon.Lemmas.InfinityCat.Stable.DetectsInvertible

/-!
# Compact generation by dualisable objects

Let a cocomplete stable tensor category have a compact unit and a small family of dualisable
objects which detects zero objects and out of which the homotopy classes of maps form small sets.
Then it is compactly generated, and its compact objects are exactly the dualisable ones.
Conversely, when this holds, a small family of dualisable objects detects zero objects, with no
shifts needed.

See more: Ben-Zvi–Francis–Nadler, Proposition 3.9.

## Main results

* `InfinityCat.Operators.compactlyGenerated_of_dualisable_detecting`: the criterion.
* `InfinityCat.Operators.exists_dualisable_detecting`: the converse.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated MonoidalCategory
  Simplicial SSet InfinityFoundations
open CategoryTheory.Triangulated CategoryTheory.Triangulated.CompactThick
open scoped Cardinal

namespace InfinityCat.Operators

/-- When tensoring commutes with shifts, the shifts of a dualisable object are dualisable. -/
theorem exists_exactPairing_shift {C : Type*} [Category C] [MonoidalCategory C] [HasShift C ℤ]
    [∀ M : C, (tensorRight M).CommShift ℤ] {W W' : C} [ExactPairing W W'] (n : ℤ) :
    ∃ L : C, Nonempty (ExactPairing (W⟦n⟧) L) := by
  obtain ⟨L, ⟨_⟩⟩ := DerivedGeometry.PerfectStacks.exists_exactPairing_shift_unit (C := C) n
  exact ⟨W' ⊗ L, ⟨exactPairingCongrLeft (X' := (𝟙_ C)⟦n⟧ ⊗ W)
    ((shiftFunctor C n).mapIso (λ_ W).symm ≪≫
      (((tensorRight W).commShiftIso n).app (𝟙_ C)).symm)⟩⟩

variable {C : SymmetricMonoidalInfinityCategory.{u + 1}}

/-- **Dualisable generators.**  A cocomplete stable tensor category with compact unit and a small
family of dualisable objects detecting zero objects, with small sets of maps out of its members,
is compactly generated, and its compact objects are the dualisable ones. -/
theorem compactlyGenerated_of_dualisable_detecting
    (hst : SSet.IsStableCategory (underlyingSSet C))
    (hco : SSet.IsCocomplete.{u} (underlyingSSet C))
    (hT : ∀ T, C.IsTensorProduct T → PreservesColimitsInEachVariable.{u} T)
    (hu : ∀ z, C.IsUnitObject z → SSet.IsCardinalCompact.{u} ℵ₀ z)
    {ι : Type u} (G : ι → Colours (isOperatorCategory_homotopyIndex C))
    (hdual : ∀ i, ∃ d, Nonempty (ExactPairing (G i) d))
    (hsmall : ∀ i (X : Colours (isOperatorCategory_homotopyIndex C)), Small.{u} (G i ⟶ X))
    (hdet : ∀ Z, (∀ i, Subsingleton (G i ⟶ Z)) → IsZero Z) :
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
  have hhotri : CategoryTheory.IsTriangulated (hoFunctor.obj (underlyingSSet C)) :=
    isTriangulated_of_isCofiberTriangle φ hst fun _ => Iff.rfl
  obtain ⟨_, _, _, _, _, _, _, L, _, hL, hLt, hX, hcop, hJ, htri⟩ :=
    exists_triangulated_monoidal_of_cocomplete hco hT hst.exists_zero φ fun _ => Iff.rfl
  have := htri hhotri
  have := hX
  have := hLt
  have := hcop
  have := hJ
  have : L.IsEquivalence := hL ▸ isEquivalence_underlyingToColours C
  have : HasCoproducts.{u} (hoFunctor.obj (underlyingSSet C)) :=
    DiscreteDiagram.hasCoproducts.{u, u + 1} hco
  let adjL : L ⊣ L.inv := L.asEquivalence.toAdjunction
  let _ : L.inv.CommShift ℤ := adjL.rightAdjointCommShift ℤ
  have : L.inv.IsTriangulated := by
    have := adjL.commShift_of_leftAdjoint ℤ
    exact adjL.isTriangulated_rightAdjoint
  let E := ((truncation 2).obj (underlyingSSet C)).HomotopyCategory
  let _ : HasShift E ℤ := ‹HasShift (hoFunctor.obj (underlyingSSet C)) ℤ›
  let _ : Preadditive E := ‹Preadditive (hoFunctor.obj (underlyingSSet C))›
  have : HasZeroObject E := ‹HasZeroObject (hoFunctor.obj (underlyingSSet C))›
  have : ∀ n : ℤ, (shiftFunctor E n).Additive :=
    ‹∀ n : ℤ, (shiftFunctor (hoFunctor.obj (underlyingSSet C)) n).Additive›
  let _ : Pretriangulated E := ‹Pretriangulated (hoFunctor.obj (underlyingSSet C))›
  -- the family closed under shifts
  choose d hd using hdual
  have hshiftDual : ∀ p : ι × ℤ, ∃ d', Nonempty (ExactPairing ((G p.1)⟦p.2⟧) d') := fun p =>
    have := (hd p.1).some
    exists_exactPairing_shift (W' := d p.1) p.2
  have hrep : ∀ p : ι × ℤ, ∃ v, L.obj (hoObj v) = (G p.1)⟦p.2⟧ := fun p => by
    obtain ⟨v, hv⟩ := exists_fibreObj_eq C ((G p.1)⟦p.2⟧).1 ((G p.1)⟦p.2⟧).2
    exact ⟨v, hL ▸ (Subtype.ext hv)⟩
  choose r hr using hrep
  have hrdual : ∀ p, IsDualisable C.proj (r p) := fun p => by
    obtain ⟨d', hd'⟩ := hshiftDual p
    refine isDualisable_iff_exactPairing.2 ⟨d', ?_⟩
    rw [← hL]
    exact (hr p).symm ▸ hd'
  have hcpt : ∀ x, IsDualisable C.proj x → SSet.IsCardinalCompact.{u} ℵ₀ x := fun x hx =>
    isCardinalCompact_of_isDualisable_of_preservesColimits hT hu hx
  let S : Set ((underlyingSSet C) _⦋0⦌) := Set.range r
  have : Small.{u} S := small_of_surjective (Set.rangeFactorization_surjective (f := r))
  have hS : ∀ s ∈ S, SSet.IsCardinalCompact.{u} ℵ₀ s := by
    rintro _ ⟨p, rfl⟩
    exact hcpt _ (hrdual p)
  have hSdet : DetectsInvertible S := by
    refine detectsInvertible_of_isZero S ?_ fun Z hZ => ?_
    · rintro _ ⟨⟨i, n⟩, rfl⟩
      refine ⟨r (i, n - 1), ⟨_, rfl⟩, ⟨L.preimageIso (((L.commShiftIso (1 : ℤ)).app _) ≪≫
        (shiftFunctor _ (1 : ℤ)).mapIso (eqToIso (hr (i, n - 1))) ≪≫
        ((shiftFunctorAdd' _ (n - 1) (1 : ℤ) n (by omega)).app (G i)).symm ≪≫
        eqToIso (hr (i, n)).symm)⟩⟩
    · refine IsZero.of_full_of_faithful_of_isZero L _ (hdet _ fun i => ⟨fun a b => ?_⟩)
      let e : L.obj (hoObj (r (i, 0))) ≅ G i :=
        eqToIso (hr (i, 0)) ≪≫ (shiftFunctorZero _ ℤ).app (G i)
      have h0 : L.preimage (e.hom ≫ a) = L.preimage (e.hom ≫ b) :=
        (hZ _ ⟨_, rfl⟩ _).trans (hZ _ ⟨_, rfl⟩ _).symm
      have h1 := congrArg L.map h0
      exact (cancel_epi e.hom).1
        ((L.map_preimage _).symm.trans (h1.trans (L.map_preimage _)))
  have hsmallS : ∀ s ∈ S, ∀ b : (underlyingSSet C) _⦋0⦌, Small.{u} (hoObj s ⟶ hoObj b) := by
    rintro _ ⟨⟨i, n⟩, rfl⟩ b
    let W := (shiftEquiv (Colours (isOperatorCategory_homotopyIndex C)) n).inverse.obj
      (L.obj (hoObj b))
    have := hsmall i W
    exact small_map ((Functor.FullyFaithful.ofFullyFaithful L).homEquiv.trans
      (((eqToIso (hr (i, n))).homCongr (Iso.refl _)).trans
        ((shiftEquiv _ n).toAdjunction.homEquiv (G i) (L.obj (hoObj b)))))
  have hloc := exists_small_homSpace_of_detecting.{u, u + 1} hst hco S hS hSdet hsmallS
  refine ⟨isCompactlyGenerated_of_detecting hco hloc S hS hSdet,
    fun x => ⟨fun hx => ?_, hcpt x⟩⟩
  have : LocallySmall.{u} (hoFunctor.obj (underlyingSSet C)) := locallySmall_hoFunctor hloc
  have : LocallySmall.{u} (Colours (isOperatorCategory_homotopyIndex C)) :=
    ⟨fun a b => small_map (Functor.FullyFaithful.ofFullyFaithful L.inv).homEquiv⟩
  have hfin : ∀ y, SSet.IsCardinalCompact.{u} ℵ₀ y →
      factorsFiniteSums.{u} _ (L.obj (hoObj y)) := fun y hy =>
    factorsFiniteSums_of_fullyFaithful (F := L.inv)
      ((factorsFiniteSums.{u} _).prop_of_iso (L.asEquivalence.unitIso.app (hoObj y))
        (StableGeneration.factorsFiniteSums_of_isCardinalCompact hco hy))
  obtain ⟨z, hz⟩ := exists_unitObject C
  obtain ⟨j⟩ := nonempty_objColour_iso_unit hz
  have hperf := DerivedGeometry.PerfectStacks.isPerfectCategory_of_dualisable_generators G
    ((factorsFiniteSums.{u} _).prop_of_iso (eqToIso (congrArg (fun F => F.obj (hoObj z)) hL) ≪≫ j)
      (hfin z (hu z hz)))
    (fun i => ⟨d i, hd i⟩) fun Z hZ => hdet Z fun i => ⟨fun a b => by
      have h0 : ∀ a : G i ⟶ Z, a = 0 := fun a =>
        (cancel_epi ((shiftFunctorZero _ ℤ).app (G i)).hom).1
          ((hZ i 0 _).trans comp_zero.symm)
      rw [h0 a, h0 b]⟩
  have hfinx := hfin x hx
  rw [hL] at hfinx
  exact isDualisable_iff_exactPairing.2 ((hperf.compact_iff _).1 hfinx)

/-- **Dualisable objects detecting invertible edges detect zero objects.**  The shifts of a small
detecting set of dualisable objects form a small family of dualisable objects which detects zero
objects in the monoidal homotopy category. -/
theorem exists_dualisable_detecting
    (hst : SSet.IsStableCategory (underlyingSSet C))
    (hco : SSet.IsCocomplete.{u} (underlyingSSet C))
    (hT : ∀ T, C.IsTensorProduct T → PreservesColimitsInEachVariable.{u} T)
    (S : Set ((underlyingSSet C) _⦋0⦌)) [Small.{u} S]
    (hS : ∀ s ∈ S, IsDualisable C.proj s) (hdet : DetectsInvertible S) :
    ∃ (ι : Type u) (G : ι → Colours (isOperatorCategory_homotopyIndex C)),
      (∀ i, ∃ d, Nonempty (ExactPairing (G i) d)) ∧
        ∀ Z, (∀ i, Subsingleton (G i ⟶ Z)) → IsZero Z := by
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
  refine ⟨Shrink.{u} S × ℤ, fun p => (L.obj (hoObj ((equivShrink S).symm p.1).1))⟦p.2⟧,
    fun p => ?_, fun Z hZ => ?_⟩
  · obtain ⟨d, hd⟩ := isDualisable_iff_exactPairing.1 (hS _ ((equivShrink S).symm p.1).2)
    rw [← hL] at hd
    have := hd.some
    exact exists_exactPairing_shift (W' := d) p.2
  · obtain ⟨b, hb⟩ := Truncated.HomotopyCategory.mk_surjective
      (V := (truncation 2).obj (underlyingSSet C)) (L.inv.obj Z)
    let e : L.obj (hoObj b) ≅ Z := L.mapIso (eqToIso hb) ≪≫ L.asEquivalence.counitIso.app Z
    refine (L.map_isZero (isZero_of_forall_hom_eq_zero_of_detectsInvertible φ hst hdet
      fun s hs n f => L.map_injective ?_)).of_iso e.symm
    have hsub := hZ ⟨equivShrink S ⟨s, hs⟩, n⟩
    simp only [Equiv.symm_apply_apply] at hsub
    refine (cancel_epi ((L.commShiftIso n).app (hoObj s)).inv).1 ((cancel_mono e.hom).1 ?_)
    exact hsub.elim _ _

end InfinityCat.Operators
