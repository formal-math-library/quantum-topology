import Canon.Lemmas.CategoryTheory.Triangulated.RightAdjointExistence
import Canon.Lemmas.DerivedGeometry.PerfectStacks.QuotientPerfect
import Canon.Lemmas.InfinityCat.Operators.LeftProjectionGenerator

/-!
# Perfect categories from dualisable generators

A monoidal triangulated category with coproducts, compact unit and a small family of dualisable
objects that detects zero objects is perfect: the dualisable objects are compact, and the compact
objects, finitely built from the generators, are dualisable, as the internal homs into the unit
exist by Brown representability (Ben-Zvi, Francis and Nadler, Proposition 3.9).

## Main results

* `DerivedGeometry.PerfectStacks.exists_exactPairing_shift_unit`: shifts of the unit are
  dualisable.
* `DerivedGeometry.PerfectStacks.exists_isTransposeUniversal`: internal homs into the unit.
* `DerivedGeometry.PerfectStacks.isPerfectCategory_of_dualisable_generators`: the theorem.
-/

open CategoryTheory Limits Pretriangulated MonoidalCategory
open CategoryTheory.Triangulated CategoryTheory.Triangulated.CompactThick

universe w v u

namespace DerivedGeometry.PerfectStacks

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasShift C ℤ]
  [∀ M : C, (tensorRight M).CommShift ℤ]

/-- The shifts of the unit have duals, namely the opposite shifts. -/
theorem exists_exactPairing_shift_unit (n : ℤ) :
    ∃ L : C, Nonempty (ExactPairing ((𝟙_ C)⟦n⟧) L) := by
  obtain ⟨i⟩ := InfinityCat.Operators.exists_iso_shift_unit (M := C) (-n)
  obtain ⟨j⟩ := InfinityCat.Operators.exists_iso_shift_unit (M := C) n
  rw [neg_neg] at i
  let M : C := (𝟙_ C)⟦n⟧
  let L : C := (𝟙_ C)⟦-n⟧
  let E : C ≌ C := CategoryTheory.Equivalence.mk (tensorRight M) (tensorRight L)
    ((rightUnitorNatIso C).symm ≪≫ (tensoringRight C).mapIso j.symm ≪≫ tensorRightTensor M L)
    ((tensorRightTensor L M).symm ≪≫ (tensoringRight C).mapIso i ≪≫ rightUnitorNatIso C)
  obtain ⟨P, -⟩ := exists_exactPairing_of_pairingAt (M := M) (D := L) i.hom fun W Z => by
    have h : Function.Bijective fun f : Z ⟶ W ⊗ L => f ▷ M :=
      E.fullyFaithfulFunctor.map_bijective Z (W ⊗ L)
    let k := α_ W L M ≪≫ whiskerLeftIso W i ≪≫ ρ_ W
    convert ((Iso.refl (Z ⊗ M)).homCongr k).bijective.comp h using 1
    funext f
    simp [pairingAt, k]
  exact ⟨L, ⟨P⟩⟩

variable [Preadditive C] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [IsTriangulated C] [MonoidalPreadditive C]
  [∀ M : C, (tensorRight M).IsTriangulated] [HasCoproducts.{w} C] [LocallySmall.{w} C]
  [∀ (M : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight M)]
  {ι : Type w} (G : ι → C)

omit [MonoidalPreadditive C] in
/-- With compact generators, every object has an internal hom into the unit. -/
theorem exists_isTransposeUniversal (hG : ∀ i, factorsFiniteSums.{w} C (G i))
    (hdetect : ∀ Z : C, (∀ (i : ι) (n : ℤ) (f : (G i)⟦n⟧ ⟶ Z), f = 0) → IsZero Z) (X : C) :
    ∃ (X' : C) (ev : X' ⊗ X ⟶ 𝟙_ C), IsTransposeUniversal ev := by
  have := isLeftAdjoint_of_compact_generators (F := tensorRight X) G hG hdetect
  let adj := Adjunction.ofIsLeftAdjoint (tensorRight X)
  refine ⟨_, adj.counit.app (𝟙_ C), fun Z => ?_⟩
  exact (adj.homEquiv Z (𝟙_ C)).symm.bijective

/-- **A compact unit and dualisable generators give a perfect category.** -/
theorem isPerfectCategory_of_dualisable_generators (hone : factorsFiniteSums.{w} C (𝟙_ C))
    (hdual : ∀ i, ∃ d, Nonempty (ExactPairing (G i) d))
    (hdetect : ∀ Z : C, (∀ (i : ι) (n : ℤ) (f : (G i)⟦n⟧ ⟶ Z), f = 0) → IsZero Z) :
    IsPerfectCategory.{w} fun x : C => ∃ d, Nonempty (ExactPairing x d) := by
  have hfin : ∀ x : C, (∃ d, Nonempty (ExactPairing x d)) → factorsFiniteSums.{w} C x :=
    fun x ⟨d, ⟨_⟩⟩ => factorsFiniteSums_of_exactPairing hone x d
  let P : ObjectProperty C := fun y => Nonempty (y ≅ 𝟙_ C) ∨ ∃ i, Nonempty (y ≅ G i)
  have : P.Nonempty := ObjectProperty.nonempty_of_prop (X := 𝟙_ C) (Or.inl ⟨Iso.refl _⟩)
  have hP : ∀ W, P W → ∀ n : ℤ, ∃ L : C, Nonempty (ExactPairing (W⟦n⟧) L) := by
    intro W hW n
    obtain ⟨W', ⟨_⟩⟩ : ∃ W', Nonempty (ExactPairing W W') := by
      rcases hW with ⟨⟨i⟩⟩ | ⟨a, ⟨i⟩⟩
      · exact ⟨_, ⟨exactPairingCongrLeft i (Y := 𝟙_ C)⟩⟩
      · obtain ⟨d, ⟨_⟩⟩ := hdual a
        exact ⟨d, ⟨exactPairingCongrLeft i⟩⟩
    obtain ⟨L, ⟨_⟩⟩ := exists_exactPairing_shift_unit (C := C) n
    exact ⟨W' ⊗ L, ⟨exactPairingCongrLeft (X' := (𝟙_ C)⟦n⟧ ⊗ W)
      ((shiftFunctor C n).mapIso (λ_ W).symm ≪≫
        (((tensorRight W).commShiftIso n).app (𝟙_ C)).symm)⟩⟩
  refine
    { exists_generators := ⟨ι, G, fun i => hfin _ (hdual i), hdetect⟩
      compact_iff := fun x => ⟨fun hx => ?_, hfin x⟩
      dual_iff := fun x => Iff.rfl }
  have hthick : P.triangEnvelope x := prop_of_factorsFiniteSums G P.triangEnvelope
    (fun i => hfin _ (hdual i)) (fun i => P.le_triangEnvelope _ (Or.inr ⟨i, ⟨Iso.refl _⟩⟩))
    hdetect hx
  obtain ⟨x', ev, hev⟩ := exists_isTransposeUniversal G (fun i => hfin _ (hdual i)) hdetect x
  obtain ⟨p, -⟩ := exists_exactPairing_of_envelope hP hev hthick
  exact ⟨x', ⟨p⟩⟩

end DerivedGeometry.PerfectStacks
