import Canon.AlgebraicTopology.Quasicategory.Presentable.Foundations.Sanity
import Canon.CategoryTheory.Monoidal.AlgebraObject.Sanity
import Canon.CategoryTheory.Presentable.DGCategory.BraidingLaws.Sanity
import Canon.CategoryTheory.Presentable.DGCategory.Monoidal
import Canon.Lemmas.ComplementaryLemmas.CoherentMonoidal.TensorData
import Canon.Lemmas.ComplementaryLemmas.NerveMonoidal.Data
import Canon.Lemmas.FurtherTheory.RelativeTensor.OrderedSetting
import Canon.Lemmas.FoundationalLemmas.SiftedComplete.Fold
import Canon.Lemmas.InfinityCat.UnitObjectExists
import Canon.Lemmas.FurtherNotions.PerfectStacks.DGCategories
import Mathlib.CategoryTheory.Monoidal.Cartesian.InfSemilattice

/-!
# Tests for cocomplete symmetric monoidal infinity-categories

Every presentably symmetric monoidal infinity-category, with all its coherences, gives such a
structure on its underlying infinity-category, with the same tensor product and the same unit.

Examples. Complexes over a ring that contains the rational numbers are cocomplete symmetric monoidal.
On vector spaces, with their tensor product, twice the exchange of factors is no symmetry.
-/

namespace ComplementaryLemmas.CocompleteSymmetricMonoidalSanity

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet InfinityCat
  InfinityCat.Operators

/-- **A presentably symmetric monoidal infinity-category** gives a cocomplete symmetric monoidal
structure with its own tensor product and unit. -/
theorem exists_of_isPresentablySymmetricMonoidal {C : SymmetricMonoidalInfinityCategory.{u}}
    (hC : C.IsPresentablySymmetricMonoidal.{w})
    {T : underlyingSSet C ⊗ underlyingSSet C ⟶ underlyingSSet C} (hT : C.IsTensorProduct T)
    {e : (underlyingSSet C) _⦋0⦌} (he : C.IsUnitObject e) :
    ∃ S : CocompleteSymmetricMonoidal.{w} (underlyingSSet C),
      S.monoidal.tensor = T ∧ S.monoidal.unit = e :=
  ⟨⟨CoherentMonoidal.monoidalData hT he, ⟨BraidingLawsSanity.coherentBraiding hT,
      BraidingLawsSanity.coherentBraiding_componentwiseInvertible hT, BraidingLawsSanity.coherent hT⟩,
    hC.1.choose, hC.1.choose_spec.1, (hC.2 T hT).2, (hC.2 T hT).1⟩, rfl, rfl⟩

/-- **Complexes** over a ring that contains the rational numbers are cocomplete symmetric monoidal,
with their tensor product. -/
theorem exists_complexes (k : Type u) [CommRing k] [Algebra ℚ k] :
    ∃ S : CocompleteSymmetricMonoidal.{u}
        (underlyingSSet (DerivedGeometry.modTensorCategory (DerivedGeometry.groundSemifree k))),
      (DerivedGeometry.modTensorCategory (DerivedGeometry.groundSemifree k)).IsTensorProduct
        S.monoidal.tensor := by
  obtain ⟨T, hT⟩ := FoundationalLemmas.exists_isTensorProduct
    (DerivedGeometry.modTensorCategory (DerivedGeometry.groundSemifree k))
  obtain ⟨e, he⟩ := SymmetricMonoidalInfinityCategory.exists_unit_object
    (DerivedGeometry.modTensorCategory (DerivedGeometry.groundSemifree k))
  obtain ⟨S, hS, -⟩ := exists_of_isPresentablySymmetricMonoidal
    (FurtherNotions.PerfectModules.isPresentablySymmetricMonoidal_modTensorCategory _) hT he
  exact ⟨S, hS ▸ hT⟩

/-! ### Complete lattices -/

section Lattice

open NerveMonoidal SemilatticeInf Opposite

/-- Taking the infimum with `a` preserves small colimits if and only if it commutes with suprema. -/
theorem preservesSmallColimits_iff {L : Type} [CompleteLattice L] (a : L) {F : nerve L ⟶ nerve L}
    (h : ∀ x : L, nerveEquiv (F.app (op ⦋0⦌) (nerveEquiv.symm x)) = a ⊓ x) :
    PreservesSmallColimits.{0} F ↔ ∀ s : Set L, a ⊓ sSup s = ⨆ b ∈ s, a ⊓ b := by
  rw [FoundationsSanity.preservesSmallColimits_nerve_iff]
  simp only [h]
  refine ⟨fun H s => ?_, fun H s b _ hb => ?_⟩
  · rw [← sSup_image]
    exact (H s _ inferInstance (isLUB_sSup s)).sSup_eq.symm
  · rw [← hb.sSup_eq, H s, ← sSup_image]
    exact isLUB_sSup _

/-- **A complete lattice** with its infimum is cocomplete symmetric monoidal if and only if the
infimum distributes over suprema. -/
theorem exists_lattice_iff (L : Type) [CompleteLattice L] :
    (∃ S : CocompleteSymmetricMonoidal.{0} (nerve L), S.monoidal = nerveMonoidalData L) ↔
      ∀ (a : L) (s : Set L), a ⊓ sSup s = ⨆ b ∈ s, a ⊓ b := by
  constructor
  · rintro ⟨S, h⟩ a
    exact (preservesSmallColimits_iff a fun x => rfl).1
      (h ▸ S.continuous_tensorLeft (ComposableArrows.mk₀ a))
  · intro H
    refine ⟨⟨nerveMonoidalData L, AlgebraObjectSanity.nerveSymmetricData L, inferInstance,
      FurtherTheory.OrderedSetting.hasSmallColimits_nerve fun s _ => ⟨_, isLUB_sSup s⟩,
      fun a => ?_, fun b => ?_⟩, rfl⟩
    · exact (preservesSmallColimits_iff (nerveEquiv a) fun x => rfl).2 (H _)
    · exact (preservesSmallColimits_iff (nerveEquiv b) fun x => inf_comm _ _).2 (H _)

open LinearMap in
/-- The subspaces of a plane, with their intersection, are not cocomplete symmetric monoidal. -/
theorem not_exists_subspaces : ¬ ∃ S : CocompleteSymmetricMonoidal.{0}
    (nerve (Submodule ℚ (ℚ × ℚ))), S.monoidal = nerveMonoidalData (Submodule ℚ (ℚ × ℚ)) := by
  rw [exists_lattice_iff]
  intro H
  have h := H (ker (fst ℚ ℚ ℚ - snd ℚ ℚ ℚ)) {ker (fst ℚ ℚ ℚ), ker (snd ℚ ℚ ℚ)}
  rw [sSup_pair, iSup_pair] at h
  have h1 : ((1, 1) : ℚ × ℚ) ∈
      ker (fst ℚ ℚ ℚ - snd ℚ ℚ ℚ) ⊓ (ker (fst ℚ ℚ ℚ) ⊔ ker (snd ℚ ℚ ℚ)) :=
    ⟨by simp, Submodule.mem_sup.2 ⟨(0, 1), by simp, (1, 0), by simp, by simp⟩⟩
  rw [h, Submodule.mem_sup] at h1
  obtain ⟨y, ⟨-, hy⟩, z, ⟨hz, hz'⟩, hyz⟩ := h1
  simp only [SetLike.mem_coe, mem_ker, LinearMap.sub_apply, fst_apply, snd_apply] at hy hz hz'
  have h2 := congrArg Prod.fst hyz
  simp only [Prod.fst_add] at h2
  linarith

/-- The dual of the natural numbers has no least element, so it is not cocomplete. -/
theorem isEmpty_dual_nat : IsEmpty (CocompleteSymmetricMonoidal.{0} (nerve ℕᵒᵈ)) := by
  refine ⟨fun S => ?_⟩
  obtain ⟨b, hb⟩ := (FoundationsSanity.isCocomplete_nerve_iff ℕᵒᵈ).1 S.isCocomplete ∅ inferInstance
  exact Nat.not_succ_le_self _ (isLUB_empty_iff.1 hb (OrderDual.toDual (OrderDual.ofDual b + 1)))

end Lattice

end ComplementaryLemmas.CocompleteSymmetricMonoidalSanity
