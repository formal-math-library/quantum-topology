/-
Tests for the composition multiplicity `[X : Y]`.
-/
import Canon.CategoryTheory.Abelian.CompositionMultiplicity
import Canon.CategoryTheory.Abelian.LocallyFinite.JordanHolder
import Canon.Lemmas.TensorCat.CompositionMultiplicity
import Canon.Lemmas.TensorCat.FiniteLength
import Canon.Lemmas.TensorCat.LengthFunction
import Canon.Lemmas.TensorCat.Vec
import Canon.Lemmas.TensorCat.VecFusion
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Tests for the composition multiplicity

* The Jordan–Hölder theorem: all Jordan–Hölder series of an object contain an object with
  the same multiplicity and have the same length, so `[X : Y]` is the multiplicity in any
  series.
* The objects with a Jordan–Hölder series are the Artinian and Noetherian ones.
* Values on zero objects and on simple objects, invariance under isomorphism, additivity on
  short exact sequences, and the characterisation of `[· : Y]` by these properties.
* Examples: `[V : k] = dim V` for finite-dimensional vector spaces; `[ℤ/4 : ℤ/2] = 2` for
  abelian groups, where `ℤ/4` is not a sum of two copies of `ℤ/2`.
* Links with the series and the multiplicity of
  `Canon.CategoryTheory.Abelian.LocallyFinite.JordanHolder` and with `TensorCat.HasFiniteLength`.
-/

namespace CategoryTheory.Abelian

open Limits TensorCat

universe v u

section General

variable {C : Type u} [Category.{v} C] [Abelian C]

/-! ### The Jordan–Hölder theorem -/

/-- Property (Jordan–Hölder). Any two Jordan–Hölder series of an object contain every object
with the same multiplicity. -/
theorem seriesMultiplicity_eq_seriesMultiplicity {X : C} {s t : RelSeries (simpleQuotient X)}
    (hs : IsJordanHolderSeries s) (ht : IsJordanHolderSeries t) (Y : C) :
    seriesMultiplicity s Y = seriesMultiplicity t Y :=
  hs.seriesMultiplicity_eq ht Y

/-- Property (Jordan–Hölder). Any two Jordan–Hölder series of an object have the same number
of steps. -/
theorem length_eq_length {X : C} {s t : RelSeries (simpleQuotient X)}
    (hs : IsJordanHolderSeries s) (ht : IsJordanHolderSeries t) : s.length = t.length :=
  hs.length_eq ht

/-- Property. `[X : Y]` does not depend on the series chosen: it is the multiplicity of `Y`
in every Jordan–Hölder series of `X`. -/
theorem compositionMultiplicity_eq_seriesMultiplicity {X : C}
    {s : RelSeries (simpleQuotient X)} (hs : IsJordanHolderSeries s) (Y : C) :
    compositionMultiplicity X Y = seriesMultiplicity s Y :=
  compositionMultiplicity_eq hs Y

/-- Property. The multiplicity of `Y` in a chain is at most the number of steps of the
chain. -/
theorem seriesMultiplicity_le_length {X : C} (s : RelSeries (simpleQuotient X)) (Y : C) :
    seriesMultiplicity s Y ≤ s.length := by
  have h := Finite.card_subtype_le
    (fun i : Fin s.length => IsQuotientIso (s i.castSucc) (s i.succ) Y)
  rwa [Nat.card_eq_fintype_card (α := Fin s.length), Fintype.card_fin] at h

/-! ### The objects with a Jordan–Hölder series -/

/-- Property. An object has a Jordan–Hölder series exactly when it is Artinian and
Noetherian: its subobjects satisfy the descending and the ascending chain condition. -/
theorem exists_isJordanHolderSeries_iff_isArtinianObject_and_isNoetherianObject (X : C) :
    (∃ s : RelSeries (simpleQuotient X), IsJordanHolderSeries s) ↔
      IsArtinianObject X ∧ IsNoetherianObject X :=
  exists_isJordanHolderSeries_iff.trans
    (exists_compositionValue_iff_isArtinianObject_and_isNoetherianObject X)

/-- Link. The objects with a Jordan–Hölder series of subobjects are the objects of finite
length in the sense of `TensorCat.HasFiniteLength`, where a series is built step by step. -/
theorem exists_isJordanHolderSeries_iff_hasFiniteLength (X : C) :
    (∃ s : RelSeries (simpleQuotient X), IsJordanHolderSeries s) ↔ HasFiniteLength X :=
  exists_isJordanHolderSeries_iff.trans
    (hasFiniteLength_iff_exists_compositionValue (fun _ : C => (1 : ℕ)) X).symm

/-- Property. A Jordan–Hölder series without steps exists exactly on zero objects. -/
theorem exists_length_eq_zero_iff (X : C) :
    (∃ s : RelSeries (simpleQuotient X), IsJordanHolderSeries s ∧ s.length = 0) ↔
      IsZero X := by
  constructor
  · rintro ⟨s, hs, hlen⟩
    have h := hs.compositionValue_length
    rw [hlen] at h
    exact CompositionValue.length_zero_iff.1 h
  · intro hX
    obtain ⟨s, hs⟩ := exists_isJordanHolderSeries_of_compositionValue
      (CompositionValue.length_zero_iff.2 hX)
    exact ⟨s, hs, CompositionValue.length_unique hs.compositionValue_length
      (CompositionValue.length_zero_iff.2 hX)⟩

/-- Property. A Jordan–Hölder series with one step exists exactly on simple objects. -/
theorem exists_length_eq_one_iff (X : C) :
    (∃ s : RelSeries (simpleQuotient X), IsJordanHolderSeries s ∧ s.length = 1) ↔
      Simple X := by
  constructor
  · rintro ⟨s, hs, hlen⟩
    have h := hs.compositionValue_length
    rw [hlen] at h
    exact CompositionValue.length_one_iff.1 h
  · intro hX
    obtain ⟨s, hs⟩ := exists_isJordanHolderSeries_of_compositionValue
      (CompositionValue.length_one_iff.2 hX)
    exact ⟨s, hs, CompositionValue.length_unique hs.compositionValue_length
      (CompositionValue.length_one_iff.2 hX)⟩

/-! ### Values and properties -/

/-- Value. `[X : Y] = 0` for a zero object `X`. -/
theorem compositionMultiplicity_of_isZero {X : C} (hX : IsZero X) (Y : C) :
    compositionMultiplicity X Y = 0 :=
  compositionMultiplicity_eq_of_compositionValue (CompositionValue.zero X hX)

open Classical in
/-- Value. For a simple object `X`, `[X : Y]` is `1` when `X` is isomorphic to `Y` and `0`
otherwise. -/
theorem compositionMultiplicity_of_simple (X : C) [Simple X] (Y : C) :
    compositionMultiplicity X Y = if Nonempty (X ≅ Y) then 1 else 0 :=
  compositionMultiplicity_eq_of_compositionValue (CompositionValue.of_simple (isoIndicator Y) X)

/-- Value. `[Y : Y] = 1` for a simple object `Y`. -/
theorem compositionMultiplicity_self (Y : C) [Simple Y] : compositionMultiplicity Y Y = 1 := by
  classical
  rw [compositionMultiplicity_of_simple, if_pos ⟨Iso.refl Y⟩]

/-- Value. `[X : Y] = 0` when `Y` is not simple, whatever `X` is: the quotients of a
Jordan–Hölder series are simple. -/
theorem compositionMultiplicity_eq_zero_of_not_simple (X : C) {Y : C} (hY : ¬ Simple Y) :
    compositionMultiplicity X Y = 0 := by
  by_cases h : ∃ s : RelSeries (simpleQuotient X), IsJordanHolderSeries s
  · obtain ⟨s, hs⟩ := h
    rw [compositionMultiplicity_eq hs, seriesMultiplicity]
    have : IsEmpty {i : Fin s.length // IsQuotientIso (s i.castSucc) (s i.succ) Y} := by
      refine ⟨fun ⟨i, hle, ⟨e⟩⟩ => hY ?_⟩
      obtain ⟨_, hsimple⟩ : ∃ h : s i.castSucc ≤ s i.succ,
        Simple (cokernel (Subobject.ofLE _ _ h)) := s.step i
      exact Simple.of_iso e.symm
    exact Nat.card_of_isEmpty
  · exact compositionMultiplicity_of_not_exists h Y

/-- Value (the stated default). `[X : Y] = 0` when `X` has no Jordan–Hölder series. -/
theorem compositionMultiplicity_eq_zero_of_not_exists {X : C}
    (h : ¬ ∃ s : RelSeries (simpleQuotient X), IsJordanHolderSeries s) (Y : C) :
    compositionMultiplicity X Y = 0 :=
  compositionMultiplicity_of_not_exists h Y

/-- Property. `[X : Y]` depends on `X` and on `Y` only up to isomorphism. -/
theorem compositionMultiplicity_congr {X X' Y Y' : C} (e : X ≅ X') (f : Y ≅ Y') :
    compositionMultiplicity X Y = compositionMultiplicity X' Y' := by
  have hfun : isoIndicator Y = isoIndicator Y' := by
    funext Z
    classical
    exact if_congr ⟨fun ⟨g⟩ => ⟨g ≪≫ f⟩, fun ⟨g⟩ => ⟨g ≪≫ f.symm⟩⟩ rfl rfl
  by_cases h : ∃ s : RelSeries (simpleQuotient X), IsJordanHolderSeries s
  · have hv := (compositionValue_compositionMultiplicity h Y).of_iso e
    rw [hfun] at hv
    exact (compositionMultiplicity_eq_of_compositionValue hv).symm
  · have h' : ¬ ∃ s : RelSeries (simpleQuotient X'), IsJordanHolderSeries s := fun h' =>
      h (exists_isJordanHolderSeries_of_compositionValue
        ((compositionValue_compositionMultiplicity h' Y').of_iso e.symm))
    rw [compositionMultiplicity_of_not_exists h, compositionMultiplicity_of_not_exists h']

/-- Property. In a short exact sequence, the middle term has a Jordan–Hölder series exactly
when both ends have one. -/
theorem exists_isJordanHolderSeries_iff_of_shortExact {S : ShortComplex C}
    (hS : S.ShortExact) :
    (∃ s : RelSeries (simpleQuotient S.X₂), IsJordanHolderSeries s) ↔
      (∃ s : RelSeries (simpleQuotient S.X₁), IsJordanHolderSeries s) ∧
        ∃ s : RelSeries (simpleQuotient S.X₃), IsJordanHolderSeries s := by
  simp_rw [exists_isJordanHolderSeries_iff_hasFiniteLength]
  exact hasFiniteLength_iff_of_shortExact hS

/-- Property (additivity). For a short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` whose middle
term has a Jordan–Hölder series, `[X₂ : Y] = [X₁ : Y] + [X₃ : Y]`. -/
theorem compositionMultiplicity_shortExact {S : ShortComplex C} (hS : S.ShortExact)
    (h : ∃ s : RelSeries (simpleQuotient S.X₂), IsJordanHolderSeries s) (Y : C) :
    compositionMultiplicity S.X₂ Y =
      compositionMultiplicity S.X₁ Y + compositionMultiplicity S.X₃ Y := by
  obtain ⟨a, c, ha, hc, hac⟩ := CompositionValue.exists_of_shortExact
    (fun _ _ e => isoIndicator_congr Y e) hS (compositionValue_compositionMultiplicity h Y)
  rw [compositionMultiplicity_eq_of_compositionValue ha,
    compositionMultiplicity_eq_of_compositionValue hc, hac]

open Classical in
/-- Property (characterisation). On the objects with a Jordan–Hölder series, `[· : Y]` is the
only function to the natural numbers that vanishes on zero objects, is additive on short exact
sequences, and on a simple object `S` is `1` when `S` is isomorphic to `Y` and `0`
otherwise. -/
theorem eq_compositionMultiplicity_of_additive (Y : C) (m : C → ℕ)
    (h0 : ∀ X : C, IsZero X → m X = 0)
    (hadd : ∀ S : ShortComplex C, S.ShortExact → m S.X₂ = m S.X₁ + m S.X₃)
    (hsimple : ∀ S : C, Simple S → m S = if Nonempty (S ≅ Y) then 1 else 0) {X : C}
    (hX : ∃ s : RelSeries (simpleQuotient X), IsJordanHolderSeries s) :
    m X = compositionMultiplicity X Y :=
  eq_of_additive_of_compositionValue Y m h0 hadd hsimple
    (compositionValue_compositionMultiplicity hX Y)

end General

/-! ### Finite-dimensional vector spaces -/

section Vec

variable (k : Type u) [Field k]

/-- Example. For a finite-dimensional vector space `V` over a field `k`, a linear abelian
category all of whose objects have finite length, `[V : k] = dim V`. -/
theorem compositionMultiplicity_fgModuleCat (V : FGModuleCat.{u} k) :
    compositionMultiplicity V (FGModuleCat.of k k) = Module.finrank k V := by
  classical
  have hV : ∃ s : RelSeries (simpleQuotient V), IsJordanHolderSeries s :=
    (exists_isJordanHolderSeries_iff_hasFiniteLength V).2 (fgModuleCat_hasFiniteLength V)
  refine (eq_compositionMultiplicity_of_additive (FGModuleCat.of k k)
    (fun W : FGModuleCat.{u} k => Module.finrank k W) ?_ ?_ ?_ hV).symm
  · intro X hX
    exact (fgModuleCat_isZero_iff_finrank X).1 hX
  · intro S hS
    exact fgModuleCat_finrank_of_shortExact hS
  · intro S hS
    rw [if_pos (fgModuleCat_simple_iso S)]
    exact fgModuleCat_finrank_eq_one_of_simple S

/-- Example. Every Jordan–Hölder series of a finite-dimensional vector space has as many
steps as the dimension of the space. -/
theorem length_fgModuleCat (V : FGModuleCat.{u} k) {s : RelSeries (simpleQuotient V)}
    (hs : IsJordanHolderSeries s) : s.length = Module.finrank k V := by
  classical
  have h1 : seriesMultiplicity s (FGModuleCat.of k k) = s.length := by
    rw [seriesMultiplicity]
    have : ∀ i : Fin s.length,
        IsQuotientIso (s i.castSucc) (s i.succ) (FGModuleCat.of k k) := by
      intro i
      obtain ⟨hle, hsimple⟩ : ∃ h : s i.castSucc ≤ s i.succ,
        Simple (cokernel (Subobject.ofLE _ _ h)) := s.step i
      exact ⟨hle, fgModuleCat_simple_iso _⟩
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv this), Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [← h1, ← compositionMultiplicity_eq_seriesMultiplicity hs,
    compositionMultiplicity_fgModuleCat]

end Vec

/-! ### Abelian groups: an object that is not semisimple -/

section ZModFour

/-- The map `ℤ/2 → ℤ/4`, `x ↦ 2 x`. -/
def zmodTwoToFour : ZMod 2 →+ ZMod 4 :=
  AddMonoidHom.mk' (fun x => 2 * (x.val : ZMod 4)) (by decide)

/-- The reduction `ℤ/4 → ℤ/2`. -/
def zmodFourToTwo : ZMod 4 →+ ZMod 2 :=
  (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)).toAddMonoidHom

/-- The group `ℤ/2` is a simple `ℤ`-module. -/
theorem isSimpleModule_zmod_two : IsSimpleModule ℤ (ZMod 2) :=
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  (isSimpleModule_iff ..).2 (AddSubgroup.toIntSubmodule (M := ZMod 2)).symm.isSimpleOrder

/-- The short complex `0 ⟶ ℤ/2 ⟶ ℤ/4 ⟶ ℤ/2 ⟶ 0` of abelian groups. -/
def zmodFourComplex : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk (ModuleCat.ofHom zmodTwoToFour.toIntLinearMap)
    (ModuleCat.ofHom zmodFourToTwo.toIntLinearMap) (by
      ext x
      revert x
      decide)

/-- The sequence `0 ⟶ ℤ/2 ⟶ ℤ/4 ⟶ ℤ/2 ⟶ 0` is exact. -/
theorem zmodFourComplex_shortExact : zmodFourComplex.ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    revert x
    show ∀ x : ZMod 4, zmodFourToTwo x = 0 → ∃ y : ZMod 2, zmodTwoToFour y = x
    decide
  · rw [ModuleCat.mono_iff_injective]
    show Function.Injective zmodTwoToFour
    decide
  · rw [ModuleCat.epi_iff_surjective]
    show Function.Surjective zmodFourToTwo
    decide

/-- Example. In the category of abelian groups `[ℤ/4 : ℤ/2] = 2`: the series `0 ⊂ 2ℤ/4 ⊂ ℤ/4`
has both quotients isomorphic to `ℤ/2`. -/
theorem compositionMultiplicity_zmod_four :
    compositionMultiplicity (ModuleCat.of ℤ (ZMod 4)) (ModuleCat.of ℤ (ZMod 2)) = 2 := by
  have := isSimpleModule_zmod_two
  have hs : Simple (ModuleCat.of ℤ (ZMod 2)) := inferInstance
  have hser : ∃ s : RelSeries (simpleQuotient (ModuleCat.of ℤ (ZMod 2))),
      IsJordanHolderSeries s := by
    obtain ⟨s, hs, -⟩ := (exists_length_eq_one_iff _).2 hs
    exact ⟨s, hs⟩
  have h := compositionMultiplicity_shortExact zmodFourComplex_shortExact
    ((exists_isJordanHolderSeries_iff_of_shortExact zmodFourComplex_shortExact).2 ⟨hser, hser⟩)
    (ModuleCat.of ℤ (ZMod 2))
  have h1 := compositionMultiplicity_self (ModuleCat.of ℤ (ZMod 2))
  exact h.trans (congrArg₂ (· + ·) h1 h1)

/-- Non-example. The group `ℤ/4` is not the direct sum of two copies of `ℤ/2`: its
multiplicity `[ℤ/4 : ℤ/2] = 2` counts quotients of a series, not direct summands. -/
theorem not_nonempty_iso_zmod_four_prod :
    ¬ Nonempty (ModuleCat.of ℤ (ZMod 4) ≅ ModuleCat.of ℤ (ZMod 2 × ZMod 2)) := by
  rintro ⟨e⟩
  have h : ∀ y : ZMod 2 × ZMod 2, (2 : ℤ) • y = 0 := by decide
  have h1 : e.hom ((2 : ℤ) • (1 : ZMod 4)) = 0 := by
    rw [map_smul]
    exact h _
  have h2 : ((2 : ℤ) • (1 : ZMod 4)) = 0 := by
    have := congrArg e.inv h1
    simpa using this
  revert h2
  decide

end ZModFour

/-! ### Links with the series and the multiplicity -/

section Link

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Link. The relation "contained with simple quotient" is the relation
`CategoryTheory.Subobject.simpleQuotientRel`. -/
theorem simpleQuotient_eq_simpleQuotientRel (X : C) :
    simpleQuotient X = Subobject.simpleQuotientRel X :=
  rfl

/-- The chain of subobjects of a Jordan–Hölder series in the sense of the older file is
a Jordan–Hölder series in the sense of this file. -/
theorem isJordanHolderSeries_toRelSeries {X : C} (s : JordanHolderSeries X) :
    IsJordanHolderSeries (X := X) s.toRelSeries :=
  ⟨s.head_eq_bot, s.last_eq_top⟩

/-- Link. The two files count the multiplicity of an object in a series in the same way. -/
theorem seriesMultiplicity_toRelSeries {X : C} (s : JordanHolderSeries X) (Y : C) :
    seriesMultiplicity (X := X) s.toRelSeries Y = s.multiplicity Y :=
  Nat.card_congr (Equiv.subtypeEquivRight fun _ => ⟨fun ⟨_, h⟩ => h, fun h => ⟨_, h⟩⟩)

/-- Link. An object has a Jordan–Hölder series in the sense of this file exactly when it has
one in the sense of the older file. -/
theorem exists_isJordanHolderSeries_iff_nonempty {X : C} :
    (∃ s : RelSeries (simpleQuotient X), IsJordanHolderSeries s) ↔
      Nonempty (JordanHolderSeries X) :=
  ⟨fun ⟨s, hs⟩ => ⟨⟨s, hs.1, hs.2⟩⟩, fun ⟨s⟩ => ⟨_, isJordanHolderSeries_toRelSeries s⟩⟩

/-- Link. For an object `X` with a Jordan–Hölder series, `[X : Y]` is the value of
`CategoryTheory.compositionMultiplicity`, which takes its values in `ℕ∞`
and is `⊤` when `X` has no series. -/
theorem natCast_compositionMultiplicity {X : C}
    (h : ∃ s : RelSeries (simpleQuotient X), IsJordanHolderSeries s) (Y : C) :
    (compositionMultiplicity X Y : ℕ∞) = _root_.CategoryTheory.compositionMultiplicity X Y := by
  have : Nonempty (JordanHolderSeries X) := exists_isJordanHolderSeries_iff_nonempty.1 h
  have hconst : ∀ s : JordanHolderSeries X,
      (s.multiplicity Y : ℕ∞) = compositionMultiplicity X Y := fun s => by
    rw [← seriesMultiplicity_toRelSeries,
      compositionMultiplicity_eq_seriesMultiplicity (isJordanHolderSeries_toRelSeries s)]
  rw [_root_.CategoryTheory.compositionMultiplicity, iInf_congr hconst, iInf_const]

end Link

end CategoryTheory.Abelian
