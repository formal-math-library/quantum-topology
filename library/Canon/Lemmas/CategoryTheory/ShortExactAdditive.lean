/-
Functions on the objects of a category that are additive on short exact sequences.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Functions additive on short exact sequences

Let `φ` be a function from the objects of a category to a commutative monoid with cancellation
such that `φ Y = φ X + φ Z` for every short exact sequence `0 ⟶ X ⟶ Y ⟶ Z ⟶ 0`. This file
proves the first consequences, in a form that does not mention any Grothendieck group so
that it applies to classes in a Grothendieck group and to dimensions alike: `φ` vanishes on
zero objects, is constant on isomorphism classes, and is additive on finite direct sums.

It also records the short exact sequences used: the ones built from a zero object and an
isomorphism, and the split ones attached to binary and finite biproducts; and that tensoring
with an object that has duals preserves finite limits and colimits, hence short exact
sequences.
-/

namespace CategoryTheory

open Limits

universe v u

variable {C : Type u} [Category.{v} C]

namespace ShortComplex

section ZeroMorphisms

variable [HasZeroMorphisms C]

/-- The sequence of zero maps `X ⟶ X ⟶ X` on a zero object `X` is short exact. -/
theorem shortExact_of_isZero {X : C} (hX : IsZero X) :
    (ShortComplex.mk (0 : X ⟶ X) (0 : X ⟶ X) zero_comp).ShortExact where
  exact := exact_of_isZero_X₂ _ hX
  mono_f := ⟨fun _ _ _ => hX.eq_of_tgt _ _⟩
  epi_g := ⟨fun _ _ _ => hX.eq_of_src _ _⟩

end ZeroMorphisms

section Preadditive

variable [Preadditive C]

/-- An isomorphism `X ≅ Y` followed by the map to a zero object `Z` is a short exact
sequence `0 ⟶ X ⟶ Y ⟶ Z ⟶ 0`. -/
theorem shortExact_of_iso_of_isZero {X Y Z : C} (e : X ≅ Y) (hZ : IsZero Z) :
    (ShortComplex.mk e.hom (0 : Y ⟶ Z) comp_zero).ShortExact := by
  have : HasZeroObject C := ⟨⟨Z, hZ⟩⟩
  exact (Splitting.ofIsIsoOfIsZero _ (inferInstanceAs (IsIso e.hom)) hZ).shortExact

/-- The map from a zero object `Z` followed by an isomorphism `X ≅ Y` is a short exact
sequence `0 ⟶ Z ⟶ X ⟶ Y ⟶ 0`. -/
theorem shortExact_of_isZero_of_iso {Z X Y : C} (hZ : IsZero Z) (e : X ≅ Y) :
    (ShortComplex.mk (0 : Z ⟶ X) e.hom zero_comp).ShortExact := by
  have : HasZeroObject C := ⟨⟨Z, hZ⟩⟩
  exact (Splitting.ofIsZeroOfIsIso _ hZ (inferInstanceAs (IsIso e.hom))).shortExact

/-- The inclusion of the first summand and the projection to the second summand of a binary
direct sum form a short exact sequence. -/
theorem shortExact_of_binaryBicone [HasZeroObject C] {X Y : C} (b : BinaryBicone X Y)
    (hb : b.IsBilimit) : (ShortComplex.mk b.inl b.snd b.inl_snd).ShortExact :=
  Splitting.shortExact
    { r := b.fst
      s := b.inr
      f_r := b.inl_fst
      s_g := b.inr_snd
      id := IsBilimit.binary_total hb }

/-- In a direct sum indexed by `Fin (n + 1)`, the inclusion of the summand of index `0` and
the projection to the direct sum of the other summands form a short exact sequence. -/
theorem shortExact_biproduct_succ [HasFiniteBiproducts C] {n : ℕ} (S : Fin (n + 1) → C) :
    (ShortComplex.mk (biproduct.ι S 0)
      (biproduct.lift fun i : Fin n => biproduct.π S i.succ)
      (by
        ext i
        simp [biproduct.ι_π_ne S (Fin.succ_ne_zero i).symm])).ShortExact := by
  have : HasZeroObject C := hasZeroObject_of_hasFiniteBiproducts C
  refine Splitting.shortExact
    { r := biproduct.π S 0
      s := biproduct.desc fun i : Fin n => biproduct.ι S i.succ
      f_r := by simp
      s_g := ?_
      id := ?_ }
  · ext i j
    by_cases h : i = j
    · subst h
      simp
    · simp [biproduct.ι_π_ne _ (Ne.symm h),
        biproduct.ι_π_ne S (fun h' : j.succ = i.succ => h (Fin.succ_injective _ h').symm)]
  · dsimp
    rw [biproduct.lift_desc, ← biproduct.total (f := S), Fin.sum_univ_succ]

end Preadditive

end ShortComplex

/-! ### Functions additive on short exact sequences -/

namespace AdditiveOnShortExact

variable {A : Type*} [AddCancelCommMonoid A] (φ : C → A)

section ZeroMorphisms

variable [HasZeroMorphisms C]
  (hφ : ∀ S : ShortComplex C, S.ShortExact → φ S.X₂ = φ S.X₁ + φ S.X₃)

include hφ

/-- A function additive on short exact sequences vanishes on zero objects. -/
theorem map_isZero {X : C} (hX : IsZero X) : φ X = 0 := by
  have h := hφ _ (ShortComplex.shortExact_of_isZero hX)
  dsimp at h
  exact add_eq_left.1 h.symm

end ZeroMorphisms

section Preadditive

variable [Preadditive C]
  (hφ : ∀ S : ShortComplex C, S.ShortExact → φ S.X₂ = φ S.X₁ + φ S.X₃)

include hφ

/-- A function additive on short exact sequences takes the same value on isomorphic
objects, in a category with a zero object. -/
theorem map_iso [HasZeroObject C] {X Y : C} (e : X ≅ Y) : φ X = φ Y := by
  have h := hφ _ (ShortComplex.shortExact_of_iso_of_isZero e (isZero_zero C))
  dsimp at h
  rw [h, map_isZero φ hφ (isZero_zero C), add_zero]

/-- A function additive on short exact sequences is additive on binary direct sums, given
as bicones. -/
theorem map_binaryBicone [HasZeroObject C] {X Y : C} (b : BinaryBicone X Y)
    (hb : b.IsBilimit) : φ b.pt = φ X + φ Y :=
  hφ _ (ShortComplex.shortExact_of_binaryBicone b hb)

/-- A function additive on short exact sequences is additive on binary direct sums. -/
theorem map_biprod [HasZeroObject C] (X Y : C) [HasBinaryBiproduct X Y] :
    φ (X ⊞ Y) = φ X + φ Y :=
  map_binaryBicone φ hφ _ (BinaryBiproduct.isBilimit X Y)

/-- A function additive on short exact sequences is additive on finite direct sums. -/
theorem map_biproduct [HasFiniteBiproducts C] {n : ℕ} (S : Fin n → C) :
    φ (⨁ S) = ∑ i, φ (S i) := by
  induction n with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    refine map_isZero φ hφ ((IsZero.iff_id_eq_zero _).2 ?_)
    rw [← biproduct.total (f := S), Finset.univ_eq_empty, Finset.sum_empty]
  | succ n ih =>
    have h := hφ _ (ShortComplex.shortExact_biproduct_succ S)
    dsimp at h
    rw [h, ih, Fin.sum_univ_succ]

/-- A function additive on short exact sequences is additive on finite direct sums, given
as bicones. -/
theorem map_bicone [HasFiniteBiproducts C] {n : ℕ} {S : Fin n → C} (b : Bicone S)
    (hb : b.IsBilimit) : φ b.pt = ∑ i, φ (S i) := by
  have : HasZeroObject C := hasZeroObject_of_hasFiniteBiproducts C
  rw [map_iso φ hφ (biproduct.uniqueUpToIso S hb), map_biproduct φ hφ S]

end Preadditive

end AdditiveOnShortExact

namespace MonoidalCategory

variable [MonoidalCategory C]

/-- Tensoring on the left with an object that has a right dual preserves finite limits: it
is a right adjoint. -/
theorem preservesFiniteLimits_tensorLeft_of_hasRightDual (U : C) [HasRightDual U] :
    PreservesFiniteLimits (tensorLeft U) := by
  have : PreservesLimitsOfSize.{0, 0} (tensorLeft U) :=
    (tensorLeftAdjunction U (Uᘁ)).rightAdjoint_preservesLimits
  exact ⟨fun J _ _ => inferInstance⟩

/-- Tensoring on the left with an object that has a left dual preserves finite colimits: it
is a left adjoint. -/
theorem preservesFiniteColimits_tensorLeft_of_hasLeftDual (U : C) [HasLeftDual U] :
    PreservesFiniteColimits (tensorLeft U) := by
  have : PreservesColimitsOfSize.{0, 0} (tensorLeft U) :=
    (tensorLeftAdjunction (ᘁU) U).leftAdjoint_preservesColimits
  exact ⟨fun J _ _ => inferInstance⟩

/-- Tensoring on the right with an object that has a left dual preserves finite limits: it
is a right adjoint. -/
theorem preservesFiniteLimits_tensorRight_of_hasLeftDual (V : C) [HasLeftDual V] :
    PreservesFiniteLimits (tensorRight V) := by
  have : PreservesLimitsOfSize.{0, 0} (tensorRight V) :=
    (tensorRightAdjunction (ᘁV) V).rightAdjoint_preservesLimits
  exact ⟨fun J _ _ => inferInstance⟩

/-- Tensoring on the right with an object that has a right dual preserves finite colimits:
it is a left adjoint. -/
theorem preservesFiniteColimits_tensorRight_of_hasRightDual (V : C) [HasRightDual V] :
    PreservesFiniteColimits (tensorRight V) := by
  have : PreservesColimitsOfSize.{0, 0} (tensorRight V) :=
    (tensorRightAdjunction V (Vᘁ)).leftAdjoint_preservesColimits
  exact ⟨fun J _ _ => inferInstance⟩

end MonoidalCategory

end CategoryTheory
