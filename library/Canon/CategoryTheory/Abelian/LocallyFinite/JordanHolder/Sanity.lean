/-
Tests for the notions of `Canon.CategoryTheory.Abelian.LocallyFinite.JordanHolder`.
-/
import Canon.CategoryTheory.Abelian.LocallyFinite.JordanHolder
import Canon.Lemmas.TensorCat.CompositionMultiplicity
import Canon.Lemmas.TensorCat.CompositionMultiplicityFamily
import Canon.Lemmas.TensorCat.EventuallyIso
import Canon.Lemmas.TensorCat.FiniteLength
import Canon.Lemmas.TensorCat.JordanHolderSeries
import Canon.Lemmas.TensorCat.LengthFunction
import Canon.Lemmas.TensorCat.ModuleValues
import Canon.Lemmas.TensorCat.Vec
import Canon.Lemmas.TensorCat.VecExtension
import Canon.Lemmas.TensorCat.VecFusion
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.RingTheory.Length

/-!
# Tests for Jordan–Hölder series, composition multiplicities and locally finite categories

* `CategoryTheory.JordanHolderSeries`: an object has a series exactly when it is Artinian and
  Noetherian; the Jordan–Hölder theorem (equal lengths, equal multiplicities, equal sums of
  any weight over the factors); the subobjects increase strictly; length zero means a zero
  object and length one a simple object. Examples: `0 ⊂ k ⊂ k ⊕ k` for finite-dimensional
  vector spaces, modules of finite length, `ℤ/4`. Non-examples: `ℤ`, the chain `0 ⊂ k ⊕ k`.
* `CategoryTheory.JordanHolderSeries.factor`: the factors are simple, a function that is
  additive on short exact sequences takes on the object the sum of its values on the factors,
  and the factors of the series of the plane are lines.
* `CategoryTheory.compositionMultiplicity`: it is the multiplicity in every series, `⊤` exactly
  when there is no series, additive on short exact sequences; values on zero and simple
  objects, on vector spaces, on `ℤ/4` and on `ℤ`.
* `CategoryTheory.objectLength` and the class of an object in the Grothendieck group: they
  are computed by every series; the length of a module is Mathlib's.
* `CategoryTheory.IsLocallyFiniteAbelian`: finite-dimensional vector spaces are locally finite;
  all vector spaces, real vector spaces over the rational numbers, and the eventually constant
  sequences of vector spaces are not; the class says that morphism spaces are finite
  dimensional and every object has a Jordan–Hölder series.
* Links with `TensorCat.JordanHolderSeries`, `TensorCat.HasFiniteLength`,
  `TensorCat.IsLocallyFinite` and `CategoryTheory.Abelian.compositionMultiplicity`.
-/

namespace CategoryTheory.JordanHolderSeries

open Limits

universe w v u

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] {X : C}

/-- Link. The Jordan–Hölder series of an object are the series of
`TensorCat.JordanHolderSeries`, with the same subobjects. -/
def equivTensorCat (X : C) : JordanHolderSeries X ≃ TensorCat.JordanHolderSeries X where
  toFun t :=
    { length := t.length
      sub := t.toFun
      sub_zero := t.head_eq_bot
      sub_last := t.last_eq_top
      le_succ := fun i => (t.step i).1
      simple_cokernel := fun i => (t.step i).2 }
  invFun s :=
    { length := s.length
      toFun := s.sub
      step := fun i => ⟨s.le_succ i, s.simple_cokernel i⟩
      head_eq_bot := s.sub_zero
      last_eq_top := s.sub_last }
  left_inv _ := rfl
  right_inv _ := rfl

/-- Link. The factors of a series are the quotients of the corresponding series of
`TensorCat.JordanHolderSeries`. -/
theorem factor_eq_cokernel_equivTensorCat (s : JordanHolderSeries X) (i : Fin s.length) :
    s.factor i = cokernel (Subobject.ofLE _ _ ((equivTensorCat X s).le_succ i)) :=
  rfl

/-- Property. An object has a Jordan–Hölder series exactly when it is Artinian and Noetherian:
its subobjects satisfy the descending and the ascending chain condition. -/
theorem nonempty_iff_isArtinianObject_and_isNoetherianObject (X : C) :
    Nonempty (JordanHolderSeries X) ↔ IsArtinianObject X ∧ IsNoetherianObject X :=
  (equivTensorCat X).nonempty_congr.trans
    ((TensorCat.nonempty_jordanHolderSeries_iff_hasFiniteLength X).trans
      (TensorCat.hasFiniteLength_iff_isArtinianObject_and_isNoetherianObject X))

/-- Property. An object has a Jordan–Hölder series exactly when it is of finite length in the
sense of `CategoryTheory.IsFiniteLengthObject`. -/
theorem nonempty_iff_isFiniteLengthObject (X : C) :
    Nonempty (JordanHolderSeries X) ↔ IsFiniteLengthObject X :=
  (nonempty_iff_isArtinianObject_and_isNoetherianObject X).trans
    ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

/-- Property (the Jordan–Hölder theorem). Two Jordan–Hölder series of an object have the same
number of steps. -/
theorem length_eq_length (s t : JordanHolderSeries X) : s.length = t.length :=
  (equivTensorCat X s).length_eq (equivTensorCat X t)

/-- Property (the Jordan–Hölder theorem). Let `φ` be a function on objects, with values in a
commutative monoid, that takes the same value on isomorphic simple objects. The sum of the
values of `φ` on the factors is the same for any two Jordan–Hölder series of an object. -/
theorem sum_factor_eq_sum_factor {A : Type w} [AddCommMonoid A] (φ : C → A)
    (hφ : ∀ S T : C, Simple S → Simple T → Nonempty (S ≅ T) → φ S = φ T)
    (s t : JordanHolderSeries X) :
    ∑ i : Fin s.length, φ (s.factor i) = ∑ i : Fin t.length, φ (t.factor i) :=
  (equivTensorCat X s).sum_eq φ hφ (equivTensorCat X t)

open Classical in
/-- Property. The multiplicity of an object in a series is the sum over the steps of the
indicator of the factors isomorphic to it. -/
theorem multiplicity_eq_sum (s : JordanHolderSeries X) (Y : C) :
    s.multiplicity Y = ∑ i : Fin s.length, if Nonempty (s.factor i ≅ Y) then 1 else 0 := by
  rw [multiplicity, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]

/-- Property (the Jordan–Hölder theorem). Two Jordan–Hölder series of an object contain every
object with the same multiplicity. -/
theorem multiplicity_eq_multiplicity (s t : JordanHolderSeries X) (Y : C) :
    s.multiplicity Y = t.multiplicity Y := by
  rw [multiplicity_eq_sum, multiplicity_eq_sum]
  exact sum_factor_eq_sum_factor (Abelian.isoIndicator Y)
    (fun S T _ _ ⟨e⟩ => Abelian.isoIndicator_congr Y e) s t

/-- Property. The multiplicity of an object in a series is at most the number of steps. -/
theorem multiplicity_le_length (s : JordanHolderSeries X) (Y : C) :
    s.multiplicity Y ≤ s.length := by
  have h := Finite.card_subtype_le (fun i : Fin s.length => Nonempty (s.factor i ≅ Y))
  rwa [Nat.card_eq_fintype_card (α := Fin s.length), Fintype.card_fin] at h

/-- Property. The subobjects of a Jordan–Hölder series increase strictly: each inclusion
`Xᵢ ⊂ Xᵢ₊₁` is proper. -/
theorem strictMono_toFun (s : JordanHolderSeries X) : StrictMono s.toFun :=
  Fin.strictMono_iff_lt_succ.2 (equivTensorCat X s).sub_lt_succ

/-- Property. The objects with a Jordan–Hölder series of length zero are the zero objects. -/
theorem exists_length_eq_zero_iff (X : C) :
    (∃ s : JordanHolderSeries X, s.length = 0) ↔ IsZero X :=
  ⟨fun ⟨s, hs⟩ =>
    (TensorCat.exists_jordanHolderSeries_length_eq_zero_iff X).1 ⟨equivTensorCat X s, hs⟩,
  fun h => by
    obtain ⟨s, hs⟩ := (TensorCat.exists_jordanHolderSeries_length_eq_zero_iff X).2 h
    exact ⟨(equivTensorCat X).symm s, hs⟩⟩

/-- Property. The objects with a Jordan–Hölder series of length one are the simple objects. -/
theorem exists_length_eq_one_iff (X : C) :
    (∃ s : JordanHolderSeries X, s.length = 1) ↔ Simple X :=
  ⟨fun ⟨s, hs⟩ =>
    (TensorCat.exists_jordanHolderSeries_length_eq_one_iff X).1 ⟨equivTensorCat X s, hs⟩,
  fun h => by
    obtain ⟨s, hs⟩ := (TensorCat.exists_jordanHolderSeries_length_eq_one_iff X).2 h
    exact ⟨(equivTensorCat X).symm s, hs⟩⟩

/-- Property. Every factor of a Jordan–Hölder series is a simple object. -/
theorem simple_factor (s : JordanHolderSeries X) (i : Fin s.length) : Simple (s.factor i) :=
  (s.step i).2

/-- Property. A function on objects, with values in a cancellative commutative monoid, that is
additive on short exact sequences takes on an object the sum of its values on the factors of
any Jordan–Hölder series: the factors are the successive quotients of a filtration that
exhausts the object. -/
theorem map_eq_sum_factor {B : Type w} [AddCancelCommMonoid B] (m : C → B)
    (hadd : ∀ S : ShortComplex C, S.ShortExact → m S.X₂ = m S.X₁ + m S.X₃)
    (s : JordanHolderSeries X) : m X = ∑ i : Fin s.length, m (s.factor i) :=
  Abelian.eq_of_compositionValue_of_shortExact m hadd
    ((equivTensorCat X s).compositionValue m)

/-- Link. An object has a Jordan–Hölder series exactly when it has finite length in the sense of
`TensorCat.HasFiniteLength`. -/
theorem nonempty_iff_hasFiniteLength (X : C) :
    Nonempty (JordanHolderSeries X) ↔ TensorCat.HasFiniteLength X :=
  (equivTensorCat X).nonempty_congr.trans
    (TensorCat.nonempty_jordanHolderSeries_iff_hasFiniteLength X)

/-! ### The multiplicity `[X : Y]` -/

/-- Property (well defined). `[X : Y]` is the multiplicity of `Y` in every Jordan–Hölder series
of `X`. -/
theorem compositionMultiplicity_eq_multiplicity (s : JordanHolderSeries X) (Y : C) :
    compositionMultiplicity X Y = s.multiplicity Y := by
  have : Nonempty (JordanHolderSeries X) := ⟨s⟩
  rw [compositionMultiplicity,
    iInf_congr fun t => by rw [multiplicity_eq_multiplicity t s Y], iInf_const]

/-- Value (the stated default). `[X : Y] = ⊤` exactly when `X` has no Jordan–Hölder series. -/
theorem compositionMultiplicity_eq_top_iff (X Y : C) :
    compositionMultiplicity X Y = ⊤ ↔ IsEmpty (JordanHolderSeries X) := by
  constructor
  · intro h
    refine not_nonempty_iff.1 fun ⟨s⟩ => ?_
    rw [compositionMultiplicity_eq_multiplicity s Y] at h
    exact ENat.natCast_ne_top _ h
  · intro h
    rw [compositionMultiplicity, iInf_of_empty]

/-- Link. For an object `X` with a Jordan–Hölder series, `[X : Y]` is the natural number
`CategoryTheory.Abelian.compositionMultiplicity X Y`. -/
theorem compositionMultiplicity_eq_natCast (s : JordanHolderSeries X) (Y : C) :
    compositionMultiplicity X Y = (Abelian.compositionMultiplicity X Y : ℕ∞) := by
  have hs : Abelian.IsJordanHolderSeries (X := X) s.toRelSeries := ⟨s.head_eq_bot, s.last_eq_top⟩
  rw [compositionMultiplicity_eq_multiplicity s Y, Abelian.compositionMultiplicity_eq hs Y]
  exact congrArg _
    (Nat.card_congr (Equiv.subtypeEquivRight fun _ => ⟨fun h => ⟨_, h⟩, fun ⟨_, h⟩ => h⟩))

/-- Value. `[X : Y] = 0` for a zero object `X`. -/
theorem compositionMultiplicity_of_isZero (hX : IsZero X) (Y : C) :
    compositionMultiplicity X Y = 0 := by
  obtain ⟨s, hs⟩ := (exists_length_eq_zero_iff X).2 hX
  have h := multiplicity_le_length s Y
  rw [compositionMultiplicity_eq_multiplicity s Y]
  exact_mod_cast Nat.le_zero.1 (hs ▸ h)

open Classical in
/-- Value. For a simple object `X`, `[X : Y]` is `1` when `X` is isomorphic to `Y` and `0`
otherwise. -/
theorem compositionMultiplicity_of_simple (X : C) [Simple X] (Y : C) :
    compositionMultiplicity X Y = if Nonempty (X ≅ Y) then 1 else 0 := by
  obtain ⟨s, -⟩ := (exists_length_eq_one_iff X).2 inferInstance
  rw [compositionMultiplicity_eq_natCast s Y,
    Abelian.compositionMultiplicity_of_iso_simple (Iso.refl X) Y, Abelian.isoIndicator]
  split_ifs <;> rfl

/-- Value. `[X : Y] = 0` when `X` has a Jordan–Hölder series and `Y` is not simple: the factors
of a series are simple. -/
theorem compositionMultiplicity_eq_zero_of_not_simple (s : JordanHolderSeries X) {Y : C}
    (hY : ¬ Simple Y) : compositionMultiplicity X Y = 0 := by
  have : IsEmpty {i : Fin s.length // Nonempty (s.factor i ≅ Y)} :=
    ⟨fun ⟨i, ⟨e⟩⟩ => hY (haveI := simple_factor s i; Simple.of_iso e.symm)⟩
  rw [compositionMultiplicity_eq_multiplicity s Y, multiplicity, Nat.card_of_isEmpty]
  rfl

/-- Property. `[X : Y]` depends on `X` and on `Y` only up to isomorphism. -/
theorem compositionMultiplicity_congr {X' Y Y' : C} (e : X ≅ X') (f : Y ≅ Y') :
    compositionMultiplicity X Y = compositionMultiplicity X' Y' := by
  have hfun : Abelian.isoIndicator Y = Abelian.isoIndicator Y' := by
    funext Z
    classical
    exact if_congr ⟨fun ⟨g⟩ => ⟨g ≪≫ f⟩, fun ⟨g⟩ => ⟨g ≪≫ f.symm⟩⟩ rfl rfl
  by_cases h : Nonempty (JordanHolderSeries X)
  · obtain ⟨s⟩ := h
    obtain ⟨s'⟩ := (nonempty_iff_hasFiniteLength X').2
      (((nonempty_iff_hasFiniteLength X).1 ⟨s⟩).of_iso e)
    have hv := (Abelian.compositionValue_compositionMultiplicity
      ⟨s.toRelSeries, s.head_eq_bot, s.last_eq_top⟩ Y).of_iso e
    rw [hfun] at hv
    rw [compositionMultiplicity_eq_natCast s, compositionMultiplicity_eq_natCast s',
      Abelian.compositionMultiplicity_eq_of_compositionValue hv]
  · have h' : ¬ Nonempty (JordanHolderSeries X') := fun h' =>
      h ((nonempty_iff_hasFiniteLength X).2
        (((nonempty_iff_hasFiniteLength X').1 h').of_iso e.symm))
    rw [(compositionMultiplicity_eq_top_iff X Y).2 (not_nonempty_iff.1 h),
      (compositionMultiplicity_eq_top_iff X' Y').2 (not_nonempty_iff.1 h')]

/-- Property (additivity). For a short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0`,
`[X₂ : Y] = [X₁ : Y] + [X₃ : Y]`; both sides are `⊤` when `X₂` has no Jordan–Hölder series,
since then one of the ends has none. -/
theorem compositionMultiplicity_shortExact {S : ShortComplex C} (hS : S.ShortExact) (Y : C) :
    compositionMultiplicity S.X₂ Y =
      compositionMultiplicity S.X₁ Y + compositionMultiplicity S.X₃ Y := by
  have hiff := TensorCat.hasFiniteLength_iff_of_shortExact hS
  simp only [← nonempty_iff_hasFiniteLength] at hiff
  by_cases h : Nonempty (JordanHolderSeries S.X₂)
  · obtain ⟨⟨s₁⟩, ⟨s₃⟩⟩ := hiff.1 h
    obtain ⟨s₂⟩ := h
    obtain ⟨a, c, ha, hc, hac⟩ := TensorCat.CompositionValue.exists_of_shortExact
      (fun _ _ e => Abelian.isoIndicator_congr Y e) hS
      (Abelian.compositionValue_compositionMultiplicity
        ⟨s₂.toRelSeries, s₂.head_eq_bot, s₂.last_eq_top⟩ Y)
    rw [compositionMultiplicity_eq_natCast s₁, compositionMultiplicity_eq_natCast s₂,
      compositionMultiplicity_eq_natCast s₃,
      Abelian.compositionMultiplicity_eq_of_compositionValue ha,
      Abelian.compositionMultiplicity_eq_of_compositionValue hc, ← hac, Nat.cast_add]
  · rw [(compositionMultiplicity_eq_top_iff S.X₂ Y).2 (not_nonempty_iff.1 h)]
    by_cases h1 : Nonempty (JordanHolderSeries S.X₁)
    · have h3 : ¬ Nonempty (JordanHolderSeries S.X₃) := fun h3 => h (hiff.2 ⟨h1, h3⟩)
      rw [(compositionMultiplicity_eq_top_iff S.X₃ Y).2 (not_nonempty_iff.1 h3), add_top]
    · rw [(compositionMultiplicity_eq_top_iff S.X₁ Y).2 (not_nonempty_iff.1 h1), top_add]

end Abelian

section Modules

variable {R : Type u} [Ring R]

/-- Property. In the category of modules over a ring, a module has a Jordan–Hölder series
exactly when it has finite length in Mathlib's sense. -/
theorem nonempty_moduleCat_iff (M : ModuleCat.{v} R) :
    Nonempty (JordanHolderSeries M) ↔ IsFiniteLength R M := by
  rw [(equivTensorCat M).nonempty_congr, TensorCat.nonempty_jordanHolderSeries_iff_hasFiniteLength]
  constructor
  · intro h
    induction h with
    | zero X hX => exact TensorCat.moduleCat_isFiniteLength_of_isZero hX
    | step i p w hi hp _ hZ ih =>
      exact TensorCat.moduleCat_isFiniteLength_of_simple_cokernel i p w hi hp ih hZ
  · intro h
    exact TensorCat.moduleCat_induction_of_isFiniteLength TensorCat.HasFiniteLength.zero
      TensorCat.HasFiniteLength.step h

/-- Value. The number of steps of a Jordan–Hölder series of a module is Mathlib's length of
the module. -/
theorem moduleCat_length_eq (M : ModuleCat.{v} R) (s : JordanHolderSeries M) :
    Module.length R M = s.length :=
  (equivTensorCat M s).moduleCat_length

/-- Value. The Jordan–Hölder series of a vector space of finite dimension `n` have `n`
steps. -/
theorem length_eq_finrank (k : Type u) [Field k] (V : ModuleCat.{v} k) [Module.Finite k V]
    (s : JordanHolderSeries V) : s.length = Module.finrank k V := by
  have h := moduleCat_length_eq V s
  rw [Module.length_eq_finrank] at h
  exact_mod_cast h.symm

/-- Example. The cyclic group of order four has a Jordan–Hölder series; it is not a direct sum
of simple groups. -/
theorem nonempty_zmod_four : Nonempty (JordanHolderSeries (ModuleCat.of ℤ (ZMod 4))) :=
  (nonempty_moduleCat_iff _).2 TensorCat.isFiniteLength_zmod_four

/-- Non-example. The abelian group of integers has no Jordan–Hölder series. -/
theorem isEmpty_int : IsEmpty (JordanHolderSeries (ModuleCat.of ℤ ℤ)) :=
  not_nonempty_iff.1 fun h => TensorCat.not_isFiniteLength_int ((nonempty_moduleCat_iff _).1 h)

/-- Value (the stated default). `[ℤ : Y] = ⊤` for the abelian group of integers, which has no
Jordan–Hölder series. -/
theorem compositionMultiplicity_int (Y : ModuleCat.{0} ℤ) :
    compositionMultiplicity (ModuleCat.of ℤ ℤ) Y = ⊤ :=
  (compositionMultiplicity_eq_top_iff _ Y).2 isEmpty_int

end Modules

section Plane

variable (k : Type u) [Field k]

/-- The inclusion of the first axis in the plane is a monomorphism of finite-dimensional
vector spaces. -/
theorem mono_inl : Mono (FGModuleCat.ofHom (LinearMap.inl k k k)) :=
  (TensorCat.fgModuleCat_mono_iff_injective _).2 LinearMap.inl_injective

attribute [local instance] mono_inl

/-- The line is a simple finite-dimensional vector space. -/
theorem simple_line : Simple (FGModuleCat.of k k) :=
  TensorCat.fgModuleCat_simple_field

attribute [local instance] simple_line

/-- The quotient of the plane by its first axis is a simple finite-dimensional vector space:
it has dimension one. -/
theorem simple_cokernel_inl : Simple (cokernel (FGModuleCat.ofHom (LinearMap.inl k k k))) := by
  have hS : (ShortComplex.mk (FGModuleCat.ofHom (LinearMap.inl k k k)) (cokernel.π _)
      (cokernel.condition _)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel _) inferInstance inferInstance
  have h := TensorCat.fgModuleCat_finrank_of_shortExact hS
  have h1 : Module.finrank k (FGModuleCat.of k (k × k)) = 2 := by
    change Module.finrank k (k × k) = 2
    rw [Module.finrank_prod, Module.finrank_self]
  have h2 : Module.finrank k (FGModuleCat.of k k) = 1 := Module.finrank_self k
  refine TensorCat.fgModuleCat_simple_of_finrank_eq_one ?_
  dsimp only at h
  omega

/-- Example. In the category of finite-dimensional vector spaces over a field `k` the plane
`k ⊕ k` has the Jordan–Hölder series `0 ⊂ k ⊂ k ⊕ k`, whose middle term is the first axis: it
has two steps and both of its factors are isomorphic to `k`. -/
theorem exists_series_plane :
    ∃ s : JordanHolderSeries (FGModuleCat.of k (k × k)), s.length = 2 ∧
      s.toFun 1 = Subobject.mk (FGModuleCat.ofHom (LinearMap.inl k k k)) ∧
      ∀ j : Fin s.length, Nonempty (s.factor j ≅ FGModuleCat.of k k) := by
  have := simple_cokernel_inl k
  exact ⟨(equivTensorCat _).symm
      (TensorCat.JordanHolderSeries.ofExtension (FGModuleCat.ofHom (LinearMap.inl k k k))),
    rfl, rfl, fun j =>
    haveI := simple_factor ((equivTensorCat _).symm
      (TensorCat.JordanHolderSeries.ofExtension (FGModuleCat.ofHom (LinearMap.inl k k k)))) j
    TensorCat.fgModuleCat_simple_iso _⟩

/-- Value. Every Jordan–Hölder series of a finite-dimensional vector space `V` has `dim V`
steps, and all its factors are isomorphic to the line. -/
theorem length_fgModuleCat (V : FGModuleCat.{u} k) (s : JordanHolderSeries V) :
    s.length = Module.finrank k V ∧
      ∀ j : Fin s.length, Nonempty (s.factor j ≅ FGModuleCat.of k k) :=
  ⟨by
    have h := map_eq_sum_factor (fun W : FGModuleCat.{u} k => Module.finrank k W)
      (fun S hS => TensorCat.fgModuleCat_finrank_of_shortExact hS) s
    have h1 : ∀ i : Fin s.length, Module.finrank k (s.factor i) = 1 := fun i =>
      haveI := simple_factor s i
      TensorCat.fgModuleCat_finrank_eq_one_of_simple _
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one] at h
    exact h.symm,
  fun j => haveI := simple_factor s j; TensorCat.fgModuleCat_simple_iso _⟩

/-- Non-example. The chain `0 ⊂ k ⊕ k` is not a Jordan–Hölder series of the plane: the plane has
no series with one step. -/
theorem not_exists_length_eq_one_plane :
    ¬ ∃ s : JordanHolderSeries (FGModuleCat.of k (k × k)), s.length = 1 := by
  rintro ⟨s, hs⟩
  have h := (length_fgModuleCat k _ s).1
  rw [hs] at h
  have h2 : Module.finrank k (FGModuleCat.of k (k × k)) = 2 := by
    change Module.finrank k (k × k) = 2
    rw [Module.finrank_prod, Module.finrank_self]
  omega

/-- Example. `[V : k] = dim V` for a finite-dimensional vector space `V` over a field `k`. -/
theorem compositionMultiplicity_fgModuleCat (V : FGModuleCat.{u} k) :
    compositionMultiplicity V (FGModuleCat.of k k) = Module.finrank k V := by
  obtain ⟨s⟩ := (nonempty_iff_hasFiniteLength V).2 (TensorCat.fgModuleCat_hasFiniteLength V)
  obtain ⟨hlen, hf⟩ := length_fgModuleCat k V s
  rw [compositionMultiplicity_eq_multiplicity s, multiplicity,
    Nat.card_congr (Equiv.subtypeUnivEquiv hf), Nat.card_eq_fintype_card, Fintype.card_fin, hlen]

/-- Value. `[k ⊕ k : k] = 2` for the plane over a field `k`. -/
theorem compositionMultiplicity_plane :
    compositionMultiplicity (FGModuleCat.of k (k × k)) (FGModuleCat.of k k) = 2 := by
  rw [compositionMultiplicity_fgModuleCat]
  have h2 : Module.finrank k (FGModuleCat.of k (k × k)) = 2 := by
    change Module.finrank k (k × k) = 2
    rw [Module.finrank_prod, Module.finrank_self]
  rw [h2]
  rfl

end Plane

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

/-- Example. In the category of abelian groups `[ℤ/4 : ℤ/2] = 2`, although `ℤ/4` is not a sum
of two copies of `ℤ/2`. -/
theorem compositionMultiplicity_zmod_four :
    compositionMultiplicity (ModuleCat.of ℤ (ZMod 4)) (ModuleCat.of ℤ (ZMod 2)) = 2 := by
  have := isSimpleModule_zmod_two
  have hs : Simple (ModuleCat.of ℤ (ZMod 2)) := inferInstance
  have h1 : compositionMultiplicity (ModuleCat.of ℤ (ZMod 2)) (ModuleCat.of ℤ (ZMod 2)) = 1 := by
    classical
    rw [compositionMultiplicity_of_simple, if_pos ⟨Iso.refl _⟩]
  have h := compositionMultiplicity_shortExact zmodFourComplex_shortExact
    (ModuleCat.of ℤ (ZMod 2))
  change compositionMultiplicity (ModuleCat.of ℤ (ZMod 4)) _ =
    compositionMultiplicity (ModuleCat.of ℤ (ZMod 2)) _ +
      compositionMultiplicity (ModuleCat.of ℤ (ZMod 2)) _ at h
  rw [h, h1]
  rfl

/-- Value. Every Jordan–Hölder series of `ℤ/4` has two steps, and both of its factors are
isomorphic to `ℤ/2`. -/
theorem factor_zmod_four (s : JordanHolderSeries (ModuleCat.of ℤ (ZMod 4))) :
    s.length = 2 ∧ ∀ i : Fin s.length, Nonempty (s.factor i ≅ ModuleCat.of ℤ (ZMod 2)) := by
  classical
  have := isSimpleModule_zmod_two
  have hlen : s.length = 2 := by
    have h : Module.length ℤ (ZMod 4) = s.length := moduleCat_length_eq _ s
    have hex : Function.Exact zmodTwoToFour.toIntLinearMap zmodFourToTwo.toIntLinearMap := by
      intro x
      revert x
      show ∀ x : ZMod 4, zmodFourToTwo x = 0 ↔ ∃ y : ZMod 2, zmodTwoToFour y = x
      decide
    rw [Module.length_eq_add_of_exact zmodTwoToFour.toIntLinearMap zmodFourToTwo.toIntLinearMap
      (show Function.Injective zmodTwoToFour by decide)
      (show Function.Surjective zmodFourToTwo by decide) hex, Module.length_eq_one,
      one_add_one_eq_two] at h
    exact_mod_cast h.symm
  refine ⟨hlen, fun i => ?_⟩
  have h2 := compositionMultiplicity_zmod_four
  rw [compositionMultiplicity_eq_multiplicity s] at h2
  have h2' : s.multiplicity (ModuleCat.of ℤ (ZMod 2)) = 2 := by exact_mod_cast h2
  by_contra hi
  have hlt : s.multiplicity (ModuleCat.of ℤ (ZMod 2)) < s.length := by
    rw [multiplicity, Nat.card_eq_fintype_card, Fintype.card_subtype]
    calc (Finset.univ.filter fun j : Fin s.length =>
          Nonempty (s.factor j ≅ ModuleCat.of ℤ (ZMod 2))).card
        < (Finset.univ : Finset (Fin s.length)).card :=
          Finset.card_lt_card (Finset.filter_ssubset.2 ⟨i, Finset.mem_univ i, hi⟩)
      _ = s.length := by simp
  omega

/-- Value. `[ℤ/4 : ℤ/3] = 0`: the simple group `ℤ/3` is not a factor of `ℤ/4`, whose series
have two steps. -/
theorem compositionMultiplicity_zmod_four_zmod_three :
    compositionMultiplicity (ModuleCat.of ℤ (ZMod 4)) (ModuleCat.of ℤ (ZMod 3)) = 0 := by
  obtain ⟨s⟩ := nonempty_zmod_four
  have : IsEmpty {i : Fin s.length // Nonempty (s.factor i ≅ ModuleCat.of ℤ (ZMod 3))} :=
    ⟨fun ⟨i, ⟨e⟩⟩ => by
      obtain ⟨e'⟩ := (factor_zmod_four s).2 i
      have h := Fintype.card_congr (e'.symm ≪≫ e).toLinearEquiv.toEquiv
      change Fintype.card (ZMod 2) = Fintype.card (ZMod 3) at h
      rw [ZMod.card, ZMod.card] at h
      omega⟩
  rw [compositionMultiplicity_eq_multiplicity s, multiplicity, Nat.card_of_isEmpty]
  rfl

end ZModFour

/-! ### Tests on the vector spaces over the rational numbers -/

section Rat

/-- Property. A rational vector space with a Jordan–Hölder series without steps is zero. -/
theorem isZero_of_length_eq_zero_rat :
    ∀ (X : ModuleCat.{0} ℚ) (s : JordanHolderSeries X), s.length = 0 → IsZero X :=
  fun X s hs => (exists_length_eq_zero_iff X).1 ⟨s, hs⟩

/-- Property. A rational vector space with a Jordan–Hölder series with one step is simple. -/
theorem simple_of_length_eq_one_rat :
    ∀ (X : ModuleCat.{0} ℚ) (s : JordanHolderSeries X), s.length = 1 → Simple X :=
  fun X s hs => (exists_length_eq_one_iff X).1 ⟨s, hs⟩

/-- Property. A rational vector space with a Jordan–Hölder series with two steps is not
simple. -/
theorem not_simple_of_length_eq_two_rat :
    ∀ (X : ModuleCat.{0} ℚ) (s : JordanHolderSeries X), s.length = 2 → ¬ Simple X :=
  fun X s hs hX => by
    obtain ⟨t, ht⟩ := (exists_length_eq_one_iff X).2 hX
    have h := length_eq_length s t
    omega

end Rat

end CategoryTheory.JordanHolderSeries

namespace CategoryTheory

open Limits

universe w v u

/-! ### The length of an object and its class in the Grothendieck group -/

section Length

variable {C : Type u} [Category.{v} C] [Abelian C] {X : C}

/-- Property (well defined). The length of an object is the number of steps of every one of its
Jordan–Hölder series. -/
theorem objectLength_eq_length (s : JordanHolderSeries X) : objectLength X = s.length := by
  have : Nonempty (JordanHolderSeries X) := ⟨s⟩
  rw [objectLength, iInf_congr fun t => by rw [JordanHolderSeries.length_eq_length t s],
    iInf_const]

/-- Value (the stated default). The length of an object is `⊤` exactly when it has no
Jordan–Hölder series. -/
theorem objectLength_eq_top_iff (X : C) : objectLength X = ⊤ ↔ IsEmpty (JordanHolderSeries X) := by
  constructor
  · intro h
    refine not_nonempty_iff.1 fun ⟨s⟩ => ?_
    rw [objectLength_eq_length s] at h
    exact ENat.natCast_ne_top _ h
  · intro h
    rw [objectLength, iInf_of_empty]

/-- Value. The length of a module, as an object of the category of modules, is Mathlib's length
of the module, infinite or not. -/
theorem objectLength_moduleCat {R : Type u} [Ring R] (M : ModuleCat.{v} R) :
    objectLength M = Module.length R M := by
  by_cases h : Nonempty (JordanHolderSeries M)
  · obtain ⟨s⟩ := h
    rw [objectLength_eq_length s, JordanHolderSeries.moduleCat_length_eq M s]
  · rw [(objectLength_eq_top_iff M).2 (not_nonempty_iff.1 h)]
    by_contra hne
    exact h ((JordanHolderSeries.nonempty_moduleCat_iff M).2
      (Module.length_ne_top_iff.1 (Ne.symm hne)))

/-- Value. A finite-dimensional vector space has length its dimension. -/
theorem objectLength_fgModuleCat (k : Type u) [Field k] (V : FGModuleCat.{u} k) :
    objectLength V = Module.finrank k V := by
  obtain ⟨s⟩ := (JordanHolderSeries.nonempty_iff_hasFiniteLength V).2
    (TensorCat.fgModuleCat_hasFiniteLength V)
  rw [objectLength_eq_length s, (JordanHolderSeries.length_fgModuleCat k V s).1]

/-- Property. The coefficient of the class of a simple object `Y` in the class of a
Jordan–Hölder series is the multiplicity of `Y` in the series. -/
theorem grothendieckClass_apply (s : JordanHolderSeries X) (Y : C) (hY : Simple Y) :
    s.grothendieckClass ⟨Quotient.mk _ Y, Y, hY, rfl⟩ = s.multiplicity Y := by
  classical
  rw [JordanHolderSeries.grothendieckClass, Finsupp.finsetSum_apply,
    JordanHolderSeries.multiplicity_eq_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.single_apply]
  have hiff : ((⟨Quotient.mk _ (s.factor i), s.factor i, Exists.snd (s.step i), rfl⟩ :
      simpleIsoClasses C) = ⟨Quotient.mk _ Y, Y, hY, rfl⟩) ↔ Nonempty (s.factor i ≅ Y) :=
    ⟨fun h => Quotient.exact (congrArg Subtype.val h), fun h => Subtype.ext (Quotient.sound h)⟩
  by_cases h : Nonempty (s.factor i ≅ Y)
  · rw [if_pos (hiff.2 h), if_pos h, Nat.cast_one]
  · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h, Nat.cast_zero]

/-- Property (well defined). The class of an object in the Grothendieck group is the class of
every one of its Jordan–Hölder series. -/
theorem simpleGrothendieckGroup_of_eq (s : JordanHolderSeries X) :
    SimpleGrothendieckGroup.of X = s.grothendieckClass := by
  have h : Nonempty (JordanHolderSeries X) := ⟨s⟩
  rw [SimpleGrothendieckGroup.of, dif_pos h]
  ext ⟨c, Y, hY, rfl⟩
  rw [grothendieckClass_apply _ Y hY, grothendieckClass_apply _ Y hY,
    JordanHolderSeries.multiplicity_eq_multiplicity h.some s Y]

end Length

/-! ### Locally finite abelian categories -/

section LocallyFinite

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]

/-- Property. A linear abelian category is locally finite exactly when its morphism spaces are
finite dimensional and each of its objects has a Jordan–Hölder series. -/
theorem isLocallyFiniteAbelian_iff_nonempty_jordanHolderSeries :
    IsLocallyFiniteAbelian k C ↔
      (∀ X Y : C, FiniteDimensional k (X ⟶ Y)) ∧ ∀ X : C, Nonempty (JordanHolderSeries X) :=
  ⟨fun h => ⟨h.finiteDimensional_hom, fun X =>
    (JordanHolderSeries.nonempty_iff_isFiniteLengthObject X).2 (h.isFiniteLengthObject X)⟩,
  fun h => ⟨h.1, fun X => (JordanHolderSeries.nonempty_iff_isFiniteLengthObject X).1 (h.2 X)⟩⟩

/-- Property. A linear abelian category is locally finite exactly when its morphism spaces are
finite dimensional and each of its objects is Artinian and Noetherian; locally finite categories
are also called artinian. -/
theorem isLocallyFiniteAbelian_iff_isArtinianObject_and_isNoetherianObject :
    IsLocallyFiniteAbelian k C ↔
      (∀ X Y : C, FiniteDimensional k (X ⟶ Y)) ∧
        ∀ X : C, IsArtinianObject X ∧ IsNoetherianObject X :=
  ⟨fun h => ⟨h.finiteDimensional_hom, fun X =>
    ⟨(h.isFiniteLengthObject X).1, (h.isFiniteLengthObject X).2⟩⟩,
  fun h => ⟨h.1, fun X => ⟨(h.2 X).1, (h.2 X).2⟩⟩⟩

/-- Link. A linear abelian category is locally finite exactly when it is locally finite in the
sense of `TensorCat.IsLocallyFinite`. -/
theorem isLocallyFiniteAbelian_iff_isLocallyFinite :
    IsLocallyFiniteAbelian k C ↔ TensorCat.IsLocallyFinite k C := by
  rw [isLocallyFiniteAbelian_iff_nonempty_jordanHolderSeries]
  exact ⟨fun h =>
    { abelian := ⟨inferInstance, rfl⟩
      finite_hom := h.1
      hasFiniteLength := fun X => (JordanHolderSeries.nonempty_iff_hasFiniteLength X).1 (h.2 X) },
  fun h => ⟨h.finite_hom, fun X =>
    (JordanHolderSeries.nonempty_iff_hasFiniteLength X).2 (h.hasFiniteLength X)⟩⟩

variable {C}

/-- Property. In a locally finite abelian category every multiplicity `[X : Y]` and every length
is finite. -/
theorem compositionMultiplicity_ne_top_of_isLocallyFiniteAbelian [IsLocallyFiniteAbelian k C]
    (X Y : C) : compositionMultiplicity X Y ≠ ⊤ ∧ objectLength X ≠ ⊤ := by
  obtain ⟨s⟩ := ((isLocallyFiniteAbelian_iff_nonempty_jordanHolderSeries k C).1 inferInstance).2 X
  rw [JordanHolderSeries.compositionMultiplicity_eq_multiplicity s Y, objectLength_eq_length s]
  exact ⟨ENat.natCast_ne_top _, ENat.natCast_ne_top _⟩

/-- Property (Schur's lemma). Over an algebraically closed field, the endomorphisms of a simple
object of a locally finite abelian category are the scalars. -/
theorem finrank_end_eq_one_of_isLocallyFiniteAbelian [IsAlgClosed k] [IsLocallyFiniteAbelian k C]
    (X : C) [Simple X] : Module.finrank k (X ⟶ X) = 1 :=
  haveI := IsLocallyFiniteAbelian.finiteDimensional_hom (k := k) X X
  finrank_endomorphism_simple_eq_one k X

end LocallyFinite

section LocallyFiniteExamples

/-- Example. The finite-dimensional vector spaces over a field `k` are a locally finite abelian
category over `k`. -/
theorem isLocallyFiniteAbelian_fgModuleCat (k : Type u) [Field k] :
    IsLocallyFiniteAbelian k (FGModuleCat.{u} k) :=
  (isLocallyFiniteAbelian_iff_nonempty_jordanHolderSeries k _).2
    ⟨fun _ _ => inferInstance, fun V =>
      (JordanHolderSeries.nonempty_iff_hasFiniteLength V).2
        (TensorCat.fgModuleCat_hasFiniteLength V)⟩

/-- Non-example. All vector spaces over a field are not a locally finite category: a space of
countably infinite dimension has endomorphisms of infinite dimension, and no Jordan–Hölder
series. -/
theorem not_isLocallyFiniteAbelian_moduleCat (k : Type u) [Field k] :
    ¬ IsLocallyFiniteAbelian k (ModuleCat.{u} k) := by
  intro h
  let V : ModuleCat.{u} k := ModuleCat.of k (ℕ →₀ k)
  have h1 : Module.Finite k (V ⟶ V) := h.finiteDimensional_hom V V
  exact TensorCat.not_finite_end_finsupp_nat k
    (Module.Finite.equiv (ModuleCat.homLinearEquiv (S := k) (M := V) (N := V)))

/-- Non-example. Clause (i) does not follow from clause (ii). Every finite-dimensional real
vector space has a Jordan–Hölder series, but these spaces are not a locally finite category
over the rational numbers: the endomorphisms of the line are the real numbers. -/
theorem not_isLocallyFiniteAbelian_rat_real :
    (∀ V : FGModuleCat.{0} ℝ, Nonempty (JordanHolderSeries V)) ∧
      ¬ IsLocallyFiniteAbelian ℚ (FGModuleCat.{0} ℝ) :=
  ⟨fun V => (JordanHolderSeries.nonempty_iff_hasFiniteLength V).2
    (TensorCat.fgModuleCat_hasFiniteLength V),
  fun h => TensorCat.fgModuleCat_not_finite_end ℚ ℝ TensorCat.not_finite_rat_real
    (h.finiteDimensional_hom _ _)⟩

/-- Non-example. Clause (ii) does not follow from clause (i). The sequences
`V₀ ⟶ V₁ ⟶ V₂ ⟶ ⋯` of finite-dimensional vector spaces whose maps are isomorphisms from some
index on, with the commuting ladders as morphisms, are an abelian category with
finite-dimensional morphism spaces. It is not locally finite: the constant sequence
`K ⟶ K ⟶ ⋯` contains the sequences `0 ⟶ ⋯ ⟶ 0 ⟶ K ⟶ K ⟶ ⋯` as a strictly decreasing chain of
subobjects, so it has no Jordan–Hölder series. -/
theorem not_isLocallyFiniteAbelian_eventuallyIso (K : Type u) [Field K] :
    (∀ X Y : (TensorCat.Sequences.eventuallyIso K).FullSubcategory,
        FiniteDimensional K (X ⟶ Y)) ∧
      ¬ IsLocallyFiniteAbelian K (TensorCat.Sequences.eventuallyIso K).FullSubcategory :=
  ⟨TensorCat.Sequences.eventuallyIso_finite_hom, fun h =>
    TensorCat.Sequences.not_isArtinianObject_tail K
      (h.isFiniteLengthObject (TensorCat.Sequences.tail K 0)).1⟩

end LocallyFiniteExamples

end CategoryTheory
