/-
Simple objects and biproducts: a simple object is a biproduct of simple objects only in the
trivial way, and the class of a finite biproduct in the Grothendieck ring is the sum of the
classes of the summands.
-/
import Canon.Lemmas.CategoryTheory.ShortExactAdditive
import Canon.Lemmas.TensorCat.VecG.Simples
import Canon.TensorCat.Grothendieck
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Simple

/-!
# Simple objects and biproducts

* `CategoryTheory.Simple.exists_unique_of_iso_biproduct`: a simple object that is a biproduct
  of simple objects is a biproduct of exactly one of them.
* `CategoryTheory.Simple.isEmpty_iso_binaryBicone_pt`: a simple object is not the direct sum of
  two simple objects.
* `CategoryTheory.Limits.isZero_of_iso_biproduct_of_isEmpty`: an empty biproduct is zero.
* `CategoryTheory.Limits.exists_iso_biproduct_of_equiv`,
  `CategoryTheory.Limits.exists_iso_biproduct_of_forall_eq`,
  `CategoryTheory.Limits.exists_iso_biproduct_of_forall_eq_or`: biproducts of families with
  renamed indices, with one member and with two members.
* `TensorCat.GrothendieckRing.mk_biproduct`: the class of a finite biproduct.
* `TensorCat.VecG.exists_simple_tensor_self_iso_unit`: the two simple objects of the category
  of vector spaces graded by the group of order two.
-/

namespace CategoryTheory

open Limits

universe w v u

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- An object isomorphic to the biproduct of the empty family is a zero object. -/
theorem Limits.isZero_of_iso_biproduct_of_isEmpty {J : Type w} [IsEmpty J] (F : J → C)
    [HasBiproduct F] {Z : C} (e : Z ≅ ⨁ F) : IsZero Z := by
  have hz : IsZero (⨁ F) := by
    rw [IsZero.iff_id_eq_zero]
    ext j
    exact isEmptyElim j
  exact hz.of_iso e

/-- A simple object that is the biproduct of a family of simple objects: the family has
exactly one member, and the object is isomorphic to it. -/
theorem Simple.exists_unique_of_iso_biproduct {J : Type w} (F : J → C) [HasBiproduct F]
    [∀ j, Simple (F j)] {Z : C} [Simple Z] (e : Z ≅ ⨁ F) :
    ∃ j : J, (∀ j', j' = j) ∧ Nonempty (Z ≅ F j) := by
  classical
  have hne : ∀ j, 𝟙 (F j) ≠ 0 := fun j => id_nonzero (F j)
  have hiso : ∀ j, IsIso (biproduct.ι F j ≫ e.inv) := fun j => by
    have : Mono (biproduct.ι F j ≫ e.inv) := mono_comp _ _
    refine (Simple.mono_isIso_iff_nonzero _).mpr fun h0 => hne j ?_
    have h1 : (biproduct.ι F j ≫ e.inv) ≫ e.hom ≫ biproduct.π F j = 𝟙 (F j) := by simp
    rw [← h1, h0, zero_comp]
  have hJ : Nonempty J := by
    by_contra hJ
    rw [not_nonempty_iff] at hJ
    exact Simple.not_isZero Z (isZero_of_iso_biproduct_of_isEmpty F e)
  obtain ⟨j⟩ := hJ
  refine ⟨j, fun j' => ?_, ⟨(@asIso _ _ _ _ _ (hiso j)).symm⟩⟩
  by_contra hjj
  have := hiso j
  have h2 : (biproduct.ι F j ≫ e.inv) ≫ e.hom ≫ biproduct.π F j' = 0 := by
    simp [biproduct.ι_π_ne F (Ne.symm hjj)]
  have h3 : e.hom ≫ biproduct.π F j' = 0 := by
    rw [← cancel_epi (biproduct.ι F j ≫ e.inv), h2, comp_zero]
  have h4 : biproduct.π F j' = 0 := by
    rw [← cancel_epi e.hom, h3, comp_zero]
  exact hne j' (by rw [← biproduct.ι_π_self F j', h4, comp_zero])

/-- A simple object is not the direct sum of two simple objects. -/
theorem Simple.isEmpty_iso_binaryBicone_pt {X Y Z : C} [Simple X] [Simple Y] [Simple Z]
    (b : BinaryBicone X Y) : IsEmpty (Z ≅ b.pt) := by
  refine ⟨fun e => id_nonzero Y ?_⟩
  have hmono : Mono b.inl := (SplitMono.mk b.fst b.inl_fst).mono
  have : Mono (b.inl ≫ e.inv) := mono_comp _ _
  have hiso : IsIso (b.inl ≫ e.inv) := by
    refine (Simple.mono_isIso_iff_nonzero _).mpr fun h0 => id_nonzero X ?_
    have h1 : (b.inl ≫ e.inv) ≫ e.hom ≫ b.fst = 𝟙 X := by simp
    rw [← h1, h0, zero_comp]
  have h2 : (b.inl ≫ e.inv) ≫ e.hom ≫ b.snd = 0 := by simp
  have h3 : e.hom ≫ b.snd = 0 := by
    rw [← cancel_epi (b.inl ≫ e.inv), h2, comp_zero]
  have h4 : b.snd = 0 := by
    rw [← cancel_epi e.hom, h3, comp_zero]
  rw [← b.inr_snd, h4, comp_zero]

/-- An object isomorphic to the apex of a biproduct bicone of a family `G` is a biproduct of
every family that arises from `G` by renaming the indices. -/
theorem Limits.exists_iso_biproduct_of_equiv {J K : Type w} (F : J → C) (G : K → C)
    (e : J ≃ K) (hFG : ∀ j, F j = G (e j)) (c : Bicone G) (hc : c.IsBilimit) {Z : C}
    (i : Z ≅ c.pt) : ∃ _ : HasBiproduct F, Nonempty (Z ≅ ⨁ F) := by
  obtain rfl : F = G ∘ e := funext hFG
  have hc' : (c.whisker e).IsBilimit := (Bicone.whiskerIsBilimitIff c e).symm hc
  exact ⟨HasBiproduct.mk ⟨c.whisker e, hc'⟩,
    ⟨i ≪≫ @biproduct.uniqueUpToIso _ _ _ _ _ (HasBiproduct.mk ⟨c.whisker e, hc'⟩) _ hc'⟩⟩

/-- An object is the biproduct of a family with exactly one member when it is isomorphic to
that member. -/
theorem Limits.exists_iso_biproduct_of_forall_eq {J : Type w} (F : J → C) (a : J)
    (ha : ∀ j, j = a) {P Z : C} (hP : F a = P) (i : Z ≅ P) :
    ∃ _ : HasBiproduct F, Nonempty (Z ≅ ⨁ F) := by
  let e : J ≃ PUnit.{w + 1} :=
    { toFun := fun _ => PUnit.unit
      invFun := fun _ => a
      left_inv := fun j => (ha j).symm
      right_inv := fun _ => rfl }
  refine exists_iso_biproduct_of_equiv F (fun _ : PUnit.{w + 1} => P) e
    (fun j => by rw [ha j, hP]) (limitBiconeOfUnique _).bicone
    (limitBiconeOfUnique _).isBilimit i

/-- An object is the biproduct of a family with exactly two members when it is isomorphic to
the apex of a binary biproduct bicone of the two. -/
theorem Limits.exists_iso_biproduct_of_forall_eq_or {J : Type} (F : J → C) {a b : J}
    (hab : a ≠ b) (h : ∀ j, j = a ∨ j = b) {P Q Z : C} (hP : F a = P) (hQ : F b = Q)
    (c : BinaryBicone P Q) (hc : c.IsBilimit) (i : Z ≅ c.pt) :
    ∃ _ : HasBiproduct F, Nonempty (Z ≅ ⨁ F) := by
  classical
  let e : J ≃ WalkingPair :=
    { toFun := fun j => if j = a then WalkingPair.left else WalkingPair.right
      invFun := fun x => WalkingPair.casesOn x a b
      left_inv := fun j => by
        rcases h j with rfl | rfl
        · simp
        · simp [Ne.symm hab]
      right_inv := fun x => by
        rcases x with _ | _
        · simp
        · simp [Ne.symm hab] }
  refine exists_iso_biproduct_of_equiv F (pairFunction P Q) e (fun j => ?_) c.toBicone
    (c.toBiconeIsBilimit.symm hc) i
  rcases h j with rfl | rfl
  · simp [e, hP]
  · simp [e, hQ, Ne.symm hab]

end CategoryTheory

namespace TensorCat.GrothendieckRing

open CategoryTheory Limits MonoidalCategory

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [HasFiniteBiproducts C]

/-- The class of the biproduct of a finite family is the sum of the classes of its members. -/
theorem mk_biproduct {J : Type w} [Finite J] (F : J → C) [HasBiproduct F] :
    (mk (⨁ F) : GrothendieckRing C) = ∑ᶠ j, mk (F j) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin J
  have hb : ((biproduct.bicone F).whisker e.symm).IsBilimit :=
    (Bicone.whiskerIsBilimitIff (biproduct.bicone F) e.symm).symm (biproduct.isBilimit F)
  have h := AdditiveOnShortExact.map_bicone (mk : C → GrothendieckRing C)
    (fun _ hS => mk_shortExact hS) _ hb
  rw [← finsum_comp_equiv e.symm, finsum_eq_sum_of_fintype]
  exact h

end TensorCat.GrothendieckRing

namespace TensorCat.VecG

open CategoryTheory MonoidalCategory

universe u

/-- The category of vector spaces graded by the group of order two has exactly two simple
objects up to isomorphism: the unit object and an object `g` with `g ⊗ g ≅ 𝟙`. -/
theorem exists_simple_tensor_self_iso_unit (k : Type u) [Field k] :
    ∃ g : VecG k (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) kˣ),
      Simple (𝟙_ (VecG k (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) kˣ))) ∧
      Simple g ∧ IsEmpty (g ≅ 𝟙_ _) ∧
      (∀ Y : VecG k (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) kˣ),
        Simple Y → Nonempty (Y ≅ 𝟙_ _) ∨ Nonempty (Y ≅ g)) ∧
      Nonempty (g ⊗ g ≅ 𝟙_ _) := by
  have hall : ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = Multiplicative.ofAdd 1 := by decide
  have hne : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) ≠ 1 := by decide
  have hsq : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by
    decide
  refine ⟨single k 1 (Multiplicative.ofAdd 1), single_simple 1, single_simple _,
    ⟨fun e => hne (single_iso_iff.mp ⟨e⟩)⟩, fun Y hY => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := exists_iso_single_of_simple Y
    have e := (asIso (incl Y i)).symm
    rcases hall (Y.deg i) with h | h
    · rw [h] at e
      exact Or.inl ⟨e⟩
    · rw [h] at e
      exact Or.inr ⟨e⟩
  · obtain ⟨e⟩ := nonempty_single_tensor_single_iso (k := k)
      (ω := (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) kˣ))
      (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
    rw [hsq] at e
    exact ⟨e⟩

end TensorCat.VecG
