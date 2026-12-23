/-
Semisimple objects of an abelian category are those of finite length all of whose subobjects are
direct summands.
-/
import Canon.Lemmas.TensorCat.FiniteLength
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Mathlib.CategoryTheory.Abelian.Basic

/-!
# Semisimple objects and direct summands

In an abelian category an object is a direct sum of finitely many simple objects
(`TensorCat.IsSemisimpleObject`) exactly when it has finite length and each of its subobjects is a
direct summand.  So the definition by a chosen decomposition does not depend on the decomposition,
and objects like `ℤ/4`, of finite length and indecomposable but not simple, are excluded.

## Main statements

* `Checks.SemisimpleObject.isSplitMono`
* `Checks.SemisimpleObject.isSemisimpleObject_iff`
-/

open CategoryTheory CategoryTheory.Limits TensorCat

universe v u

namespace Checks.SemisimpleObject

attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- If every subobject of `B` is a direct summand and `S` is simple, then every subobject of
`X = S ⊕ B` is a direct summand.  Of the projections `p`, `q` and the inclusions `t`, `i` only the
equation `p ≫ t + q ≫ i = 𝟙 X` is used. -/
theorem isSplitMono_of_simple_summand {S B X : C} [Simple S] {p : X ⟶ S} {t : S ⟶ X}
    {q : X ⟶ B} {i : B ⟶ X} (htotal : p ≫ t + q ≫ i = 𝟙 X)
    (hB : ∀ (Y : C) (j : Y ⟶ B) [Mono j], IsSplitMono j) {Y : C} (j : Y ⟶ X) [Mono j] :
    IsSplitMono j := by
  have hker : ∀ {W : C} (f : W ⟶ X), f ≫ p = 0 → (f ≫ q) ≫ i = f := fun f hf => by
    have := congrArg (f ≫ ·) htotal
    simpa [Preadditive.comp_add, reassoc_of% hf] using this
  by_cases h0 : j ≫ p = 0
  · have : Mono (j ≫ q) := ⟨fun a b hab => (cancel_mono j).1 <| by
      rw [← hker j h0, ← Category.assoc a, hab, Category.assoc]⟩
    obtain ⟨r, hr⟩ := (hB Y (j ≫ q)).exists_splitMono
    exact ⟨⟨q ≫ r, by simpa using hr⟩⟩
  · have hepi : Epi (j ≫ p) := epi_of_nonzero_to_simple h0
    let k := kernel.ι (j ≫ p)
    have hk : (k ≫ j) ≫ p = 0 := by simp [k]
    have : Mono ((k ≫ j) ≫ q) := ⟨fun a b hab => (cancel_mono (k ≫ j)).1 <| by
      rw [← hker (k ≫ j) hk, ← Category.assoc a, hab, Category.assoc]⟩
    obtain ⟨r, hr⟩ := (hB _ ((k ≫ j) ≫ q)).exists_splitMono
    have hr' : k ≫ j ≫ q ≫ r = 𝟙 _ := by simpa using hr
    -- `1 - (j ≫ q ≫ r) ≫ k` kills the kernel of `j ≫ p`, so it factors through `S`
    have hzero : k ≫ (𝟙 Y - (j ≫ q ≫ r) ≫ k) = 0 := by
      rw [Preadditive.comp_sub, Category.comp_id]
      have := congrArg (· ≫ k) hr'
      simp only [Category.assoc, Category.id_comp] at this
      simp [this]
    let s : S ⟶ Y := Abelian.epiDesc (j ≫ p) _ hzero
    have hs : (j ≫ p) ≫ s = 𝟙 Y - (j ≫ q ≫ r) ≫ k := Abelian.comp_epiDesc _ _ hzero
    refine ⟨⟨(q ≫ r) ≫ k + p ≫ s, ?_⟩⟩
    rw [Preadditive.comp_add, ← Category.assoc j p, hs]
    simp

/-- Every subobject of a semisimple object is a direct summand. -/
theorem isSplitMono {X : C} (hX : IsSemisimpleObject X) {Y : C} (j : Y ⟶ X) [Mono j] :
    IsSplitMono j := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := hX
  suffices h : ∀ (Y : C) (j : Y ⟶ b.pt) [Mono j], IsSplitMono j by
    obtain ⟨r, hr⟩ := (h Y (j ≫ e.hom)).exists_splitMono
    exact ⟨⟨e.hom ≫ r, by simpa using hr⟩⟩
  clear e
  induction n with
  | zero =>
    intro Y j _
    have hz : IsZero b.pt := (IsZero.iff_id_eq_zero _).2 <| by
      rw [← IsBilimit.total hb, Fin.sum_univ_zero]
    exact ⟨⟨0, (hz.of_mono j).eq_of_src _ _⟩⟩
  | succ n ih =>
    intro Y j _
    have := hS 0
    let c := biproduct.bicone fun i : Fin n => S i.succ
    let i : c.pt ⟶ b.pt := biproduct.desc fun i => b.ι i.succ
    let q : b.pt ⟶ c.pt := biproduct.lift fun i => b.π i.succ
    refine isSplitMono_of_simple_summand (p := b.π 0) (t := b.ι 0) (q := q) (i := i) ?_
      (ih (fun i => S i.succ) c (fun i => hS i.succ) (biproduct.isBilimit _)) j
    rw [← IsBilimit.total hb, Fin.sum_univ_succ, biproduct.lift_desc]

/-- In an abelian category an object is semisimple exactly when it has finite length and each of
its subobjects is a direct summand. -/
theorem isSemisimpleObject_iff {X : C} :
    IsSemisimpleObject X ↔ HasFiniteLength X ∧ ∀ (Y : C) (j : Y ⟶ X) [Mono j], IsSplitMono j := by
  refine ⟨fun h => ⟨h.hasFiniteLength, fun Y j _ => isSplitMono h j⟩, ?_⟩
  rintro ⟨hl, hs⟩
  induction hl with
  | zero X h => exact IsSemisimpleObject.of_isZero h
  | @step X Y Z i p w hi hp _ hZ ih =>
    have := hs X i
    have hX : IsSemisimpleObject X := ih fun W j _ => by
      obtain ⟨r, hr⟩ := (hs W (j ≫ i)).exists_splitMono
      exact ⟨⟨i ≫ r, by simpa using hr⟩⟩
    exact IsSemisimpleObject.of_binaryBicone _
      (isBilimitBinaryBiconeOfIsSplitMonoOfCokernel hp.some) hX (IsSemisimpleObject.of_simple Z)

end Checks.SemisimpleObject
