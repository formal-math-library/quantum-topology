/-
Type DA bimodules of slices as operations given by coefficients.
-/
import Canon.BorderedKnot.Bimodule
import Canon.Lemmas.BorderedKnot.BoxProductRelation
import Mathlib.Algebra.BigOperators.Fin

/-!
# Bimodules over slice algebras and their coefficients

The operations of a bimodule over two slice algebras are turned into combinations of pairs of an
output pure element and a generator, so that the calculus of `BoxProductRelation` applies.  The
structure equation is the relation of that calculus, read at one generator at a time.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.DAOperations.sliceAt_relation`: the two forms of the structure equation agree.
* `BorderedKnot.DAOperations.relation_eq_zero_iff`: so they vanish together.
-/

open Finsupp

namespace BorderedKnot

open Coefficients

namespace SliceAlgebra

variable {m k : ℕ} {S : Finset ℕ}

/-- An element as a combination of pure elements. -/
noncomputable def toFinsupp : SliceAlgebra m k S ≃ₗ[ZMod 2] (PureElement m k S →₀ ZMod 2) :=
  LinearEquiv.refl (ZMod 2) (PureElement m k S →₀ ZMod 2)

/-- The coefficients of the product of pure elements. -/
noncomputable def mulCoef (p q : PureElement m k S) : PureElement m k S →₀ ZMod 2 :=
  toFinsupp (ofOption (PureElement.mul p q))

/-- The coefficients of the differential of a pure element. -/
noncomputable def diffCoef (p : PureElement m k S) : PureElement m k S →₀ ZMod 2 :=
  toFinsupp (differential (basisElem p))

/-- A basis element as a combination. -/
@[simp]
theorem toFinsupp_basisElem (p : PureElement m k S) :
    toFinsupp (basisElem p) = single p 1 := rfl

/-- The coefficient of a pure element in a combination. -/
theorem coeff_eq (a : SliceAlgebra m k S) (p : PureElement m k S) :
    coeff a p = toFinsupp a p := rfl

/-- The product in terms of coefficients. -/
theorem toFinsupp_mul (a a' : SliceAlgebra m k S) :
    toFinsupp (a * a') =
      spread (fun b => spread (mulCoef b) (toFinsupp a')) (toFinsupp a) := by
  induction a using induction_linear with
  | zero => simp
  | add a b ha hb => simp [add_mul, ha, hb]
  | single p r =>
    induction a' using induction_linear with
    | zero => simp
    | add a b ha hb =>
      rw [mul_add, map_add, ha, hb]
      simp [spread, Finsupp.linearCombination_single]
    | single q r' =>
      simp [mul_def, mulHom_basisElem, map_smul, spread, Finsupp.linearCombination_single, mulCoef,
        smul_comm r]

/-- The differential in terms of coefficients. -/
theorem toFinsupp_differential (a : SliceAlgebra m k S) :
    toFinsupp (differential a) = spread diffCoef (toFinsupp a) := by
  induction a using induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single p r => simp [map_smul, spread, Finsupp.linearCombination_single, diffCoef]

end SliceAlgebra

namespace Coefficients

variable {α β γ G H : Type*}

open Classical in
/-- The part of a combination of pairs at one second coordinate. -/
noncomputable def sliceAt (z : H) : (β × H →₀ ZMod 2) →ₗ[ZMod 2] (β →₀ ZMod 2) :=
  spread fun p => if p.2 = z then single p.1 1 else 0

/-- The part at `z` of a combination at one second coordinate. -/
theorem sliceAt_mapDomain (z y : H) (v : β →₀ ZMod 2) [Decidable (y = z)] :
    sliceAt z (mapDomain (fun b => (b, y)) v) = if y = z then v else 0 := by
  classical
  rw [sliceAt, spread_mapDomain]
  split_ifs with h
  · subst h
    simp [spread, Finsupp.linearCombination_apply]
  · exact spread_eq_zero fun b _ => rfl

/-- Combinations of pairs agree when their parts do. -/
theorem sliceAt_ext {v w : β × H →₀ ZMod 2} (h : ∀ z, sliceAt z v = sliceAt z w) : v = w := by
  classical
  have key : ∀ (u : β × H →₀ ZMod 2) b z, sliceAt z u b = u (b, z) := fun u b z => by
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add u u' hu hu' => simp [hu, hu']
    | single p r =>
      obtain ⟨p1, p2⟩ := p
      rw [show single (p1, p2) r = r • single (p1, p2) 1 by simp, map_smul, sliceAt,
        spread_single]
      by_cases h2 : p2 = z <;> by_cases h1 : p1 = b <;> simp [h1, h2]
  refine Finsupp.ext fun p => ?_
  rw [← key v p.1 p.2, ← key w p.1 p.2, h]

/-- The entrywise differential as a sum over positions. -/
theorem spread_dList_eq_sum {Y : Type*} (d : α → α →₀ ZMod 2) (F : List α → Y →₀ ZMod 2)
    (as : List α) :
    spread F (dList d as) =
      ∑ j : Fin as.length, spread (fun b => F (as.set (j : ℕ) b)) (d as[(j : ℕ)]) := by
  induction as generalizing F with
  | nil => simp [dList]
  | cons a r ih =>
    simp [dList, Fin.sum_univ_succ, ih fun l => F (a :: l)]

/-- The products of adjacent entries as a sum over positions. -/
theorem spread_pList_eq_sum {Y : Type*} (mul : α → α → α →₀ ZMod 2) (F : List α → Y →₀ ZMod 2)
    (as : List α) :
    spread F (pList mul as) =
      ∑ j : Fin (as.length - 1),
        spread (fun b => F (as.take (j : ℕ) ++ b :: as.drop ((j : ℕ) + 2)))
          (mul (as[(j : ℕ)]'(by omega)) (as[(j : ℕ) + 1]'(by omega))) := by
  induction as generalizing F with
  | nil => simp [pList]
  | cons a r ih =>
    cases r with
    | nil => simp [pList]
    | cons b r =>
      simp only [pList, map_add, spread_mapDomain, ih fun l => F (a :: l)]
      rw [show (∑ j : Fin ((a :: b :: r).length - 1), _) = _ from
        Fin.sum_univ_succ (n := r.length) _]
      rfl

/-- A cutting sum as a sum over the places of the cut. -/
theorem splitSum_eq_sum {M : Type*} [AddCommMonoid M] (f : List α → List α → M) (as : List α) :
    splitSum f as = ∑ j ∈ Finset.range (as.length + 1), f (as.take j) (as.drop j) := by
  induction as generalizing f with
  | nil => simp [splitSum]
  | cons a r ih =>
    rw [List.length_cons, Finset.sum_range_succ' _ (r.length + 1), add_comm]
    simp [splitSum, ih fun u => f (a :: u)]

end Coefficients

namespace DAOperations

open SliceAlgebra

variable {m₂ k₂ m₁ k₁ : ℕ} {S₂ S₁ : Finset ℕ}

/-- The operations of a bimodule as combinations of an output and a generator. -/
noncomputable def opSum (X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) (g : X.Gen)
    (as : List (PureElement m₁ k₁ S₁)) : PureElement m₂ k₂ S₂ × X.Gen →₀ ZMod 2 :=
  ∑ y : X.Gen, mapDomain (fun b => (b, y)) (toFinsupp (X.op g as y))

variable (X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁)

/-- A linear extension of the operations, generator by generator. -/
theorem spread_opSum {Y : Type*} (F : PureElement m₂ k₂ S₂ × X.Gen → Y →₀ ZMod 2) (g : X.Gen)
    (as : List (PureElement m₁ k₁ S₁)) :
    spread F (X.opSum g as) =
      ∑ y : X.Gen, spread (fun b => F (b, y)) (toFinsupp (X.op g as y)) := by
  simp [opSum, map_sum]

/-- The part of the operations at a generator. -/
theorem sliceAt_opSum (g : X.Gen) (as : List (PureElement m₁ k₁ S₁)) (z : X.Gen) :
    sliceAt z (X.opSum g as) = toFinsupp (X.op g as z) := by
  classical
  simp [opSum, map_sum, sliceAt_mapDomain]

/-- The two forms of the structure equation agree. -/
theorem sliceAt_relation (g : X.Gen) (as : List (PureElement m₁ k₁ S₁)) (z : X.Gen) :
    sliceAt z (Coefficients.relation mulCoef diffCoef mulCoef diffCoef X.opSum g as) =
      toFinsupp (X.relation g as z) := by
  classical
  have h1 : sliceAt z (spread (onFst diffCoef) (X.opSum g as)) =
      toFinsupp (differential (X.op g as z)) := by
    rw [spread_opSum, map_sum, Finset.sum_eq_single z]
    · rw [toFinsupp_differential]
      unfold sliceAt
      rw [spread_spread]
      refine spread_congr fun b _ => ?_
      simp only [onFst, spread_mapDomain, if_true]
      simp [spread, Finsupp.linearCombination_apply]
    · intro y _ hy
      unfold sliceAt
      rw [spread_spread]
      exact spread_eq_zero fun b _ => by simp [onFst, hy]
    · simp
  have h2 : ∀ v, sliceAt z (spread (X.opSum g) v) =
      spread (fun l => toFinsupp (X.op g l z)) v := fun v => by
    conv_lhs => unfold sliceAt
    rw [spread_spread]
    exact spread_congr fun l _ => X.sliceAt_opSum g l z
  have h3 : ∀ u v, sliceAt z (pairing mulCoef X.opSum g u v) =
      toFinsupp (∑ w : X.Gen, X.op g u w * X.op w v z) := fun u v => by
    simp only [pairing, map_sum, spread_opSum, toFinsupp_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    unfold sliceAt
    rw [spread_spread]
    refine spread_congr fun b _ => ?_
    rw [map_sum, Finset.sum_eq_single z]
    · rw [spread_spread]
      refine spread_congr fun b' _ => ?_
      simp only [spread_mapDomain, if_true]
      simp [spread, Finsupp.linearCombination_apply]
    · intro y _ hy
      rw [spread_spread]
      exact spread_eq_zero fun b' _ => by simp [hy]
    · simp
  have hmul : ∀ a b : PureElement m₁ k₁ S₁,
      toFinsupp (basisElem a * basisElem b) = mulCoef a b := fun a b => by
    rw [mul_def, mulHom_basisElem]; rfl
  have hext : ∀ (f : PureElement m₁ k₁ S₁ → SliceAlgebra m₂ k₂ S₂) (a : SliceAlgebra m₁ k₁ S₁),
      toFinsupp (extend f a) = spread (fun b => toFinsupp (f b)) (toFinsupp a) := fun f a => by
    induction a using SliceAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single p r => simp [map_smul, spread, Finsupp.linearCombination_single]
  unfold Coefficients.relation barD DAOperations.relation
  rw [map_add, map_add, h1, h2, splitSum_eq_sum, map_sum, map_add]
  simp only [h3, map_add, map_sum, hext, hmul, spread_dList_eq_sum, spread_pList_eq_sum]
  simp only [diffCoef]
  abel

/-- The two forms of the structure equation vanish together. -/
theorem relation_eq_zero_iff (g : X.Gen) (as : List (PureElement m₁ k₁ S₁)) :
    Coefficients.relation mulCoef diffCoef mulCoef diffCoef X.opSum g as = 0 ↔
      ∀ z, X.relation g as z = 0 := by
  constructor
  · intro h z
    have := X.sliceAt_relation g as z
    rw [h, map_zero] at this
    exact toFinsupp.injective (by simpa using this.symm)
  · intro h
    refine sliceAt_ext fun z => ?_
    rw [X.sliceAt_relation g as z, h z, map_zero, map_zero]

end DAOperations

end BorderedKnot
