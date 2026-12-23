/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookExcursions
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookStepSim

/-!
# Pairs of steps inside a sweep

A factorisation of two steps composes with another, holds before and behind further edges and is
one of sweeps that begin with the two steps.  Two steps at separate places may be exchanged in
both directions.

## Main results

* `DefectTQFT.BookCells.TwoFactors.trans`, `beforeEdges`, `carryEdges`, `absorbs`: the rules.
* `DefectTQFT.BookCells.twoFactors_exchange`, `twoFactors_exchange_inv`: the exchanges.
* `DefectTQFT.BookCells.swapFront_conj`: a coupon round an object that passes.
-/

open CategoryTheory MonoidalCategory TensorCat Autonomous DefectTQFT.NeutralBraiding
open Functor.LaxMonoidal Functor.OplaxMonoidal
open DefectTQFT.BookCells.Run (frontMap)

noncomputable section

universe w w' v u

namespace DefectTQFT.BookCells

section Plain

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (N : NeutralBraiding C)

/-- Factorisations of two steps compose. -/
theorem TwoFactors.trans {A A' A'' B B' B'' Z Z' Z'' X X' X'' : C} {U V V' V'' W : List C}
    {f : A' ⊗ B' ⟶ A ⊗ B} {f' : A'' ⊗ B'' ⟶ A' ⊗ B'}
    {φ : path U ⊗ A ⟶ path (Z :: V)} {ψ : path V ⊗ B ⟶ path (X :: W)}
    {φ' : path U ⊗ A' ⟶ path (Z' :: V')} {ψ' : path V' ⊗ B' ⟶ path (X' :: W)}
    {φ'' : path U ⊗ A'' ⟶ path (Z'' :: V'')} {ψ'' : path V'' ⊗ B'' ⟶ path (X'' :: W)}
    (h : TwoFactors f φ ψ φ' ψ') (h' : TwoFactors f' φ' ψ' φ'' ψ'') :
    TwoFactors (f' ≫ f) φ ψ φ'' ψ'' := by
  obtain ⟨τ, hτ⟩ := h
  obtain ⟨τ', hτ'⟩ := h'
  refine ⟨τ' ≫ τ, ?_⟩
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hτ, reassoc_of% hτ', frontMap_comp]

/-- A factorisation of two steps holds before further edges. -/
theorem TwoFactors.beforeEdges {A A' B B' Z Z' X X' : C} {U V V' W : List C}
    {f : A' ⊗ B' ⟶ A ⊗ B} {φ : path U ⊗ A ⟶ path (Z :: V)} {ψ : path V ⊗ B ⟶ path (X :: W)}
    {φ' : path U ⊗ A' ⟶ path (Z' :: V')} {ψ' : path V' ⊗ B' ⟶ path (X' :: W)}
    (h : TwoFactors f φ ψ φ' ψ') (hA : N.mem A) (hB : N.mem B) (hA' : N.mem A') (hB' : N.mem B')
    (R : List C) :
    TwoFactors (U := U ++ R) (V := V ++ R) (V' := V' ++ R) (W := W ++ R) f
      (before N φ hA R) (before N ψ hB R) (before N φ' hA' R) (before N ψ' hB' R) :=
  ⟨_, before_twoSteps N h.choose_spec hA hB hA' hB' R⟩

/-- A step before an edge and then before others, one edge pushed to two. -/
theorem before_before_one_hole {A Z : C} {u v v' q : C} (φ : path [u] ⊗ A ⟶ path [Z, v, v'])
    (hA : N.mem A) (R : List C) :
    before N (U := [u, q]) (V := [Z, v, v', q]) (before N φ hA [q]) hA R =
      before N φ hA (q :: R) := by
  simp only [before, rightCell, path, List.cons_append, List.nil_append, appIso_cons_hom,
    appIso_cons_inv, appIso_nil_hom, appIso_nil_inv, β_inv_tensor_right, β_inv_unit]
  monoidal

/-- A step before an edge and then before others, two edges pushed to one. -/
theorem before_before_two_hole {A Z : C} {u u' v q : C} (φ : path [u, u'] ⊗ A ⟶ path [Z, v])
    (hA : N.mem A) (R : List C) :
    before N (U := [u, u', q]) (V := [Z, v, q]) (before N φ hA [q]) hA R =
      before N φ hA (q :: R) := by
  simp only [before, rightCell, path, List.cons_append, List.nil_append, appIso_cons_hom,
    appIso_cons_inv, appIso_nil_hom, appIso_nil_inv, β_inv_tensor_right, β_inv_unit]
  monoidal

/-- Equal steps are similar. -/
theorem Similar.of_eq {A Z : C} {U V : List C} {φ ψ : path U ⊗ A ⟶ path (Z :: V)} (h : φ = ψ) :
    Similar φ ψ :=
  h ▸ .refl ψ

/-- A factorisation of two steps at the front of a sweep. -/
theorem TwoFactors.absorbs {A A' B B' Z Z' X X' R : C} {U V V' W W' : List C}
    {f : A' ⊗ B' ⟶ A ⊗ B} {φ : path U ⊗ A ⟶ path (Z :: V)} {ψ : path V ⊗ B ⟶ path (X :: W)}
    {φ' : path U ⊗ A' ⟶ path (Z' :: V')} {ψ' : path V' ⊗ B' ⟶ path (X' :: W)}
    (h : TwoFactors f φ ψ φ' ψ') (r : Run W W') :
    Run.Absorbs R (Run.cons φ (Run.cons ψ r)) (Run.cons φ' (Run.cons ψ' r))
      (couponFront f (Run.obj r R)) :=
  (Run.Factors.pair h.choose_spec r).absorbs

/-- A coupon between an object that passes another and one that has passed it, written with the
passage of the first. -/
@[reassoc]
theorem swapFront_conj {A B D : C} (hA : N.mem A) (hD : N.mem D) (f : A ⊗ D ⟶ A ⊗ D) (R : C) :
    A ◁ swapFrontInv N hD B R ≫ couponFront f (B ⊗ R) ≫ A ◁ swapFront N hD B R =
      swapFront N hA B (D ⊗ R) ≫ B ◁ couponFront f R ≫ swapFrontInv N hA B (D ⊗ R) := by
  rw [← reassoc_of% (swapFront_couponFront N hA hD (B := B) f R)]
  simp [swapFront, swapFrontInv]

end Plain

section Holes

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (S : BraidedGCrossed k G C)

/-- A factorisation of two steps holds behind further edges. -/
theorem TwoFactors.carryEdges {g : G} {P : List C} {A A' B B' Z Z' X X' : C} {U V V' W : List C}
    {f : A' ⊗ B' ⟶ A ⊗ B} {φ : path U ⊗ A ⟶ path (Z :: V)} {ψ : path V ⊗ B ⟶ path (X :: W)}
    {φ' : path U ⊗ A' ⟶ path (Z' :: V')} {ψ' : path V' ⊗ B' ⟶ path (X' :: W)}
    (h : TwoFactors f φ ψ φ' ψ') (hP : S.grading.component g (path P)) :
    TwoFactors f (carry S φ hP) (carry S ψ hP) (carry S φ' hP) (carry S ψ' hP) :=
  ⟨_, carry_twoSteps S h.choose_spec hP⟩

/-- A plain step behind further edges is similar to a plain one. -/
theorem similar_carry_plain {g : G} {A : C} {P U V : List C} (φ : path U ⊗ A ⟶ path V)
    (hP : S.grading.component g (path P)) :
    Similar (carry S (plain φ) hP) (plain (behind P φ)) :=
  ⟨Functor.Monoidal.εIso (S.action.F g), carry_plain S φ hP⟩

/-- A step behind two edges is similar to one behind the first of one behind the second. -/
theorem similar_carry_pair {g h m : G} {p q B X : C} {R R' : List C}
    (ψ : path R ⊗ B ⟶ path (X :: R')) (hm : g * h = m) (hp : S.grading.component g p)
    (hq : S.grading.component h (path [q])) (hpq : S.grading.component m (path [p, q])) :
    Similar (carry S (P := [p]) (R := q :: R) (R' := q :: R') (carry S (P := [q]) ψ hq)
        (component_path_singleton S hp))
      (carry S (P := [p, q]) ψ hpq) :=
  let h := carry_cons S ψ hm hp (component_path_singleton S hp) hq hpq
  ⟨h.choose.symm, h.choose_spec.2⟩

/-- A step after a cut, both behind further edges, is similar to one after the carried cut. -/
theorem similar_carry_preCut {g : G} {A Q Z : C} {P U U' V : List C}
    (σ : path U ⟶ path (Q :: U')) (φ : path U' ⊗ A ⟶ path (Z :: V))
    (hP : S.grading.component g (path P)) :
    Similar (carry S (preCut σ φ) hP) (preCut (cutCarry S σ hP) (carry S φ hP)) :=
  ⟨⟨μ (S.action.F g) Q Z, δ (S.action.F g) Q Z, Functor.Monoidal.μ_δ _ _ _,
    Functor.Monoidal.δ_μ _ _ _⟩, carry_preCut S σ φ hP⟩

/-- Two steps at separate places, the objects exchanged back. -/
theorem twoFactors_exchange_inv {g h m : G} {A B Z X : C} {U V R R' : List C}
    (φ : path U ⊗ A ⟶ path (Z :: V)) (hA : S.grading.component 1 A)
    (ψ : path R ⊗ B ⟶ path (X :: R')) (hm : g * h = m) (hU : S.grading.component m (path U))
    (hZ : S.grading.component g Z) (hV : S.grading.component h (path V)) :
    TwoFactors (U := U ++ R) (V := V ++ R) (W := V ++ R') (S.trivialBraiding A hA B).inv
      (before (.ofCrossed S) φ hA R) (carry S ψ hV)
      (carry S ψ hU) (before (.ofCrossed S) φ hA R') :=
  let h := exchange_twoSteps S φ hA ψ hm hU hZ hV
  ⟨_, h.choose_spec.2⟩

/-- Two steps at separate places, the objects exchanged. -/
theorem twoFactors_exchange {g h m : G} {A B Z X : C} {U V R R' : List C}
    (φ : path U ⊗ A ⟶ path (Z :: V)) (hA : S.grading.component 1 A)
    (ψ : path R ⊗ B ⟶ path (X :: R')) (hm : g * h = m) (hU : S.grading.component m (path U))
    (hZ : S.grading.component g Z) (hV : S.grading.component h (path V)) :
    TwoFactors (U := U ++ R) (V' := V ++ R) (W := V ++ R') (S.trivialBraiding A hA B).hom
      (carry S ψ hU) (before (.ofCrossed S) φ hA R')
      (before (.ofCrossed S) φ hA R) (carry S ψ hV) :=
  let h := exchange_twoSteps S φ hA ψ hm hU hZ hV
  ⟨_, h.choose_spec.1⟩

end Holes

end DefectTQFT.BookCells

end
