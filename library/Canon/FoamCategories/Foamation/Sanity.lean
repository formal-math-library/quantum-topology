/-
Tests of the foamation of Queffelec and Rose and of classes of webs.
-/
import Canon.FoamCategories.CategorifiedGl.Sanity
import Canon.FoamCategories.Foamation
import Canon.KacMoody.Bubble
import Canon.Lemmas.Bicategory.GradedDecategorification
import Canon.Lemmas.CategoryTheory.KrullSchmidt.Summand
import Canon.Lemmas.FoamCategories.EmptySequence
import Canon.Lemmas.FoamCategories.Foam.TwoCategory
import Canon.Lemmas.FoamCategories.Bending.BentRelations
import Canon.Lemmas.FoamCategories.FoamCalculus.OneStrand
import Canon.Lemmas.FoamCategories.Foamation.AdditiveClasses
import Canon.Lemmas.FoamCategories.Foamation.Decategorification
import Canon.Lemmas.FoamCategories.Foamation.FunctorImages
import Canon.Lemmas.FoamCategories.Foamation.GeneratorFoams
import Canon.Lemmas.FoamCategories.Foamation.GlWords
import Canon.Lemmas.FoamCategories.Foamation.ImageOfDiagram
import Canon.Lemmas.FoamCategories.Foamation.Matrices
import Canon.Lemmas.FoamCategories.Foamation.OneSum
import Canon.Lemmas.FoamCategories.Foamation.WebSpan
import Canon.Lemmas.FoamCategories.FoamationAdditive
import Canon.Lemmas.FoamCategories.SingleStrand
import Canon.Lemmas.FurtherTheory.Foamation.ClassMap
import Canon.Lemmas.FurtherTheory.Foamation.Decategorification
import Canon.Lemmas.FurtherTheory.Foamation.ImageRelations
import Canon.Lemmas.FurtherTheory.Foamation.Lifts
import Canon.Lemmas.FurtherTheory.Foamation.RepeatedLetters
import Canon.Lemmas.FurtherTheory.Foamation.ScalarFunctor
import Canon.Lemmas.FoamCategories.SkewHowe.Weights
import Canon.Lemmas.FoamCategories.SymModel.NonDegenerate
import Canon.Lemmas.KTheory.GradedVectorSpace
import Canon.Lemmas.QuantumGroup.IdempotentedFormCore

/-!
# Tests for `Canon.FoamCategories.Foamation`

* a weight keeps its zeros, and a weight that is not `n`-bounded is the zero object;
* one rung: it moves one unit to the left for `E` and to the right for `F`, and leads to the
  zero object past the bound;
* the foam of each generator lies between the ladders of its two words and has its degree; the
  signs of cups and caps at small weights, and coefficient `1` for dots and crossings;
* the images of the generators at weights with positive labels, and the relations between them:
  nilHecke relations, double crossings and bubbles of degree zero;
* the class of a shift is `q⁻¹` times the class, isomorphic sums have one class, and the classes
  of the empty ladder of the weight `0` and of a strand of label `1` are not zero;
* a foamation sends `E_i 1_λ` to its ladder and a dot to a non-zero foam, commutes with scalars
  and is not constant;
* the class of a sum is the sum of the classes, the class of a web is free over `ℤ[q, q⁻¹]`, the
  classes of summands span those over `ℚ(q)`, and a digon on a strand of label `a` has the class
  `[a]` times that of the strand;
* a generating diagram that meets a region that is not `n`-bounded goes to zero, and a foamation
  takes direct sums to direct sums;
* weights of `gl_m` are the weights of `sl_m` in the copies of their sums, `E_i` moves one unit to
  the left, concatenation of words is composition and degree-zero bubbles are the signs;
* a 2-functor that is additive and keeps shifts has exactly one decategorification: for the identity
  it is the homomorphism of Khovanov and Lauda, and for `gl_0` no other change of shifts has one;
* there are foamations with decategorifications, which are not zero and for which the values on
  words suffice: units go to units and products to composites;
* maps on classes that lift the skew Howe functor vanish past the bound;
* with the generators of Queffelec and Rose degree-zero bubbles are identities and the strands
  straighten, and their images have the printed signs;
* their relations: the nilHecke and braid relations, cyclic dots and crossings, the mixed relation
  and the extended `sl₂` relations with fake bubbles, and those of the `q`-Schur quotient at the
  weights `[0, 1]` and `[1, 0]`;
* neither the constant 2-functor nor zero maps on classes lift the skew Howe functor, and composites
  of ladders go to the classes of the same webs, read from right to left;
* a graded 2-functor is linear, extends to the idempotent completions and gives maps on classes
  that are linear over `ℤ[q, q⁻¹]`; for `gl_0` it may neither move scalars nor change shifts;
* the ladder of a word is its image under quantum skew Howe duality: zero through a weight that is
  not `n`-bounded, with divided powers, the square switch and the digon as values;
* the classes of the category of sums of webs itself, without images of idempotents, are a part of
  all classes, and over a field they are all: two sums have one class exactly when they are stably
  isomorphic. On a strand of label `1` the classes over `ℚ(q)` form a line.
-/

namespace FoamCat.FoamationTest

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody
open FurtherTheory.Foamation (IsFoamationTwoFunctor sourceFoam sourceImage)

noncomputable section

variable {k : Type u} [CommRing k] {n m : ℕ}

/-! ### Objects -/

theorem foamObj_keeps_zeros :
    underObj (foamObj k 2 ![(0 : ℤ), 2, 1]) = (some [0, 2, 1] : FoamObject 2) := by
  have h : IsBounded 2 ![(0 : ℤ), 2, 1] := by intro a; fin_cases a <;> simp
  simp [foamObj, h, List.ofFn_succ]
  rfl

theorem foamObj_above : underObj (foamObj k 2 ![(3 : ℤ), 0]) = (none : FoamObject 2) := by
  have h : ¬ IsBounded 2 ![(3 : ℤ), 0] := fun h => by simpa using (h 0).2
  simp [foamObj, h]
  rfl

theorem foamObj_below : underObj (foamObj k 2 ![(1 : ℤ), -1]) = (none : FoamObject 2) := by
  have h : ¬ IsBounded 2 ![(1 : ℤ), -1] := fun h => by simpa using (h 1).1
  simp [foamObj, h]
  rfl

theorem glWeight_injective : Function.Injective (glWeight k : (Fin m → ℤ) → _) := fun a b h => by
  have := congrArg (fun x : FormalSums (Shifted (CategorifiedGl.Diagrams k m)) => x.as.as) h
  exact congrArg Subtype.val this

/-! ### Ladders -/

theorem rungWord_E : rungWord 3 [((1 : ℤˣ), (0 : Fin 1))] ![(1 : ℤ), 2] =
    [.merge 0, .split 1 1] := by
  decide

theorem rungWord_F : rungWord 3 [((-1 : ℤˣ), (0 : Fin 1))] ![(2 : ℤ), 1] =
    [.merge 1, .split 0 1] := by
  decide

theorem rungWord_order : rungWord 3 [((1 : ℤˣ), (0 : Fin 2)), ((1 : ℤˣ), (1 : Fin 2))]
      ![(1 : ℤ), 1, 1] = [.merge 0, .split 1 1, .merge 1] := by
  decide

theorem rungWord_erased :
    rungWord 2 [((1 : ℤˣ), (0 : Fin 1))] ![(0 : ℤ), 1] = [] ∧
      rungWord 3 [((-1 : ℤˣ), (0 : Fin 1))] ![(1 : ℤ), 2] = [.merge 0] := by
  decide

theorem rungWord_past_bound : wordAct (webAct 2) (rungWord 2 [((1 : ℤˣ), (0 : Fin 1))] ![(2 : ℤ),
    1])
    (some [2, 1]) = none := by
  decide

/-- A ladder through a weight with a negative entry is zero, though its two ends are bounded and
have the same labels after erasure. -/
theorem rungWord_through_negative : wordAct (webAct 2)
    (rungWord 2 [((-1 : ℤˣ), (0 : Fin 2)), ((1 : ℤˣ), (0 : Fin 2))] ![(1 : ℤ), 0, 1])
    (some [1, 1]) = none := by
  decide

theorem rungWord_through_unbounded : wordAct (webAct 2)
    (rungWord 2 [((-1 : ℤˣ), (0 : Fin 1)), ((1 : ℤˣ), (0 : Fin 1))] ![(2 : ℤ), 1])
    (some [2, 1]) = none := by
  decide

/-- A ladder of one rung joins the sequences of its two weights. -/
theorem wordAct_rungWord_singleton (e : ℤˣ) (i : Fin (m - 1)) {lam : Fin m → ℤ}
    (h : IsBounded n lam) (h' : IsBounded n (act (glRoot m) (e, i) lam)) :
    wordAct (webAct n) (rungWord n [(e, i)] lam) (some (eraseZeros (labels lam))) =
      some (eraseZeros (labels (act (glRoot m) (e, i) lam))) := by
  have hi : (i : ℕ) + 1 < m := by have := i.isLt; omega
  set mu := act (glRoot m) (e, i) lam with hmu
  have hval : ∀ a, mu a = lam a + signedRoot e i a := fun a => rfl
  have htake : (labels mu).take i = (labels lam).take i :=
    take_labels_congr fun a ha => by rw [hval, signedRoot_apply]; simp [show (a : ℕ) ≠ i by omega,
        show (a : ℕ) ≠ i + 1 by omega]
  have hdrop : (labels mu).drop (i + 2) = (labels lam).drop (i + 2) := by
    refine List.ext_getElem (by simp [labels]) fun j h₁ h₂ => ?_
    simp only [labels, List.getElem_drop, List.getElem_ofFn, hval]
    rw [signedRoot_apply]
    simp [show (i : ℕ) + 2 + j ≠ i by omega, show (i : ℕ) + 2 + j ≠ i + 1 by omega]
  have hl := h ⟨i, by omega⟩; have hr := h ⟨i + 1, hi⟩
  have hl' := h' ⟨i, by omega⟩; have hr' := h' ⟨i + 1, hi⟩
  have vl : mu ⟨i, by omega⟩ = lam ⟨i, by omega⟩ + (e : ℤ) := by
    rw [hval, signedRoot_apply]; simp
  have vr : mu ⟨i + 1, hi⟩ = lam ⟨i + 1, hi⟩ - (e : ℤ) := by
    rw [hval, signedRoot_apply]; simp [sub_eq_add_neg]
  rw [rungWord, rungWord, List.append_nil, wordAct_nil, rungLetter, if_pos ⟨h, h'⟩,
    congrArg (fun l => some (eraseZeros l)) (labels_eq_cut₂ lam i hi),
    congrArg (fun l => some (eraseZeros l)) (labels_eq_cut₂ mu i hi), htake, hdrop]
  rcases Int.units_eq_one_or e with rfl | rfl
  · have key := wordAct_eRung (n := n) ((labels lam).take i) (lam ⟨i, by omega⟩).toNat
      ((lam ⟨i + 1, hi⟩).toNat - 1) 1 ((labels lam).drop (i + 2)) (by simp at vl; omega)
    simp only [Units.val_one] at vl vr
    rw [show 1 + ((lam ⟨i + 1, hi⟩).toNat - 1) = (lam ⟨i + 1, hi⟩).toNat by omega,
      show (lam ⟨i, by omega⟩).toNat + 1 = (mu ⟨i, by omega⟩).toNat by omega,
      show (lam ⟨i + 1, hi⟩).toNat - 1 = (mu ⟨i + 1, hi⟩).toNat by omega] at key
    simpa [leftUpright, rightUpright, show (lam ⟨i + 1, hi⟩).toNat - 1 = (mu ⟨i + 1, hi⟩).toNat by
        omega]
      using key
  · have key := wordAct_fRung (n := n) ((labels lam).take i) ((lam ⟨i, by omega⟩).toNat - 1)
      (lam ⟨i + 1, hi⟩).toNat 1 ((labels lam).drop (i + 2)) (by simp at vr; omega)
    simp only [Units.val_neg, Units.val_one] at vl vr
    rw [show (lam ⟨i, by omega⟩).toNat - 1 + 1 = (lam ⟨i, by omega⟩).toNat by omega,
      show 1 + (lam ⟨i + 1, hi⟩).toNat = (mu ⟨i + 1, hi⟩).toNat by omega] at key
    simpa [leftUpright, rightUpright, show (lam ⟨i, by omega⟩).toNat - 1 = (mu ⟨i, by omega⟩).toNat
        by omega]
      using key

/-! ### The foams of the generators -/

open FoamHomogeneous

/-- Each generator goes to a foam of the degree of a dot, a crossing, a cup or a cap. -/
theorem sourceFoam_deg_dot (i j : Fin (m - 1)) (lam : Fin m → ℤ) :
    IsDeg (sourceFoam k (Gen.dot i lam)) 2 ∧
      IsDeg (sourceFoam k (Gen.cross i j lam)) (-(QuantumGroup.glCartan m).cartan i j) := by
  refine ⟨isDeg_dotFoam .., ?_⟩
  have hc : (QuantumGroup.glCartan m).cartan i j =
      if i = j then 2 else if (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1 then -1 else 0 := by
    simp [QuantumGroup.glCartan, QuantumGroup.CartanDatum.typeA, QuantumGroup.CartanDatum.ofSymm,
      CartanMatrix.A, Fin.ext_iff]
    split_ifs <;> omega
  simp only [Gen.cross, sourceFoam, Sum.elim_inr, Sum.elim_inl, crossFoam, hc]
  rcases eq_or_ne i j with h₁ | h₁
  · rw [if_pos h₁, if_pos h₁]
    exact isDeg_crossSameFoam ..
  rw [if_neg h₁, if_neg h₁]
  by_cases h₂ : (j : ℕ) = i + 1
  · rw [if_pos h₂, if_pos (Or.inl h₂)]
    exact of_eq (isDeg_crossUpFoam ..) (by simp)
  rw [if_neg h₂]
  by_cases h₃ : (i : ℕ) = j + 1
  · rw [if_pos h₃, if_pos (Or.inr h₃)]
    exact of_eq (isDeg_crossDownFoam ..) (by simp)
  rw [if_neg h₃, if_neg (not_or.2 ⟨h₂, h₃⟩), neg_zero]
  split_ifs
  · exact (isDeg_crossFar ..).1
  · exact (isDeg_crossFar ..).2

/-- The cups and caps at a bounded weight whose other region is bounded have the degrees
`1 + h` and `1 - h`. -/
theorem sourceFoam_deg_cups (i : Fin (m - 1)) (lam : Fin m → ℤ) (h : IsBounded n lam) :
    (IsBounded n (act (glRoot m) (1, i) lam) →
      IsDeg (sourceFoam k (Gen.unit i lam)) (1 + (lam (leftUpright i) - lam (rightUpright i))) ∧
      IsDeg (sourceFoam k (Gen.lcounit i lam))
        (1 + (lam (leftUpright i) - lam (rightUpright i)))) ∧
    (IsBounded n (act (glRoot m) (-1, i) lam) →
      IsDeg (sourceFoam k (Gen.counit i lam)) (1 - (lam (leftUpright i) - lam (rightUpright i))) ∧
      IsDeg (sourceFoam k (Gen.lunit i lam))
        (1 - (lam (leftUpright i) - lam (rightUpright i)))) := by
  have hne : leftUpright i ≠ rightUpright i := by simp [leftUpright, rightUpright, Fin.ext_iff]
  have hl := h (leftUpright i); have hr := h (rightUpright i)
  constructor <;> intro h'
  · have := (h' (rightUpright i)).1
    have e : act (glRoot m) (1, i) lam (rightUpright i) = lam (rightUpright i) - 1 := by
      simp [act, glRoot, QuantumGroup.ReductiveDatum.gl, rightUpright, Fin.ext_iff,
        sub_eq_add_neg]
    exact ⟨isDeg_smul _ (of_eq (isDeg_cupsCaps ..).2.2.1 (by omega)),
      of_eq (isDeg_cupsCaps ..).2.2.2 (by omega)⟩
  · have := (h' (leftUpright i)).1
    have e : act (glRoot m) (-1, i) lam (leftUpright i) = lam (leftUpright i) - 1 := by
      simp [act, glRoot, QuantumGroup.ReductiveDatum.gl, leftUpright, Fin.ext_iff,
        sub_eq_add_neg]
    exact ⟨isDeg_smul _ (of_eq (isDeg_cupsCaps ..).2.1 (by omega)),
      of_eq (isDeg_cupsCaps ..).1 (by omega)⟩

/-- `rungWord` of one letter at bounded ends is the ladder with one rung. -/
theorem rungWord_single_eq (i : Fin (m - 1)) {lam : Fin m → ℤ} (e : ℤˣ)
    (h : IsBounded n lam) (h' : IsBounded n (act (glRoot m) (e, i) lam)) :
    rungWord n [(e, i)] lam = if e = 1 then
        eRung ((labels lam).take i) (lam (leftUpright i)).toNat
          ((lam (rightUpright i)).toNat - 1) 1
      else fRung ((labels lam).take i) ((lam (leftUpright i)).toNat - 1)
          (lam (rightUpright i)).toNat 1 := by
  simp [rungWord, rungLetter, h, h']

/-- The dot and the four cups and caps lie between the ladders of their two words. -/
theorem sourceFoam_mem_E (i : Fin (m - 1)) {lam : Fin m → ℤ} (h : IsBounded n lam)
    (h' : IsBounded n (act (glRoot m) (1, i) lam)) :
    sourceFoam k (Gen.dot i lam) ∈ foamCells k n (some (eraseZeros (labels lam)))
        (rungWord n [(1, i)] lam) (rungWord n [(1, i)] lam) ∧
      sourceFoam k (Gen.unit i lam) ∈ foamCells k n (some (eraseZeros (labels lam)))
        [] (rungWord n [(-1, i), (1, i)] lam) ∧
      sourceFoam k (Gen.lcounit i lam) ∈ foamCells k n (some (eraseZeros (labels lam)))
        (rungWord n [(-1, i), (1, i)] lam) [] := by
  have hi : (i : ℕ) + 1 < m := by have := i.isLt; omega
  have hl := h (leftUpright i); have hr := h (rightUpright i)
  have hl' := h' (leftUpright i); have hr' := h' (rightUpright i)
  have el : act (glRoot m) (1, i) lam (leftUpright i) = lam (leftUpright i) + 1 := by
    simp [act, glRoot, QuantumGroup.ReductiveDatum.gl, leftUpright, Fin.ext_iff]
  have er : act (glRoot m) (1, i) lam (rightUpright i) = lam (rightUpright i) - 1 := by
    simp [act, glRoot, QuantumGroup.ReductiveDatum.gl, rightUpright, Fin.ext_iff,
      sub_eq_add_neg]
  have back : act (glRoot m) (-1, i) (act (glRoot m) (1, i) lam) = lam := by simp [act]
  have htake : (labels (act (glRoot m) (1, i) lam)).take i = (labels lam).take i :=
    take_labels_congr fun a ha => by
      change lam a + signedRoot 1 i a = lam a
      rw [signedRoot_apply]
      simp [show (a : ℕ) ≠ i by omega, show (a : ℕ) ≠ i + 1 by omega]
  have two : rungWord n [(-1, i), (1, i)] lam =
      fRung ((labels lam).take i) (lam (leftUpright i)).toNat
          ((lam (rightUpright i)).toNat - 1) 1 ++
        eRung ((labels lam).take i) (lam (leftUpright i)).toNat
          ((lam (rightUpright i)).toNat - 1) 1 := by
    have e1 := rungWord_single_eq (n := n) i 1 h h'
    simp only [rungWord, List.append_nil, if_pos, wordAct_nil, wordAct_cons] at e1 ⊢
    rw [e1]
    have e2 : rungLetter n (-1, i) (act (glRoot m) (1, i) lam) =
        fRung ((labels lam).take i) (lam (leftUpright i)).toNat
          ((lam (rightUpright i)).toNat - 1) 1 := by
      rw [rungLetter, if_pos ⟨h', back.symm ▸ h⟩, if_neg (show (-1 : ℤˣ) ≠ 1 by decide), htake,
        el, er, show (lam (leftUpright i) + 1).toNat - 1 = (lam (leftUpright i)).toNat by omega,
        show (lam (rightUpright i) - 1).toNat = (lam (rightUpright i)).toNat - 1 by omega]
    rw [e2]
  have ho : eraseZeros ((labels lam).take i ++ [(lam (leftUpright i)).toNat,
      (lam (rightUpright i)).toNat - 1 + 1] ++ (labels lam).drop (i + 2)) =
      eraseZeros (labels lam) := by
    rw [show (lam (rightUpright i)).toNat - 1 + 1 = (lam (rightUpright i)).toNat by omega,
      congrArg eraseZeros (labels_eq_cut₂ lam i hi)]
    simp [leftUpright, rightUpright]
  rw [two, rungWord_single_eq i 1 h h', if_pos rfl, ← ho]
  exact ⟨dotFoam_mem (n := n) _ _ _ _,
    Submodule.smul_mem _ _ (cupFEFoam_mem _ _ _ _ (by omega) (by omega)),
    capFEFoam_mem _ _ _ _ (by omega) (by omega)⟩

/-- Uprights behind the two of the generator do not count for the signs: at `(1, 0, 1)` and
`(1, 1, 0)` all four foams of the second node are identities. -/
theorem sourceFoam_behind :
    sourceFoam k (Gen.unit (1 : Fin 2) ![(1 : ℤ), 0, 1]) = 1 ∧
      sourceFoam k (Gen.lcounit (1 : Fin 2) ![(1 : ℤ), 0, 1]) = 1 ∧
      sourceFoam k (Gen.counit (1 : Fin 2) ![(1 : ℤ), 1, 0]) = 1 ∧
      sourceFoam k (Gen.lunit (1 : Fin 2) ![(1 : ℤ), 1, 0]) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [Gen.unit, Gen.counit, Gen.lunit, Gen.lcounit, Gen.extra, sourceFoam, cupFEFoam,
      capFEFoam, cupEFFoam, capEFFoam, placed, pieceCell, FoamPiece.labels, labels, leftUpright,
      rightUpright, List.ofFn_succ]

/-- The dot sits on the rung, the middle facet after the split and before the merge, and not on
an upright. -/
theorem dot_on_rung :
    sourceFoam k (Gen.dot (0 : Fin 1) ![(1 : ℤ), 2]) =
      FreeAlgebra.ι k ([.merge 0], (⟨[1], .dot 1 0, [1]⟩ : FoamGen), [.split 1 1]) := by
  simp [Gen.dot, sourceFoam, dotFoam, placed, pieceCell, FoamPiece.labels, labels,
    leftUpright, rightUpright, List.ofFn_succ, mergeWord, splitWord, eraseZeros]

/-- The dot and the cups and caps on the other side lie between their ladders at `(2, 1, 3)`. -/
theorem sourceFoam_mem_213 :
    sourceFoam k (Gen.counit (0 : Fin 2) ![(2 : ℤ), 1, 3]) ∈
        foamCells k 3 (some [2, 1, 3]) [.merge 0, .split 1 1, .merge 1, .split 0 1] [] ∧
      sourceFoam k (Gen.lunit (0 : Fin 2) ![(2 : ℤ), 1, 3]) ∈
        foamCells k 3 (some [2, 1, 3]) [] [.merge 0, .split 1 1, .merge 1, .split 0 1] := by
  have h₁ := capEFFoam_mem (k := k) (n := 3) [] 1 1 [3] (by omega) (by omega)
  have h₂ := cupEFFoam_mem (k := k) (n := 3) [] 1 1 [3] (by omega) (by omega)
  constructor
  · refine Submodule.smul_mem _ _ ?_
    simpa [eRung, fRung, mergeWord, splitWord, eraseZeros, labels, leftUpright, rightUpright,
      List.ofFn_succ] using h₁
  · change cupEFFoam k _ _ _ _ ∈ _
    simpa [eRung, fRung, mergeWord, splitWord, eraseZeros, labels, leftUpright, rightUpright,
      List.ofFn_succ] using h₂

theorem crossFoam_same_mem :
    sourceFoam k (Gen.cross (0 : Fin 1) 0 ![(1 : ℤ), 3]) ∈
      foamCells k 3 (some [1, 3]) (rungWord 3 [(1, 0), (1, 0)] ![(1 : ℤ), 3])
        (rungWord 3 [(1, 0), (1, 0)] ![(1 : ℤ), 3]) := by
  have h := crossSameFoam_mem (k := k) (n := 3) [] 1 1 [] (by omega)
  rw [show rungWord 3 [((1 : ℤˣ), (0 : Fin 1)), (1, 0)] ![(1 : ℤ), 3] = eeWeb [] 1 1 by decide]
  simpa [Gen.cross, sourceFoam, crossFoam, eraseZeros, labels, List.ofFn_succ] using h

theorem crossFoam_neighbours_mem :
    sourceFoam k (Gen.cross (0 : Fin 2) 1 ![(1 : ℤ), 1, 1]) ∈
        foamCells k 3 (some [1, 1, 1]) (rungWord 3 [(1, 0), (1, 1)] ![(1 : ℤ), 1, 1])
          (rungWord 3 [(1, 1), (1, 0)] ![(1 : ℤ), 1, 1]) ∧
      sourceFoam k (Gen.cross (1 : Fin 2) 0 ![(1 : ℤ), 1, 1]) ∈
        foamCells k 3 (some [1, 1, 1]) (rungWord 3 [(1, 1), (1, 0)] ![(1 : ℤ), 1, 1])
          (rungWord 3 [(1, 0), (1, 1)] ![(1 : ℤ), 1, 1]) := by
  rw [show rungWord 3 [((1 : ℤˣ), (0 : Fin 2)), (1, 1)] ![(1 : ℤ), 1, 1] = upWeb [] 1 0 0 by decide,
    show rungWord 3 [((1 : ℤˣ), (1 : Fin 2)), (1, 0)] ![(1 : ℤ), 1, 1] = downWeb [] 1 0 0 by decide]
  have h₁ := crossUpFoam_mem (k := k) (n := 3) [] 1 0 0 [] (by omega) (by omega)
  have h₂ := crossDownFoam_mem (k := k) (n := 3) [] 1 0 0 [] (by omega) (by omega)
  constructor
  · simpa [Gen.cross, sourceFoam, crossFoam, eraseZeros, labels, List.ofFn_succ] using h₁
  · simpa [Gen.cross, sourceFoam, crossFoam, eraseZeros, labels, List.ofFn_succ] using h₂

theorem crossFoam_far_mem :
    sourceFoam k (Gen.cross (0 : Fin 3) 2 ![(1 : ℤ), 2, 1, 2]) ∈
        foamCells k 3 (some [1, 2, 1, 2]) (rungWord 3 [(1, 0), (1, 2)] ![(1 : ℤ), 2, 1, 2])
          (rungWord 3 [(1, 2), (1, 0)] ![(1 : ℤ), 2, 1, 2]) ∧
      sourceFoam k (Gen.cross (2 : Fin 3) 0 ![(1 : ℤ), 2, 1, 2]) ∈
        foamCells k 3 (some [1, 2, 1, 2]) (rungWord 3 [(1, 2), (1, 0)] ![(1 : ℤ), 2, 1, 2])
          (rungWord 3 [(1, 0), (1, 2)] ![(1 : ℤ), 2, 1, 2]) := by
  rw [show rungWord 3 [((1 : ℤˣ), (0 : Fin 3)), (1, 2)] ![(1 : ℤ), 2, 1, 2] =
      farWeb [] 1 1 1 1 [] by decide,
    show rungWord 3 [((1 : ℤˣ), (2 : Fin 3)), (1, 0)] ![(1 : ℤ), 2, 1, 2] =
      farWeb' [] 1 1 1 1 [] by decide]
  have h := crossFar_mem (k := k) (n := 3) [] 1 1 1 1 [] [] (by omega) (by omega)
  constructor
  · simpa [Gen.cross, sourceFoam, crossFoam, eraseZeros, labels, List.ofFn_succ] using h.1
  · simpa [Gen.cross, sourceFoam, crossFoam, eraseZeros, labels, List.ofFn_succ] using h.2

theorem dot_erased_mem :
    sourceFoam k (Gen.dot (0 : Fin 1) ![(0 : ℤ), 1]) ∈ foamCells k 2 (some [1]) [] [] := by
  have h := pieceCell_dot_mem (k := k) (n := 2) [] 1 0 []
  simpa [Gen.dot, sourceFoam, dotFoam, placed, eraseZeros, labels, leftUpright, rightUpright,
    List.ofFn_succ, mergeWord, splitWord, pieceCell, FoamPiece.labels] using h

theorem crossFoam_neighbours_mem_122 :
    sourceFoam k (Gen.cross (0 : Fin 2) 1 ![(1 : ℤ), 2, 2]) ∈
        foamCells k 3 (some [1, 2, 2]) (rungWord 3 [(1, 0), (1, 1)] ![(1 : ℤ), 2, 2])
          (rungWord 3 [(1, 1), (1, 0)] ![(1 : ℤ), 2, 2]) ∧
      sourceFoam k (Gen.cross (1 : Fin 2) 0 ![(1 : ℤ), 2, 2]) ∈
        foamCells k 3 (some [1, 2, 2]) (rungWord 3 [(1, 1), (1, 0)] ![(1 : ℤ), 2, 2])
          (rungWord 3 [(1, 0), (1, 1)] ![(1 : ℤ), 2, 2]) := by
  rw [show rungWord 3 [((1 : ℤˣ), (0 : Fin 2)), (1, 1)] ![(1 : ℤ), 2, 2] = upWeb [] 1 1 1 by decide,
    show rungWord 3 [((1 : ℤˣ), (1 : Fin 2)), (1, 0)] ![(1 : ℤ), 2, 2] = downWeb [] 1 1 1 by decide]
  have h₁ := crossUpFoam_mem (k := k) (n := 3) [] 1 1 1 [] (by omega) (by omega)
  have h₂ := crossDownFoam_mem (k := k) (n := 3) [] 1 1 1 [] (by omega) (by omega)
  constructor
  · simpa [Gen.cross, sourceFoam, crossFoam, eraseZeros, labels, List.ofFn_succ] using h₁
  · simpa [Gen.cross, sourceFoam, crossFoam, eraseZeros, labels, List.ofFn_succ] using h₂

theorem crossFoam_same_mem_121 :
    sourceFoam k (Gen.cross (0 : Fin 2) 0 ![(1 : ℤ), 2, 1]) ∈
      foamCells k 3 (some [1, 2, 1]) (rungWord 3 [(1, 0), (1, 0)] ![(1 : ℤ), 2, 1])
        (rungWord 3 [(1, 0), (1, 0)] ![(1 : ℤ), 2, 1]) := by
  have h := crossSameFoam_mem (k := k) (n := 3) [] 1 0 [1] (by omega)
  rw [show rungWord 3 [((1 : ℤˣ), (0 : Fin 2)), (1, 0)] ![(1 : ℤ), 2, 1] = eeWeb [] 1 0 by decide]
  simpa [Gen.cross, sourceFoam, crossFoam, eraseZeros, labels, List.ofFn_succ] using h

/-- At `(0, 2)` the crossing of two rungs of one colour is the cap of a digon followed by the cup
of a digon between two seam crossings, in this order and with coefficient `1`. -/
theorem crossFoam_same_value :
    sourceFoam k (Gen.cross (0 : Fin 1) 0 ![(0 : ℤ), 2]) =
      FreeAlgebra.ι k ([], (⟨[], .cup 1 1, []⟩ : FoamGen), [.merge 0, .split 0 1]) *
        FreeAlgebra.ι k ([.merge 0], (⟨[], .unzip 1 1, []⟩ : FoamGen), [.split 0 1]) *
      (pieceCell k [] (.cap 1 1) [] * pieceCell k [] (.cup 1 1) []) *
      (FreeAlgebra.ι k ([], (⟨[], .cup 1 1, []⟩ : FoamGen), [.merge 0, .split 0 1]) *
        FreeAlgebra.ι k ([.merge 0], (⟨[], .unzip 1 1, []⟩ : FoamGen), [.split 0 1])) := by
  simp [Gen.cross, sourceFoam, crossFoam, crossSameFoam, placed, pieceCell, FoamPiece.labels,
    labels, List.ofFn_succ, mergeWord, splitWord, eraseZeros, mergeRight, splitRight, mergeAssoc,
    mergeCoassoc, Vertex.labels, mergeLeft]

/-- At `(0, 1, 1)`, where the erased sheets leave a split and merge against two strands, the
crossing of neighbours unzips. -/
theorem crossFoam_neighbours_value :
    sourceFoam k (Gen.cross (0 : Fin 2) 1 ![(0 : ℤ), 1, 1]) =
      FreeAlgebra.ι k ([.split 0 1], (⟨[], .cup 1 1, []⟩ : FoamGen), [.merge 0]) *
        FreeAlgebra.ι k ([.split 0 1, .merge 0], (⟨[], .unzip 1 1, []⟩ : FoamGen), []) *
      pieceCell k [] (.unzip 1 1) [] := by
  simp [Gen.cross, sourceFoam, crossFoam, crossUpFoam, placed, pieceCell, FoamPiece.labels,
    labels, List.ofFn_succ, mergeWord, splitWord, eraseZeros, squareToN, squareI, squareN,
    mergeCoassoc, Vertex.labels, mergeRight, mergeLeft]

/-- At `(1, 1, 1, 1)` the crossing of two distant rungs exchanges the heights of their two
merges. -/
theorem crossFoam_far_value :
    crossFoam k (0 : Fin (4 - 1)) 2 ![(1 : ℤ), 1, 1, 1] =
      FreeAlgebra.ι k ([], (⟨[], .interchange (.merge 1 1) [] (.merge 1 1),
          []⟩ : FoamGen), []) := by
  simp [crossFoam, crossFarFoam, placed, pieceCell, FoamPiece.labels, Vertex.labels, labels,
    List.ofFn_succ, mergeWord, splitWord, eraseZeros]

/-- In the other order it exchanges them back. -/
theorem crossFoam_farInv_value :
    crossFoam k (2 : Fin (4 - 1)) 0 ![(1 : ℤ), 1, 1, 1] =
      FreeAlgebra.ι k ([], (⟨[], .interchangeInv (.merge 1 1) [] (.merge 1 1), []⟩ : FoamGen),
        []) := by
  simp [crossFoam, crossFarInvFoam, placed, pieceCell, FoamPiece.labels, Vertex.labels, labels,
    List.ofFn_succ, mergeWord, splitWord, eraseZeros]

/-- The sum of the coefficients of a combination of diagrams. -/
abbrev coeffSum (k : Type u) [CommRing k] : FoamCell k →ₐ[k] k :=
  FreeAlgebra.lift k fun _ => (1 : k)

theorem coeffSum_placed (u : List WebStep) (L : List ℕ) (π : FoamPiece) (R : List ℕ)
    (v : List WebStep) : coeffSum k (placed k u L π R v) = 1 := by
  simp only [placed, pieceCell]
  split_ifs <;> simp

theorem coeffSum_whisk (u v : List WebStep) (γ : FoamCell k) :
    coeffSum k (whisk k u v γ) = coeffSum k γ := by
  have h : (coeffSum k).comp (whisk k u v) = coeffSum k :=
    FreeAlgebra.hom_ext (funext fun l => by simp)
  exact DFunLike.congr_fun h γ

/-- A dot and a crossing go to single diagrams with the coefficient `1`, at every weight: no sign
and no scalar enters, unlike for cups and caps. -/
theorem coeffSum_dot_cross (i j : Fin (m - 1)) (lam : Fin m → ℤ) :
    coeffSum k (sourceFoam k (Gen.dot i lam)) = 1 ∧
      coeffSum k (sourceFoam k (Gen.cross i j lam)) = 1 := by
  refine ⟨by simp [Gen.dot, sourceFoam, dotFoam, coeffSum_placed], ?_⟩
  change coeffSum k (crossFoam k i j lam) = 1
  simp only [crossFoam]
  have hp : ∀ (L : List ℕ) (π : FoamPiece) (R : List ℕ), coeffSum k (pieceCell k L π R) = 1 := by
    intro L π R
    simp only [pieceCell]
    split_ifs <;> simp
  split_ifs <;>
    simp [crossSameFoam, crossUpFoam, crossDownFoam, crossFarFoam, crossFarInvFoam, squareToN,
      squareToI, mergeAssoc, mergeCoassoc, coeffSum_placed, coeffSum_whisk, hp]

/-! ### The images of the generators -/

section Images

open FurtherTheory.Foamation

/-- The image of the generator of the shape of `g` is the combination of foams `ρ`, for every
bound, all objects and all shifts. -/
def HasImage (g : Gen (Fin (m - 1)) (Fin m → ℤ) (LeftGen (Fin (m - 1)) (Fin m → ℤ)))
    (ρ : FoamCell k) : Prop :=
  ∀ (n : ℕ) (a b : NFoam k n) (s t : ℤ), sourceImage a b g s t = foamMatrix ρ _ _

/-- The piece of foam `π` between the labels `L` and `R`, on the web of the steps `v`, then the
piece, then the steps `u`. -/
def layer (u : List WebStep) (L : List ℕ) (π : FoamPiece) (R : List ℕ) (v : List WebStep) :
    FoamCell k :=
  FreeAlgebra.ι k (u, ⟨L, π, R⟩, v)

theorem hasImage_of_eq {g : Gen (Fin (m - 1)) (Fin m → ℤ) (LeftGen (Fin (m - 1)) (Fin m → ℤ))}
    {ρ : FoamCell k} (h : sourceFoam k g = ρ) : HasImage g ρ := fun _ _ _ _ _ => by
  rw [sourceImage, h]

/-- The image of the generator of the shape of `g` is given by a combination of foams from the
ladder of its lower word to that of its upper word, on the labels `L`. -/
def IsBetweenLadders (k : Type u) [CommRing k] (n : ℕ) (L : List ℕ)
    (g : Gen (Fin (m - 1)) (Fin m → ℤ) (LeftGen (Fin (m - 1)) (Fin m → ℤ))) : Prop :=
  HasImage g (sourceFoam k g) ∧ sourceFoam k g ∈ foamCells k n (some L)
    (rungWord n (g.dom leftDom) (g.reg leftReg)) (rungWord n (g.cod leftCod) (g.reg leftReg))

/-- So it is for the cups and caps at `(2, 3)` and `(3, 2)`, where the facets of each digon differ,
for the crossings of neighbours at `(1, 1, 1)` and for those of distant colours at
`(1, 2, 1, 2)`. -/
theorem sourceImage_between :
    (IsBetweenLadders k 3 [2, 3] (Gen.unit (0 : Fin 1) ![(2 : ℤ), 3]) ∧
      IsBetweenLadders k 3 [2, 3] (Gen.lcounit (0 : Fin 1) ![(2 : ℤ), 3])) ∧
    (IsBetweenLadders k 3 [3, 2] (Gen.lunit (0 : Fin 1) ![(3 : ℤ), 2]) ∧
      IsBetweenLadders k 3 [3, 2] (Gen.counit (0 : Fin 1) ![(3 : ℤ), 2])) ∧
    (IsBetweenLadders k 3 [1, 1, 1] (Gen.cross (0 : Fin 2) 1 ![(1 : ℤ), 1, 1]) ∧
      IsBetweenLadders k 3 [1, 1, 1] (Gen.cross (1 : Fin 2) 0 ![(1 : ℤ), 1, 1])) ∧
    IsBetweenLadders k 3 [1, 2, 1, 2] (Gen.cross (0 : Fin 3) 2 ![(1 : ℤ), 2, 1, 2]) ∧
      IsBetweenLadders k 3 [1, 2, 1, 2] (Gen.cross (2 : Fin 3) 0 ![(1 : ℤ), 2, 1, 2]) := by
  have h : IsBounded 3 ![(2 : ℤ), 3] := by intro a; fin_cases a <;> simp
  have e := (sourceFoam_mem_E (k := k) (n := 3) (0 : Fin (2 - 1)) h (by decide)).2
  have f := cupEFFoam_mem (k := k) (n := 3) [] 2 2 [] (by omega) (by omega)
  have f' := capEFFoam_mem (k := k) (n := 3) [] 2 2 [] (by omega) (by omega)
  exact ⟨⟨⟨hasImage_of_eq rfl, e.1⟩, ⟨hasImage_of_eq rfl, e.2⟩⟩,
    ⟨⟨hasImage_of_eq rfl, f⟩, ⟨hasImage_of_eq rfl, Submodule.smul_mem _ _ f'⟩⟩,
    ⟨⟨hasImage_of_eq rfl, crossFoam_neighbours_mem.1⟩,
      ⟨hasImage_of_eq rfl, crossFoam_neighbours_mem.2⟩⟩,
    ⟨hasImage_of_eq rfl, crossFoam_far_mem.1⟩, ⟨hasImage_of_eq rfl, crossFoam_far_mem.2⟩⟩

/-- At `(1, 2)` the dot sits on the rung, after the split and before the merge. -/
theorem sourceImage_dot : HasImage (k := k) (Gen.dot (0 : Fin 1) ![(1 : ℤ), 2])
    (layer [.merge 0] [1] (.dot 1 0) [1] [.split 1 1]) :=
  hasImage_of_eq dot_on_rung

/-- At `(1, 2)` the cup `1 ⇒ F E` opens a digon on the front sheet and then zips it with the back
sheet; at `(2, 1)` the cup `1 ⇒ E F` opens it on the back sheet. -/
theorem sourceImage_cups :
    HasImage (k := k) (Gen.unit (0 : Fin 1) ![(1 : ℤ), 2])
        (-(layer [] [1] (.cup 1 1) [] [] * layer [.merge 1] [] (.zip 1 1) [1] [.split 1 1])) ∧
      HasImage (k := k) (Gen.lunit (0 : Fin 1) ![(2 : ℤ), 1])
        (layer [] [] (.cup 1 1) [1] [] * layer [.merge 0] [1] (.zip 1 1) [] [.split 0 1]) := by
  constructor <;> refine hasImage_of_eq ?_ <;>
    simp [Gen.unit, Gen.lunit, Gen.extra, sourceFoam, cupFEFoam, cupEFFoam, placed, pieceCell,
      FoamPiece.labels, labels, leftUpright, rightUpright, List.ofFn_succ, mergeWord,
      splitWord, eraseZeros, pow_succ, layer]

/-- The caps first unzip and then close the digon. -/
theorem sourceImage_caps :
    HasImage (k := k) (Gen.lcounit (0 : Fin 1) ![(1 : ℤ), 2])
        (layer [.merge 1] [] (.unzip 1 1) [1] [.split 1 1] * layer [] [1] (.cap 1 1) [] []) ∧
      HasImage (k := k) (Gen.counit (0 : Fin 1) ![(2 : ℤ), 1])
        (-(layer [.merge 0] [1] (.unzip 1 1) [] [.split 0 1] * layer [] [] (.cap 1 1) [1] [])) := by
  constructor <;> refine hasImage_of_eq ?_ <;>
    simp [Gen.counit, Gen.lcounit, Gen.extra, sourceFoam, capFEFoam, capEFFoam, placed,
      pieceCell, FoamPiece.labels, labels, leftUpright, rightUpright, List.ofFn_succ, mergeWord,
      splitWord, eraseZeros, pow_succ, layer]

/-- The seam crossing that joins two rungs of one colour at `(1, 3)` to a digon. -/
def seamJoin : FoamCell k :=
  layer [.merge 0] [] (.interchangeInv (.merge 1 1) [] (.split 1 1)) [] [.split 1 1] *
    layer [] [] (.cup 1 2) [1] [.merge 0, .merge 0, .split 2 1, .split 1 1] *
    layer [.merge 0] [1] (.cup 1 1) [1]
      [.split 0 1, .merge 0, .merge 0, .split 2 1, .split 1 1] *
    layer [.merge 0, .merge 1] [] (.coassoc 1 1 1) [1]
      [.merge 0, .merge 0, .split 2 1, .split 1 1] *
    layer [.merge 0, .merge 1, .split 0 1] [] (.unzip 2 1) [1]
      [.merge 0, .split 2 1, .split 1 1] *
    layer [.merge 0, .merge 1] [] (.unzip 1 1) [1, 1] [.split 2 1, .split 1 1] *
    layer [.merge 0, .merge 1] [1] (.coassoc 1 1 1) [] []

/-- The seam crossing that takes the digon apart into two rungs. -/
def seamPart : FoamCell k :=
  layer [.merge 0, .merge 1] [1] (.assoc 1 1 1) [] [] *
    layer [] [] (.cup 2 1) [1] [.merge 0, .merge 1, .split 2 1, .split 1 1] *
    layer [.merge 0] [] (.cup 1 1) [1, 1]
      [.split 0 2, .merge 0, .merge 1, .split 2 1, .split 1 1] *
    layer [.merge 0, .merge 0] [] (.assoc 1 1 1) [1]
      [.merge 0, .merge 1, .split 2 1, .split 1 1] *
    layer [.merge 0, .merge 0, .split 1 1] [] (.unzip 1 2) [1]
      [.merge 1, .split 2 1, .split 1 1] *
    layer [.merge 0, .merge 0] [1] (.unzip 1 1) [1] [.split 2 1, .split 1 1] *
    layer [.merge 0] [] (.interchange (.merge 1 1) [] (.split 1 1)) [] [.split 1 1]

/-- At `(1, 3)` the crossing of one colour joins the rungs to a digon, caps and cups it and takes
it apart. -/
theorem sourceImage_cross_same : HasImage (k := k) (Gen.cross (0 : Fin 1) 0 ![(1 : ℤ), 3])
    (seamJoin * layer [.merge 0] [1] (.cap 1 1) [1] [.split 1 2] *
      layer [.merge 0] [1] (.cup 1 1) [1] [.split 1 2] * seamPart) := by
  refine hasImage_of_eq ?_
  simp [Gen.cross, sourceFoam, crossFoam, crossSameFoam, placed, pieceCell, FoamPiece.labels,
    labels, List.ofFn_succ, mergeWord, splitWord, eraseZeros, mergeRight, splitRight, mergeAssoc,
    mergeCoassoc, Vertex.labels, mergeLeft, layer, seamJoin, seamPart, mul_assoc]

/-- At `(1, 1, 1)` the crossing `E_0 E_1 ⇒ E_1 E_0` of neighbours ends with an unzip of the middle
sheet. -/
theorem sourceImage_cross_up : HasImage (k := k) (Gen.cross (0 : Fin 2) 1 ![(1 : ℤ), 1, 1])
    (layer [.merge 0, .split 1 1] [1] (.cup 1 1) [] [.merge 1] *
      layer [.merge 0, .split 1 1, .merge 1] [1] (.unzip 1 1) [] [] *
      layer [.merge 0] [1] (.unzip 1 1) [] []) := by
  refine hasImage_of_eq ?_
  simp [Gen.cross, sourceFoam, crossFoam, crossUpFoam, placed, pieceCell, FoamPiece.labels,
    labels, List.ofFn_succ, mergeWord, splitWord, eraseZeros, squareToN, squareI, squareN,
    mergeCoassoc, Vertex.labels, mergeRight, mergeLeft, layer]

/-- The crossing back, `E_1 E_0 ⇒ E_0 E_1`, begins with a zip. -/
theorem sourceImage_cross_down : HasImage (k := k) (Gen.cross (1 : Fin 2) 0 ![(1 : ℤ), 1, 1])
    (layer [.merge 0] [1] (.zip 1 1) [] [] *
      layer [.merge 0, .split 1 1] [1] (.cup 1 1) [] [.merge 1] *
      layer [.merge 0, .split 1 1, .merge 1] [1] (.unzip 1 1) [] []) := by
  refine hasImage_of_eq ?_
  simp [Gen.cross, sourceFoam, crossFoam, crossDownFoam, placed, pieceCell, FoamPiece.labels,
    labels, List.ofFn_succ, mergeWord, splitWord, eraseZeros, squareToI, squareI, squareN,
    Vertex.labels, mergeRight, mergeLeft, mergeAssoc, layer, mul_assoc]

/-- At `(1, 2, 1, 2)` the crossing of distant colours exchanges the heights of the splits and
merges of the two rungs. -/
theorem sourceImage_cross_heights :
    HasImage (k := k) (Gen.cross (0 : Fin 3) 2 ![(1 : ℤ), 2, 1, 2])
      (layer [.merge 0] [1] (.interchange (.split 1 1) [] (.merge 1 1)) [1] [.split 3 1] *
        layer [.merge 0, .merge 3] [1] (.interchange (.split 1 1) [1] (.split 1 1)) [] [] *
        layer [] [] (.interchange (.merge 1 1) [1] (.merge 1 1)) [1] [.split 4 1, .split 1 1] *
        layer [.merge 2] [] (.interchange (.merge 1 1) [1, 1] (.split 1 1)) [] [.split 1 1]) := by
  refine hasImage_of_eq ?_
  simp [Gen.cross, sourceFoam, crossFoam, crossFarFoam, placed, pieceCell, FoamPiece.labels,
    Vertex.labels, labels, List.ofFn_succ, mergeWord, splitWord, eraseZeros, layer]

/-- The image of a generator is zero unless the shifts differ by its degree. -/
theorem sourceImage_degree
    (g : Gen (Fin (m - 1)) (Fin m → ℤ) (LeftGen (Fin (m - 1)) (Fin m → ℤ))) (b : NFoam k n)
    (s t : ℤ) (h : sourceImage (foamObj k n (g.reg leftReg)) b g s t ≠ 0) :
    s - t = Gen.deg (QuantumGroup.glCartan m) (QuantumGroup.ReductiveDatum.gl m).coroot
      (leftDeg (QuantumGroup.glCartan m) (QuantumGroup.ReductiveDatum.gl m).coroot) g := by
  by_contra hst
  refine h ?_
  by_cases hd : WordBounded n (g.dom leftDom) (g.reg leftReg)
  swap
  · exact funext fun p => ((isEmpty_ladder hd).false p).elim
  by_cases hc : WordBounded n (g.cod leftCod) (g.reg leftReg)
  swap
  · exact funext fun p => funext fun q => ((isEmpty_ladder hc).false q).elim
  refine foamMatrix_eq_zero_of_deg ?_ (Ne.symm hst)
  exact sourceFoam_eq (k := k) g ▸ isDeg_smul _ (isDeg_foamationImage g hd hc)

/-- The foam of a dot on the rung of `E_i` in the ladder of the word `u E_i v`. -/
def dotOn (n : ℕ) (k : Type u) [CommRing k] (u : List (Letter (Fin (m - 1)))) (i : Fin (m - 1))
    (v : List (Letter (Fin (m - 1)))) (lam : Fin m → ℤ) : FoamCell k :=
  whisk k (rungWord n u (wordAct (act (glRoot m)) ((1, i) :: v) lam)) (rungWord n v lam)
    (sourceFoam k (Gen.dot i (wordAct (act (glRoot m)) v lam)))

/-- The crossing of one colour squares to zero. -/
theorem sourceImage_cross_sq (i : Fin (m - 1)) (lam : Fin m → ℤ) (b : NFoam k n) (s t u : ℤ) :
    sourceImage (foamObj k n lam) b (Gen.cross i i lam) s t ≫
      sourceImage (foamObj k n lam) b (Gen.cross i i lam) t u = 0 :=
  crossImage_sq i lam b s t u

/-- A dot slides through the crossing of one colour up to the identity. -/
theorem sourceImage_cross_dot (i : Fin (m - 1)) (lam : Fin m → ℤ) (b : NFoam k n) (s : ℤ) :
    let E := fun t => webSum (foamObj k n lam) b (rungWord n [(1, i), (1, i)] lam) t
    let X : ∀ t t', E t ⟶ E t' := sourceImage (foamObj k n lam) b (Gen.cross i i lam)
    foamMatrix (dotOn n k [] i [(1, i)] lam) (E s) (E (s - 2)) ≫ X (s - 2) s =
      X s (s + 2) ≫ foamMatrix (dotOn n k [(1, i)] i [] lam) (E (s + 2)) (E s) + 𝟙 (E s) :=
  crossImage_dot i lam b s

/-- The crossing of one colour at `(1, 3)` is not zero. -/
theorem sourceImage_cross_ne_zero (s : ℤ) :
    sourceImage (foamObj ℚ 3 ![(1 : ℤ), 3]) (foamObj ℚ 3 ![(3 : ℤ), 1])
      (Gen.cross (0 : Fin 1) 0 ![(1 : ℤ), 3]) s (s + 2) ≠ 0 := by
  refine crossImage_same_ne_zero (by decide) ?_ s
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> intro a <;> revert a <;> decide

/-- A crossing of neighbours and back is the dot on the one rung minus the dot on the other. -/
theorem sourceImage_cross_double {i j : Fin (m - 1)} (hj : (j : ℕ) = i + 1) (lam : Fin m → ℤ)
    (b : NFoam k n) (s : ℤ) :
    sourceImage (foamObj k n lam) b (Gen.cross i j lam) s (s - 1) ≫
        sourceImage (foamObj k n lam) b (Gen.cross j i lam) (s - 1) (s - 2) =
      foamMatrix (dotOn n k [(1, i)] j [] lam - dotOn n k [] i [(1, j)] lam) _ _ :=
  crossImage_double hj lam b s

/-- The crossings of distant colours are inverse. -/
theorem sourceImage_cross_far {i j : Fin (m - 1)} (hij : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i)
    (lam : Fin m → ℤ) (b : NFoam k n) (s : ℤ) :
    sourceImage (foamObj k n lam) b (Gen.cross i j lam) s s ≫
      sourceImage (foamObj k n lam) b (Gen.cross j i lam) s s = 𝟙 _ :=
  crossImage_far hij lam b s

/-- Bubbles `1 ⇒ F E ⇒ 1` of degree zero are identities. -/
theorem sourceImage_bubble_FE (i : Fin (m - 1)) (lam : Fin m → ℤ) (r : ℕ)
    (hr : lam (leftUpright i) + r + 1 = lam (rightUpright i)) (b : NFoam k n) (s : ℤ) :
    sourceImage (foamObj k n lam) b (Gen.unit i lam) s (s + r) ≫
        foamMatrix (dotOn n k [(-1, i)] i [] lam ^ r) _ _ ≫
          sourceImage (foamObj k n lam) b (Gen.lcounit i lam) (s - r) s =
      foamMatrix 1 _ _ :=
  bubbleImage_FE i lam r hr b s

/-- Bubbles `1 ⇒ E F ⇒ 1` of degree zero are identities. -/
theorem sourceImage_bubble_EF (i : Fin (m - 1)) (lam : Fin m → ℤ) (r : ℕ)
    (hr : lam (rightUpright i) + r + 1 = lam (leftUpright i)) (b : NFoam k n) (s : ℤ) :
    sourceImage (foamObj k n lam) b (Gen.lunit i lam) s (s + r) ≫
        foamMatrix (dotOn n k [] i [(-1, i)] lam ^ r) _ _ ≫
          sourceImage (foamObj k n lam) b (Gen.counit i lam) (s - r) s =
      foamMatrix 1 _ _ :=
  bubbleImage_EF i lam r hr b s

end Images

/-! ### Words and diagrams of the categorified quantum group -/

theorem glWord_E (i : Fin (m - 1)) (lam mu : Fin m → ℤ)
    (h : lam + glRoot m i = mu) (t : ℤ) :
    ((glWord k [(1, i)] lam mu (by simpa [act] using h) t).X ⟨⟩).1 =
        U.E k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) i lam mu
          h ∧
      ((glWord k [(1, i)] lam mu (by simpa [act] using h) t).X ⟨⟩).2 = t :=
  ⟨rfl, rfl⟩

theorem glDiagram_dot (i : Fin (m - 1)) (lam : Fin m → ℤ) :
    glDiagram (U.E k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m)
        i lam (lam + glRoot m i) rfl)
      (U.E k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m)
        i lam (lam + glRoot m i) rfl)
      (gen k (glRoot m) lam [] (Gen.dot i) []) =
    U.dot k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) i lam :=
  rfl

/-- The diagram of one crossing is the crossing. -/
theorem glDiagram_cross (i j : Fin (m - 1)) (lam : Fin m → ℤ) :
    glDiagram _ _ (gen k (glRoot m) lam [] (Gen.cross i j) []) =
      U.cross k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m)
        i j lam :=
  rfl

/-- The diagram of a crossing of two strands of one colour has degree `-2`. -/
theorem glDiagram_cross_same_deg (i : Fin (m - 1)) (lam mu : Fin m → ℤ)
    (h : wordAct (act (glRoot m)) [((1 : ℤˣ), i), (1, i)] lam = mu) :
    glDiagram (glHom k [((1 : ℤˣ), i), (1, i)] lam mu h) (glHom k [((1 : ℤˣ), i), (1, i)] lam mu h)
        (gen k (glRoot m) lam [] (Gen.cross i i) []) ∈
      Grading.deg (glHom k [((1 : ℤˣ), i), (1, i)] lam mu h)
        (glHom k [((1 : ℤˣ), i), (1, i)] lam mu h) (-2) := by
  have hh : -((((QuantumGroup.glCartan m).d i : ℤ)) * (QuantumGroup.glCartan m).cartan i i) =
      (-2 : ℤ) := by
    simp [QuantumGroup.glCartan, QuantumGroup.CartanDatum.typeA, QuantumGroup.CartanDatum.ofSymm,
      CartanMatrix.A]
  have hd : gen k (glRoot m) lam [] (Gen.cross i i) [] ∈
      PreCell.homogeneousPart k (glDegree m) (-2) :=
    mem_homogeneousPart_of_eq (ι_mem_homogeneousPart _) hh
  have hc : gen k (glRoot m) lam [] (Gen.cross i i) [] ∈
      glCells k lam [((1 : ℤˣ), i), (1, i)] [((1 : ℤˣ), i), (1, i)] :=
    gen_cross_mem_cells lam [] i i []
  exact (glDiagram_spec (f := glHom k [((1 : ℤˣ), i), (1, i)] lam mu h)
    (g := glHom k [((1 : ℤˣ), i), (1, i)] lam mu h) hc hd).2

/-- So the matrix of a crossing of one colour keeps it between shifts that rise by `2`. -/
theorem glMatrix_cross_same (i : Fin (m - 1)) (lam mu : Fin m → ℤ)
    (h : wordAct (act (glRoot m)) [((1 : ℤˣ), i), (1, i)] lam = mu) (t : ℤ) :
    let e := glHom k [((1 : ℤˣ), i), (1, i)] lam mu h
    let w := glWord k [((1 : ℤˣ), i), (1, i)] lam mu h
    (glMatrix (gen k (glRoot m) lam [] (Gen.cross i i) []) (w t) (w (t + 2)) ⟨⟩ ⟨⟩).1 =
      glDiagram e e (gen k (glRoot m) lam [] (Gen.cross i i) []) := by
  intro e w
  unfold glMatrix
  rw [dif_pos]
  · rfl
  · exact Grading.mem_of_eq (show (-2 : ℤ) = t - (t + 2) by ring)
      (glDiagram_cross_same_deg i lam mu h)

/-! ### Classes -/

attribute [local instance] shiftAlgebra

/-- A shift by `1` multiplies the class by `q⁻¹`. -/
theorem foamClass_shift {a b : FormalSums (Shifted (NFoamDiagrams k n))} (f : a.as.as ⟶ b.as.as)
    (t : ℤ) :
    foamClass (Shifted.oneSum (Shifted.Hom.mk f (t + 1)) : a ⟶ b) =
      ((QuantumGroup.Udot.indeterminate⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        foamClass (Shifted.oneSum (Shifted.Hom.mk f t) : a ⟶ b) := by
  have cl : ∀ s, foamClass (Shifted.oneSum (Shifted.Hom.mk f s) : a ⟶ b) =
      TensorProduct.tmul (LaurentPolynomial ℤ) (1 : RatFunc ℚ)
        (SplitGrothendieck.classOf (B := Shifted (NFoamDiagrams k n)) (a := Shifted.mk a.as.as)
          (b := Shifted.mk b.as.as)
          (Shifted.Hom.mk f s : Shifted.Hom (Shifted.mk a.as.as) (Shifted.mk b.as.as))) := by
    intro s
    refine congrArg (fun z => TensorProduct.tmul (LaurentPolynomial ℤ) (1 : RatFunc ℚ) z) ?_
    refine congrArg KTheory.SplitK0.of ?_
    refine Idempotents.Karoubi.ext rfl ?_
    erw [Category.comp_id, Category.id_comp]
    exact ((Mat_.embedding (Shifted.Hom (Shifted.mk a.as.as) (Shifted.mk b.as.as))).map_id
      _).symm
  rw [cl, cl, ← SplitGrothendieck.T_one_smul_classOf, TensorProduct.tmul_smul,
    TensorProduct.smul_tmul']
  refine Eq.trans ?_ (TensorProduct.smul_tmul' _ _ _).symm
  congr 1
  rw [smul_eq_mul, mul_one]
  change (shiftAlgebra.toSMul.smul (LaurentPolynomial.T 1) (1 : RatFunc ℚ)) = _
  rw [show shiftAlgebra.toSMul.smul (LaurentPolynomial.T 1) (1 : RatFunc ℚ) =
    algebraMap (LaurentPolynomial ℤ) (RatFunc ℚ) (LaurentPolynomial.T 1) from
    (Algebra.algebraMap_eq_smul_one _).symm]
  simp [QuantumGroup.UdotOver.laurentEval, RingHom.algebraMap_toAlgebra]

/-- A web between sequences of labels is not zero. -/
theorem not_isZero_web {a b : NFoamDiagrams ℚ n} {w : List WebStep}
    (h : wordAct (webAct n) w (eraseObject (FoamTwoCategory.label a)) =
      eraseObject (FoamTwoCategory.label b)) (hb : eraseObject (FoamTwoCategory.label b) ≠ none) :
    ¬Limits.IsZero (FoamTwoCategory.web w h) := fun hz =>
  NFoamDiagrams.id_ne_zero _ (fun e => hb (h.symm.trans e)) ((Limits.IsZero.iff_id_eq_zero _).1 hz)

/-- Where a graded character is defined, a web that is not zero has a non-zero class. -/
theorem foamClass_oneSum_ne_zero {a b : FormalSums (Shifted (NFoamDiagrams ℚ n))}
    (χ : GradedCharacter a.as.as b.as.as (RatFunc ℚ)) {f : a.as.as ⟶ b.as.as}
    (hf : ¬Limits.IsZero f) (t : ℤ) :
    foamClass (Shifted.oneSum (Shifted.Hom.mk f t) : a ⟶ b) ≠ 0 := by
  let q := (QuantumGroup.Udot.indeterminate⁻¹ : (RatFunc ℚ)ˣ)
  refine χ.tmul_ne_zero q (fun s => ?_) fun h =>
    Units.ne_zero (q ^ t) ((χ.classValue_oneSum q hf t).symm.trans h)
  simp [RingHom.algebraMap_toAlgebra, QuantumGroup.UdotOver.laurentEval, q]

/-- The class of the empty ladder of the weight `0`, with any shift, is not zero. -/
theorem foamClass_zero_weight_ne_zero (t : ℤ) :
    foamClass (webSum (foamObj ℚ n (0 : Fin m → ℤ)) (foamObj ℚ n (0 : Fin m → ℤ)) [] t) ≠ 0 := by
  have hb : IsBounded n (0 : Fin m → ℤ) := fun a => by simp
  have e : eraseObject (FoamTwoCategory.label (underObj (foamObj ℚ n (0 : Fin m → ℤ)))) =
      some [] := by
    simp [foamObj, hb, eraseObject, eraseZeros]
    exact ⟨_, rfl, by simp⟩
  have hne := e.trans_ne (Option.some_ne_none _)
  rw [webSum, dif_pos ⟨rfl, hne⟩]
  exact foamClass_oneSum_ne_zero (EmptySequence.character e (RatFunc ℚ)) (not_isZero_web rfl hne) t

/-- The strand of label `1` has a non-zero class. -/
theorem foamClass_strand_ne_zero (hn : n ≠ 0) (t : ℤ) :
    foamClass (webSum (foamObj ℚ n ![(1 : ℤ), 0]) (foamObj ℚ n ![(1 : ℤ), 0]) [] t) ≠ 0 := by
  have hb : IsBounded n ![(1 : ℤ), 0] := fun i => by
    fin_cases i
    · simp
      omega
    · simp
  have e : eraseObject (FoamTwoCategory.label (underObj (foamObj ℚ n ![(1 : ℤ), 0]))) =
      some [1] := by
    simp [foamObj, hb, eraseObject, eraseZeros]
    exact ⟨_, rfl, by simp⟩
  have hne := e.trans_ne (Option.some_ne_none _)
  rw [webSum, dif_pos ⟨rfl, hne⟩]
  exact foamClass_oneSum_ne_zero (SingleStrand.character e (RatFunc ℚ)) (not_isZero_web rfl hne) t

/-- Isomorphic sums of webs have the same class. -/
theorem foamClass_iso {a b : NFoam k n} {F G : a ⟶ b} (e : F ≅ G) : foamClass F = foamClass G :=
  congrArg (TensorProduct.tmul (LaurentPolynomial ℤ) (1 : RatFunc ℚ))
    (KTheory.SplitK0.of_iso ((Idempotents.toKaroubi _).mapIso e))

theorem glUdotWord_nil (lam : Fin m → ℤ) :
    glUdotWord [] lam lam rfl = QuantumGroup.UdotOver.one (QuantumGroup.glCartan m) (glRoot m)
      (QuantumGroup.ReductiveDatum.gl m).coroot (RatFunc ℚ) QuantumGroup.Udot.indeterminate lam :=
  Subtype.ext rfl

theorem glUdotWord_letter (e : ℤˣ) (i : Fin (m - 1)) (lam mu : Fin m → ℤ)
    (h : lam + (e : ℤ) • (QuantumGroup.ReductiveDatum.gl m).root i = mu) :
    glUdotWord [(e, i)] lam mu h = glGen e i lam mu h :=
  rfl

/-- The matrix of a dot keeps it between shifts that differ by its degree. -/
theorem glMatrix_dot {k : Type} [CommRing k] {m : ℕ} (i : Fin (m - 1)) (lam : Fin m → ℤ) (t : ℤ) :
    (glMatrix (k := k) (gen k (glRoot m) lam [] (Gen.dot i) [])
      (glWord k [(1, i)] lam (lam + glRoot m i) (by simp [act]) (t + 2))
      (glWord k [(1, i)] lam (lam + glRoot m i) (by simp [act]) t) ⟨⟩ ⟨⟩).1 =
      U.dot k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) i
        lam := by
  unfold glMatrix
  rw [dif_pos]
  · rfl
  · exact Grading.mem_of_eq (show (2 : ℤ) = t + 2 - t by ring)
      (CategorifiedGlSanity.dot_cross_mem_deg k i i lam).1

/-- A web between two objects carries the shift it is given. -/
theorem webSum_shift (a b : NFoam k n) (w : List WebStep) (t : ℤ) (p : (webSum a b w t).ι) :
    ((webSum a b w t).X p).2 = t := by
  revert p
  by_cases h : wordAct (webAct n) w (eraseObject (FoamTwoCategory.label (underObj a))) =
        eraseObject (FoamTwoCategory.label (underObj b)) ∧
      eraseObject (FoamTwoCategory.label (underObj b)) ≠ none
  · rw [show webSum a b w t = _ from dif_pos h]
    exact fun _ => rfl
  · rw [show webSum a b w t = _ from dif_neg h]
    exact fun p => PEmpty.elim p

/-- The empty diagram is the identity. -/
theorem glDiagram_one {a b : CategorifiedGl.Diagrams k m} (f : a ⟶ b) : glDiagram f f 1 = 𝟙 f :=
  (dif_pos (one_mem_cells _ _)).trans (id_eq_cell f).symm

/-- Products of diagrams are vertical composites. -/
theorem glDiagram_comp {a b : CategorifiedGl.Diagrams k m} {f g h : a ⟶ b}
    {γ δ : PreCell k (Letter (Fin (m - 1)))
      (Gen (Fin (m - 1)) (Fin m → ℤ) (LeftGen (Fin (m - 1)) (Fin m → ℤ)))}
    (hγ : γ ∈ cells k (act (glRoot m)) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      a.as f.1 g.1)
    (hδ : δ ∈ cells k (act (glRoot m)) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      a.as g.1 h.1) :
    glDiagram f g γ ≫ glDiagram g h δ = glDiagram f h (γ * δ) := by
  refine Eq.trans (congrArg₂ (· ≫ ·) (dif_pos hγ) (dif_pos hδ)) ?_
  exact (cell_comp_cell hγ hδ).trans (dif_pos (mul_mem_cells hγ hδ)).symm

/-! ### Foamations -/

variable {Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k n)}

/-- A web that does not lead to a non-zero object is the empty sum. -/
theorem webSum_empty (a b : NFoam k n) (w : List WebStep) (t : ℤ)
    (h : wordAct (webAct n) w (eraseObject (FoamTwoCategory.label (underObj a))) = none) :
    IsEmpty (webSum a b w t).ι := by
  rw [webSum, dif_neg fun h' => h'.2 (h'.1.symm.trans h)]
  exact inferInstanceAs (IsEmpty PEmpty)

/-- Up to isomorphism a foamation sends `E_i 1_λ` and `F_i 1_λ` to their ladders. -/
theorem map_letter (hΦ : IsFoamation n Φ) (e : ℤˣ) (i : Fin (m - 1)) (lam mu : Fin m → ℤ)
    (hw : wordAct (act (glRoot m)) [(e, i)] lam = mu) :
    Nonempty (Φ.map (glWord k [(e, i)] lam mu hw 0) ≅
      webSum (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu)) (rungWord n [(e, i)] lam) 0) := by
  obtain ⟨ι, -⟩ := hΦ.images
  exact ⟨ι [(e, i)] lam mu hw 0⟩

/-- Past the bound a generator goes to the empty sum. -/
theorem map_letter_past_bound (hΦ : IsFoamation n Φ) (e : ℤˣ) (i : Fin (m - 1))
    (lam mu : Fin m → ℤ) (hw : wordAct (act (glRoot m)) [(e, i)] lam = mu)
    (hmu : ¬ IsBounded n mu) :
    ∃ W : Φ.obj (glWeight k lam) ⟶ Φ.obj (glWeight k mu),
      IsEmpty W.ι ∧ Nonempty (Φ.map (glWord k [(e, i)] lam mu hw 0) ≅ W) := by
  refine ⟨_, ?_, map_letter hΦ e i lam mu hw⟩
  apply webSum_empty
  have hk : rungWord n [(e, i)] lam = [killStep] := by
    have hne : ¬ (IsBounded n lam ∧ IsBounded n (act (glRoot m) (e, i) lam)) := fun h =>
      hmu (by simpa [← hw] using h.2)
    simp [rungWord, rungLetter, hne]
  rw [hk]
  cases eraseObject (FoamTwoCategory.label (underObj (Φ.obj (glWeight k lam)))) with
  | none => rfl
  | some l => cases l <;> simp [killStep, webAct, WebStep.apply, WebStep.splitLabels]

/-- A foamation keeps a bounded weight off the zero object. -/
theorem obj_ne_zero_object (hΦ : IsFoamation n Φ) (lam : Fin m → ℤ) (h : IsBounded n lam) :
    underObj (Φ.obj (glWeight k lam)) ≠ (none : FoamObject n) := fun e => by
  rw [hΦ.obj_weight lam] at e
  simp [foamObj, h] at e
  cases e

/-- The laws of a foamation are those of a foamation 2-functor. -/
theorem isFoamation_iff_isFoamationTwoFunctor : IsFoamation n Φ ↔ IsFoamationTwoFunctor n Φ :=
  ⟨fun ⟨h, o, i⟩ => ⟨h, o, i⟩, fun ⟨h, o, i⟩ => ⟨h, o, i⟩⟩

/-- A foamation 2-functor respects scalars. -/
theorem isFoamationTwoFunctor_map₂_smul (hΦ : IsFoamationTwoFunctor n Φ)
    {x y : CategorifiedGl k m} {F G : x ⟶ y} (r : k) (η ψ : F ⟶ G)
    (h : ∀ p q, (ψ p q).1 = r • (η p q).1) :
    ∀ p q, (Φ.map₂ ψ p q).1 = r • (Φ.map₂ η p q).1 := fun p q => by
  have h0 : (Φ.map₂ (fun _ _ => 0 : F ⟶ G) p q).1 = 0 := by
    have e := hΦ.isGradedTwoFunctor.map₂_linear (1 : k) (fun _ _ => 0 : F ⟶ G) (fun _ _ => 0)
      (fun _ _ => 0) (fun _ _ => by simp) p q
    rwa [one_smul, left_eq_add] at e
  have e := hΦ.isGradedTwoFunctor.map₂_linear r η (fun _ _ => 0) ψ
    (fun a b => by rw [h a b]; exact (add_zero _).symm) p q
  rw [e, h0, add_zero]

/-- The constant 2-functor at an object. -/
def constantFunctor (B C : Type*) [Bicategory B] [Bicategory C] (c : C) : Pseudofunctor B C where
  obj _ := c
  map _ := 𝟙 c
  map₂ _ := 𝟙 _
  mapId _ := Iso.refl _
  mapComp _ _ := (λ_ _).symm

/-- The constant 2-functor at the zero object is no foamation 2-functor. -/
theorem not_isFoamationTwoFunctor_constant :
    ¬ IsFoamationTwoFunctor n (constantFunctor (CategorifiedGl k m) (NFoam k n)
      (sumsOf (FoamTwoCategory.obj (none : FoamObject n) : NFoamDiagrams k n))) := fun h => by
  have e := congrArg (fun x : NFoam k n => underObj x) (h.obj_weight 0)
  have hb : IsBounded n (0 : Fin m → ℤ) := fun a => by simp
  simp [constantFunctor, foamObj, hb] at e
  cases e

/-- The matrix of the foam of a dot on an upright is not zero. -/
theorem foamMatrix_dot_ne_zero {a b : NFoam ℚ 2}
    (ha : eraseObject (FoamTwoCategory.label (underObj a)) = some [1])
    (hb : eraseObject (FoamTwoCategory.label (underObj b)) = some [1]) :
    foamMatrix (sourceFoam ℚ (Gen.dot (0 : Fin 1) ![(0 : ℤ), 1]))
      (webSum a b [] 0) (webSum a b [] (-2)) ≠ 0 := by
  have hρ : sourceFoam ℚ (Gen.dot (0 : Fin 1) ![(0 : ℤ), 1]) =
      facetDecor ℚ [] 1 [] (MvPolynomial.X 0) := by
    simp [Gen.dot, sourceFoam, dotFoam, placed, eraseZeros, labels, leftUpright, rightUpright,
      List.ofFn_succ, mergeWord, splitWord, pieceCell, FoamPiece.labels, facetDecor,
      MvPolynomial.support_X, List.finRange_succ]
  have h1 : wordAct (webAct 2) [] (eraseObject (FoamTwoCategory.label (underObj a))) =
      eraseObject (FoamTwoCategory.label (underObj b)) := ha.trans hb.symm
  rw [webSum, webSum, dif_pos ⟨h1, by simp [hb]⟩, dif_pos ⟨h1, by simp [hb]⟩]
  intro h
  have h2 := congrArg Subtype.val (congrFun (congrFun h PUnit.unit) PUnit.unit)
  simp only [foamMatrix] at h2
  rw [dif_pos (NFoamDiagrams.foam_mem_deg (of_eq
    (sourceFoam_deg_dot (k := ℚ) (0 : Fin 1) 0 ![(0 : ℤ), 1]).1
    (by norm_num : (2 : ℤ) = 0 - -2)).mem)] at h2
  change FoamTwoCategory.foam _ _ _ = 0 at h2
  rw [hρ] at h2
  refine NFoamDiagrams.foam_facetDecor_ne_zero (a := underObj a) (L := []) (R := []) (d := 1)
    (P := MvPolynomial.X 0) (MvPolynomial.X_ne_zero _) (by simp) (by simpa [eraseZeros] using ha) ?_
  have hm : facetDecor ℚ [] 1 [] (MvPolynomial.X 0) ∈
      FoamTwoCategory.cellsBetween (𝟙 (underObj a)) (𝟙 (underObj a)) := by
    rw [FoamTwoCategory.cellsBetween, FoamTwoCategory.word_id, ha]
    simpa [eraseZeros] using facetDecor_mem (k := ℚ) (n := 2) [] 1 [] (MvPolynomial.X 0)
  rw [← FoamTwoCategory.foam_zero (𝟙 (underObj a)) (𝟙 (underObj a)),
    FoamTwoCategory.foam_eq_foam_iff hm (zero_mem _)]
  exact (FoamTwoCategory.foam_eq_foam_iff (f := FoamTwoCategory.web [] h1)
    (g := FoamTwoCategory.web [] h1) hm (zero_mem _)).1
      (h2.trans (FoamTwoCategory.foam_zero _ _).symm)

/-- A foamation sends a dot, between shifts that differ by its degree, to a non-zero matrix. -/
theorem dot_image_ne_zero {Φ : Pseudofunctor (CategorifiedGl ℚ 2) (NFoam ℚ 2)}
    (hΦ : IsFoamation 2 Φ)
    (hw : wordAct (act (glRoot 2)) [((1 : ℤˣ), (0 : Fin 1))] ![(0 : ℤ), 1] = ![(1 : ℤ), 0]) :
    Φ.map₂ (FurtherTheory.Foamation.sourceGenerator (m := 2) ℚ (Gen.dot (0 : Fin 1) ![(0 : ℤ), 1])
      ![(1 : ℤ), 0] hw hw 0 (-2)) ≠ 0 := by
  intro h0
  obtain ⟨ι, -, -, hg⟩ := hΦ.images
  have e := hg (Gen.dot (0 : Fin 1) ![(0 : ℤ), 1]) ![(1 : ℤ), 0] hw hw 0 (-2)
  have hlab : ∀ (v : Fin 2 → ℤ), IsBounded 2 v → eraseZeros (labels v) = [1] →
      eraseObject (FoamTwoCategory.label (underObj (Φ.obj (glWeight ℚ v)))) = some [1] := by
    intro v hv hl
    rw [hΦ.obj_weight v, ← hl]
    simp [foamObj, hv, eraseObject, labels, eraseZeros]
    exact ⟨_, rfl, by simp⟩
  refine foamMatrix_dot_ne_zero
    (hlab ![(0 : ℤ), 1] (fun a => by fin_cases a <;> simp)
      (by simp [labels, eraseZeros, List.ofFn_succ]))
    (hlab ![(1 : ℤ), 0] (fun a => by fin_cases a <;> simp)
      (by simp [labels, eraseZeros, List.ofFn_succ])) ?_
  refine e.symm.trans ?_
  refine (congrArg (fun η => _ ≫ η ≫ _) h0).trans ?_
  exact (congrArg (_ ≫ ·) Limits.zero_comp).trans Limits.comp_zero

/-! ### Decategorifications -/

/-- The element of a word is the product of the generators of its letters. -/
theorem glUdotWord_eq_wordClass (w : List (Letter (Fin (m - 1)))) (lam mu : Fin m → ℤ)
    (hw : wordAct (act (glRoot m)) w lam = mu) :
    glUdotWord w lam mu hw = QuantumGroup.Udot.wordClass (QuantumGroup.glCartan m) (glRoot m)
      (QuantumGroup.ReductiveDatum.gl m).coroot lam mu w
      ((FurtherTheory.Foamation.wordAct_eq_add_wt w lam).symm.trans hw) :=
  Subtype.ext (congrArg (QuantumGroup.UdotOver.mkFrom _ _ _ _ _ lam) (by
    simp [QuantumGroup.UdotOver.word, QuantumGroup.UdotOver.divWordFree, QuantumGroup.dividedPowerB,
      QuantumGroup.qFactorial, QuantumGroup.qInt_one, List.map_map, Function.comp_def]))

section Decategorification

open FurtherTheory.Foamation

attribute [local instance] Shifted.formalSumsHomShift

universe w v u'

variable {B : Type u'} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]
  {Φ : Pseudofunctor (CategorifiedGl k m) (FormalSums (Shifted B))}

/-- Linear maps from the parts of `U̇_q(gl_m)` to the classes between the images of the weights. -/
abbrev _root_.Supplements.FoamationTest.ClassMaps
    (Φ : Pseudofunctor (CategorifiedGl k m) (FormalSums (Shifted B))) : Type _ :=
  ∀ lam mu : Fin m → ℤ, GlUdotHom lam mu →ₗ[RatFunc ℚ]
    K0Rat (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu))

open Supplements.FoamationTest

/-- Classes over `ℚ(q)` compose as 1-morphisms. -/
theorem comp_of {a b c : FormalSums (Shifted B)} (F : a ⟶ b) (G : b ⟶ c) :
    K0Rat.comp a b c (K0Rat.of F) (K0Rat.of G) = K0Rat.of (F ≫ G) :=
  (comp_ofIntegral _ _).trans (congrArg K0Rat.ofIntegral (sumClass_comp F G).symm)

/-- A 2-functor has at most one decategorification. -/
theorem isDecategorification_ext {γ γ' : ∀ lam mu : Fin m → ℤ, GlUdotHom lam mu →ₗ[RatFunc ℚ]
      K0Rat (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu))}
    (h : IsDecategorification Φ γ) (h' : IsDecategorification Φ γ') : γ = γ' := by
  refine funext fun lam => funext fun mu => linearMap_ext_word fun w hw => ?_
  have hs := wtDiv_word w lam mu hw
  have e := (h.map_divWord _ lam mu hs 0).trans (h'.map_divWord _ lam mu hs 0).symm
  rwa [neg_zero, LaurentPolynomial.T_zero, one_smul] at e

/-- A 2-functor that is additive and keeps the shifts of identities has exactly one. -/
theorem existsUnique_isDecategorification (hadd : ∀ a b, (Φ.mapFunctor a b).Additive)
    (hshift : ∀ (a : CategorifiedGl k m) (t : ℤ),
      Nonempty (Φ.map ((𝟙 a : a ⟶ a)⟦t⟧) ≅ (𝟙 (Φ.obj a) : Φ.obj a ⟶ Φ.obj a)⟦t⟧)) :
    ∃! γ : ClassMaps Φ, IsDecategorification Φ γ := by
  obtain ⟨γ, hγ⟩ := FurtherTheory.Foamation.exists_isDecategorification hadd hshift
  exact ⟨γ, hγ, fun _ h => isDecategorification_ext h hγ⟩

/-- The identity 2-functor has exactly one. -/
theorem existsUnique_isDecategorification_id (k : Type u) [CommRing k] (m : ℕ) :
    ∃! γ : ∀ lam mu : Fin m → ℤ, GlUdotHom lam mu →ₗ[RatFunc ℚ]
        K0Rat (glWeight k lam) (glWeight k mu),
      IsDecategorification (Pseudofunctor.id (CategorifiedGl k m)) γ :=
  existsUnique_isDecategorification (Φ := Pseudofunctor.id (CategorifiedGl k m))
    (fun _ _ => ⟨rfl⟩) fun _ _ => ⟨Iso.refl _⟩

/-- It is the homomorphism of Khovanov and Lauda. They let `q` act as the shift `{1}`, so the bar
involution, which exchanges `q` and `q⁻¹`, comes first: then `E_s 1_λ` goes to its class, and
multiplication by `q` to the shift. -/
theorem isDecategorification_id_iff {γ : ∀ lam mu : Fin m → ℤ, GlUdotHom lam mu →ₗ[RatFunc ℚ]
      K0Rat (glWeight k lam) (glWeight k mu)} :
    IsDecategorification (Pseudofunctor.id (CategorifiedGl k m)) γ ↔
      ∀ (p : LaurentPolynomial ℤ) (s : List (ℤˣ × Fin (m - 1) × ℕ)) (lam mu : Fin m → ℤ)
        (hs : lam + QuantumGroup.Udot.wtDiv (glRoot m) s = mu),
        γ lam mu (QuantumGroup.Udot.bar _ _ _ lam mu
            (p • QuantumGroup.AUdot.divWord _ _ _ s lam mu hs : GlIntegralHom lam mu).1) =
          K0Rat.ofIntegral (p • glDivClass k s lam mu hs) := by
  have key {γ : ∀ lam mu : Fin m → ℤ, GlUdotHom lam mu →ₗ[RatFunc ℚ]
      K0Rat (glWeight k lam) (glWeight k mu)}
      (h : IsDecategorification (Pseudofunctor.id (CategorifiedGl k m)) γ) (p : LaurentPolynomial ℤ)
      (s : List (ℤˣ × Fin (m - 1) × ℕ)) (lam mu : Fin m → ℤ)
      (hs : lam + QuantumGroup.Udot.wtDiv (glRoot m) s = mu) :
      γ lam mu (QuantumGroup.Udot.bar _ _ _ lam mu
          (p • QuantumGroup.AUdot.divWord _ _ _ s lam mu hs : GlIntegralHom lam mu).1) =
        K0Rat.ofIntegral (p • glDivClass k s lam mu hs) := by
    have e₀ := h.map_divWord s lam mu hs 0
    rw [neg_zero, LaurentPolynomial.T_zero, one_smul] at e₀
    have e₁ : γ lam mu (QuantumGroup.AUdot.divWord _ _ _ s lam mu hs : GlIntegralHom lam mu).1 =
        K0Rat.ofIntegral (glDivClass k s lam mu hs) := by
      refine e₀.trans (congrArg K0Rat.ofIntegral ((of_glDivWord k s lam mu hs 0).trans ?_))
      rw [LaurentPolynomial.T_zero, one_smul]
    refine Eq.trans ?_ (laurentEval_inv_smul_ofIntegral p (glDivClass k s lam mu hs))
    refine Eq.trans (congrArg (γ lam mu) ?_) ((map_smul (γ lam mu) _ _).trans (congrArg (_ • ·) e₁))
    exact (map_smulₛₗ (QuantumGroup.Udot.bar _ _ _ lam mu) _ _).trans
      (congrArg₂ (· • ·) (ratFuncBar_laurentEval_inv p) (bar_divWord _ _ _ s lam mu hs))
  refine ⟨key, fun h => ?_⟩
  obtain ⟨δ, hδ, -⟩ := existsUnique_isDecategorification_id k m
  have e : γ = δ := funext fun lam => funext fun mu => linearMap_ext_word fun w hw => by
    have hs := wtDiv_word w lam mu hw
    have e₀ := (h 1 _ lam mu hs).trans (key hδ 1 _ lam mu hs).symm
    rw [one_smul] at e₀
    have e₁ := bar_divWord (QuantumGroup.glCartan m) (glRoot m)
      (QuantumGroup.ReductiveDatum.gl m).coroot _ lam mu hs
    exact (congrArg (γ lam mu) e₁).symm.trans (e₀.trans (congrArg (δ lam mu) e₁))
  exact e ▸ hδ

/-- With all exponents one `E_s 1_λ{t}` is the 1-morphism of the word. -/
theorem glDivWord_word (w : List (Letter (Fin (m - 1)))) (lam mu : Fin m → ℤ)
    (hw : wordAct (act (glRoot m)) w lam = mu) (hs) (t : ℤ) :
    glDivWord k (w.map fun l => (l.1, l.2, 1)) lam mu hs t =
      (Idempotents.toKaroubi _).obj (glWord k w lam mu hw t) :=
  FurtherTheory.Foamation.glDivWord_word k w lam mu hw hs t

/-- The divided power `E_i^(a) 1_λ{t}` is a summand of `E_i^a 1_λ{t - a(a - 1)/2}`. -/
theorem glDivWord_replicate_X (e : ℤˣ) (i : Fin (m - 1)) (a : ℕ) (lam mu : Fin m → ℤ)
    (hw : wordAct (act (glRoot m)) (List.replicate a (e, i)) lam = mu) (hs) (t : ℤ) :
    (glDivWord k [(e, i, a)] lam mu hs t).X =
      glWord k (List.replicate a (e, i)) lam mu hw (t - a.choose 2) := by
  have key : ∀ v (_ : v = List.replicate a (e, i)) (h : wordAct (act (glRoot m)) v lam = mu) r
      (_ : r = t - a.choose 2), glWord k v lam mu h r =
        glWord k (List.replicate a (e, i)) lam mu hw (t - a.choose 2) := by
    rintro _ rfl h _ rfl
    rfl
  refine (congrArg Idempotents.Karoubi.X (U.translate_dividedPower (QuantumGroup.glCartan m) _ _ _
    _ lam mu hs t)).trans (key _ ?_ ((wordAct_plainWord _ _ lam).trans hs) _ ?_)
  · simp [plainWord]
  · simp [divShift, QuantumGroup.glCartan, QuantumGroup.CartanDatum.typeA,
      QuantumGroup.CartanDatum.ofSymm, neg_add_eq_sub]

/-- `[a]!` times the class of the divided power `E_i^(a) 1_λ{t}` is that of `E_i^a 1_λ{t}`. -/
theorem glDivWord_replicate (e : ℤˣ) (i : Fin (m - 1)) (a : ℕ) (lam mu : Fin m → ℤ)
    (h : lam + ((a : ℤ) * (e : ℤ)) • glRoot m i = mu)
    (hw : wordAct (act (glRoot m)) (List.replicate a (e, i)) lam = mu) (hs) (t : ℤ) :
    QuantumGroup.qFactorial QuantumGroup.Udot.indeterminate a •
        (K0Rat.ofIntegral (KTheory.SplitK0.of (glDivWord k [(e, i, a)] lam mu hs t)) :
          K0Rat (glWeight k lam) (glWeight k mu)) =
      K0Rat.of (glWord k (List.replicate a (e, i)) lam mu hw t) := by
  obtain ⟨γ, hγ, -⟩ := existsUnique_isDecategorification_id k m
  refine Eq.trans ?_ (hγ.map_word_shift _ lam mu hw t)
  rw [glUdotWord_replicate a e i h hw, smul_comm]
  refine Eq.trans (congrArg (_ • ·) ?_) (map_smul (γ lam mu) _ _).symm
  exact (hγ.map_divWord _ lam mu hs t).symm.trans (congrArg (γ lam mu) (val_T_neg_smul t _))

end Decategorification

/-! ### Sums, weights, products and units -/

section More

variable {Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k n)}

/-- A foamation takes a direct sum of 1-morphisms to the direct sum of their images. -/
theorem map_directSum (hΦ : IsFoamation n Φ) {a b : CategorifiedGl k m} {J : Type} [Finite J]
    (f : J → (a ⟶ b)) [Limits.HasBiproduct f] [Limits.HasBiproduct fun j => Φ.map (f j)] :
    Nonempty (Φ.map (⨁ f) ≅ ⨁ fun j => Φ.map (f j)) := by
  have := hΦ.additive a b
  exact ⟨(Φ.mapFunctor a b).mapBiproduct f⟩

/-- A foamation takes a formal sum of shifted words to the direct sum of the images of its
summands. -/
theorem map_formalSum (hΦ : IsFoamation n Φ) {a b : CategorifiedGl k m} (F : a ⟶ b) :
    Nonempty (Φ.map F ≅ ⨁ fun p => Φ.map (Shifted.oneSum (F.X p) : a ⟶ b)) :=
  hΦ.nonempty_map_iso_biproduct F

/-- The images lie modulo `foamRel`, the isotopy, seam, decoration, KLR and pitchfork relations:
combinations of foams that differ by them have one matrix, and conversely two foams with one class
differ by them. -/
theorem foamMatrix_congr_foamRel {a b : NFoam k n} (F G : a ⟶ b) {ρ σ : FoamCell k}
    (hρ : ∀ p q, ρ ∈ FoamTwoCategory.cellsBetween (F.X p).1 (G.X q).1)
    (hσ : ∀ p q, σ ∈ FoamTwoCategory.cellsBetween (F.X p).1 (G.X q).1) :
    ((∀ p q, ρ - σ ∈ ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (foamRel k n)
        (eraseObject (FoamTwoCategory.label (underObj a)))
        (FoamTwoCategory.word (F.X p).1) (FoamTwoCategory.word (G.X q).1)) →
      foamMatrix ρ F G = foamMatrix σ F G) ∧
    ∀ p q, FoamTwoCategory.foam (F.X p).1 (G.X q).1 ρ =
        FoamTwoCategory.foam (F.X p).1 (G.X q).1 σ →
      ρ - σ ∈ ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (foamRel k n)
        (eraseObject (FoamTwoCategory.label (underObj a)))
        (FoamTwoCategory.word (F.X p).1) (FoamTwoCategory.word (G.X q).1) := by
  refine ⟨fun h => funext fun p => funext fun q => ?_,
    fun p q e => (FoamTwoCategory.foam_eq_foam_iff (hρ p q) (hσ p q)).1 e⟩
  have e := (FoamTwoCategory.foam_eq_foam_iff (hρ p q) (hσ p q)).2 (h p q)
  simp only [foamMatrix, e]
  split_ifs with h₁ h₂ h₃ <;>
    first | rfl | exact absurd (e ▸ h₁) h₂ | exact absurd (e.symm ▸ h₃) h₁

/-- Equal `sl_m` weights in the copies of equal sums are equal weights of `gl_m`. -/
theorem glWeight_eq_iff (lam mu : Fin m → ℤ) :
    glWeight k lam = glWeight k mu ↔
      (∀ i, (QuantumGroup.ReductiveDatum.gl m).coroot i lam =
        (QuantumGroup.ReductiveDatum.gl m).coroot i mu) ∧ ∑ a, lam a = ∑ a, mu a := by
  refine ⟨fun h => by rw [glWeight_injective h]; exact ⟨fun _ => rfl, rfl⟩, fun ⟨h, hs⟩ => ?_⟩
  refine congrArg _ (funext fun a => ?_)
  have step : ∀ (i : ℕ) (hi : i < m),
      lam ⟨i, hi⟩ - mu ⟨i, hi⟩ = lam ⟨0, by omega⟩ - mu ⟨0, by omega⟩ := by
    intro i
    induction i with
    | zero => intro hi; rfl
    | succ i ih =>
      intro hi
      have := h ⟨i, by omega⟩
      simp [QuantumGroup.ReductiveDatum.gl] at this
      have := ih (by omega)
      omega
  have hsum : ∑ b, (lam b - mu b) = m * (lam a - mu a) := by
    rw [Finset.sum_congr rfl fun b _ => (step b.1 b.2).trans (step a.1 a.2).symm]
    simp [mul_sub]
  rw [Finset.sum_sub_distrib, hs, sub_self] at hsum
  have hm : (m : ℤ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.1 a.pos)
  linarith [(mul_eq_zero.1 hsum.symm).resolve_left hm]

/-- There is a 1-morphism with the summand `E_i` from `λ` to `μ` exactly when `μ` is `λ` with one
unit moved from the entry `i + 1` to the entry `i`. -/
theorem glWeight_E_iff (i : Fin (m - 1)) (lam mu : Fin m → ℤ) :
    (∃ (F : glWeight k lam ⟶ glWeight k mu) (p : F.ι), (F.X p).1.1 = [((1 : ℤˣ), i)]) ↔
      mu = lam + Pi.single (leftUpright i) 1 - Pi.single (rightUpright i) 1 := by
  have h : wordAct (act (glRoot m)) [((1 : ℤˣ), i)] lam =
      lam + Pi.single (leftUpright i) 1 - Pi.single (rightUpright i) 1 := by
    simp [act, glRoot, QuantumGroup.ReductiveDatum.gl, leftUpright, rightUpright, add_sub_assoc]
  constructor
  · rintro ⟨F, p, hF⟩
    exact (F.X p).1.2.symm.trans ((congrArg (wordAct (act (glRoot m)) · lam) hF).trans h)
  · rintro rfl
    exact ⟨glWord k [(1, i)] lam _ h 0, ⟨⟩, rfl⟩

/-- The copies for different sums do not meet: every 1-morphism between them is an empty sum. -/
theorem isEmpty_of_sum_ne {lam mu : Fin m → ℤ} (h : ∑ a, lam a ≠ ∑ a, mu a)
    (F : glWeight k lam ⟶ glWeight k mu) : IsEmpty F.ι :=
  isEmpty_glWeight_hom h F

/-- The classes of `E_i F_i 1_λ` and `F_i E_i 1_λ` differ by the quantum integer of
`λ_i - λ_{i+1}` times that of `1_λ`: the weight is read as that weight of `sl_m`. -/
theorem glWord_EF_sub_FE (i : Fin (m - 1)) (lam : Fin m → ℤ)
    (h1 : wordAct (act (glRoot m)) [(1, i), (-1, i)] lam = lam)
    (h2 : wordAct (act (glRoot m)) [(-1, i), (1, i)] lam = lam) :
    sumClass (glWord k [(1, i), (-1, i)] lam lam h1 0) -
        sumClass (glWord k [(-1, i), (1, i)] lam lam h2 0) =
      QuantumGroup.qInt
          ((LaurentPolynomial.isUnit_T 1).unit ^ (QuantumGroup.glCartan m).d i :
            (LaurentPolynomial ℤ)ˣ)
          ((QuantumGroup.ReductiveDatum.gl m).coroot i lam) •
        sumClass (glWord k [] lam lam rfl 0) :=
  sumClass_glWord_EF_sub_FE i lam h1 h2

/-- The letters of a word keep their order: in `E_0 E_1` the strand `E_0` is on the left. -/
theorem glWord_order {lam mu : Fin 3 → ℤ}
    (hw : wordAct (act (glRoot 3)) [((1 : ℤˣ), (0 : Fin 2)), (1, 1)] lam = mu) (t : ℤ) :
    ((glWord k [((1 : ℤˣ), (0 : Fin 2)), (1, 1)] lam mu hw t).X ⟨⟩).1.1 =
      [((1 : ℤˣ), (0 : Fin 2)), (1, 1)] :=
  rfl

/-- A concatenation is the composite, the part on the right first, and shifts add. -/
theorem glWord_append (w v : List (Letter (Fin (m - 1)))) (lam mu nu : Fin m → ℤ)
    (hw : wordAct (act (glRoot m)) w lam = mu) (hv : wordAct (act (glRoot m)) v mu = nu)
    (s t : ℤ) :
    Nonempty (glWord k (v ++ w) lam nu (wordAct_append_of_eq hw hv) (s + t) ≅
      glWord k w lam mu hw s ≫ glWord k v mu nu hv t) := by
  let A := glWord k (v ++ w) lam nu (wordAct_append_of_eq hw hv) (s + t)
  let B := glWord k w lam mu hw s ≫ glWord k v mu nu hv t
  have e : ∀ (p : A.ι) (q : B.ι), A.X p = B.X q := fun p q => rfl
  let f : (A : Mat_ _) ⟶ B := fun p q => eqToHom (e p q)
  let g : (B : Mat_ _) ⟶ A := fun q p => eqToHom (e p q).symm
  letI : Unique B.ι := { default := (PUnit.unit, PUnit.unit), uniq := fun _ => rfl }
  letI : Unique A.ι := { default := PUnit.unit, uniq := fun _ => rfl }
  refine ⟨⟨f, g, funext fun p => funext fun q => ?_, funext fun p => funext fun q => ?_⟩⟩
  · obtain rfl := Subsingleton.elim p q
    exact (Fintype.sum_unique fun r : B.ι => f p r ≫ g r p).trans
      ((eqToHom_trans _ _).trans (Mat_.id_apply_self (A : Mat_ _) p).symm)
  · obtain rfl := Subsingleton.elim p q
    exact (Fintype.sum_unique fun r : A.ι => g p r ≫ f r p).trans
      ((eqToHom_trans _ _).trans (Mat_.id_apply_self (B : Mat_ _) p).symm)

/-- A word of one `E` after one `F`: through `(0, 1)` from `(1, 0)` and back. -/
theorem glWord_EF_example :
    wordAct (act (glRoot 2)) [((1 : ℤˣ), (0 : Fin 1)), ((-1 : ℤˣ), (0 : Fin 1))] ![(1 : ℤ), 0] =
        ![(1 : ℤ), 0] ∧
      wordAct (act (glRoot 2)) [((-1 : ℤˣ), (0 : Fin 1))] ![(1 : ℤ), 0] = ![(0 : ℤ), 1] := by
  decide

/-- A word of two letters is the composite of its strands, the one on the right first. -/
theorem glWord_two (i j : Fin (m - 1)) (lam mid mu : Fin m → ℤ) (h : lam + glRoot m j = mid)
    (h' : mid + glRoot m i = mu)
    (hw : wordAct (act (glRoot m)) [((1 : ℤˣ), i), (1, j)] lam = mu) (t : ℤ) :
    ((glWord k [((1 : ℤˣ), i), (1, j)] lam mu hw t).X ⟨⟩).1 =
      U.E k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) j lam mid
          h ≫
        U.E k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) i mid
          mu h' :=
  Subtype.ext rfl

/-- The dot, of degree `2`, is a 2-morphism from `E_i{t + 2}` to `E_i{t}`: a 2-morphism from `{t}`
to `{s}` has the degree `t - s`. -/
theorem glWord_dot_lowers {k : Type} [CommRing k] {m : ℕ} (i : Fin (m - 1)) (lam mu : Fin m → ℤ)
    (hw : wordAct (act (glRoot m)) [((1 : ℤˣ), i)] lam = mu) (t : ℤ) :
    U.dot k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) i lam ∈
      Grading.deg
        (U.E k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) i lam
          (lam + glRoot m i) rfl)
        (U.E k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) i lam
          (lam + glRoot m i) rfl)
        (((glWord k [(1, i)] lam mu hw (t + 2)).X ⟨⟩).2 -
          ((glWord k [(1, i)] lam mu hw t).X ⟨⟩).2) :=
  Grading.mem_of_eq (show (2 : ℤ) = t + 2 - t by ring)
    (CategorifiedGlSanity.dot_cross_mem_deg k i i lam).1

/-- The variable of `ℤ[q, q⁻¹]` moves the shift of a word. -/
theorem T_smul_sumClass_glWord (w : List (Letter (Fin (m - 1)))) (lam mu : Fin m → ℤ)
    (hw : wordAct (act (glRoot m)) w lam = mu) (t : ℤ) :
    (LaurentPolynomial.T t : LaurentPolynomial ℤ) • sumClass (glWord k w lam mu hw 0) =
      sumClass (glWord k w lam mu hw t) :=
  (sumClass_oneSum_shift _ t).symm

/-! ### Classes over `ℤ[q, q⁻¹]` -/


/-- The class of a direct sum is the sum of the classes. -/
theorem foamIntegralClass_directSum {a b : NFoam k n} (F G : a ⟶ b)
    [Limits.HasBinaryBiproduct F G] :
    foamIntegralClass (F ⊞ G) = foamIntegralClass F + foamIntegralClass G := by
  have := Limits.preservesBinaryBiproduct_of_preservesBiproduct (Idempotents.toKaroubi (a ⟶ b)) F G
  exact (KTheory.SplitK0.of_iso ((Idempotents.toKaroubi _).mapBiprod F G)).trans
    (KTheory.SplitK0.of_biprod _ _)

/-- The class of a direct sum over `ℚ(q)` is the sum of the classes. -/
theorem foamClass_directSum {a b : NFoam k n} (F G : a ⟶ b) [Limits.HasBinaryBiproduct F G] :
    foamClass (F ⊞ G) = foamClass F + foamClass G :=
  (congrArg K0Rat.ofIntegral (foamIntegralClass_directSum F G)).trans (TensorProduct.tmul_add _ _ _)

/-- The classes of the summands of sums of webs span the classes over `ℚ(q)`. -/
theorem span_foamK0Rat (a b : NFoam k n) :
    Submodule.span (RatFunc ℚ) (Set.range fun P : Idempotents.Karoubi (a ⟶ b) =>
      (K0Rat.ofIntegral (KTheory.SplitK0.of P) : FoamK0Rat k a b)) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem hx hy
  | tmul r x =>
    obtain ⟨P, Q, rfl⟩ := KTheory.SplitK0.exists_of_sub_of x
    have e (y : (SplitGrothendieck.mk a.as :
        SplitGrothendieck (Shifted (NFoamDiagrams k n))) ⟶ SplitGrothendieck.mk b.as) :
        (TensorProduct.tmul (LaurentPolynomial ℤ) r y : FoamK0Rat k a b) =
          r • K0Rat.ofIntegral y :=
      congrArg (fun z : RatFunc ℚ => (TensorProduct.tmul (LaurentPolynomial ℤ) z y :
        TensorProduct (LaurentPolynomial ℤ) (RatFunc ℚ) _)) (mul_one r).symm
    exact Set.mem_of_eq_of_mem ((TensorProduct.tmul_sub r _ _).trans
      (congrArg₂ (· - ·) (e _) (e _))) (sub_mem (Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨P, rfl⟩)) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Q, rfl⟩)))

/-- The variable acts as the shift by `1`. -/
theorem T_smul_foamIntegralClass {a b : FormalSums (Shifted (NFoamDiagrams k n))}
    (f : a.as.as ⟶ b.as.as) (t : ℤ) :
    (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) •
        foamIntegralClass (Shifted.oneSum (Shifted.Hom.mk f t) : a ⟶ b) =
      foamIntegralClass (Shifted.oneSum (Shifted.Hom.mk f (t + 1)) : a ⟶ b) := by
  have cl : ∀ s, foamIntegralClass (Shifted.oneSum (Shifted.Hom.mk f s) : a ⟶ b) =
      SplitGrothendieck.classOf (B := Shifted (NFoamDiagrams k n)) (a := Shifted.mk a.as.as)
          (b := Shifted.mk b.as.as)
          (Shifted.Hom.mk f s : Shifted.Hom (Shifted.mk a.as.as) (Shifted.mk b.as.as)) := by
    intro s
    refine congrArg KTheory.SplitK0.of (Idempotents.Karoubi.ext rfl ?_)
    erw [Category.comp_id, Category.id_comp]
    exact ((Mat_.embedding (Shifted.Hom (Shifted.mk a.as.as) (Shifted.mk b.as.as))).map_id
      _).symm
  rw [cl, cl]
  exact SplitGrothendieck.T_one_smul_classOf f t

/-- Where a graded character is defined, the class of a web that is not zero is free over
`ℤ[q, q⁻¹]`, and stays so over `ℚ(q)`. -/
theorem smul_foamIntegralClass_ne_zero {a b : FormalSums (Shifted (NFoamDiagrams ℚ n))}
    (χ : GradedCharacter a.as.as b.as.as (RatFunc ℚ)) {f : a.as.as ⟶ b.as.as}
    (hf : ¬Limits.IsZero f) (t : ℤ) (P : LaurentPolynomial ℤ)
    (hP : algebraMap (LaurentPolynomial ℤ) (RatFunc ℚ) P ≠ 0) :
    P • foamIntegralClass (Shifted.oneSum (Shifted.Hom.mk f t) : a ⟶ b) ≠ 0 := by
  intro h
  have h' := congrArg (fun x : FoamK0 ℚ a b =>
    (TensorProduct.tmul (LaurentPolynomial ℤ) (1 : RatFunc ℚ) x :
      TensorProduct (LaurentPolynomial ℤ) (RatFunc ℚ) (FoamK0 ℚ a b))) h
  simp only [TensorProduct.tmul_smul, TensorProduct.tmul_zero, TensorProduct.smul_tmul'] at h'
  rw [Algebra.smul_def, mul_one] at h'
  refine foamClass_oneSum_ne_zero χ hf t
    ((smul_eq_zero.1 (?_ : _ • foamClass _ = 0)).resolve_left hP)
  exact ((TensorProduct.smul_tmul' _ _ _).trans (by rw [smul_eq_mul, mul_one]; rfl)).trans h'

/-- Classes see the shift: where a graded character is defined, a web that is not zero and its shift
have different classes. -/
theorem foamIntegralClass_shift_ne {a b : FormalSums (Shifted (NFoamDiagrams ℚ n))}
    (χ : GradedCharacter a.as.as b.as.as ℚ) {f : a.as.as ⟶ b.as.as} (hf : ¬Limits.IsZero f)
    (t : ℤ) :
    foamIntegralClass (Shifted.oneSum (Shifted.Hom.mk f t) : a ⟶ b) ≠
      foamIntegralClass (Shifted.oneSum (Shifted.Hom.mk f (t + 1)) : a ⟶ b) := by
  let u : ℚˣ := Units.mk0 2 two_ne_zero
  have value : ∀ s : ℤ, χ.classValue u (foamIntegralClass
      (Shifted.oneSum (Shifted.Hom.mk f s) : a ⟶ b)) = ((u ^ s : ℚˣ) : ℚ) := by
    intro s
    refine (χ.classValue_of u _).trans ?_
    refine (Fintype.sum_unique (fun p : PUnit => χ.weighted u
      (((Idempotents.toKaroubi _).obj
        (Shifted.oneSum (Shifted.Hom.mk f s) : a ⟶ b)).p p p))).trans ?_
    show ((u ^ s : ℚˣ) : ℚ) * χ.val _ = _
    refine (congrArg (_ * ·)
      ((congrArg χ.val (oneSum_id_apply _ _ _)).trans (χ.val_id _ hf))).trans ?_
    exact mul_one _
  intro h
  have e := ((value t).symm.trans (congrArg (χ.classValue u) h)).trans (value (t + 1))
  rw [zpow_add_one, Units.val_mul] at e
  exact absurd ((mul_eq_left₀ (Units.ne_zero (u ^ t))).1 e.symm) (by norm_num [u])

/-- The empty ladder of the weight `0` and its shift have different classes. -/
theorem foamIntegralClass_zero_weight_shift_ne (t : ℤ) :
    foamIntegralClass (webSum (foamObj ℚ n (0 : Fin m → ℤ)) (foamObj ℚ n (0 : Fin m → ℤ)) [] t) ≠
      foamIntegralClass
        (webSum (foamObj ℚ n (0 : Fin m → ℤ)) (foamObj ℚ n (0 : Fin m → ℤ)) [] (t + 1)) := by
  have hb : IsBounded n (0 : Fin m → ℤ) := fun a => by simp
  have e : eraseObject (FoamTwoCategory.label (underObj (foamObj ℚ n (0 : Fin m → ℤ)))) =
      some [] := by
    simp [foamObj, hb, eraseObject, eraseZeros]
    exact ⟨_, rfl, by simp⟩
  have hne := e.trans_ne (Option.some_ne_none _)
  rw [webSum, webSum, dif_pos ⟨rfl, hne⟩, dif_pos ⟨rfl, hne⟩]
  exact foamIntegralClass_shift_ne (EmptySequence.character e ℚ) (not_isZero_web rfl hne) t

/-- The composite of classes is bilinear and is the class of the composite. -/
theorem foamK0_comp_bilinear {a b c : NFoam k n} (F : a ⟶ b) (G : b ⟶ c)
    (x : FoamK0 k a b) (y : FoamK0 k b c) (P Q : LaurentPolynomial ℤ) :
    let comp : FoamK0 k a b → FoamK0 k b c → FoamK0 k a c := fun x y => x ≫ y
    comp (foamIntegralClass F) (foamIntegralClass G) = foamIntegralClass (F ≫ G) ∧
      comp (P • x) (Q • y) = (P * Q) • comp x y ∧
      comp (x + P • x) y = comp x y + P • comp x y ∧
      comp x (y + Q • y) = comp x y + Q • comp x y := by
  refine ⟨(sumClass_comp F G).symm, ?_, ?_, ?_⟩
  · refine ((Linear.smul_comp _ _ _ P x _).trans ?_)
    exact (congrArg (P • ·) (Linear.comp_smul _ _ _ x Q y)).trans (smul_smul P Q _)
  · exact (Preadditive.add_comp _ _ _ x (P • x) y).trans
      (congrArg (_ + ·) (Linear.smul_comp _ _ _ P x y))
  · exact (Preadditive.comp_add _ _ _ x y (Q • y)).trans
      (congrArg (_ + ·) (Linear.comp_smul _ _ _ x Q y))

/-! ### Maps on classes of a foamation -/

/-- For a foamation the values on words suffice. -/
theorem isFoamation_isDecategorification_iff (hΦ : IsFoamation n Φ)
    {γ : ∀ lam mu : Fin m → ℤ, GlUdotHom lam mu →ₗ[RatFunc ℚ]
      FoamK0Rat k (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu))} :
    IsDecategorification Φ γ ↔ ∀ w lam mu (hw : wordAct (act (glRoot m)) w lam = mu),
      γ lam mu (glUdotWord w lam mu hw) = foamClass (Φ.map (glWord k w lam mu hw 0)) :=
  ⟨fun h => h.map_word, FurtherTheory.Foamation.isDecategorification_of_word hΦ.additive
    hΦ.isGradedTwoFunctor.map_id_shift⟩

/-- The maps on classes send the identity `1_λ` to the class of the identity: a unit goes to a
unit. -/
theorem decategorification_id
    {γ : ∀ lam mu : Fin m → ℤ, GlUdotHom lam mu →ₗ[RatFunc ℚ]
      FoamK0Rat k (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu))}
    (h : IsDecategorification Φ γ) (lam : Fin m → ℤ) :
    γ lam lam (glUdotWord [] lam lam rfl) = foamClass (𝟙 (Φ.obj (glWeight k lam))) :=
  (h.map_word [] lam lam rfl).trans (foamClass_iso (Φ.mapId _))

/-- The maps on classes send the product of two words to the composite of their classes. -/
theorem decategorification_append
    {γ : ∀ lam mu : Fin m → ℤ, GlUdotHom lam mu →ₗ[RatFunc ℚ]
      FoamK0Rat k (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu))}
    (h : IsDecategorification Φ γ) (w v : List (Letter (Fin (m - 1))))
    (lam mu nu : Fin m → ℤ)
    (hw : wordAct (act (glRoot m)) w lam = mu) (hv : wordAct (act (glRoot m)) v mu = nu) :
    γ lam nu (glUdotWord (v ++ w) lam nu (wordAct_append_of_eq hw hv)) =
      postClass (sumClass (Φ.map (glWord k v mu nu hv 0))) (γ lam mu (glUdotWord w lam mu hw)) := by
  have e₁ : γ lam mu (glUdotWord w lam mu hw) = foamClass (Φ.map (glWord k w lam mu hw 0)) :=
    h.map_word w lam mu hw
  rw [e₁, postClass_foamClass]
  refine (h.map_word (v ++ w) lam nu _).trans ?_
  obtain ⟨e⟩ := glWord_append (k := k) w v lam mu nu hw hv 0 0
  exact foamClass_iso ((Φ.mapFunctor _ _).mapIso e ≪≫ Φ.mapComp _ _)

/-- For every `n` and `m` there is a foamation with a decategorification. -/
theorem exists_isDecategorification (n m : ℕ) :
    ∃ Φ : Pseudofunctor (CategorifiedGl ℚ m) (NFoam ℚ n), IsFoamation n Φ ∧
      ∃ γ, IsDecategorification Φ γ := by
  obtain ⟨Φ, h, -, S, γ, hγ, -⟩ :=
    FurtherTheory.Foamation.exists_foamation (respectsRelations (k := ℚ) (n := n) (m := m))
  exact ⟨Φ, isFoamation_iff_isFoamationTwoFunctor.2 h, γ, hγ⟩

/-- `q` acts as the grading shift: a decategorification sends `q⁻ᵗ` times a word to the class of the
image of the word with shift `t`. -/
theorem decategorification_shift
    {γ : ∀ lam mu : Fin m → ℤ, GlUdotHom lam mu →ₗ[RatFunc ℚ]
      FoamK0Rat k (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu))}
    (hγ : IsDecategorification Φ γ) (w : List (Letter (Fin (m - 1)))) (lam mu : Fin m → ℤ)
    (hw : wordAct (act (glRoot m)) w lam = mu) (t : ℤ) :
    γ lam mu (((QuantumGroup.Udot.indeterminate⁻¹ ^ t : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        glUdotWord w lam mu hw) = foamClass (Φ.map (glWord k w lam mu hw t)) :=
  hγ.map_word_shift w lam mu hw t

/-- The zero maps decategorify no foamation. -/
theorem not_isDecategorification_zero {Φ : Pseudofunctor (CategorifiedGl ℚ m) (NFoam ℚ n)}
    (hΦ : IsFoamation n Φ) : ¬ IsDecategorification Φ fun _ _ => 0 := by
  intro h
  obtain ⟨ι, -⟩ := hΦ.images
  have e : (0 : FoamK0Rat ℚ (Φ.obj (glWeight ℚ 0)) (Φ.obj (glWeight ℚ 0))) =
      foamClass (Φ.map (glWord ℚ [] (0 : Fin m → ℤ) 0 rfl 0)) := h.map_word [] 0 0 rfl
  rw [foamClass_iso (ι [] 0 0 rfl 0)] at e
  revert e
  rw [hΦ.obj_weight 0]
  exact fun e => foamClass_zero_weight_ne_zero 0 e.symm

/-! ### Relations between diagrams -/

/-- The clockwise bubble of degree zero, as a combination of diagrams, is the sign `glBubble`
times the identity, so the rescaled bubble of the source is the identity. -/
theorem glDiagram_bubble (i : Fin (m - 1)) (lam : Fin m → ℤ) (r : ℕ)
    (hr : (r : ℤ) = (QuantumGroup.ReductiveDatum.gl m).coroot i lam - 1) :
    (((glBubble k m lam i)⁻¹ : kˣ) : k) • glDiagram
        (𝟙 (U.obj k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m)
          lam))
        (𝟙 _) (bubbleCW k (glRoot m) lam i r) = 𝟙 _ := by
  have e : glDiagram
      (𝟙 (U.obj k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m)
        lam))
      (𝟙 _) (bubbleCW k (glRoot m) lam i r) = (glBubble k m lam i : k) • 𝟙 _ :=
    (dif_pos (bubbleCW_mem_cells lam i r)).trans
      (U.bubblePair_fst_eq_smul_id k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m)
        (glBubble k m) i lam r hr)
  rw [e]
  exact (smul_smul _ _ _).trans (by simp)

/-- The clockwise bubble with fewer dots vanishes. -/
theorem glDiagram_bubble_negative (i : Fin (m - 1)) (lam : Fin m → ℤ) (r : ℕ)
    (hr : (r : ℤ) < (QuantumGroup.ReductiveDatum.gl m).coroot i lam - 1) :
    glDiagram
        (𝟙 (U.obj k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m)
          lam))
        (𝟙 _) (bubbleCW k (glRoot m) lam i r) = 0 :=
  (dif_pos (bubbleCW_mem_cells lam i r)).trans
    (U.bubblePair_fst_eq_zero k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m)
      (glBubble k m) i lam r hr)

/-- Strands of neighbouring colours that cross twice are minus the dot on `i` plus the dot on
`i + 1`: the relation of the double crossing with the scalars of Cautis and Lauda. -/
theorem glDiagram_double_crossing {i j : Fin (m - 1)} (hj : (j : ℕ) = i + 1)
    (lam mu : Fin m → ℤ)
    (hmu : wordAct (act (glRoot m)) [((1 : ℤˣ), i), (1, j)] lam = mu) :
    let f : U.obj k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m)
        lam ⟶ U.obj k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m)
        (glBubble k m) mu := homMk [((1 : ℤˣ), i), (1, j)] hmu
    glDiagram f f (gen k (glRoot m) lam [] (Gen.cross i j) [] *
        gen k (glRoot m) lam [] (Gen.cross j i) []) =
      glDiagram f f (-gen k (glRoot m) lam [] (Gen.dot i) [(1, j)] +
        gen k (glRoot m) lam [(1, i)] (Gen.dot j) []) :=
  glDiagram_cross_cross_next hj lam mu hmu

/-- Biadjointness: a cup followed by a cap on the other side straightens, on a strand `E_i` and
for both dualities. -/
theorem glDiagram_zigzag (i : Fin (m - 1)) (lam mu : Fin m → ℤ) (h : lam + glRoot m i = mu) :
    let e := U.E k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m)
      i lam mu h
    glDiagram e e (gen k (glRoot m) lam [(1, i)] (Gen.unit i) [] *
        gen k (glRoot m) lam [] (Gen.counit i) [(1, i)]) = 𝟙 e ∧
      glDiagram e e (gen k (glRoot m) lam [] (Gen.lunit i) [(1, i)] *
        gen k (glRoot m) lam [(1, i)] (Gen.lcounit i) []) = 𝟙 e :=
  by
  subst h
  intro e
  have key : ∀ x : PreCell k (Letter (Fin (m - 1)))
      (Gen (Fin (m - 1)) (Fin m → ℤ) (LeftGen (Fin (m - 1)) (Fin m → ℤ))),
      x - 1 ∈ coreRel k (glRoot m) (glQ k m) lam [(1, i)] [(1, i)] ∪
        extendedRel k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glBubble k m) lam
          [(1, i)] [(1, i)] →
      x ∈ cells k (act (glRoot m)) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
        [(1, i)] [(1, i)] → glDiagram e e x = 𝟙 e := by
    intro x hx hc
    refine (dif_pos hc).trans (Eq.trans ?_ (id_eq_cell e).symm)
    exact cell_eq_cell_iff.2 (mem_ideal_of_mem hx (sub_mem hc (one_mem_cells _ _)))
  constructor
  · refine key _ (Or.inl ?_) (mul_mem_cells (gen_unit_mem_cells lam [((1 : ℤˣ), i)] i [])
      (gen_counit_mem_cells lam [] i [((1 : ℤˣ), i)]))
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)))))))
  · refine key _ (Or.inr ?_) (mul_mem_cells (gen_lunit_mem_cells lam [] i [((1 : ℤˣ), i)])
      (gen_lcounit_mem_cells lam [((1 : ℤˣ), i)] i []))
    exact Or.inl ⟨i, rfl, rfl, rfl⟩

end More

/-! ### The generators of Queffelec and Rose and their images -/

section Source

open FurtherTheory.Foamation Supplements.FoamationTest

/-- At `(0, 1)` and `(1, 0)` the leftward cap and cup are minus the generating diagrams; a dot
is the generating diagram. -/
theorem sourceGenerator_values :
    sourceDiagram k (Gen.lcounit (0 : Fin 1) ![(0 : ℤ), 1]) =
        -FreeAlgebra.ι k ([], Gen.lcounit (0 : Fin 1) ![(0 : ℤ), 1], []) ∧
      sourceDiagram k (Gen.lunit (0 : Fin 1) ![(1 : ℤ), 0]) =
        -FreeAlgebra.ι k ([], Gen.lunit (0 : Fin 1) ![(1 : ℤ), 0], []) ∧
      sourceDiagram k (Gen.dot (0 : Fin 1) ![(0 : ℤ), 1]) =
        FreeAlgebra.ι k ([], Gen.dot (0 : Fin 1) ![(0 : ℤ), 1], []) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [sourceDiagram, sourceScalar, Gen.lunit, Gen.lcounit, Gen.dot, Gen.extra, glBubble,
      Finset.sum_filter, Fin.sum_univ_two]

/-- As a 2-morphism a generator is the matrix of its generating diagram, entry by entry times its
scalar: for a dot the diagram itself. -/
theorem sourceGenerator_entries
    (g : Gen (Fin (m - 1)) (Fin m → ℤ) (LeftGen (Fin (m - 1)) (Fin m → ℤ))) (mu : Fin m → ℤ)
    (hd : wordAct (act (glRoot m)) (g.dom leftDom) (g.reg leftReg) = mu)
    (hc : wordAct (act (glRoot m)) (g.cod leftCod) (g.reg leftReg) = mu) (s t : ℤ) (p q) :
    (sourceGenerator k g mu hd hc s t p q).1 = (sourceScalar k g : k) •
      (glMatrix (FreeAlgebra.ι k ([], g, [])) (glWord k _ _ mu hd s) (glWord k _ _ mu hc t) p q).1 :=
  glMatrix_units_smul _ _ _ _ p q

/-- The clockwise bubble of degree zero of the generators of Queffelec and Rose is the identity. -/
theorem sourceGenerator_bubbleCW (i : Fin (m - 1)) (lam : Fin m → ℤ) (r : ℕ)
    (hr : (r : ℤ) = (QuantumGroup.ReductiveDatum.gl m).coroot i lam - 1) :
    glDiagram
        (𝟙 (U.obj k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m)
          lam))
        (𝟙 _) (sourceDiagram k (Gen.lunit i lam) *
          gen k (glRoot m) lam [] (Gen.dot i) [(-1, i)] ^ r *
            sourceDiagram k (Gen.counit i lam)) = 𝟙 _ := by
  have e : sourceDiagram k (Gen.lunit i lam) *
      gen k (glRoot m) lam [] (Gen.dot i) [(-1, i)] ^ r * sourceDiagram k (Gen.counit i lam) =
      (((glBubble k m lam i)⁻¹ : kˣ) : k) • bubbleCW k (glRoot m) lam i r := by
    simp [sourceDiagram, sourceScalar, bubbleCW, gen, Gen.lunit, Gen.counit, Gen.extra]
  rw [e]
  exact (glDiagram_units_smul _ _ _ _).trans (glDiagram_bubble i lam r hr)

/-- So is the counterclockwise one. -/
theorem sourceGenerator_bubbleCCW (i : Fin (m - 1)) (lam : Fin m → ℤ) (r : ℕ)
    (hr : (r : ℤ) = -(QuantumGroup.ReductiveDatum.gl m).coroot i lam - 1) :
    glDiagram
        (𝟙 (U.obj k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m)
          lam))
        (𝟙 _) (sourceDiagram k (Gen.unit i lam) *
          gen k (glRoot m) lam [(-1, i)] (Gen.dot i) [] ^ r *
            sourceDiagram k (Gen.lcounit i lam)) = 𝟙 _ := by
  have e : sourceDiagram k (Gen.unit i lam) *
      gen k (glRoot m) lam [(-1, i)] (Gen.dot i) [] ^ r * sourceDiagram k (Gen.lcounit i lam) =
      (glBubble k m lam i : k) • bubbleCCW k (glRoot m) lam i r := by
    simp [sourceDiagram, sourceScalar, bubbleCCW, gen, Gen.unit, Gen.lcounit, Gen.extra]
  rw [e]
  refine (glDiagram_units_smul _ _ _ _).trans ?_
  refine (congrArg ((glBubble k m lam i : k) • ·) ((dif_pos (bubbleCCW_mem_cells lam i r)).trans
    (U.bubblePair_snd_eq_smul_id k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m)
      (glBubble k m) i lam r hr))).trans ?_
  exact (smul_smul _ _ _).trans ((congrArg (· • _) (Units.mul_inv _)).trans (one_smul _ _))

/-- Their leftward cup followed by their leftward cap straightens on a strand `E_i`: the two
units cancel. -/
theorem sourceGenerator_zigzag (i : Fin (m - 1)) (lam mu : Fin m → ℤ)
    (h : lam + glRoot m i = mu) :
    let e := U.E k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m)
      i lam mu h
    glDiagram e e (whisk k [] [(1, i)] (sourceDiagram k (Gen.lunit i mu)) *
        whisk k [(1, i)] [] (sourceDiagram k (Gen.lcounit i lam))) = 𝟙 e := by
  intro e
  have hm : wordAct (act (glRoot m)) [((1 : ℤˣ), i)] lam = mu := by simpa [act] using h
  have hc : (((glBubble k m mu i)⁻¹ : kˣ) : k) * (glBubble k m lam i : k) = 1 := by
    rw [← h, Units.inv_mul_eq_iff_eq_mul, mul_one]
    have h1 := glBubble_mul_glBubble_add_root (k := k) lam i
    have h2 : (glBubble k m lam i : k) * glBubble k m lam i = 1 := by
      rw [← Units.val_mul, glBubble, ← mul_zpow]
      simp
    calc (glBubble k m lam i : k)
        = (glBubble k m (lam + glRoot m i) i * glBubble k m lam i) * glBubble k m lam i := by
          rw [h1, one_mul]
      _ = glBubble k m (lam + glRoot m i) i := by rw [mul_assoc, h2, mul_one]
  have eq : whisk k [] [(1, i)] (sourceDiagram k (Gen.lunit i mu)) *
        whisk k [(1, i)] [] (sourceDiagram k (Gen.lcounit i lam)) =
      gen k (glRoot m) lam [] (Gen.lunit i) [(1, i)] *
        gen k (glRoot m) lam [(1, i)] (Gen.lcounit i) [] := by
    simp [sourceDiagram, sourceScalar, gen, Gen.lunit, Gen.lcounit, Gen.extra, hm, smul_smul,
      mul_comm (glBubble k m lam i : k), hc]
  rw [eq]
  exact (glDiagram_zigzag i lam mu h).2

/-- The foams of the cups and caps at small weights: at `(0, 1)` and `(1, 0)` identities with no
sign; at `(0, 2)` and `(1, 1)` the signs are those of the right upright. -/
theorem sourceFoam_values :
    sourceFoam k (Gen.lcounit (0 : Fin 1) ![(0 : ℤ), 1]) = 1 ∧
      sourceFoam k (Gen.lunit (0 : Fin 1) ![(1 : ℤ), 0]) = 1 ∧
      sourceFoam k (Gen.unit (0 : Fin 1) ![(0 : ℤ), 1]) = 1 ∧
      sourceFoam k (Gen.counit (0 : Fin 1) ![(1 : ℤ), 0]) = 1 ∧
      sourceFoam k (Gen.unit (0 : Fin 1) ![(0 : ℤ), 2]) = -pieceCell k [] (.cup 1 1) [] ∧
      sourceFoam k (Gen.counit (0 : Fin 1) ![(1 : ℤ), 1]) = -pieceCell k [] (.unzip 1 1) [] ∧
      sourceFoam k (Gen.lcounit (0 : Fin 1) ![(0 : ℤ), 2]) = pieceCell k [] (.cap 1 1) [] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Gen.unit, Gen.counit, Gen.lunit, Gen.lcounit, Gen.extra, sourceFoam, cupFEFoam,
      capFEFoam, cupEFFoam, capEFFoam, placed, pieceCell, FoamPiece.labels, labels, leftUpright,
      rightUpright, List.ofFn_succ, mergeWord, splitWord, eraseZeros, pow_succ]

/-- The dot is on the rung of label `1` between the sheets of the two uprights, and the labels
beyond the uprights stay in front of it. -/
theorem sourceFoam_dot :
    sourceFoam k (Gen.dot (0 : Fin 2) ![(1 : ℤ), 2, 1]) =
      FreeAlgebra.ι k ([.merge 0], (⟨[1], .dot 1 0, [1, 1]⟩ : FoamGen), [.split 1 1]) := by
  simp [Gen.dot, sourceFoam, dotFoam, placed, pieceCell, FoamPiece.labels, labels, leftUpright,
    rightUpright, List.ofFn_succ, mergeWord, splitWord, eraseZeros]

/-- The images are the matrices of these foams. -/
theorem sourceImage_values (a b : NFoam k n) (s t : ℤ) :
    sourceImage a b (Gen.lcounit (0 : Fin 1) ![(0 : ℤ), 1]) s t = foamMatrix 1 _ _ ∧
      sourceImage a b (Gen.lunit (0 : Fin 1) ![(1 : ℤ), 0]) s t = foamMatrix 1 _ _ ∧
      sourceImage a b (Gen.unit (0 : Fin 1) ![(0 : ℤ), 2]) s t =
        foamMatrix (-pieceCell k [] (.cup 1 1) []) _ _ :=
  ⟨congrArg (fun ρ => foamMatrix ρ _ _) sourceFoam_values.1,
    congrArg (fun ρ => foamMatrix ρ _ _) sourceFoam_values.2.1,
    congrArg (fun ρ => foamMatrix ρ _ _) sourceFoam_values.2.2.2.2.1⟩

/-- Where all four vertices of two rungs of distant colours are erased, their crossing is the
identity, in either order. -/
theorem sourceImage_crossFar (a b : NFoam k n) (s t : ℤ) :
    sourceImage a b (Gen.cross (0 : Fin 3) 2 ![(0 : ℤ), 1, 0, 1]) s t = foamMatrix 1 _ _ ∧
      sourceImage a b (Gen.cross (2 : Fin 3) 0 ![(0 : ℤ), 1, 0, 1]) s t = foamMatrix 1 _ _ := by
  refine ⟨?_, ?_⟩ <;> refine congrArg (fun ρ => foamMatrix ρ _ _) ?_ <;>
    simp [Gen.cross, sourceFoam, crossFoam, crossFarFoam, crossFarInvFoam, placed, pieceCell,
      FoamPiece.labels, Vertex.labels, labels, List.ofFn_succ, mergeWord, splitWord]

/-- Between bounded weights the foam of a generator of Queffelec and Rose joins the two ladders
and has the degree of the generator. -/
theorem sourceFoam_mem_deg
    (g : Gen (Fin (m - 1)) (Fin m → ℤ) (LeftGen (Fin (m - 1)) (Fin m → ℤ)))
    (hd : WordBounded n (g.dom leftDom) (g.reg leftReg))
    (hc : WordBounded n (g.cod leftCod) (g.reg leftReg)) :
    sourceFoam k g ∈ foamCells k n (weightLabels n (g.reg leftReg))
        (rungWord n (g.dom leftDom) (g.reg leftReg)) (rungWord n (g.cod leftCod) (g.reg leftReg)) ∧
      IsDeg (sourceFoam k g) (glDegree m g) := by
  rw [sourceFoam_eq]
  exact ⟨Submodule.smul_mem _ _ (foamationImage_mem g hd hc),
    isDeg_smul _ (isDeg_foamationImage g hd hc)⟩

/-- A generator that meets a region that is not `n`-bounded goes to zero. -/
theorem sourceImage_eq_zero_of_not_bounded
    (g : Gen (Fin (m - 1)) (Fin m → ℤ) (LeftGen (Fin (m - 1)) (Fin m → ℤ))) (mu : Fin m → ℤ)
    (hd : wordAct (act (glRoot m)) (g.dom leftDom) (g.reg leftReg) = mu)
    (hc : wordAct (act (glRoot m)) (g.cod leftCod) (g.reg leftReg) = mu)
    (hb : ¬ (WordBounded n (g.dom leftDom) (g.reg leftReg) ∧
      WordBounded n (g.cod leftCod) (g.reg leftReg))) (s t : ℤ) :
    sourceImage (k := k) (foamObj k n (g.reg leftReg)) (foamObj k n mu) g s t = 0 := by
  funext p q
  exact absurd ⟨(leadsTo_rungWord_iff hd).1 (leadsTo_of_index p),
    (leadsTo_rungWord_iff hc).1 (leadsTo_of_index q)⟩ hb

/-- The dot between shifts that differ by its degree is not zero. -/
theorem sourceImage_dot_ne_zero {a b : NFoam ℚ 2}
    (ha : eraseObject (FoamTwoCategory.label (underObj a)) = some [1])
    (hb : eraseObject (FoamTwoCategory.label (underObj b)) = some [1]) :
    foamMatrix (sourceFoam ℚ (Gen.dot (0 : Fin 1) ![(0 : ℤ), 1]))
      (webSum a b [] 0) (webSum a b [] (-2)) ≠ 0 :=
  foamMatrix_dot_ne_zero ha hb

/-! ### The relations of Queffelec and Rose -/

/-- The word `x` from the weight `lam` to the weight `mu` as a 1-morphism of the 2-category of
diagrams. -/
abbrev wordHom (k : Type u) [CommRing k] (x : List (Letter (Fin (m - 1)))) {lam mu : Fin m → ℤ}
    (hx : wordAct (act (glRoot m)) x lam = mu) :
    U.obj k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) lam ⟶
      U.obj k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) mu :=
  homMk x hx

/-- Two combinations of diagrams from the word `x` to the word `y` over the weight `lam` are the
same 2-morphism. -/
def SameDiagram (lam : Fin m → ℤ) (x y : List (Letter (Fin (m - 1)))) (γ δ : GlCell k m) : Prop :=
  γ ∈ glCells k lam x y ∧ δ ∈ glCells k lam x y ∧
    ∀ (mu : Fin m → ℤ) (hx : wordAct (act (glRoot m)) x lam = mu)
      (hy : wordAct (act (glRoot m)) y lam = mu),
      glDiagram (wordHom k x hx) (wordHom k y hy) γ = glDiagram (wordHom k x hx) (wordHom k y hy) δ

/-- Combinations of diagrams that differ by relations give the same 2-morphism. -/
theorem glDiagram_congr {lam mu : Fin m → ℤ} {x y : List (Letter (Fin (m - 1)))}
    (hx : wordAct (act (glRoot m)) x lam = mu) (hy : wordAct (act (glRoot m)) y lam = mu)
    {γ δ : GlCell k m} (hγ : γ ∈ glCells k lam x y) (hδ : δ ∈ glCells k lam x y)
    (h : γ - δ ∈ U.rel (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot k (glQ k m)
      (glBubble k m) lam x y) :
    glDiagram (wordHom k x hx) (wordHom k y hy) γ =
      glDiagram (wordHom k x hx) (wordHom k y hy) δ := by
  refine ((dif_pos hγ).trans ?_).trans (dif_pos hδ).symm
  exact cell_eq_cell_iff.2 h

/-- Combinations of diagrams that differ by relations are the same. -/
theorem sameDiagram_of_mem {lam : Fin m → ℤ} {x y : List (Letter (Fin (m - 1)))}
    {γ δ : GlCell k m} (hγ : γ ∈ glCells k lam x y) (hδ : δ ∈ glCells k lam x y)
    (h : γ - δ ∈ U.rel (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot k (glQ k m)
      (glBubble k m) lam x y) : SameDiagram lam x y γ δ :=
  ⟨hγ, hδ, fun _ hx hy => glDiagram_congr hx hy hγ hδ h⟩

/-- Two strands `E_i` cross twice to zero, and a dot slides through their crossing up to the
identity. -/
theorem glDiagram_nilHecke (lam : Fin m → ℤ) (i : Fin (m - 1)) :
    let τ : GlCell k m := gen k (glRoot m) lam [] (Gen.cross i i) []
    let x := gen k (glRoot m) lam [] (Gen.dot i) [(1, i)]
    let y := gen k (glRoot m) lam [(1, i)] (Gen.dot i) []
    SameDiagram lam [(1, i), (1, i)] [(1, i), (1, i)] (τ * τ) 0 ∧
      SameDiagram lam [(1, i), (1, i)] [(1, i), (1, i)] (x * τ - τ * y) 1 ∧
      SameDiagram lam [(1, i), (1, i)] [(1, i), (1, i)] (τ * x - y * τ) 1 := by
  intro τ x y
  have hτ : τ ∈ glCells k lam [(1, i), (1, i)] [(1, i), (1, i)] :=
    gen_cross_mem_cells lam [] i i []
  have hx : x ∈ glCells k lam [(1, i), (1, i)] [(1, i), (1, i)] :=
    gen_dot_mem_cells lam [] i [(1, i)]
  have hy : y ∈ glCells k lam [(1, i), (1, i)] [(1, i), (1, i)] :=
    gen_dot_mem_cells lam [(1, i)] i []
  have h₁ := one_mem_cells (k := k) (act := act (glRoot m)) (reg := Gen.reg leftReg)
    (dom := Gen.dom leftDom) (cod := Gen.cod leftCod) lam [((1 : ℤˣ), i), (1, i)]
  have h₂ := sub_mem (mul_mem_cells hx hτ) (mul_mem_cells hτ hy)
  have h₃ := sub_mem (mul_mem_cells hτ hx) (mul_mem_cells hy hτ)
  refine ⟨sameDiagram_of_mem (mul_mem_cells hτ hτ) (zero_mem _) ?_,
    sameDiagram_of_mem h₂ h₁ ?_, sameDiagram_of_mem h₃ h₁ ?_⟩
  · refine mem_ideal_of_mem (Or.inl (Or.inl ⟨i, i, rfl, rfl, ?_⟩))
      (sub_mem (mul_mem_cells hτ hτ) (zero_mem _))
    simp [τ, glQ, KLRAlgebra.evalTwo]
  · exact mem_ideal_of_mem (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)))))
      (sub_mem h₂ h₁)
  · rw [show τ * x - y * τ - 1 = -(y * τ - τ * x + 1) by abel]
    exact neg_mem (mem_ideal_of_mem (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨i, rfl, rfl, rfl⟩)))))) (add_mem (sub_mem (mul_mem_cells hy hτ) (mul_mem_cells hτ hx)) h₁))

/-- Three strands `E_i E_j E_i` of neighbouring colours: the two ways of crossing all of them
differ by `t_ij` times the identity. -/
theorem glDiagram_braid (lam : Fin m → ℤ) {i j : Fin (m - 1)}
    (hij : (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1) :
    let g := gen k (glRoot m) (Ex := LeftGen (Fin (m - 1)) (Fin m → ℤ)) lam
    SameDiagram lam [(1, i), (1, j), (1, i)] [(1, i), (1, j), (1, i)]
      (g [] (Gen.cross i j) [(1, i)] * g [(1, j)] (Gen.cross i i) [] *
          g [] (Gen.cross j i) [(1, i)] -
        g [(1, i)] (Gen.cross j i) [] * g [] (Gen.cross i i) [(1, j)] *
          g [(1, i)] (Gen.cross i j) [])
      ((glScalar k m i j : k) • 1) := by
  intro g
  have hne : i ≠ j := fun e => by rw [e] at hij; omega
  have e₁ := mul_mem_cells (mul_mem_cells (gen_cross_mem_cells (k := k) (α := glRoot m)
    (regEx := leftReg) (domEx := leftDom) (codEx := leftCod) lam [] i j [(1, i)])
    (gen_cross_mem_cells lam [(1, j)] i i [])) (gen_cross_mem_cells lam [] j i [(1, i)])
  have e₂ := mul_mem_cells (mul_mem_cells (gen_cross_mem_cells (k := k) (α := glRoot m)
    (regEx := leftReg) (domEx := leftDom) (codEx := leftCod) lam [(1, i)] j i [])
    (gen_cross_mem_cells lam [] i i [(1, j)])) (gen_cross_mem_cells lam [(1, i)] i j [])
  have h₁ := Submodule.smul_mem _ (glScalar k m i j : k) (one_mem_cells (k := k)
    (act := act (glRoot m)) (reg := Gen.reg leftReg) (dom := Gen.dom leftDom)
    (cod := Gen.cod leftCod) lam [((1 : ℤˣ), i), (1, j), (1, i)])
  refine sameDiagram_of_mem (sub_mem e₁ e₂) h₁ (mem_ideal_of_mem (Or.inl (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, rfl, rfl, ?_⟩))))))))
    (sub_mem (sub_mem e₁ e₂) h₁))
  rw [glQ, if_neg hne, if_pos hij, KLRAlgebra.divDiff_add, MvPolynomial.C_mul_X_eq_monomial,
    MvPolynomial.C_mul_X_eq_monomial, KLRAlgebra.divDiff_monomial, KLRAlgebra.divDiff_monomial]
  simp [g]

/-- The generator of Queffelec and Rose of the shape `g`, between the strands `u` on its left and
`v` on its right, over the weight `lam` of the rightmost region. -/
def placedGenerator (k : Type u) [CommRing k] (lam : Fin m → ℤ) (u : List (Letter (Fin (m - 1))))
    (g : (Fin m → ℤ) → Gen (Fin (m - 1)) (Fin m → ℤ) (LeftGen (Fin (m - 1)) (Fin m → ℤ)))
    (v : List (Letter (Fin (m - 1)))) : GlCell k m :=
  whisk k u v (sourceDiagram k (g (wordAct (act (glRoot m)) v lam)))

/-- It is the generating diagram times the scalar of the generator. -/
theorem placedGenerator_eq (lam : Fin m → ℤ) (u v : List (Letter (Fin (m - 1))))
    (g : (Fin m → ℤ) → Gen (Fin (m - 1)) (Fin m → ℤ) (LeftGen (Fin (m - 1)) (Fin m → ℤ))) :
    placedGenerator k lam u g v =
      (sourceScalar k (g (wordAct (act (glRoot m)) v lam)) : k) • gen k (glRoot m) lam u g v := by
  simp [placedGenerator, sourceDiagram, gen]

/-- These diagrams are the generators with strands beside them: where the shifts differ by its
degree, the entry of `sourceGenerator` with the word `v` on its right and `u` on its left. -/
theorem sourceGenerator_placed {lam mu nu : Fin m → ℤ} (u v : List (Letter (Fin (m - 1))))
    (x : Gen (Fin (m - 1)) (Fin m → ℤ) (LeftGen (Fin (m - 1)) (Fin m → ℤ)))
    (hv : wordAct (act (glRoot m)) v lam = x.reg leftReg)
    (hd : wordAct (act (glRoot m)) (x.dom leftDom) (x.reg leftReg) = mu)
    (hc : wordAct (act (glRoot m)) (x.cod leftCod) (x.reg leftReg) = mu)
    (hu : wordAct (act (glRoot m)) u mu = nu) {s t : ℤ} (hs : s - t = glDegree m x) :
    wordHom k v hv ◁ (sourceGenerator k x mu hd hc s t ⟨⟩ ⟨⟩).1 ▷ wordHom k u hu =
      glDiagram (wordHom k v hv ≫ wordHom k _ hd ≫ wordHom k u hu)
        (wordHom k v hv ≫ wordHom k _ hc ≫ wordHom k u hu) (whisk k u v (sourceDiagram k x)) := by
  have hx : sourceDiagram k x ∈ glCells k (x.reg leftReg) (x.dom leftDom) (x.cod leftCod) :=
    Submodule.smul_mem _ _ (ι_mem_cells ⟨rfl, hd.trans hc.symm, by simp, by simp [isDiag_nil_iff]⟩)
  have hxd : sourceDiagram k x ∈ PreCell.homogeneousPart k (glDegree m) (s - t) :=
    Submodule.smul_mem _ _ (hs ▸ ι_mem_homogeneousPart (gdeg := glDegree m)
      (([], x, []) : Layer (Letter (Fin (m - 1))) _))
  have e : (sourceGenerator k x mu hd hc s t ⟨⟩ ⟨⟩).1 =
      cell (wordHom k _ hd) (wordHom k _ hc) _ hx := glMatrix_glWord_apply hd hc hx hxd ⟨⟩ ⟨⟩
  refine (congrArg (fun η => wordHom k v hv ◁ η ▷ wordHom k u hu) e).trans ?_
  have hm : whisk k u v (sourceDiagram k x) ∈
      glCells k lam (wordHom k v hv ≫ wordHom k _ hd ≫ wordHom k u hu).1
        (wordHom k v hv ≫ wordHom k _ hc ≫ wordHom k u hu).1 := by
    have h := whisk_right_mem_cells v hv (whisk_left_mem_cells u hx)
    rwa [whisk_whisk] at h
  exact (cell_congr (whisk_whisk _ _ _ _ _)).trans (dif_pos hm).symm

/-- The scalars of the six kinds of generators. -/
theorem placedGenerator_values (lam : Fin m → ℤ) (u v : List (Letter (Fin (m - 1))))
    (i j : Fin (m - 1)) :
    placedGenerator k lam u (Gen.dot i) v = gen k (glRoot m) lam u (Gen.dot i) v ∧
      placedGenerator k lam u (Gen.cross i j) v = gen k (glRoot m) lam u (Gen.cross i j) v ∧
      placedGenerator k lam u (Gen.unit i) v = gen k (glRoot m) lam u (Gen.unit i) v ∧
      placedGenerator k lam u (Gen.counit i) v = gen k (glRoot m) lam u (Gen.counit i) v ∧
      placedGenerator k lam u (Gen.lunit i) v =
        (((glBubble k m (wordAct (act (glRoot m)) v lam) i)⁻¹ : kˣ) : k) •
          gen k (glRoot m) lam u (Gen.lunit i) v ∧
      placedGenerator k lam u (Gen.lcounit i) v =
        (glBubble k m (wordAct (act (glRoot m)) v lam) i : k) •
          gen k (glRoot m) lam u (Gen.lcounit i) v := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [placedGenerator_eq] <;>
    simp [Gen.dot, Gen.cross, Gen.unit, Gen.counit, Gen.lunit, Gen.lcounit, Gen.extra, sourceScalar]

/-- Along the root `α j` the sign of a weight at `i` changes by the scalar `t_ij`. -/
theorem glBubble_act (lam : Fin m → ℤ) (i j : Fin (m - 1)) (e : ℤˣ) :
    glBubble k m (act (glRoot m) (e, j) lam) i =
      glScalar k m i j ^ (e : ℤ) * glBubble k m lam i := by
  have h := fun mu => glBubble_add_root k mu i j
  rcases Int.units_eq_one_or e with rfl | rfl
  · simpa [act] using h lam
  · simpa [act, sub_eq_add_neg, eq_inv_mul_iff_mul_eq] using (h (lam - glRoot m j)).symm

/-- The scalar `t_ii` is `1`. -/
theorem glScalar_self (i : Fin (m - 1)) : glScalar k m i i = 1 := by simp [glScalar]

/-- The further relations of the presentation hold between 2-morphisms. -/
theorem sameDiagram_of_extendedRel {lam : Fin m → ℤ} {x y : List (Letter (Fin (m - 1)))}
    {γ δ : GlCell k m} (hγ : γ ∈ glCells k lam x y) (hδ : δ ∈ glCells k lam x y)
    (h : γ - δ ∈ extendedRel k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot
      (glBubble k m) lam x y) : SameDiagram lam x y γ δ :=
  sameDiagram_of_mem hγ hδ
    (KacMoody.Sanity.extendedRel_mem_ideal (fun _ _ _ => Set.subset_union_right) h)

/-- Bending a dot on `E_i` down by the first or by the second duality gives the same dot on
`F_i`. -/
theorem sourceGenerator_dot_cyclic (lam : Fin m → ℤ) (i : Fin (m - 1)) :
    let S := placedGenerator k lam
    SameDiagram lam [(-1, i)] [(-1, i)]
      (S [] (Gen.unit i) [(-1, i)] * S [(-1, i)] (Gen.dot i) [(-1, i)] *
        S [(-1, i)] (Gen.counit i) [])
      (S [(-1, i)] (Gen.lunit i) [] * S [(-1, i)] (Gen.dot i) [(-1, i)] *
        S [] (Gen.lcounit i) [(-1, i)]) := by
  intro S
  have hS := placedGenerator_values (k := k) (m := m)
  have e : S [(-1, i)] (Gen.lunit i) [] * S [(-1, i)] (Gen.dot i) [(-1, i)] *
        S [] (Gen.lcounit i) [(-1, i)] = gen k (glRoot m) lam [(-1, i)] (Gen.lunit i) [] *
      gen k (glRoot m) lam [(-1, i)] (Gen.dot i) [(-1, i)] *
        gen k (glRoot m) lam [] (Gen.lcounit i) [(-1, i)] := by
    simp only [S, hS _ _ _ i i, wordAct_nil, wordAct_cons, glBubble_act, glScalar_self,
      one_zpow, one_mul, smul_mul_assoc, mul_smul_comm, smul_smul, Units.mul_inv, one_smul]
  rw [e]
  simp only [S, hS _ _ _ i i]
  refine sameDiagram_of_extendedRel ?_ ?_ (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, rfl⟩)))
  · exact mul_mem_cells (mul_mem_cells (gen_unit_mem_cells lam [] i [(-1, i)])
      (gen_dot_mem_cells lam [(-1, i)] i [(-1, i)])) (gen_counit_mem_cells lam [(-1, i)] i [])
  · exact mul_mem_cells (mul_mem_cells (gen_lunit_mem_cells lam [(-1, i)] i [])
      (gen_dot_mem_cells lam [(-1, i)] i [(-1, i)])) (gen_lcounit_mem_cells lam [] i [(-1, i)])

/-- Crossings are cyclic up to the scalars: `t_ij⁻¹` times the crossing of `E_i` and `E_j` bent
down by the first duality is `t_ji⁻¹` times the same crossing bent down by the second. -/
theorem sourceGenerator_cross_cyclic (lam : Fin m → ℤ) (i j : Fin (m - 1)) :
    let S := placedGenerator k lam
    SameDiagram lam [(-1, i), (-1, j)] [(-1, j), (-1, i)]
      ((((glScalar k m i j)⁻¹ : kˣ) : k) • (S [] (Gen.unit j) [(-1, i), (-1, j)] *
          S [(-1, j)] (Gen.unit i) [(1, j), (-1, i), (-1, j)] *
          S [(-1, j), (-1, i)] (Gen.cross i j) [(-1, i), (-1, j)] *
          S [(-1, j), (-1, i), (1, j)] (Gen.counit i) [(-1, j)] *
          S [(-1, j), (-1, i)] (Gen.counit j) []))
      ((((glScalar k m j i)⁻¹ : kˣ) : k) • (S [(-1, i), (-1, j)] (Gen.lunit i) [] *
          S [(-1, i), (-1, j), (1, i)] (Gen.lunit j) [(-1, i)] *
          S [(-1, i), (-1, j)] (Gen.cross i j) [(-1, j), (-1, i)] *
          S [(-1, i)] (Gen.lcounit j) [(1, i), (-1, j), (-1, i)] *
          S [] (Gen.lcounit i) [(-1, j), (-1, i)])) := by
  intro S
  have hS := placedGenerator_values (k := k) (m := m)
  have e : (((glScalar k m j i)⁻¹ : kˣ) : k) • (S [(-1, i), (-1, j)] (Gen.lunit i) [] *
          S [(-1, i), (-1, j), (1, i)] (Gen.lunit j) [(-1, i)] *
          S [(-1, i), (-1, j)] (Gen.cross i j) [(-1, j), (-1, i)] *
          S [(-1, i)] (Gen.lcounit j) [(1, i), (-1, j), (-1, i)] *
          S [] (Gen.lcounit i) [(-1, j), (-1, i)]) =
      (((glScalar k m i j)⁻¹ : kˣ) : k) •
        (gen k (glRoot m) lam [(-1, i), (-1, j)] (Gen.lunit i) [] *
          gen k (glRoot m) lam [(-1, i), (-1, j), (1, i)] (Gen.lunit j) [(-1, i)] *
          gen k (glRoot m) lam [(-1, i), (-1, j)] (Gen.cross i j) [(-1, j), (-1, i)] *
          gen k (glRoot m) lam [(-1, i)] (Gen.lcounit j) [(1, i), (-1, j), (-1, i)] *
          gen k (glRoot m) lam [] (Gen.lcounit i) [(-1, j), (-1, i)]) := by
    simp only [S, hS _ _ _ i j, hS _ _ _ j i, wordAct_nil, wordAct_cons, glBubble_act,
      glScalar_self, one_zpow, one_mul, smul_mul_assoc, mul_smul_comm, smul_smul, ← Units.val_mul]
    congr 2
    simp [mul_assoc, mul_left_comm (glBubble k m lam i)]
  rw [e]
  simp only [S, hS _ _ _ i j, hS _ _ _ j i]
  have e₁ := mul_mem_cells (mul_mem_cells (mul_mem_cells (mul_mem_cells
      (gen_unit_mem_cells (k := k) (α := glRoot m) (regEx := leftReg) (domEx := leftDom)
        (codEx := leftCod) lam [] j [(-1, i), (-1, j)])
      (gen_unit_mem_cells lam [(-1, j)] i [(1, j), (-1, i), (-1, j)]))
      (gen_cross_mem_cells lam [(-1, j), (-1, i)] i j [(-1, i), (-1, j)]))
      (gen_counit_mem_cells lam [(-1, j), (-1, i), (1, j)] i [(-1, j)]))
      (gen_counit_mem_cells lam [(-1, j), (-1, i)] j [])
  have e₂ := mul_mem_cells (mul_mem_cells (mul_mem_cells (mul_mem_cells
      (gen_lunit_mem_cells (k := k) (α := glRoot m) lam [(-1, i), (-1, j)] i [])
      (gen_lunit_mem_cells lam [(-1, i), (-1, j), (1, i)] j [(-1, i)]))
      (gen_cross_mem_cells lam [(-1, i), (-1, j)] i j [(-1, j), (-1, i)]))
      (gen_lcounit_mem_cells lam [(-1, i)] j [(1, i), (-1, j), (-1, i)]))
      (gen_lcounit_mem_cells lam [] i [(-1, j), (-1, i)])
  refine sameDiagram_of_mem (Submodule.smul_mem _ _ e₁) (Submodule.smul_mem _ _ e₂) ?_
  rw [← smul_sub]
  exact Submodule.smul_mem _ _ (KacMoody.Sanity.extendedRel_mem_ideal
    (fun _ _ _ => Set.subset_union_right) (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, rfl, rfl, rfl⟩)))))

/-- The sideways crossing `E_i F_j ⇒ F_j E_i` made with the generators of Queffelec and Rose. -/
def sidewaysRight (k : Type u) [CommRing k] (lam : Fin m → ℤ) (i j : Fin (m - 1)) : GlCell k m :=
  placedGenerator k lam [] (Gen.unit j) [(1, i), (-1, j)] *
    placedGenerator k lam [(-1, j)] (Gen.cross j i) [(-1, j)] *
    placedGenerator k lam [(-1, j), (1, i)] (Gen.counit j) []

/-- The sideways crossing `F_j E_i ⇒ E_i F_j` made with the generators of Queffelec and Rose. -/
def sidewaysLeft (k : Type u) [CommRing k] (lam : Fin m → ℤ) (i j : Fin (m - 1)) : GlCell k m :=
  placedGenerator k lam [(-1, j), (1, i)] (Gen.lunit j) [] *
    placedGenerator k lam [(-1, j)] (Gen.cross i j) [(-1, j)] *
    placedGenerator k lam [] (Gen.lcounit j) [(1, i), (-1, j)]

/-- The first is the sideways crossing of the presentation. -/
theorem sidewaysRight_eq (lam : Fin m → ℤ) (i j : Fin (m - 1)) :
    sidewaysRight k lam i j = sigma k (glRoot m) lam i j := by
  simp only [sidewaysRight, sigma, placedGenerator_values _ _ _ j i]

/-- The second is `t_ji` times that of the presentation. -/
theorem sidewaysLeft_eq (lam : Fin m → ℤ) (i j : Fin (m - 1)) :
    sidewaysLeft k lam i j = (glScalar k m j i : k) • sigma' k (glRoot m) lam i j := by
  simp only [sidewaysLeft, sigma', placedGenerator_values _ _ _ i j,
    placedGenerator_values _ _ _ j i, wordAct_nil, wordAct_cons, glBubble_act, glScalar_self,
    one_zpow, one_mul, smul_mul_assoc, mul_smul_comm, smul_smul, ← Units.val_mul]
  congr 2
  simp [mul_assoc]

/-- The first leads from `E_i F_j` to `F_j E_i`. -/
theorem sidewaysRight_mem (lam : Fin m → ℤ) (i j : Fin (m - 1)) :
    sidewaysRight k lam i j ∈ glCells k lam [(1, i), (-1, j)] [(-1, j), (1, i)] := by
  rw [sidewaysRight_eq]
  exact KacMoody.sigma_mem_cells lam i j

/-- The second leads from `F_j E_i` to `E_i F_j`. -/
theorem sidewaysLeft_mem (lam : Fin m → ℤ) (i j : Fin (m - 1)) :
    sidewaysLeft k lam i j ∈ glCells k lam [(-1, j), (1, i)] [(1, i), (-1, j)] := by
  rw [sidewaysLeft_eq]
  exact Submodule.smul_mem _ _ (sigma'_mem_cells lam i j)

/-- The mixed relations: for `i ≠ j` strands `E_i` and `F_j` that cross twice are `t_ji` times the
identity, and so are `F_j` and `E_i`. -/
theorem sourceGenerator_mixed (lam : Fin m → ℤ) {i j : Fin (m - 1)} (hij : i ≠ j) :
    SameDiagram lam [(1, i), (-1, j)] [(1, i), (-1, j)]
        (sidewaysRight k lam i j * sidewaysLeft k lam i j) ((glScalar k m j i : k) • 1) ∧
      SameDiagram lam [(-1, j), (1, i)] [(-1, j), (1, i)]
        (sidewaysLeft k lam i j * sidewaysRight k lam i j) ((glScalar k m j i : k) • 1) := by
  have h₁ := mul_mem_cells (sidewaysRight_mem (k := k) lam i j) (sidewaysLeft_mem lam i j)
  have h₂ := mul_mem_cells (sidewaysLeft_mem (k := k) lam i j) (sidewaysRight_mem lam i j)
  refine ⟨sameDiagram_of_mem h₁ (Submodule.smul_mem _ _ (one_mem_cells _ _)) ?_,
    sameDiagram_of_mem h₂ (Submodule.smul_mem _ _ (one_mem_cells _ _)) ?_⟩ <;>
  · simp only [sidewaysRight_eq, sidewaysLeft_eq, mul_smul_comm, smul_mul_assoc, ← smul_sub]
    refine Submodule.smul_mem _ _ (KacMoody.Sanity.extendedRel_mem_ideal
      (fun _ _ _ => Set.subset_union_right) ?_)
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_)))))))
    first
    | exact Or.inl ⟨i, j, hij, rfl, rfl, rfl⟩
    | exact Or.inr (Or.inl ⟨i, j, hij, rfl, rfl, rfl⟩)

/-- The clockwise bubble with `r` dots made with the generators of Queffelec and Rose. -/
def clockwise (k : Type u) [CommRing k] (lam : Fin m → ℤ) (i : Fin (m - 1)) (r : ℕ) : GlCell k m :=
  placedGenerator k lam [] (Gen.lunit i) [] * placedGenerator k lam [] (Gen.dot i) [(-1, i)] ^ r *
    placedGenerator k lam [] (Gen.counit i) []

/-- The counterclockwise bubble with `r` dots made with the generators of Queffelec and Rose. -/
def counterclockwise (k : Type u) [CommRing k] (lam : Fin m → ℤ) (i : Fin (m - 1)) (r : ℕ) :
    GlCell k m :=
  placedGenerator k lam [] (Gen.unit i) [] * placedGenerator k lam [(-1, i)] (Gen.dot i) [] ^ r *
    placedGenerator k lam [] (Gen.lcounit i) []

/-- It is the clockwise bubble of the presentation divided by the sign `glBubble`. -/
theorem clockwise_eq (lam : Fin m → ℤ) (i : Fin (m - 1)) (r : ℕ) :
    clockwise k lam i r =
      (((glBubble k m lam i)⁻¹ : kˣ) : k) • bubbleCW k (glRoot m) lam i r := by
  simp only [clockwise, bubbleCW, placedGenerator_values _ _ _ i i, wordAct_nil, smul_mul_assoc]

/-- It is the counterclockwise bubble of the presentation times the sign `glBubble`. -/
theorem counterclockwise_eq (lam : Fin m → ℤ) (i : Fin (m - 1)) (r : ℕ) :
    counterclockwise k lam i r = (glBubble k m lam i : k) • bubbleCCW k (glRoot m) lam i r := by
  simp only [counterclockwise, bubbleCCW, placedGenerator_values _ _ _ i i, wordAct_nil,
    mul_smul_comm]

/-- The fake bubbles that belong to the bubbles `q`, where `q j` has degree `2 j`: that of degree
`0` is the identity, and that of degree `2 j` is minus the sum of the products of a fake bubble of
degree `2 a` with `q (j - a)` over `a < j`. -/
def fakeBubble {B : Type*} [Ring B] (q : ℕ → B) : ℕ → B
  | 0 => 1
  | j + 1 => -∑ a : Fin (j + 1), fakeBubble q a * q (j + 1 - a)

/-- The fake bubbles of the presentation are these, up to the value of the bubble of degree
zero. -/
theorem invSeries_eq_smul_fakeBubble {B : Type*} [Ring B] [Algebra k B] (c : k) (q : ℕ → B)
    (n a : ℕ) (ha : a < n) : invSeries k c q n a = c • fakeBubble (fun j => c • q j) a := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    rw [invSeries_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 ha with h | rfl
    · rw [Function.update_of_ne h.ne, ih a h]
    · rw [Function.update_self]
      rcases a with _ | a
      · simp [fakeBubble, Algebra.algebraMap_eq_smul_one]
      · rw [if_neg (Nat.succ_ne_zero a), fakeBubble, smul_neg, Fin.sum_univ_eq_sum_range
          (fun b => fakeBubble (fun j => c • q j) b * (c • q (a + 1 - b)))]
        refine congrArg (fun x => -(c • x)) (Finset.sum_congr rfl fun b hb => ?_)
        rw [ih b (Finset.mem_range.1 hb), smul_mul_assoc, mul_smul_comm]

/-- The extended `sl₂` relations for `λ_i = r ≥ 0`: the identity of `E_i F_i` is minus the double
sideways crossing plus the cups and caps with `f₁` and `f₃` dots around the counterclockwise fake
bubble of degree `2 f₂`, over `f₁ + f₂ + f₃ = r - 1`; that of `F_i E_i` is minus the double
crossing. -/
theorem sourceGenerator_extended (lam : Fin m → ℤ) (i : Fin (m - 1)) (r : ℕ)
    (hr : (QuantumGroup.ReductiveDatum.gl m).coroot i lam = r) :
    let S := placedGenerator k lam
    SameDiagram lam [(1, i), (-1, i)] [(1, i), (-1, i)] 1
        (-(sidewaysRight k lam i i * sidewaysLeft k lam i i) +
          ∑ f₁ ∈ Finset.range r, ∑ f₂ ∈ Finset.range (r - f₁),
            S [] (Gen.dot i) [(-1, i)] ^ f₁ * S [] (Gen.counit i) [] *
              fakeBubble (fun j => clockwise k lam i (r - 1 + j)) f₂ *
              S [] (Gen.lunit i) [] * S [] (Gen.dot i) [(-1, i)] ^ (r - 1 - f₁ - f₂)) ∧
      SameDiagram lam [(-1, i), (1, i)] [(-1, i), (1, i)] 1
        (-(sidewaysLeft k lam i i * sidewaysRight k lam i i)) := by
  intro S
  have hS := placedGenerator_values (k := k) (m := m)
  simp only [sidewaysRight_eq, sidewaysLeft_eq, glScalar_self, Units.val_one, one_smul, S,
    hS _ _ _ i i, wordAct_nil]
  have hs := mul_mem_cells (KacMoody.sigma_mem_cells (k := k) (α := glRoot m) (regEx := leftReg)
    (domEx := leftDom) (codEx := leftCod) lam i i) (sigma'_mem_cells lam i i)
  have hs' := mul_mem_cells (sigma'_mem_cells lam i i) (KacMoody.sigma_mem_cells (k := k)
    (α := glRoot m) (regEx := leftReg) (domEx := leftDom) (codEx := leftCod) lam i i)
  have hn : ((QuantumGroup.ReductiveDatum.gl m).coroot i lam).toNat = r := by omega
  have hn' : (-(QuantumGroup.ReductiveDatum.gl m).coroot i lam).toNat = 0 := by rw [hr]; omega
  have hf : ∀ f₁ ∈ Finset.range r, ∀ f₂ ∈ Finset.range (r - f₁),
      gen k (glRoot m) lam [] (Gen.dot i) [(-1, i)] ^ f₁ *
              gen k (glRoot m) lam [] (Gen.counit i) [] *
              fakeBubble (fun j => clockwise k lam i (r - 1 + j)) f₂ *
              ((((glBubble k m lam i)⁻¹ : kˣ) : k) • gen k (glRoot m) lam [] (Gen.lunit i) []) *
            gen k (glRoot m) lam [] (Gen.dot i) [(-1, i)] ^ (r - 1 - f₁ - f₂) =
        gen k (glRoot m) lam [] (Gen.dot i) [(-1, i)] ^ f₁ *
              gen k (glRoot m) lam [] (Gen.counit i) [] *
              ccwBubble k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glBubble k m) lam
                i f₂ *
              gen k (glRoot m) lam [] (Gen.lunit i) [] *
            gen k (glRoot m) lam [] (Gen.dot i) [(-1, i)] ^ (r - 1 - f₁ - f₂) := by
    intro f₁ h₁ f₂ h₂
    have h₁ := Finset.mem_range.1 h₁
    have h₂ := Finset.mem_range.1 h₂
    have e : (fun j => clockwise k lam i (r - 1 + j)) = fun j : ℕ =>
        (((glBubble k m lam i)⁻¹ : kˣ) : k) • bubbleCW k (glRoot m) lam i
          ((QuantumGroup.ReductiveDatum.gl m).coroot i lam - 1 + j).toNat := by
      funext j
      rw [clockwise_eq, hr, show ((r : ℤ) - 1 + j).toNat = r - 1 + j by omega]
    rw [ccwBubble, if_neg (by omega), invSeries_eq_smul_fakeBubble _ _ _ _ (Nat.lt_succ_self _),
      ← e]
    simp only [mul_smul_comm, smul_mul_assoc]
  rw [Finset.sum_congr rfl fun f₁ h₁ => Finset.sum_congr rfl (hf f₁ h₁)]
  constructor
  · refine sameDiagram_of_extendedRel (one_mem_cells _ _) ?_ ?_
    · refine Submodule.add_mem _ (Submodule.neg_mem _ hs) (Submodule.sum_mem _ fun f₁ _ =>
        Submodule.sum_mem _ fun f₂ _ => ?_)
      exact mul_mem_cells (mul_mem_cells (mul_mem_cells (mul_mem_cells
        (pow_mem_cells (gen_dot_mem_cells lam [] i [(-1, i)]) _) (gen_counit_mem_cells lam [] i []))
        (ccwBubble_mem_cells _ _ lam i f₂)) (gen_lunit_mem_cells lam [] i []))
        (pow_mem_cells (gen_dot_mem_cells lam [] i [(-1, i)]) _)
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, ?_⟩))))))))))))
      rw [hn]
      abel
  · refine sameDiagram_of_extendedRel (one_mem_cells _ _) (Submodule.neg_mem _ hs') ?_
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr ⟨i, rfl, rfl, ?_⟩))))))))))))
    rw [hn']
    simp

/-- The extended `sl₂` relations for `λ_i = -r ≤ 0`: the identity of `F_i E_i` is minus the double
sideways crossing plus the cups and caps with `g₁` and `g₃` dots around the clockwise fake bubble of
degree `2 g₂`, over `g₁ + g₂ + g₃ = r - 1`; that of `E_i F_i` is minus the double crossing. -/
theorem sourceGenerator_extended_neg (lam : Fin m → ℤ) (i : Fin (m - 1)) (r : ℕ)
    (hr : (QuantumGroup.ReductiveDatum.gl m).coroot i lam = -r) :
    let S := placedGenerator k lam
    SameDiagram lam [(-1, i), (1, i)] [(-1, i), (1, i)] 1
        (-(sidewaysLeft k lam i i * sidewaysRight k lam i i) +
          ∑ g₁ ∈ Finset.range r, ∑ g₂ ∈ Finset.range (r - g₁),
            S [(-1, i)] (Gen.dot i) [] ^ g₁ * S [] (Gen.lcounit i) [] *
              fakeBubble (fun j => counterclockwise k lam i (r - 1 + j)) g₂ *
              S [] (Gen.unit i) [] * S [(-1, i)] (Gen.dot i) [] ^ (r - 1 - g₁ - g₂)) ∧
      SameDiagram lam [(1, i), (-1, i)] [(1, i), (-1, i)] 1
        (-(sidewaysRight k lam i i * sidewaysLeft k lam i i)) := by
  intro S
  have hS := placedGenerator_values (k := k) (m := m)
  simp only [sidewaysRight_eq, sidewaysLeft_eq, glScalar_self, Units.val_one, one_smul, S,
    hS _ _ _ i i, wordAct_nil]
  have hs := mul_mem_cells (KacMoody.sigma_mem_cells (k := k) (α := glRoot m) (regEx := leftReg)
    (domEx := leftDom) (codEx := leftCod) lam i i) (sigma'_mem_cells lam i i)
  have hs' := mul_mem_cells (sigma'_mem_cells lam i i) (KacMoody.sigma_mem_cells (k := k)
    (α := glRoot m) (regEx := leftReg) (domEx := leftDom) (codEx := leftCod) lam i i)
  have hn : ((QuantumGroup.ReductiveDatum.gl m).coroot i lam).toNat = 0 := by rw [hr]; omega
  have hn' : (-(QuantumGroup.ReductiveDatum.gl m).coroot i lam).toNat = r := by rw [hr]; omega
  have hf : ∀ g₁ ∈ Finset.range r, ∀ g₂ ∈ Finset.range (r - g₁),
      gen k (glRoot m) lam [(-1, i)] (Gen.dot i) [] ^ g₁ *
              ((glBubble k m lam i : k) • gen k (glRoot m) lam [] (Gen.lcounit i) []) *
              fakeBubble (fun j => counterclockwise k lam i (r - 1 + j)) g₂ *
              gen k (glRoot m) lam [] (Gen.unit i) [] *
            gen k (glRoot m) lam [(-1, i)] (Gen.dot i) [] ^ (r - 1 - g₁ - g₂) =
        gen k (glRoot m) lam [(-1, i)] (Gen.dot i) [] ^ g₁ *
              gen k (glRoot m) lam [] (Gen.lcounit i) [] *
              cwBubble k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glBubble k m) lam
                i g₂ *
              gen k (glRoot m) lam [] (Gen.unit i) [] *
            gen k (glRoot m) lam [(-1, i)] (Gen.dot i) [] ^ (r - 1 - g₁ - g₂) := by
    intro g₁ h₁ g₂ h₂
    have h₁ := Finset.mem_range.1 h₁
    have h₂ := Finset.mem_range.1 h₂
    have e : (fun j => counterclockwise k lam i (r - 1 + j)) = fun j : ℕ =>
        (glBubble k m lam i : k) • bubbleCCW k (glRoot m) lam i
          (-(QuantumGroup.ReductiveDatum.gl m).coroot i lam - 1 + j).toNat := by
      funext j
      rw [counterclockwise_eq, hr, show (-(-(r : ℤ)) - 1 + j).toNat = r - 1 + j by omega]
    rw [cwBubble, if_neg (by omega), invSeries_eq_smul_fakeBubble _ _ _ _ (Nat.lt_succ_self _),
      ← e]
    simp only [mul_smul_comm, smul_mul_assoc]
  rw [Finset.sum_congr rfl fun g₁ h₁ => Finset.sum_congr rfl (hf g₁ h₁)]
  constructor
  · refine sameDiagram_of_extendedRel (one_mem_cells _ _) ?_ ?_
    · refine Submodule.add_mem _ (Submodule.neg_mem _ hs') (Submodule.sum_mem _ fun g₁ _ =>
        Submodule.sum_mem _ fun g₂ _ => ?_)
      exact mul_mem_cells (mul_mem_cells (mul_mem_cells (mul_mem_cells
        (pow_mem_cells (gen_dot_mem_cells lam [(-1, i)] i []) _)
        (gen_lcounit_mem_cells lam [] i []))
        (cwBubble_mem_cells _ _ lam i g₂)) (gen_unit_mem_cells lam [] i []))
        (pow_mem_cells (gen_dot_mem_cells lam [(-1, i)] i []) _)
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr ⟨i, rfl, rfl, ?_⟩))))))))))))
      rw [hn']
      abel
  · refine sameDiagram_of_extendedRel (one_mem_cells _ _) (Submodule.neg_mem _ hs) ?_
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, ?_⟩))))))))))))
    rw [hn]
    simp

/-- The 2-morphism of a difference. -/
theorem glDiagram_sub {a b : CategorifiedGl.Diagrams k m} {f g : a ⟶ b} {γ δ : GlCell k m}
    (hγ : γ ∈ glCells k a.as f.1 g.1) (hδ : δ ∈ glCells k a.as f.1 g.1) :
    glDiagram f g (γ - δ) = glDiagram f g γ - glDiagram f g δ := by
  rw [show glDiagram f g γ = cell f g γ hγ from dif_pos hγ,
    show glDiagram f g δ = cell f g δ hδ from dif_pos hδ]
  exact (dif_pos (sub_mem hγ hδ)).trans (cell_sub hγ hδ)

/-- The ideal that Queffelec and Rose divide out to obtain the categorified `q`-Schur algebra: sums
of 2-morphisms that factor through a word which meets a weight with a negative entry. -/
def negativeWeights {a b : CategorifiedGl.Diagrams k m} (f g : a ⟶ b) : AddSubgroup (f ⟶ g) :=
  AddSubgroup.closure {θ | ∃ (e : a ⟶ b) (η : f ⟶ e) (ζ : e ⟶ g)
    (u v : List (Letter (Fin (m - 1)))), e.1 = u ++ v ∧
      (∃ x, wordAct (act (glRoot m)) v a.as x < 0) ∧ η ≫ ζ = θ}

/-- A product of diagrams through a word that meets a weight with a negative entry. -/
theorem glDiagram_mul_mem_negativeWeights {lam : Fin m → ℤ} {w w' : List (Letter (Fin (m - 1)))}
    (hw : wordAct (act (glRoot m)) w lam = lam) (hw' : wordAct (act (glRoot m)) w' lam = lam)
    {γ δ : GlCell k m} (hγ : γ ∈ glCells k lam w w') (hδ : δ ∈ glCells k lam w' w)
    {u v : List (Letter (Fin (m - 1)))} {x : Fin m} (e : w' = u ++ v)
    (hx : wordAct (act (glRoot m)) v lam x < 0) :
    glDiagram (wordHom k w hw) (wordHom k w hw) (γ * δ) ∈
      negativeWeights (wordHom k w hw) (wordHom k w hw) :=
  AddSubgroup.subset_closure ⟨wordHom k w' hw', glDiagram _ _ γ, glDiagram _ _ δ, u, v, e, ⟨x, hx⟩,
    glDiagram_comp (f := wordHom k w hw) (g := wordHom k w' hw') (h := wordHom k w hw) hγ hδ⟩

/-- In the categorified `q`-Schur algebra the identity of `F_i E_i` at `[0, 1]` is the cap followed
by the cup. -/
theorem glDiagram_qSchur {lam : Fin m → ℤ} {i : Fin (m - 1)} (h₀ : lam (leftUpright i) = 0)
    (h₁ : lam (rightUpright i) = 1)
    (h : wordAct (act (glRoot m)) [((-1 : ℤˣ), i), (1, i)] lam = lam) :
    let f := wordHom k _ h
    𝟙 f - glDiagram f f (placedGenerator k lam [] (Gen.lcounit i) [] *
      placedGenerator k lam [] (Gen.unit i) []) ∈ negativeWeights f f := by
  intro f
  have hc : (QuantumGroup.ReductiveDatum.gl m).coroot i lam =
      lam (leftUpright i) - lam (rightUpright i) := by
    simp [QuantumGroup.ReductiveDatum.gl, leftUpright, rightUpright]
  have e := (sourceGenerator_extended_neg (k := k) lam i 1 (by rw [hc, h₀, h₁]; rfl)).1.2.2 lam h h
  have hγ : placedGenerator k lam [] (Gen.lcounit i) [] * placedGenerator k lam [] (Gen.unit i) [] ∈
      glCells k lam [(-1, i), (1, i)] [(-1, i), (1, i)] := by
    simp only [placedGenerator_values _ _ _ i i]
    exact mul_mem_cells (Submodule.smul_mem _ _ (gen_lcounit_mem_cells lam [] i []))
      (gen_unit_mem_cells lam [] i [])
  simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_zero, Nat.sub_self, fakeBubble,
    pow_zero, one_mul, mul_one, neg_add_eq_sub, glDiagram_one] at e
  have e₂ := glDiagram_sub (a := U.obj k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot
    (glQ k m) (glBubble k m) lam) (f := f) (g := f) hγ
    (mul_mem_cells (sidewaysLeft_mem lam i i) (sidewaysRight_mem lam i i))
  rw [e, e₂, sub_sub_cancel_left]
  refine neg_mem (glDiagram_mul_mem_negativeWeights h (w' := [(1, i), (-1, i)]) ?_
    (sidewaysLeft_mem lam i i) (sidewaysRight_mem lam i i) (u := [(1, i)]) (v := [(-1, i)])
    (x := leftUpright i) rfl ?_)
  · rw [← h]
    simp [act]
  · have e₃ : wordAct (act (glRoot m)) [((-1 : ℤˣ), i)] lam (leftUpright i) =
        lam (leftUpright i) - 1 := by
      simp [act, glRoot, QuantumGroup.ReductiveDatum.gl, leftUpright, Fin.ext_iff, sub_eq_add_neg]
    omega

/-- In the categorified `q`-Schur algebra the identity of `E_i F_i` at `[1, 0]` is the cap followed
by the cup. -/
theorem glDiagram_qSchur' {lam : Fin m → ℤ} {i : Fin (m - 1)} (h₀ : lam (leftUpright i) = 1)
    (h₁ : lam (rightUpright i) = 0)
    (h : wordAct (act (glRoot m)) [((1 : ℤˣ), i), (-1, i)] lam = lam) :
    let f := wordHom k _ h
    𝟙 f - glDiagram f f (placedGenerator k lam [] (Gen.counit i) [] *
      placedGenerator k lam [] (Gen.lunit i) []) ∈ negativeWeights f f := by
  intro f
  have hc : (QuantumGroup.ReductiveDatum.gl m).coroot i lam =
      lam (leftUpright i) - lam (rightUpright i) := by
    simp [QuantumGroup.ReductiveDatum.gl, leftUpright, rightUpright]
  have e := (sourceGenerator_extended (k := k) lam i 1 (by rw [hc, h₀, h₁]; rfl)).1.2.2 lam h h
  have hγ : placedGenerator k lam [] (Gen.counit i) [] * placedGenerator k lam [] (Gen.lunit i) [] ∈
      glCells k lam [(1, i), (-1, i)] [(1, i), (-1, i)] := by
    simp only [placedGenerator_values _ _ _ i i]
    exact mul_mem_cells (gen_counit_mem_cells lam [] i [])
      (Submodule.smul_mem _ _ (gen_lunit_mem_cells lam [] i []))
  simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_zero, Nat.sub_self, fakeBubble,
    pow_zero, one_mul, mul_one, neg_add_eq_sub, glDiagram_one] at e
  have e₂ := glDiagram_sub (a := U.obj k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot
    (glQ k m) (glBubble k m) lam) (f := f) (g := f) hγ
    (mul_mem_cells (sidewaysRight_mem lam i i) (sidewaysLeft_mem lam i i))
  rw [e, e₂, sub_sub_cancel_left]
  refine neg_mem (glDiagram_mul_mem_negativeWeights h (w' := [(-1, i), (1, i)]) ?_
    (sidewaysRight_mem lam i i) (sidewaysLeft_mem lam i i) (u := [(-1, i)]) (v := [(1, i)])
    (x := rightUpright i) rfl ?_)
  · rw [← h]
    simp [act]
  · have e₃ : wordAct (act (glRoot m)) [((1 : ℤˣ), i)] lam (rightUpright i) =
        lam (rightUpright i) - 1 := by
      simp [act, glRoot, QuantumGroup.ReductiveDatum.gl, rightUpright, Fin.ext_iff, sub_eq_add_neg]
    omega

/-- The ideal is proper: in the vector representation of `gl_2` the identity of `F E` at `[0, 1]` is
not zero, while 2-morphisms through negative weights are. -/
theorem id_notMem_negativeWeights (k : Type) [CommRing k] [Nontrivial k]
    (h : wordAct (act (glRoot 2)) [((-1 : ℤˣ), (0 : Fin (2 - 1))), (1, 0)] ![(0 : ℤ), 1] =
      ![(0 : ℤ), 1]) :
    𝟙 (wordHom k _ h) ∉ negativeWeights (wordHom k _ h) (wordHom k _ h) := by
  intro hmem
  have hs : Supported (act GlTwoModel.root) GlTwoModel.support ![0, 1] [(-1, 0), (1, 0)] :=
    ⟨Or.inr ⟨rfl, rfl⟩, GlTwoModel.supported_E⟩
  let ψ := character (GlTwoModel.charHom_rel (0 : k)) (a := PresentedBicategory.mk ![0, 1])
    (b := PresentedBicategory.mk ![0, 1]) (homMk [(-1, 0), (1, 0)] h) (homMk [(-1, 0), (1, 0)] h)
  let χ : (wordHom k _ h ⟶ wordHom k _ h) → k := ψ
  have h₁ : ∀ η ζ, χ (η + ζ) = χ η + χ ζ := ψ.map_add
  have hχ : negativeWeights (wordHom k _ h) (wordHom k _ h) ≤
      (AddMonoidHom.mk' χ h₁).ker := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨e, η, ζ, u, v, he, ⟨x, hx⟩, rfl⟩
    refine (character_comp (GlTwoModel.charHom_rel (0 : k)) η ζ).trans ((congrArg (· * _)
      (character_eq_zero (GlTwoModel.charHom_rel (0 : k)) (fun hn => ?_) η)).trans (zero_mul _))
    have hv := (he ▸ hn.2 : Supported (act GlTwoModel.root) GlTwoModel.support ![0, 1] (u ++ v))
    have hx' : wordAct (act GlTwoModel.root) v ![0, 1] x < 0 := hx
    rcases (supported_append.1 hv).1.wordAct_mem with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ <;>
      fin_cases x <;> simp_all
  exact one_ne_zero ((character_id (GlTwoModel.charHom_rel (0 : k)) (f := wordHom k _ h)
    hs).symm.trans (hχ hmem))

/-- Combinations of diagrams with the same 2-morphism have the same matrices. -/
theorem glMatrix_congr {lam mu : Fin m → ℤ} {x y : List (Letter (Fin (m - 1)))}
    (hx : wordAct (act (glRoot m)) x lam = mu) (hy : wordAct (act (glRoot m)) y lam = mu)
    {γ δ : GlCell k m}
    (h : glDiagram (wordHom k x hx) (wordHom k y hy) γ =
      glDiagram (wordHom k x hx) (wordHom k y hy) δ)
    (s t : ℤ) :
    glMatrix γ (glWord k x lam mu hx s) (glWord k y lam mu hy t) =
      glMatrix δ (glWord k x lam mu hx s) (glWord k y lam mu hy t) := by
  funext p q
  have e : glDiagram ((glWord k x lam mu hx s).X p).1 ((glWord k y lam mu hy t).X q).1 γ =
    glDiagram ((glWord k x lam mu hx s).X p).1 ((glWord k y lam mu hy t).X q).1 δ := h
  unfold glMatrix
  generalize glDiagram ((glWord k x lam mu hx s).X p).1 ((glWord k y lam mu hy t).X q).1 γ = z at e
  subst e
  rfl

/-- In the graded 2-category: the cup `1 ⇒ E_i F_i`, `λ_i - 1` dots on `E_i` and the cap
`E_i F_i ⇒ 1` of Queffelec and Rose compose to the identity of `1_λ`. -/
theorem sourceGenerator_clockwise (i : Fin (m - 1)) (lam : Fin m → ℤ) (r : ℕ)
    (hr : (r : ℤ) = (QuantumGroup.ReductiveDatum.gl m).coroot i lam - 1)
    (h : wordAct (act (glRoot m)) [((1 : ℤˣ), i), (-1, i)] lam = lam) :
    sourceGenerator k (Gen.lunit i lam) lam rfl h 0 r ≫
        glMatrix (placedGenerator k lam [] (Gen.dot i) [(-1, i)] ^ r)
          (glWord k [(1, i), (-1, i)] lam lam h r) (glWord k [(1, i), (-1, i)] lam lam h (-r)) ≫
        sourceGenerator k (Gen.counit i lam) lam h rfl (-r) 0 =
      𝟙 (glWord k [] lam lam rfl 0) := by
  have hS := placedGenerator_values (k := k) (m := m)
  have h₁ : sourceDiagram k (Gen.lunit i lam) ∈ glCells k lam [] [(1, i), (-1, i)] :=
    Submodule.smul_mem _ _ (gen_lunit_mem_cells lam [] i [])
  have h₂ : placedGenerator k lam [] (Gen.dot i) [(-1, i)] ^ r ∈
      glCells k lam [(1, i), (-1, i)] [(1, i), (-1, i)] := by
    rw [(hS _ _ _ i i).1]
    exact pow_mem_cells (gen_dot_mem_cells lam [] i [(-1, i)]) r
  have h₃ : sourceDiagram k (Gen.counit i lam) ∈ glCells k lam [(1, i), (-1, i)] [] :=
    Submodule.smul_mem _ _ (gen_counit_mem_cells lam [] i [])
  have hd : (((QuantumGroup.glCartan m).d i : ℕ) : ℤ) = 1 := rfl
  have d₁ : sourceDiagram k (Gen.lunit i lam) ∈ PreCell.homogeneousPart k (glDegree m) (0 - r) := by
    have e := gen_lunit_mem_homogeneousPart (k := k) (α := glRoot m) (C := QuantumGroup.glCartan m)
      (h := (QuantumGroup.ReductiveDatum.gl m).coroot) lam [] i []
    refine Submodule.smul_mem _ _ (mem_homogeneousPart_of_eq e ?_)
    rw [hd, wordAct_nil]
    omega
  have d₂ : placedGenerator k lam [] (Gen.dot i) [(-1, i)] ^ r ∈
      PreCell.homogeneousPart k (glDegree m) (r - -r) := by
    rw [(hS _ _ _ i i).1]
    have e := pow_mem_homogeneousPart (gen_dot_mem_homogeneousPart (k := k) (α := glRoot m)
      (QuantumGroup.glCartan m) (QuantumGroup.ReductiveDatum.gl m).coroot
      (leftDeg (QuantumGroup.glCartan m) (QuantumGroup.ReductiveDatum.gl m).coroot)
      lam [] i [(-1, i)]) r
    refine mem_homogeneousPart_of_eq e ?_
    rw [hd]
    ring
  have d₃ : sourceDiagram k (Gen.counit i lam) ∈
      PreCell.homogeneousPart k (glDegree m) (-r - 0) := by
    have e := gen_counit_mem_homogeneousPart (k := k) (α := glRoot m)
      (QuantumGroup.glCartan m) (QuantumGroup.ReductiveDatum.gl m).coroot
      (leftDeg (QuantumGroup.glCartan m) (QuantumGroup.ReductiveDatum.gl m).coroot) lam [] i []
    refine Submodule.smul_mem _ _ (mem_homogeneousPart_of_eq e ?_)
    rw [hd, wordAct_nil]
    omega
  refine (congrArg (_ ≫ ·) (glMatrix_comp h h rfl h₂ d₂ h₃ d₃)).trans ?_
  have d₂₃ := mul_mem_homogeneousPart d₂ d₃
  rw [sub_add_sub_cancel] at d₂₃
  refine (glMatrix_comp rfl h rfl h₁ d₁ (mul_mem_cells h₂ h₃) d₂₃).trans ?_
  refine (glMatrix_congr rfl rfl ?_ 0 0).trans (glMatrix_one (k := k) (x := []) (s := 0) rfl)
  have e := sourceGenerator_bubbleCW (k := k) i lam r hr
  rw [← mul_assoc, (hS _ _ _ i i).1]
  exact e.trans (glDiagram_one _).symm

/-- In the graded 2-category: the cup `1 ⇒ F_i E_i`, `-λ_i - 1` dots on `E_i` and the cap
`F_i E_i ⇒ 1` of Queffelec and Rose compose to the identity of `1_λ`. -/
theorem sourceGenerator_counterclockwise (i : Fin (m - 1)) (lam : Fin m → ℤ) (r : ℕ)
    (hr : (r : ℤ) = -(QuantumGroup.ReductiveDatum.gl m).coroot i lam - 1)
    (h : wordAct (act (glRoot m)) [((-1 : ℤˣ), i), (1, i)] lam = lam) :
    sourceGenerator k (Gen.unit i lam) lam rfl h 0 r ≫
        glMatrix (placedGenerator k lam [(-1, i)] (Gen.dot i) [] ^ r)
          (glWord k [(-1, i), (1, i)] lam lam h r) (glWord k [(-1, i), (1, i)] lam lam h (-r)) ≫
        sourceGenerator k (Gen.lcounit i lam) lam h rfl (-r) 0 =
      𝟙 (glWord k [] lam lam rfl 0) := by
  have hS := placedGenerator_values (k := k) (m := m)
  have h₁ : sourceDiagram k (Gen.unit i lam) ∈ glCells k lam [] [(-1, i), (1, i)] :=
    Submodule.smul_mem _ _ (gen_unit_mem_cells lam [] i [])
  have h₂ : placedGenerator k lam [(-1, i)] (Gen.dot i) [] ^ r ∈
      glCells k lam [(-1, i), (1, i)] [(-1, i), (1, i)] := by
    rw [(hS _ _ _ i i).1]
    exact pow_mem_cells (gen_dot_mem_cells lam [(-1, i)] i []) r
  have h₃ : sourceDiagram k (Gen.lcounit i lam) ∈ glCells k lam [(-1, i), (1, i)] [] :=
    Submodule.smul_mem _ _ (gen_lcounit_mem_cells lam [] i [])
  have hd : (((QuantumGroup.glCartan m).d i : ℕ) : ℤ) = 1 := rfl
  have d₁ : sourceDiagram k (Gen.unit i lam) ∈ PreCell.homogeneousPart k (glDegree m) (0 - r) := by
    have e := gen_unit_mem_homogeneousPart (k := k) (α := glRoot m)
      (QuantumGroup.glCartan m) (QuantumGroup.ReductiveDatum.gl m).coroot
      (leftDeg (QuantumGroup.glCartan m) (QuantumGroup.ReductiveDatum.gl m).coroot) lam [] i []
    refine Submodule.smul_mem _ _ (mem_homogeneousPart_of_eq e ?_)
    rw [hd, wordAct_nil]
    omega
  have d₂ : placedGenerator k lam [(-1, i)] (Gen.dot i) [] ^ r ∈
      PreCell.homogeneousPart k (glDegree m) (r - -r) := by
    rw [(hS _ _ _ i i).1]
    have e := pow_mem_homogeneousPart (gen_dot_mem_homogeneousPart (k := k) (α := glRoot m)
      (QuantumGroup.glCartan m) (QuantumGroup.ReductiveDatum.gl m).coroot
      (leftDeg (QuantumGroup.glCartan m) (QuantumGroup.ReductiveDatum.gl m).coroot)
      lam [(-1, i)] i []) r
    refine mem_homogeneousPart_of_eq e ?_
    rw [hd]
    ring
  have d₃ : sourceDiagram k (Gen.lcounit i lam) ∈
      PreCell.homogeneousPart k (glDegree m) (-r - 0) := by
    have e := gen_lcounit_mem_homogeneousPart (k := k) (α := glRoot m)
      (C := QuantumGroup.glCartan m) (h := (QuantumGroup.ReductiveDatum.gl m).coroot) lam [] i []
    refine Submodule.smul_mem _ _ (mem_homogeneousPart_of_eq e ?_)
    rw [hd, wordAct_nil]
    omega
  refine (congrArg (_ ≫ ·) (glMatrix_comp h h rfl h₂ d₂ h₃ d₃)).trans ?_
  have d₂₃ := mul_mem_homogeneousPart d₂ d₃
  rw [sub_add_sub_cancel] at d₂₃
  refine (glMatrix_comp rfl h rfl h₁ d₁ (mul_mem_cells h₂ h₃) d₂₃).trans ?_
  refine (glMatrix_congr rfl rfl ?_ 0 0).trans (glMatrix_one (k := k) (x := []) (s := 0) rfl)
  have e := sourceGenerator_bubbleCCW (k := k) i lam r hr
  rw [← mul_assoc, (hS _ _ _ i i).1]
  exact e.trans (glDiagram_one _).symm

/-! ### Graded 2-functors and foamation 2-functors -/

variable {Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k n)}

attribute [local instance] Shifted.formalSumsHomShift

/-- A word with shift `t` is the word without shift, shifted by `t`. -/
theorem glWord_shift (w : List (Letter (Fin (m - 1)))) (lam mu : Fin m → ℤ)
    (hw : wordAct (act (glRoot m)) w lam = mu) (t : ℤ) :
    glWord k w lam mu hw t = (glWord k w lam mu hw 0)⟦t⟧ :=
  congrArg (Mat_.mk PUnit) (funext fun _ => Prod.ext rfl (zero_add t).symm)

/-- The constant 2-functor at the empty sequence sends zero to an identity, so it is not a graded
2-functor. -/
theorem not_isGradedTwoFunctor_constant (m n : ℕ) :
    ¬ IsGradedTwoFunctor (constantFunctor (CategorifiedGl ℚ m) (NFoam ℚ n)
      (foamObj ℚ n (0 : Fin m → ℤ))) := fun h => by
  let c : NFoam ℚ n := foamObj ℚ n (0 : Fin m → ℤ)
  let F := glWord ℚ [] (0 : Fin m → ℤ) 0 rfl 0
  have hc : eraseObject (FoamTwoCategory.label (underObj c)) = some [] := by
    simp [c, foamObj, IsBounded, eraseObject, eraseZeros]
    exact ⟨_, rfl, by simp⟩
  have := h.additive (glWeight ℚ 0) (glWeight ℚ 0)
  have e := ((constantFunctor (CategorifiedGl ℚ m) (NFoam ℚ n) c).mapFunctor _ _).map_zero F F
  have e' : (𝟙 (𝟙 (underObj c))) = 0 :=
    (oneSum_id_apply (a := c) (b := c) (Shifted.Hom.mk (𝟙 (underObj c)) 0)
      PUnit.unit PUnit.unit).symm.trans
        (congrArg Subtype.val (congrFun (congrFun e PUnit.unit) PUnit.unit))
  exact NFoamDiagrams.id_ne_zero (𝟙 (underObj c)) (hc.trans_ne (Option.some_ne_none _)) e'

/-- The 2-functor of `gl_0` that acts on the scalars by `σ` and on the shifts by `τ` is graded
exactly if both are identities: the scalars may not be conjugated, nor the shifts forgotten or
reversed. -/
theorem isGradedTwoFunctor_scalarFunctor_iff {k : Type u} [Field k] [CharZero k] (n : ℕ)
    (σ : k →+* k) (τ : ℤ →+ ℤ) :
    IsGradedTwoFunctor (scalarFunctor n σ τ) ↔ σ = RingHom.id k ∧ τ = AddMonoidHom.id ℤ := by
  constructor
  · intro h
    obtain ⟨c, -⟩ := h.commShift
    exact ⟨scalarFunctor_eq_id_of_linear h.map₂_linear,
      scalarFunctor_eq_id_of_shift fun t => ⟨((c _ _).commShiftIso t).app _⟩⟩
  · rintro ⟨rfl, rfl⟩
    obtain ⟨c, h, h'⟩ := scalarFunctor_commShift n (RingHom.id k) rfl
    exact ⟨fun r η θ ψ e p q => scalarFunctor_semilinear n _ _ r η θ ψ e p q,
      scalarFunctor_additive n _ _, c, fun a b d F G t => h a b d F G t _ _,
      fun a b d F G t => h' a b d F G t _ _⟩

/-- The 2-functor of `gl_0` that changes the shifts by `τ` has a decategorification exactly if `τ`
is the identity: multiplication by `q⁻¹` goes to the shift by `1`. -/
theorem exists_isDecategorification_scalarFunctor_iff (n : ℕ) (τ : ℤ →+ ℤ) :
    (∃ γ, IsDecategorification (scalarFunctor n (RingHom.id ℚ) τ) γ) ↔ τ = AddMonoidHom.id ℤ := by
  constructor
  · rintro ⟨γ, h⟩
    refine AddMonoidHom.ext fun t => ?_
    let c : NFoam ℚ n := sumsOf (emptySequence ℚ n)
    let W (s : ℤ) : c ⟶ c := Shifted.oneSum (Shifted.Hom.mk (𝟙 (emptySequence ℚ n)) s)
    have hW (s : ℤ) : foamClass (W s) =
        ((QuantumGroup.Udot.indeterminate⁻¹ ^ s : (RatFunc ℚ)ˣ) : RatFunc ℚ) • foamClass (W 0) := by
      rw [← QuantumGroup.UdotOver.laurentEval_T]
      exact (congrArg K0Rat.ofIntegral (sumClass_oneSum_shift _ s)).trans
        (laurentEval_inv_smul_ofIntegral _ _).symm
    have hc : eraseObject (FoamTwoCategory.label (underObj c)) = some [] := by
      simp [c, eraseObject, eraseZeros]
      exact ⟨_, rfl, by simp⟩
    have hv : foamClass (W 0) ≠ 0 := foamClass_oneSum_ne_zero (a := c) (b := c)
      (EmptySequence.character hc (RatFunc ℚ))
      (fun h => id_id_emptySequence_ne_zero ℚ n ((Limits.IsZero.iff_id_eq_zero _).1 h)) 0
    have e (s : ℤ) : ((QuantumGroup.Udot.indeterminate⁻¹ ^ s : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        γ 0 0 (glUdotWord [] 0 0 rfl) = foamClass (W (τ s)) :=
      (map_smul (γ 0 0) _ _).symm.trans
        (h.map_word_shift [] 0 0 rfl s)
    have e₀ := e 0
    rw [zpow_zero, Units.val_one, one_smul, map_zero] at e₀
    have e₁ := e t
    rw [e₀, hW (τ t)] at e₁
    have e₂ := Units.ext (smul_left_injective (RatFunc ℚ) hv e₁)
    rw [inv_zpow, inv_zpow, inv_inj, ← mul_inv_eq_one, ← zpow_neg, ← zpow_add] at e₂
    have := QuantumGroup.ratFuncX_zpow_eq_one _ e₂
    show τ t = t
    omega
  · rintro rfl
    exact (existsUnique_isDecategorification (scalarFunctor_additive n _ _)
      ((isGradedTwoFunctor_scalarFunctor_iff n (RingHom.id ℚ) _).2 ⟨rfl, rfl⟩).map_id_shift).exists

/-- The scalars on the 2-morphisms of the categorified quantum group. -/
abbrev glLinear (a b : CategorifiedGl k m) : Linear k (a ⟶ b) := (CategorifiedGl k m).str.linear a b

/-- The scalars on the 2-morphisms of `nFoam`. -/
abbrev foamLinear (a b : NFoam k n) : Linear k (a ⟶ b) := (NFoam k n).str.linear a b

section

attribute [local instance] glLinear foamLinear

/-- On each category of 1-morphisms a graded 2-functor is a linear functor. -/
theorem isGradedTwoFunctor_linear (h : IsGradedTwoFunctor Φ) (a b : CategorifiedGl k m) :
    (Φ.mapFunctor a b).Linear k := by
  have := h.additive a b
  refine ⟨fun {F G} η r => funext fun p => funext fun q => Subtype.ext ?_⟩
  refine (h.map₂_linear r η 0 (r • η) (fun _ _ => (add_zero _).symm) p q).trans ?_
  have h0 : Φ.map₂ (0 : F ⟶ G) = 0 := (Φ.mapFunctor a b).map_zero F G
  rw [h0]
  exact add_zero _

end

open LocalIdempotentCompletion (inclusion of) in
/-- A graded 2-functor extends to the idempotent completions, that of the categorified quantum group
being `U̇`, and the extension is additive. -/
theorem isGradedTwoFunctor_completion (h : IsGradedTwoFunctor Φ) (a b : CategorifiedGl k m) :
    ((completed Φ).mapFunctor (of a) (of b)).Additive ∧
      Nonempty ((inclusion _).mapFunctor a b ⋙ (completed Φ).mapFunctor (of a) (of b) ≅
        Φ.mapFunctor a b ⋙ (inclusion _).mapFunctor (Φ.obj a) (Φ.obj b)) :=
  ⟨completed_additive (h.additive a b), ⟨completedRestrictIso a b⟩⟩

open LocalIdempotentCompletion (of) in
/-- The extension commutes with shifts. -/
theorem _root_.Supplements.FoamationTest.isGradedTwoFunctor_completion_shift
    (h : IsGradedTwoFunctor Φ) (a b : CategorifiedGl k m) (t : ℤ) :
    Nonempty (LocalIdempotentCompletion.shiftFunctor (of a) (of b) t ⋙
        (completed Φ).mapFunctor (of a) (of b) ≅
      (completed Φ).mapFunctor (of a) (of b) ⋙ LocalIdempotentCompletion.shiftFunctor _ _ t) := by
  obtain ⟨c, -⟩ := h.commShift
  have := c a b
  exact ⟨completedShiftIso t⟩

/-- On split Grothendieck groups a graded 2-functor gives maps that are linear over `ℤ[q, q⁻¹]` and
respect composition. -/
theorem isGradedTwoFunctor_classMap (h : IsGradedTwoFunctor Φ) (a b c : CategorifiedGl k m) :
    (∀ (P : LaurentPolynomial ℤ) (x : SumClasses a b),
      classMap Φ h.additive a b (P • x) = P • classMap Φ h.additive a b x) ∧
    ∀ (x : SumClasses a b) (y : SumClasses b c), classMap Φ h.additive a c (x ≫ y) =
      classMap Φ h.additive a b x ≫ classMap Φ h.additive b c y := by
  refine ⟨classMap_smul h.additive fun a t => ?_, classMap_comp h.additive⟩
  obtain ⟨c, -⟩ := h.commShift
  exact ⟨((c a a).commShiftIso t).app (𝟙 a) ≪≫ (shiftFunctor _ t).mapIso (Φ.mapId a)⟩

/-- Foamation 2-functors and lifts of skew Howe duality exist for every `n` and `m`. -/
theorem exists_isFoamationTwoFunctor (n m : ℕ) :
    ∃ Φ : Pseudofunctor (CategorifiedGl ℚ m) (NFoam ℚ n), IsFoamationTwoFunctor n Φ ∧
      IsGradedTwoFunctor Φ ∧ ∃ S γ, LiftsSkewHowe Φ γ S := by
  obtain ⟨Φ, h, -, S, γ, -, hl⟩ :=
    FurtherTheory.Foamation.exists_foamation (respectsRelations (k := ℚ) (n := n) (m := m))
  exact ⟨Φ, h, h.isGradedTwoFunctor, S, γ, hl⟩

/-- The values on the generators determine those on all diagrams: a foamation 2-functor sends
every homogeneous combination of diagrams between two words to the foams drawn layer by layer. -/
theorem isFoamationTwoFunctor_diagrams (h : IsFoamationTwoFunctor n Φ) :
    ∃ ι : FoamationIso Φ, ∀ lam mu x y (hx : wordAct (act (glRoot m)) x lam = mu)
      (hy : wordAct (act (glRoot m)) y lam = mu) (s t : ℤ) (γ : GlCell k m),
      γ ∈ glCells k lam x y → γ ∈ PreCell.homogeneousPart k (glDegree m) (s - t) →
        (ι x lam mu hx s).inv ≫
          Φ.map₂ (glMatrix γ (glWord k x lam mu hx s) (glWord k y lam mu hy t)) ≫
            (ι y lam mu hy t).hom =
          foamMatrix (diagramFoam n k lam γ) (webSum _ _ (rungWord n x lam) s)
            (webSum _ _ (rungWord n y lam) t) := by
  obtain ⟨ι, hι⟩ := (isFoamation_iff_isFoamationTwoFunctor.2 h).exists_isCoherent
  exact ⟨ι, fun lam mu x y hx hy s t γ hγ hd => (isImage_diagramFoam hι hx hy hγ hd).2.2⟩

/-- Through isomorphisms of the images of the words `x` and `y` with their ladders, `Φ` takes the
combination `γ` of diagrams to the foam `ρ`. -/
def _root_.Supplements.FoamationTest.TakesTo (Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k n))
    {lam mu : Fin m → ℤ} {x y : List (Letter (Fin (m - 1)))}
    (hx : wordAct (act (glRoot m)) x lam = mu) (hy : wordAct (act (glRoot m)) y lam = mu)
    (γ : GlCell k m) (ρ : FoamCell k) : Prop :=
  ∃ (M : Φ.map (glWord k x lam mu hx 0) ≅ webSum _ _ (rungWord n x lam) 0)
    (N : Φ.map (glWord k y lam mu hy 0) ≅ webSum _ _ (rungWord n y lam) 0),
    M.inv ≫ Φ.map₂ (glMatrix γ (glWord k x lam mu hx 0) (glWord k y lam mu hy 0)) ≫ N.hom =
      foamMatrix ρ _ _

/-- A foamation 2-functor sends the leftward cap at `(0, 1)` to the identity foam, with no sign. -/
theorem lcounit_image {Φ : Pseudofunctor (CategorifiedGl k 2) (NFoam k n)}
    (h : IsFoamationTwoFunctor n Φ)
    (hd : wordAct (act (glRoot 2)) [((-1 : ℤˣ), (0 : Fin 1)), (1, 0)] ![(0 : ℤ), 1] =
      ![(0 : ℤ), 1]) :
    TakesTo Φ hd (rfl : wordAct (act (glRoot 2)) [] ![(0 : ℤ), 1] = ![(0 : ℤ), 1])
      (-FreeAlgebra.ι k ([], Gen.lcounit (0 : Fin 1) ![(0 : ℤ), 1], [])) 1 := by
  obtain ⟨ι, -, -, hg⟩ := h.images
  have e := hg (Gen.lcounit (0 : Fin 1) ![(0 : ℤ), 1]) ![(0 : ℤ), 1] hd rfl 0 0
  unfold sourceGenerator at e
  erw [sourceGenerator_values.1] at e
  exact ⟨_, _, e.trans (sourceImage_values _ _ 0 0).1⟩

/-! ### Lifts of quantum skew Howe duality -/

/-- The composite of no ladders is the vertical strands, and zero past the bound. -/
theorem ladderComposite_values :
    ladderComposite n [] (0 : Fin m → ℤ) 0 rfl = 𝟙 _ ∧
      ladderComposite 2 [] ![(-1 : ℤ), 1] _ rfl = 0 :=
  ⟨if_pos fun a => by simp, if_neg fun h => by simpa using (h 0).1⟩

/-- The functor of quantum skew Howe duality sends the element of a word to the composite of its
ladders. -/
theorem ladderComposite_eq_map (S : SkewHoweFunctor n m) (w : List (Letter (Fin (m - 1))))
    (lam mu : Fin m → ℤ) (hw : wordAct (act (glRoot m)) w lam = mu) :
    S.map lam mu (glUdotWord w lam mu hw) = ladderComposite n w lam mu hw :=
  map_glUdotWord S lam w mu hw

/-- A word through a weight that is not `n`-bounded has the composite zero, wherever in the word
that weight is met. -/
theorem ladderComposite_through_unbounded (u v : List (Letter (Fin (m - 1))))
    (lam mu : Fin m → ℤ) (hw : wordAct (act (glRoot m)) (u ++ v) lam = mu)
    (h : ¬ IsBounded n (wordAct (act (glRoot m)) v lam)) :
    ladderComposite n (u ++ v) lam mu hw = 0 := by
  induction u generalizing mu with
  | nil =>
    obtain rfl : wordAct (act (glRoot m)) v lam = mu := hw
    cases v with
    | nil => exact if_neg h
    | cons l v =>
      exact (congrArg (ladderComposite n v lam _ rfl ≫ ·) (dif_neg fun hb => h hb.2)).trans
        Limits.comp_zero
  | cons l u ih =>
    exact (congrArg (· ≫ ladderRung n l.1 l.2 _ mu hw) (ih _ rfl)).trans Limits.zero_comp

/-- One letter more is one rung more on top. -/
theorem ladderComposite_cons (l : Letter (Fin (m - 1))) (w : List (Letter (Fin (m - 1))))
    (lam mid mu : Fin m → ℤ) (hw : wordAct (act (glRoot m)) w lam = mid)
    (h : act (glRoot m) l mid = mu) (hlw : wordAct (act (glRoot m)) (l :: w) lam = mu) :
    ladderComposite n (l :: w) lam mu hlw =
      ladderComposite n w lam mid hw ≫ ladderRung n l.1 l.2 mid mu h := by
  subst hw
  rfl

/-- The ladder of a concatenation is the composite, the part on the right first. -/
theorem ladderComposite_append (u v : List (Letter (Fin (m - 1)))) (lam mid mu : Fin m → ℤ)
    (hv : wordAct (act (glRoot m)) v lam = mid) (hu : wordAct (act (glRoot m)) u mid = mu)
    (hw : wordAct (act (glRoot m)) (u ++ v) lam = mu) :
    ladderComposite n (u ++ v) lam mu hw =
      ladderComposite n v lam mid hv ≫ ladderComposite n u mid mu hu := by
  subst hv
  induction u generalizing mu with
  | nil =>
    obtain rfl : wordAct (act (glRoot m)) v lam = mu := hu
    by_cases h : IsBounded n (wordAct (act (glRoot m)) v lam)
    · show _ = _ ≫ (if IsBounded n (wordAct (act (glRoot m)) v lam) then 𝟙 _ else 0)
      rw [if_pos h]
      exact (Category.comp_id _).symm
    · have e := ladderComposite_through_unbounded [] v lam _ rfl h
      exact e.trans (((congrArg (· ≫ _) e).trans Limits.zero_comp).symm)
  | cons l u ih =>
    refine (ladderComposite_cons l (u ++ v) lam _ mu (wordAct_append _ _ _) hu hw).trans ?_
    refine (congrArg (· ≫ _) (ih _ (wordAct_append _ _ _) rfl)).trans ?_
    exact (Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (ladderComposite_cons l u _ _ mu rfl hu hu).symm)

/-- A rung of label `1` drawn `r` times is `[r]!` times one rung of label `r`. -/
theorem ladderComposite_replicate (r : ℕ) (e : ℤˣ) (i : Fin (m - 1)) {lam mu : Fin m → ℤ}
    (h : lam + ((r : ℤ) * (e : ℤ)) • (QuantumGroup.ReductiveDatum.gl m).root i = mu)
    (hw : wordAct (act (glRoot m)) (List.replicate r (e, i)) lam = mu) :
    ladderComposite n (List.replicate r (e, i)) lam mu hw =
      QuantumGroup.qFactorial QuantumGroup.Udot.indeterminate r •
        ladderPower n r e i lam mu h := by
  obtain ⟨S⟩ := nonempty_skewHoweFunctor n m
  rw [← map_glUdotWord S, glUdotWord_replicate r e i h]
  exact (map_smul (S.map lam mu) _ _).trans (congrArg _ (S.map_power r e i lam mu h))

/-- The ladder of `F₁^(r) F₂^(t) E₁^(s)` on three uprights, with rungs of labels `s`, `t` and `r`
from bottom to top: `[r]! [t]! [s]!` times it is the composite of the one-rung ladders of the word
`F₁^r F₂^t E₁^s`. -/
theorem ladderComposite_divided_powers (r s t : ℕ) {lam mid mid' mu : Fin 3 → ℤ}
    (h : lam + ((s : ℤ) * ((1 : ℤˣ) : ℤ)) • (QuantumGroup.ReductiveDatum.gl 3).root 0 = mid)
    (h' : mid + ((t : ℤ) * ((-1 : ℤˣ) : ℤ)) • (QuantumGroup.ReductiveDatum.gl 3).root 1 = mid')
    (h'' : mid' + ((r : ℤ) * ((-1 : ℤˣ) : ℤ)) • (QuantumGroup.ReductiveDatum.gl 3).root 0 = mu)
    (hw : wordAct (act (glRoot 3)) (List.replicate r (-1, 0) ++ (List.replicate t (-1, 1) ++
      List.replicate s (1, 0))) lam = mu) :
    ladderComposite n (List.replicate r (-1, 0) ++ (List.replicate t (-1, 1) ++
        List.replicate s (1, 0))) lam mu hw =
      (QuantumGroup.qFactorial QuantumGroup.Udot.indeterminate r *
          QuantumGroup.qFactorial QuantumGroup.Udot.indeterminate t *
          QuantumGroup.qFactorial QuantumGroup.Udot.indeterminate s) •
        (ladderPower n s 1 0 lam mid h ≫ ladderPower n t (-1) 1 mid mid' h' ≫
          ladderPower n r (-1) 0 mid' mu h'') := by
  have e := wordAct_replicate s 1 0 h
  have e' := wordAct_replicate t (-1) 1 h'
  have e'' := wordAct_replicate r (-1) 0 h''
  rw [ladderComposite_append _ _ lam mid' mu (by rw [wordAct_append, e, e']) e'' hw,
    ladderComposite_append _ _ lam mid mid' e e', ladderComposite_replicate s 1 0 h,
    ladderComposite_replicate t (-1) 1 h', ladderComposite_replicate r (-1) 0 h'']
  simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, Category.assoc, mul_assoc]

/-- The square switch: a rung to the right followed by one to the left, minus the other order, is
`[λ_i - λ_(i+1)]` times the vertical strands. -/
theorem ladderComposite_switch (i : Fin (m - 1)) (lam : Fin m → ℤ) (hl : IsBounded n lam)
    (h₁ : wordAct (act (glRoot m)) [((1 : ℤˣ), i), (-1, i)] lam = lam)
    (h₂ : wordAct (act (glRoot m)) [((-1 : ℤˣ), i), (1, i)] lam = lam) :
    ladderComposite n [(1, i), (-1, i)] lam lam h₁ -
        ladderComposite n [(-1, i), (1, i)] lam lam h₂ =
      QuantumGroup.qInt QuantumGroup.Udot.indeterminate
        (lam (leftUpright i) - lam (rightUpright i)) • 𝟙 (weightObj n lam) := by
  have two (e e' : ℤˣ) (hw : wordAct (act (glRoot m)) [(e, i), (e', i)] lam = lam) :
      ladderComposite n [(e, i), (e', i)] lam lam hw =
        ladderRung n e' i lam _ rfl ≫ ladderRung n e i _ lam hw := by
    show ((if IsBounded n lam then 𝟙 (weightObj n lam) else 0) ≫ _) ≫ _ = _
    rw [if_pos hl]
    exact congrArg (· ≫ _) (Category.id_comp _)
  rw [two, two]
  exact (ladderRung_commutator n hl i _ _ _ _).trans (by
    simp [QuantumGroup.ReductiveDatum.gl, leftUpright, rightUpright])

/-- Where the right upright has the label `0`, a rung to the right followed by one to the left is a
digon, `[λ_i]` times the vertical strands, as the other order passes a negative weight. -/
theorem ladderComposite_digon (i : Fin (m - 1)) (lam : Fin m → ℤ) (hl : IsBounded n lam)
    (h0 : lam (rightUpright i) = 0)
    (h : wordAct (act (glRoot m)) [((1 : ℤˣ), i), (-1, i)] lam = lam) :
    ladderComposite n [(1, i), (-1, i)] lam lam h =
      QuantumGroup.qInt QuantumGroup.Udot.indeterminate (lam (leftUpright i)) •
        𝟙 (weightObj n lam) := by
  have h₂ : wordAct (act (glRoot m)) [((-1 : ℤˣ), i), (1, i)] lam = lam := by simp [act]
  have hz : ladderComposite n [((-1 : ℤˣ), i), (1, i)] lam lam h₂ = 0 :=
    ladderComposite_through_unbounded [(-1, i)] [(1, i)] lam lam h₂ fun hb => by
      have : (1 : ℤ) ≤ lam (rightUpright i) := by
        simpa [act, glRoot, QuantumGroup.ReductiveDatum.gl, rightUpright, Fin.ext_iff] using
          (hb (rightUpright i)).1
      omega
  have e := ladderComposite_switch i lam hl h h₂
  rwa [hz, sub_zero, h0, sub_zero] at e

/-- A digon with one side of label `1` on a strand of label `a` has the class `[a]` times that of
the strand. -/
theorem foamClass_digon {a : ℕ} (ha : a ≤ n) :
    foamClass (webSum (foamObj ℚ n ![(a : ℤ), 0]) (foamObj ℚ n ![(a : ℤ), 0])
        (rungWord n [((1 : ℤˣ), (0 : Fin 1)), (-1, 0)] ![(a : ℤ), 0]) 0) =
      QuantumGroup.qInt QuantumGroup.Udot.indeterminate (a : ℤ) •
        foamClass (webSum (foamObj ℚ n ![(a : ℤ), 0]) (foamObj ℚ n ![(a : ℤ), 0]) [] 0) := by
  obtain ⟨Φ, -, -, S, γ, -, hobj, -, ψ, hψ, -⟩ := exists_isFoamationTwoFunctor n 2
  have hb : IsBounded n ![(a : ℤ), 0] := fun i => by fin_cases i <;> simp [ha]
  have hw : wordAct (act (glRoot 2)) [((1 : ℤˣ), (0 : Fin 1)), (-1, 0)] ![(a : ℤ), 0] =
      ![(a : ℤ), 0] := by
    simp [act]
  have e := hψ _ _ _ hw
  have e' : ψ ![(a : ℤ), 0] ![(a : ℤ), 0] (𝟙 _) = foamClass (webSum
      (Φ.obj (glWeight ℚ ![(a : ℤ), 0])) (Φ.obj (glWeight ℚ ![(a : ℤ), 0])) [] 0) :=
    (congrArg _ (if_pos hb).symm).trans (hψ [] ![(a : ℤ), 0] _ rfl)
  rw [ladderComposite_digon (m := 2) 0 _ hb rfl hw, map_smul, e', hobj] at e
  exact e.symm

/-- A lift sends each word to the class of the composite web of its ladders. -/
theorem lifts_word {γ : ∀ lam mu : Fin m → ℤ, GlUdotHom lam mu →ₗ[RatFunc ℚ]
      FoamK0Rat k (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu))} {S : SkewHoweFunctor n m}
    (h : LiftsSkewHowe Φ γ S) (w : List (Letter (Fin (m - 1)))) (lam mu : Fin m → ℤ)
    (hw : wordAct (act (glRoot m)) w lam = mu) :
    γ lam mu (glUdotWord w lam mu hw) =
      foamClass (webSum (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu)) (rungWord n w lam) 0) := by
  obtain ⟨-, -, -, ψ, hψ, hγ⟩ := h
  rw [hγ, LinearMap.comp_apply, map_glUdotWord S lam w mu hw, hψ]

/-- The maps on classes of a lift vanish at weights that are not `n`-bounded. -/
theorem lifts_unbounded {γ : ∀ lam mu : Fin m → ℤ, GlUdotHom lam mu →ₗ[RatFunc ℚ]
      FoamK0Rat k (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu))} {S : SkewHoweFunctor n m}
    (h : LiftsSkewHowe Φ γ S) (lam mu : Fin m → ℤ)
    (hb : ¬ (IsBounded n lam ∧ IsBounded n mu)) : γ lam mu = 0 := by
  obtain ⟨-, -, -, ψ, -, hγ⟩ := h
  rw [hγ, S.map_of_not_bounded lam mu hb, LinearMap.comp_zero]

/-- A word that the skew Howe functor kills has an image of class `0`. -/
theorem lifts_word_eq_zero {γ : ∀ lam mu : Fin m → ℤ, GlUdotHom lam mu →ₗ[RatFunc ℚ]
      FoamK0Rat k (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu))} {S : SkewHoweFunctor n m}
    (h : LiftsSkewHowe Φ γ S) (w : List (Letter (Fin (m - 1)))) (lam mu : Fin m → ℤ)
    (hw : wordAct (act (glRoot m)) w lam = mu) (h0 : S.map lam mu (glUdotWord w lam mu hw) = 0) :
    foamClass (Φ.map (glWord k w lam mu hw 0)) = 0 := by
  obtain ⟨-, -, hd, ψ, -, hγ⟩ := h
  refine (hd.map_word w lam mu hw).symm.trans ?_
  rw [hγ, LinearMap.comp_apply, h0, map_zero]

/-- On a generator a lift gives the class of the image of that generator. -/
theorem lifts_letter {γ : ∀ lam mu : Fin m → ℤ, GlUdotHom lam mu →ₗ[RatFunc ℚ]
      FoamK0Rat k (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu))} {S : SkewHoweFunctor n m}
    (h : LiftsSkewHowe Φ γ S) (e : ℤˣ) (i : Fin (m - 1)) (lam mu : Fin m → ℤ)
    (hi : lam + (e : ℤ) • (QuantumGroup.ReductiveDatum.gl m).root i = mu) :
    γ lam mu (glGen e i lam mu hi) = foamClass (Φ.map (glWord k [(e, i)] lam mu hi 0)) :=
  h.2.2.1.map_word [(e, i)] lam mu hi

/-- The passage from webs to classes respects composition of ladders: two rungs one after the
other go to the composite of the classes of the two images. -/
theorem lifts_two_ladders {γ : ClassMaps Φ} {S : SkewHoweFunctor n m}
    (h : LiftsSkewHowe Φ γ S) (e e' : ℤˣ) (i i' : Fin (m - 1)) (lam mu nu : Fin m → ℤ)
    (hi : lam + (e : ℤ) • (QuantumGroup.ReductiveDatum.gl m).root i = mu)
    (hi' : mu + (e' : ℤ) • (QuantumGroup.ReductiveDatum.gl m).root i' = nu)
    (ψ : ∀ a b : Fin m → ℤ, (weightObj n a ⟶ weightObj n b) →ₗ[RatFunc ℚ]
      FoamK0Rat k (Φ.obj (glWeight k a)) (Φ.obj (glWeight k b)))
    (hγ : ∀ a b, γ a b = (ψ a b).comp (S.map a b)) :
      ψ lam nu (ladderRung n e i lam mu hi ≫ ladderRung n e' i' mu nu hi') =
        postClass (sumClass (Φ.map (glWord k [(e', i')] mu nu hi' 0)))
          (foamClass (Φ.map (glWord k [(e, i)] lam mu hi 0))) := by
  have hw : wordAct (act (glRoot m)) [(e, i)] lam = mu := hi
  have hv : wordAct (act (glRoot m)) [(e', i')] mu = nu := hi'
  rw [← S.map_gen e i lam mu hi, ← S.map_gen e' i' mu nu hi', ← S.map_comp]
  refine (LinearMap.congr_fun (hγ lam nu) _).symm.trans ?_
  refine (congrArg (γ lam nu)
    (glUdotWord_cons (e', i') [(e, i)] lam mu nu hw hv (wordAct_append_of_eq hw hv))).trans ?_
  refine (decategorification_append h.2.2.1 [(e, i)] [(e', i')] lam mu nu hw hv).trans ?_
  exact congrArg _ (h.2.2.1.map_word [(e, i)] lam mu hw)

/-- A lift commutes with scalars. -/
theorem lifts_map₂_smul {γ : ∀ lam mu : Fin m → ℤ, GlUdotHom lam mu →ₗ[RatFunc ℚ]
      FoamK0Rat k (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu))} {S : SkewHoweFunctor n m}
    (h : LiftsSkewHowe Φ γ S) {x y : CategorifiedGl k m} {F G : x ⟶ y} (r : k) (η ψ : F ⟶ G)
    (hψ : ∀ p q, (ψ p q).1 = r • (η p q).1) (p : (Φ.map F).ι) (q : (Φ.map G).ι) :
    (Φ.map₂ ψ p q).1 = r • (Φ.map₂ η p q).1 := by
  have := h.1.additive x y
  have e := h.1.map₂_linear r η 0 ψ (fun a b => (hψ a b).trans (add_zero _).symm) p q
  have h0 : Φ.map₂ (0 : F ⟶ G) = 0 := (Φ.mapFunctor x y).map_zero F G
  rw [h0] at e
  exact e.trans (add_zero _)

/-- A lift reads a word from right to left: on a strand of label `1` the class of `E F` is that of
the strand, which is not zero, and the class of `F E` is zero. -/
theorem lifts_order (hn : n ≠ 0) {Φ : Pseudofunctor (CategorifiedGl ℚ 2) (NFoam ℚ n)}
    {γ : ClassMaps Φ} {S : SkewHoweFunctor n 2} (h : LiftsSkewHowe Φ γ S)
    (hw : wordAct (act (glRoot 2)) [((1 : ℤˣ), (0 : Fin 1)), (-1, 0)] ![(1 : ℤ), 0] = ![(1 : ℤ), 0])
    (hw' : wordAct (act (glRoot 2)) [((-1 : ℤˣ), (0 : Fin 1)), (1, 0)] ![(1 : ℤ), 0] =
      ![(1 : ℤ), 0]) :
    γ _ _ (glUdotWord _ _ _ hw) ≠ 0 ∧ γ _ _ (glUdotWord _ _ _ hw') = 0 := by
  constructor
  · rw [lifts_word h, h.2.1]
    have hb : IsBounded n ![(1 : ℤ), 0] := fun i => by
      fin_cases i <;> simp [Nat.one_le_iff_ne_zero, hn]
    have hb' : IsBounded n ![(0 : ℤ), 1] := fun i => by
      fin_cases i <;> simp [Nat.one_le_iff_ne_zero, hn]
    have e : act (glRoot 2) (-1, 0) ![(1 : ℤ), 0] = ![0, 1] := by decide
    have e' : act (glRoot 2) (1, 0) ![(0 : ℤ), 1] = ![1, 0] := by decide
    have h₁ : rungLetter n (1, 0) ![(0 : ℤ), 1] = [] :=
      (if_pos ⟨hb', e'.symm ▸ hb⟩).trans (by decide)
    have h₂ : rungLetter n (-1, 0) ![(1 : ℤ), 0] = [] :=
      (if_pos ⟨hb, e.symm ▸ hb'⟩).trans (by decide)
    have hr : rungWord n [((1 : ℤˣ), (0 : Fin 1)), (-1, 0)] ![(1 : ℤ), 0] = [] := by
      show rungLetter n (1, 0) (act (glRoot 2) (-1, 0) ![(1 : ℤ), 0]) ++
        (rungLetter n (-1, 0) ![(1 : ℤ), 0] ++ []) = []
      rw [e, h₁, h₂]
      rfl
    rw [hr]
    exact foamClass_strand_ne_zero hn 0
  · obtain ⟨-, -, -, ψ, -, hγ⟩ := h
    rw [hγ, LinearMap.comp_apply, ladderComposite_eq_map]
    refine (congrArg _ (ladderComposite_through_unbounded [(-1, 0)] [(1, 0)] _ _ hw'
      fun hb => ?_)).trans (map_zero _)
    simpa [act, glRoot, QuantumGroup.ReductiveDatum.gl] using (hb 1).1

/-- A lift determines its maps on classes. -/
theorem lifts_unique {γ γ' : ∀ lam mu : Fin m → ℤ, GlUdotHom lam mu →ₗ[RatFunc ℚ]
      FoamK0Rat k (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu))} {S T : SkewHoweFunctor n m}
    (h : LiftsSkewHowe Φ γ S) (h' : LiftsSkewHowe Φ γ' T) : γ = γ' :=
  isDecategorification_ext h.2.2.1 h'.2.2.1

/-- Zero maps on classes lift nothing, for any 2-functor: the vertical strands of the weight `0`
have a non-zero class. -/
theorem not_lifts_zero (Φ : Pseudofunctor (CategorifiedGl ℚ m) (NFoam ℚ n))
    (S : SkewHoweFunctor n m) : ¬ LiftsSkewHowe Φ (fun _ _ => 0) S := fun h => by
  have e := lifts_word h [] 0 0 rfl
  rw [LinearMap.zero_apply, h.2.1 0] at e
  exact foamClass_zero_weight_ne_zero 0 e.symm

/-- The constant 2-functor at the zero object lifts nothing. -/
theorem not_lifts_constant {γ} {S : SkewHoweFunctor n m} :
    ¬ LiftsSkewHowe (k := k) (constantFunctor (CategorifiedGl k m) (NFoam k n)
      (sumsOf (FoamTwoCategory.obj (none : FoamObject n) : NFoamDiagrams k n))) γ S := fun h => by
  have e := congrArg (fun x : NFoam k n => underObj x) (h.2.1 0)
  have hb : IsBounded n (0 : Fin m → ℤ) := fun a => by simp
  simp [constantFunctor, foamObj, hb] at e
  cases e

end Source

end

end FoamCat.FoamationTest

/-! ### The classes of the category of webs itself, and those on one strand -/

namespace Supplements.FoamationTest

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Idempotents CategoryTheory.Limits
  FurtherTheory.Foamation FoamCat FoamCat.FoamationTest KTheory PresentedBicategory

open scoped TensorProduct

noncomputable section

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {k : Type*} [CommRing k] {n m : ℕ}

attribute [local instance] glLinear foamLinear in
/-- On each category of 1-morphisms a foamation is a linear and additive functor. -/
theorem isFoamation_linear {Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k n)}
    (h : IsFoamation n Φ) (a b : CategorifiedGl k m) :
    (Φ.mapFunctor a b).Linear k ∧ (Φ.mapFunctor a b).Additive :=
  ⟨isGradedTwoFunctor_linear h.isGradedTwoFunctor a b, h.additive a b⟩

section Additive

attribute [local instance] shiftAlgebra Shifted.formalSumsHomShift

/-- The grading shifts of sums of webs are additive. -/
local instance (a b : FormalSums (Shifted (NFoamDiagrams k n))) (t : ℤ) :
    (shiftFunctor (a ⟶ b) t).Additive :=
  ⟨rfl⟩

variable {a b : FormalSums (Shifted (NFoamDiagrams k n))}

variable (a b) in
/-- The split Grothendieck group of the category of sums of webs itself, over `ℚ(q)`, is a part of
the group that is formed with images of idempotents. -/
theorem exists_additive_embedding :
    ∃ ι : RatFunc ℚ ⊗[LaurentPolynomial ℤ] SplitK0 (a ⟶ b) →ₗ[RatFunc ℚ] FoamK0Rat k a b,
      Function.Injective ι ∧ ∀ F, ι (1 ⊗ₜ SplitK0.of F) = foamClass F :=
  exists_linear_embedding_rat a b

/-- Over a field it is the whole group, over `ℤ[q, q⁻¹]` and over `ℚ(q)`: classes of sums of webs are
all classes, and images of idempotents add nothing. -/
theorem exists_additive_equiv {k : Type*} [Field k]
    (a b : FormalSums (Shifted (NFoamDiagrams k n))) :
    (∃ e : SplitK0 (a ⟶ b) ≃ₗ[LaurentPolynomial ℤ] FoamK0 k a b,
      ∀ F, e (SplitK0.of F) = foamIntegralClass F) ∧
    ∃ e : RatFunc ℚ ⊗[LaurentPolynomial ℤ] SplitK0 (a ⟶ b) ≃ₗ[RatFunc ℚ] FoamK0Rat k a b,
      ∀ F, e (1 ⊗ₜ SplitK0.of F) = foamClass F :=
  ⟨exists_linearEquiv a b, exists_linearEquiv_rat a b⟩

/-- Two sums of webs have one class exactly when they become isomorphic after a sum of webs is
added to both. -/
theorem foamIntegralClass_eq_iff (F G : a ⟶ b) :
    (foamIntegralClass F : FoamK0 k a b) = foamIntegralClass G ↔
      ∃ H : a ⟶ b, Nonempty (F ⊞ H ≅ G ⊞ H) := by
  have h (F : a ⟶ b) : SplitK0.map (toKaroubi (a ⟶ b)) (SplitK0.of F) = foamIntegralClass F :=
    SplitK0.map_of _ F
  exact ⟨fun e => SplitK0.of_eq_of_iff.1
      (splitK0_toKaroubi_injective ((h F).trans (e.trans (h G).symm))),
    fun e => (h F).symm.trans ((congrArg _ (SplitK0.of_eq_of_iff.2 e)).trans (h G))⟩

end Additive

section Local

variable {D : Type*} [Category D] [Preadditive D]

open scoped Classical in
/-- A finite direct sum keeps its value when zero summands are left out. -/
theorem nonempty_iso_biproduct_of_isZero [HasFiniteBiproducts D] {I J : Type} [Fintype I]
    [Fintype J] (T : J → D) (σ : I → J) (hσ : Function.Injective σ)
    (h : ∀ j, j ∉ Set.range σ → IsZero (T j)) : Nonempty ((⨁ T) ≅ ⨁ fun i => T (σ i)) := by
  refine ⟨⟨biproduct.lift fun i => biproduct.π T (σ i), biproduct.desc fun i => biproduct.ι T (σ i),
    ?_, ?_⟩⟩
  · rw [biproduct.lift_desc, ← biproduct.total, ← Finset.sum_image
      (f := fun j => biproduct.π T j ≫ biproduct.ι T j) (g := σ) fun i _ j _ e => hσ e]
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
    rw [(h j fun ⟨i, hi⟩ => hj (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩)).eq_of_tgt
      (biproduct.π T j) 0, zero_comp]
  · refine biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => ?_
    by_cases hij : i = j
    · subst hij
      simp
    · rw [biproduct.ι_desc_assoc, Category.assoc, biproduct.lift_π, Category.comp_id,
        biproduct.ι_π_ne _ (hσ.ne hij), biproduct.ι_π_ne _ hij]

/-- If the objects that are not zero have local endomorphism rings, every object of the completion
by formal sums and images of idempotents is a direct sum of such objects. -/
theorem exists_iso_biproduct_completed (hD : ∀ Y : D, IsZero Y ∨ IsLocalRing (End Y))
    (P : Karoubi (Mat_ D)) : ∃ (J : Type) (_ : Fintype J) (Y : J → D), (∀ j, ¬IsZero (Y j)) ∧
      Nonempty (P ≅ ⨁ fun j => (toKaroubi (Mat_ D)).obj ((Mat_.embedding D).obj (Y j))) := by
  classical
  let F : D ⥤ Karoubi (Mat_ D) := Mat_.embedding D ⋙ toKaroubi (Mat_ D)
  let σ := (Fintype.equivFin {i : P.X.ι // ¬IsZero (P.X.X i)}).symm
  have hS (i) : IsLocalRing (End (F.obj (P.X.X (σ i)))) :=
    (F.isLocalRing_end_obj_iff _).2 ((hD _).resolve_left (σ i).2)
  obtain ⟨e⟩ := nonempty_iso_biproduct_of_isZero (fun i => F.obj (P.X.X i)) (fun i => (σ i).1)
    (Subtype.val_injective.comp σ.injective) fun j hj => F.map_isZero <| not_not.1 fun h =>
      hj ⟨σ.symm ⟨j, h⟩, congrArg Subtype.val (σ.apply_symm_apply _)⟩
  obtain ⟨J, _, f, e'⟩ := exists_iso_biproduct_of_isIdempotentComplete _ hS
    (P.decomposition ≪≫ (toKaroubi _).mapIso (Mat_.isoBiproductEmbedding P.X) ≪≫
      (toKaroubi _).mapBiproduct _ ≪≫ e)
  exact ⟨J, inferInstance, _, fun j => (σ (f j)).2, e'⟩

end Local

section Strand

variable {a : NFoamDiagrams ℚ n} (ha : eraseObject (FoamTwoCategory.label a) = some [1])

include ha

/-- A web on a strand of label `1` is the strand or zero. -/
theorem eq_id_of_not_isZero {f : a ⟶ a} (hf : ¬IsZero f) : f = 𝟙 a :=
  FoamTwoCategory.word_injective (SingleStrand.word_web ha hf)

/-- The foams of degree zero on the strand are the scalars. -/
theorem exists_eq_smul_id {η : 𝟙 a ⟶ 𝟙 a} (h : η ∈ Grading.deg (𝟙 a) (𝟙 a) 0) :
    ∃ c : ℚ, η = c • 𝟙 (𝟙 a) := by
  obtain ⟨ρ, hρ, hh, e⟩ := Hom₂.mem_degree_iff.1 h
  have hρ' : ρ ∈ cells ℚ (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (some [1]) [] [] := by
    rw [← ha]
    exact hρ
  obtain ⟨c, rfl⟩ := exists_smul_one_of_mem_cells hρ' hh
  exact ⟨c, e.symm⟩

/-- A shifted web on the strand is zero or has a local endomorphism ring. -/
theorem isZero_or_isLocalRing_end
    (Y : (Shifted.mk a : Shifted (NFoamDiagrams ℚ n)) ⟶ Shifted.mk a) :
    IsZero Y ∨ IsLocalRing (End Y) := by
  obtain ⟨f, t⟩ := Y
  by_cases hf : IsZero f
  · exact .inl ((IsZero.iff_id_eq_zero _).2 (Subtype.ext (hf.eq_of_src _ _)))
  obtain rfl := eq_id_of_not_isZero ha hf
  let Y : (Shifted.mk a : Shifted (NFoamDiagrams ℚ n)) ⟶ Shifted.mk a := (𝟙 a, t)
  have hd (r : ℚ) : r • 𝟙 (𝟙 a) ∈ Grading.deg (𝟙 a) (𝟙 a) (t - t) :=
    smul_mem_foamDegree r (Grading.mem_of_eq (sub_self t).symm (Grading.id_mem _))
  let φ (r : ℚ) : End Y := ⟨r • 𝟙 (𝟙 a), hd r⟩
  have hu (r : ℚ) (hr : r ≠ 0) : IsUnit (φ r) := by
    have h (s u : ℚ) (hsu : s * u = 1) : φ u * φ s = 1 := Subtype.ext <| by
      show (s • 𝟙 (𝟙 a)) ≫ (u • 𝟙 (𝟙 a)) = 𝟙 (𝟙 a)
      rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul, hsu, one_smul]
    exact ⟨⟨φ r, φ r⁻¹, h _ _ (inv_mul_cancel₀ hr), h _ _ (mul_inv_cancel₀ hr)⟩, rfl⟩
  refine .inr (show IsLocalRing (End Y) from
    { exists_pair_ne := ⟨1, 0, fun h => hf ((IsZero.iff_id_eq_zero _).2 (congrArg Subtype.val h))⟩
      isUnit_or_isUnit_of_add_one := fun {x y} hxy => ?_ })
  obtain ⟨r, hr⟩ := exists_eq_smul_id ha (Grading.mem_of_eq (sub_self t) x.2)
  obtain rfl : x = φ r := Subtype.ext hr
  rcases eq_or_ne r 0 with rfl | hr
  · have h0 : φ 0 = 0 := Subtype.ext (zero_smul _ _)
    rw [h0, zero_add] at hxy
    exact .inr (hxy ▸ isUnit_one)
  · exact .inl (hu r hr)

end Strand

attribute [local instance] shiftAlgebra in
/-- The classes of the shifts of a web over `ℚ(q)` lie on a line. -/
theorem foamClass_shift_mem_span {a b : FormalSums (Shifted (NFoamDiagrams k n))}
    (f : a.as.as ⟶ b.as.as) (t : ℤ) :
    foamClass (Shifted.oneSum (Shifted.Hom.mk f t) : a ⟶ b) ∈
      Submodule.span (RatFunc ℚ) {foamClass (Shifted.oneSum (Shifted.Hom.mk f 0) : a ⟶ b)} := by
  induction t using Int.induction_on with
  | zero => exact Submodule.mem_span_singleton_self _
  | succ t ih =>
    rw [foamClass_shift]
    exact Submodule.smul_mem _ _ ih
  | pred t ih =>
    have h := foamClass_shift f (-(t : ℤ) - 1)
    rw [sub_add_cancel] at h
    rw [h] at ih
    exact (Submodule.smul_mem_iff _ (Units.ne_zero _)).1 ih

attribute [local instance] shiftAlgebra in
/-- On a strand of label `1` every class over `ℚ(q)` is a multiple of that of the strand. -/
theorem span_foamClass_strand {a : NFoam ℚ n}
    (ha : eraseObject (FoamTwoCategory.label (underObj a)) = some [1]) :
    Submodule.span (RatFunc ℚ) {(foamClass (𝟙 a) : FoamK0Rat ℚ a a)} = ⊤ := by
  have h1 : foamClass (𝟙 a) = foamClass (Shifted.oneSum (Shifted.Hom.mk (𝟙 (underObj a)) 0) :
      a ⟶ a) := foamClass_iso (Iso.refl _)
  let L : FoamK0 ℚ a a →+ FoamK0Rat ℚ a a :=
    AddMonoidHom.mk' K0Rat.ofIntegral fun x y => TensorProduct.tmul_add _ x y
  rw [← top_le_iff, ← span_foamK0Rat a a, Submodule.span_le, h1]
  rintro _ ⟨P, rfl⟩
  obtain ⟨J, _, Y, hY, ⟨e⟩⟩ := exists_iso_biproduct_completed (isZero_or_isLocalRing_end ha) P
  refine Set.mem_of_eq_of_mem ((congrArg L ((SplitK0.of_iso e).trans
    (SplitK0.of_biproduct _))).trans (map_sum L _ _)) (Submodule.sum_mem _ fun j _ => ?_)
  have hf : ¬IsZero (Y j).1 := fun h =>
    hY j ((IsZero.iff_id_eq_zero _).2 (Subtype.ext (h.eq_of_src _ _)))
  obtain hj : Y j = (𝟙 (underObj a), (Y j).2) := Prod.ext (eq_id_of_not_isZero ha hf) rfl
  rw [hj]
  exact foamClass_shift_mem_span _ _

/-- On a strand of label `1` the classes over `ℚ(q)` form a line. -/
theorem finrank_foamK0Rat_strand (hn : n ≠ 0) : Module.finrank (RatFunc ℚ)
    (FoamK0Rat ℚ (foamObj ℚ n ![(1 : ℤ), 0]) (foamObj ℚ n ![(1 : ℤ), 0])) = 1 := by
  have hb : IsBounded n ![(1 : ℤ), 0] := fun i => by
    fin_cases i
    · simp
      omega
    · simp
  have e : eraseObject (FoamTwoCategory.label (underObj (foamObj ℚ n ![(1 : ℤ), 0]))) =
      some [1] := by
    simp [foamObj, hb, eraseObject, eraseZeros]
    exact ⟨_, rfl, by simp⟩
  refine finrank_eq_one_iff'.2 ⟨foamClass (𝟙 _), ?_, fun w => ?_⟩
  · refine foamClass_oneSum_ne_zero (f := 𝟙 (underObj (foamObj ℚ n ![(1 : ℤ), 0])))
      (SingleStrand.character e (RatFunc ℚ)) (fun h => ?_) 0
    exact NFoamDiagrams.id_ne_zero (𝟙 _) (e.trans_ne (Option.some_ne_none _))
      ((IsZero.iff_id_eq_zero _).1 h)
  · exact Submodule.mem_span_singleton.1 ((span_foamClass_strand e).ge trivial)

end

end Supplements.FoamationTest
