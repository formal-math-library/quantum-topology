/-
The idempotents of divided powers of the slice presentation in `KacMoody.A`.
-/
import Canon.Bridge.Proofs.KacMoody.ColourDiagramMap
import Canon.Lemmas.KacMoody.DivPowIdempotent
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Decategorification.StrandPowerClasses

/-!
# The idempotents of divided powers of the slice presentation in `KacMoody.A`

The staircase of dots followed by the longest word of the slice presentation is, up to
relations, the product in the order of `KacMoody.stairDots` and `KacMoody.longCross`. Through
the map of diagrams to `KacMoody.A` the idempotent of a divided power on upward or downward
strands of one colour absorbs, and is absorbed by, the staircase followed by the crossing of all
the strands, with the sign `(-1) ^ (m (m - 1) / 2)` downwards.

## Main statements

* `KacMoody.RouquierBridge.dividedIdempotent_image_absorb`: the absorption.
-/

noncomputable section

namespace Canon

namespace NilHeckeRelations

variable {A : Type*} [Ring A] {n : ℕ} {t x : ℕ → A}

/-- The staircase followed by the longest word, as products over lists. -/
theorem staircase_mul_longestWord_eq_prod (h : NilHeckeRelations n t x) :
    staircase x n * longestWord t n =
      ((List.range n).map fun r => x r ^ (n - 1 - r)).prod *
        ((List.range n).reverse.map fun j => ((List.range j).map t).prod).prod := by
  have hasc : ∀ j, ascendingWord t j = ((List.range j).map t).prod := fun j => by
    induction j with
    | zero => simp [ascendingWord]
    | succ j ih => simp [ascendingWord, ih, List.range_succ]
  have hlong : ∀ j, j ≤ n →
      longestWord t j = ((List.range j).reverse.map fun p => ((List.range p).map t).prod).prod :=
    fun j => by
    induction j with
    | zero => simp [longestWord]
    | succ j ih =>
      intro hj
      rw [h.longestWord_eq hj, ih (by omega), hasc, List.range_succ, List.reverse_append,
        List.reverse_singleton, List.singleton_append, List.map_cons, List.prod_cons]
  have hinit : ∀ j, initialProduct x j = KLRAlgebra.nilDots x j := fun j => by
    induction j with
    | zero => simp [initialProduct, KLRAlgebra.nilDots]
    | succ j ih => simp [initialProduct, KLRAlgebra.nilDots, ih]
  have hstair : ∀ j, staircase x j = KLRAlgebra.nilStair x j := fun j => by
    induction j with
    | zero => simp [staircase, KLRAlgebra.nilStair]
    | succ j ih => simp [staircase, KLRAlgebra.nilStair, hinit, ih]
  rw [hstair, KLRAlgebra.nilStair_eq_prod x n (fun a b ha hb => h.dots a b ha hb) n le_rfl,
    hlong n le_rfl]

end NilHeckeRelations

namespace TwoPresentation.IsNilHeckeStrand

variable {k L X Γ : Type*} [CommRing k] [AddCommGroup X] [AddCommGroup Γ]
  {S : TwoPresentation k L X Γ} {l : L} {d c : S.quiver.Gen}

/-- On parallel strands the staircase followed by the longest word is, up to relations, the
product of the powers of the dots followed by the ascending words in descending order. -/
theorem staircaseLongest_congr_prod (h : S.IsNilHeckeStrand l d c) (lam : X) (m : ℕ) :
    S.Congr lam (List.replicate m l) (List.replicate m l) (S.quiver.staircaseLongest k l d c m)
      (((List.range m).map fun r => S.quiver.onStrands k l d 1 m r ^ (m - 1 - r)).prod *
        ((List.range m).reverse.map fun j =>
          ((List.range j).map (S.quiver.onStrands k l c 2 m)).prod).prod) := by
  let E := (S.endDiagrams (List.replicate m l)).val.toRingHom
  let x := fun a => (⟨_, h.dot_mem m a⟩ : S.endDiagrams (List.replicate m l))
  let t := fun a => (⟨_, h.cross_mem m a⟩ : S.endDiagrams (List.replicate m l))
  let P := ((List.range m).map fun r => x r ^ (m - 1 - r)).prod *
    ((List.range m).reverse.map fun j => ((List.range j).map t).prod).prod
  have key : S.toEndRing lam _ (staircase x m * longestWord t m) = S.toEndRing lam _ P := by
    rw [map_mul, map_staircase, map_longestWord]
    refine ((h.nilHeckeRelations lam m).staircase_mul_longestWord_eq_prod).trans ?_
    simp [P, x, t, map_list_prod, Function.comp_def, ← map_pow]
  have h1 : E (staircase x m * longestWord t m) = S.quiver.staircaseLongest k l d c m := by
    rw [map_mul, map_staircase, map_longestWord]
    rfl
  have h2 : E P = ((List.range m).map fun r => S.quiver.onStrands k l d 1 m r ^ (m - 1 - r)).prod *
      ((List.range m).reverse.map fun j =>
        ((List.range j).map (S.quiver.onStrands k l c 2 m)).prod).prod := by
    simp [P, E, x, t, Function.comp_def]
  rw [← h1, ← h2]
  exact (toEndRing_eq_iff _).1 key

end TwoPresentation.IsNilHeckeStrand

end Canon

namespace KacMoody.RouquierBridge

open PresentedBicategory
open Canon (GeneralizedCartanMatrix GeneralizedRootDatum SignedIndex TwoPresentation)
open Canon.TwoKacMoody (IsStrandGrading upwardMap downwardMap upGenerator)

universe u u' v v' w w'

variable {I : Type u} {J : Type u'} {X : Type v} [AddCommGroup X] {Y : Type v'} [AddCommGroup Y]
  {Γ : Type w'} [AddCommGroup Γ] {k : Type w} [CommRing k] {C : GeneralizedCartanMatrix J}
  {R : GeneralizedRootDatum C Y} {deg : Y → Canon.TwoKacMoody.Generator J → Γ}
  {degB : Canon.QuiverHecke.Generator J → Γ} (hdeg : IsStrandGrading R deg degB)
  {σ : J → I} (hσ : Function.Injective σ) {α : I → X}
  {h : I → X →+ ℤ} {π : Y →+ X} {Q : I → I → MvPolynomial (Fin 2) k}
  (hroot : ∀ j, π (R.root j) = α (σ j)) (hco : ∀ j y, h (σ j) (π y) = R.coroot j y)
  (hQ0 : ∀ i, Q i i = 0) (hQs : ∀ i j, MvPolynomial.rename (Equiv.swap 0 1) (Q i j) = Q j i)

/-- The image of a slice. -/
theorem colourDiagramMap_hom_slice (y : Y) (l : List (SignedIndex J))
    (g : Canon.TwoKacMoody.Generator J) (r : List (SignedIndex J)) :
    (colourDiagramMap hσ hroot hco hQ0 hQs deg).hom y
        ((Canon.TwoKacMoody.quiver R deg).slice k l g r) =
      whisk k (l.map (colourLetter σ ∘ toLetter)) (r.map (colourLetter σ ∘ toLetter))
        (relabel k (colourLetter σ) (colourGen σ h) (ofGenerator k (fun j => h (σ j))
          (π (y + (Canon.TwoKacMoody.quiver R deg).pathWeight r)) g)) := by
  show relabel k (colourLetter σ) (colourGen σ h) (ofOther k R deg (fun j => α (σ j))
    (fun j => h (σ j)) (π y) _) = _
  rw [ofOther_slice, wordAct_map_toLetter (R := R) (deg := deg) hroot, relabel_whisk,
    List.map_map, List.map_map]

/-- The image of a slice of a dot, a crossing, a unit or a counit is that layer. -/
theorem colourDiagramMap_hom_slice_basic (y : Y) (l r : List (SignedIndex J)) (i j : J) :
    (colourDiagramMap hσ hroot hco hQ0 hQs deg).hom y
        ((Canon.TwoKacMoody.quiver R deg).slice k l (.dot i) r) =
      gen k α (π y) (l.map (colourLetter σ ∘ toLetter)) (Gen.dot (σ i))
        (r.map (colourLetter σ ∘ toLetter)) ∧
    (colourDiagramMap hσ hroot hco hQ0 hQs deg).hom y
        ((Canon.TwoKacMoody.quiver R deg).slice k l (.cross i j) r) =
      gen k α (π y) (l.map (colourLetter σ ∘ toLetter)) (Gen.cross (σ i) (σ j))
        (r.map (colourLetter σ ∘ toLetter)) ∧
    (colourDiagramMap hσ hroot hco hQ0 hQs deg).hom y
        ((Canon.TwoKacMoody.quiver R deg).slice k l (.unit i) r) =
      gen k α (π y) (l.map (colourLetter σ ∘ toLetter)) (Gen.unit (σ i))
        (r.map (colourLetter σ ∘ toLetter)) ∧
    (colourDiagramMap hσ hroot hco hQ0 hQs deg).hom y
        ((Canon.TwoKacMoody.quiver R deg).slice k l (.counit i) r) =
      gen k α (π y) (l.map (colourLetter σ ∘ toLetter)) (Gen.counit (σ i))
        (r.map (colourLetter σ ∘ toLetter)) := by
  have hr : π (y + (Canon.TwoKacMoody.quiver R deg).pathWeight r) =
      wordAct (act α) (r.map (colourLetter σ ∘ toLetter)) (π y) :=
    ((colourDiagramMap hσ hroot hco hQ0 hQs deg).wordAct_map y r).symm
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [colourDiagramMap_hom_slice hσ hroot hco hQ0 hQs y l _ r, hr] <;>
    simp [ofGenerator, gen, relabelLayer, colourGen, Gen.dot,
      Gen.cross, Gen.unit, Gen.counit]

/-- The image of an upward dot or crossing among parallel strands. -/
theorem hom_upwardMap_onStrands (y : Y) (i : J) (m a : ℕ) :
    (a < m →
      (colourDiagramMap hσ hroot hco hQ0 hQs deg).hom y
          ((upwardMap (fun i j => Q (σ i) (σ j)) hdeg).onDiagrams y
            ((Canon.QuiverHecke.quiver degB).onStrands k i (.dot i) 1 m a)) =
        strandDot k α (π y) 1 (σ i) (List.replicate a (1, σ i))
          (List.replicate (m - 1 - a) (1, σ i))) ∧
    (a + 1 < m →
      (colourDiagramMap hσ hroot hco hQ0 hQs deg).hom y
          ((upwardMap (fun i j => Q (σ i) (σ j)) hdeg).onDiagrams y
            ((Canon.QuiverHecke.quiver degB).onStrands k i (.cross i i) 2 m a)) =
        strandCross k α (π y) 1 (σ i) (List.replicate a (1, σ i))
          (List.replicate (m - 2 - a) (1, σ i))) := by
  refine ⟨fun ha => ?_, fun ha => ?_⟩
  · rw [Canon.TwoKacMoody.upwardMap_onStrands_dot, Canon.TwoKacMoody.strandDot, if_pos ha,
      Canon.TwoKacMoody.dotAt, (colourDiagramMap_hom_slice_basic hσ hroot hco hQ0 hQs y _ _ i i).1,
      strandDot, if_pos rfl]
    simp [List.map_replicate, toLetter]
  · rw [Canon.TwoKacMoody.upwardMap_onStrands_cross, Canon.TwoKacMoody.strandCrossing, if_pos ha,
      (colourDiagramMap_hom_slice_basic hσ hroot hco hQ0 hQs y _ _ i i).2.1, strandCross,
      if_pos rfl]
    simp [List.map_replicate, toLetter]

/-- The image of a downward dot or crossing among parallel strands. -/
theorem hom_downwardMap_onStrands (y : Y) (i : J) (m a : ℕ) :
    (a < m →
      (colourDiagramMap hσ hroot hco hQ0 hQs deg).hom y
          ((downwardMap (fun i j => Q (σ i) (σ j)) hdeg).onDiagrams y
            ((Canon.QuiverHecke.quiver degB).onStrands k i (.dot i) 1 m a)) =
        strandDot k α (π y) (-1) (σ i) (List.replicate a (-1, σ i))
          (List.replicate (m - 1 - a) (-1, σ i))) ∧
    (a + 1 < m →
      (colourDiagramMap hσ hroot hco hQ0 hQs deg).hom y
          ((downwardMap (fun i j => Q (σ i) (σ j)) hdeg).onDiagrams y
            ((Canon.QuiverHecke.quiver degB).onStrands k i (.cross i i) 2 m a)) =
        -strandCross k α (π y) (-1) (σ i) (List.replicate a (-1, σ i))
          (List.replicate (m - 2 - a) (-1, σ i))) := by
  refine ⟨fun ha => ?_, fun ha => ?_⟩
  · rw [Canon.GradedTwoQuiver.onStrands, if_pos (show a + 1 ≤ m by omega)]
    erw [Canon.TwoKacMoody.downwardMap_slice, Canon.TwoPresentation.StrandDuals.mate_apply]
    simp [Canon.TwoPresentation.mateBetween,
      Canon.TwoPresentation.StrandDuals.pathUnit, Canon.TwoPresentation.StrandDuals.pathCounit,
      Canon.TwoPresentation.StrandDuals.dualPath, Canon.TwoKacMoody.strandDuals, upGenerator,
      Canon.QuiverHecke.Generator.source, Canon.QuiverHecke.Generator.target,
      Canon.GradedTwoQuiver.whisker_slice, colourDiagramMap_hom_slice_basic hσ hroot
          hco hQ0 hQs _ _ _ i i,
      strandDot, List.map_replicate, toLetter]
  · rw [Canon.GradedTwoQuiver.onStrands, if_pos (show a + 2 ≤ m by omega)]
    erw [Canon.TwoKacMoody.downwardMap_slice, Canon.TwoPresentation.StrandDuals.mate_apply]
    simp [Canon.TwoPresentation.mateBetween,
      Canon.TwoPresentation.StrandDuals.pathUnit, Canon.TwoPresentation.StrandDuals.pathCounit,
      Canon.TwoPresentation.StrandDuals.dualPath, Canon.TwoKacMoody.strandDuals, upGenerator,
      Canon.QuiverHecke.Generator.source, Canon.QuiverHecke.Generator.target,
      Canon.GradedTwoQuiver.whisker_slice, colourDiagramMap_hom_slice_basic hσ hroot
          hco hQ0 hQs _ _ _ i i,
      strandCross, List.map_replicate, toLetter, mul_assoc]

/-- The products of the negated ascending words, taken in descending order, carry the sign
`(-1) ^ (m (m - 1) / 2)`. -/
theorem longProd_neg {A : Type*} [Ring A] [Algebra k A] (f : ℕ → A) (m : ℕ) :
    ((List.range m).reverse.map fun j => ((List.range j).map fun r => -f r).prod).prod =
      ((-1 : k) ^ m.choose 2) •
        ((List.range m).reverse.map fun j => ((List.range j).map f).prod).prod := by
  have hasc : ∀ j, ((List.range j).map fun r => -f r).prod =
      ((-1 : k) ^ j) • ((List.range j).map f).prod := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      simp [List.range_succ, ih, pow_succ]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ih, hasc, smul_mul_smul_comm,
      ← pow_add, Nat.choose_succ_succ', Nat.choose_one_right]

/-- The image of the idempotent of a divided power of quiver Hecke algebras on upward or
downward strands is, up to relations, the staircase followed by the crossing of all the strands
with the sign of the block. -/
theorem sub_hom_strandsMap_mem_ideal (y : Y) (i : J) (m : ℕ) :
    ((colourDiagramMap hσ hroot hco hQ0 hQs deg).hom y
          ((upwardMap (fun i j => Q (σ i) (σ j)) hdeg).onDiagrams y
            (Canon.QuiverHecke.dividedIdempotent k degB i m)) -
        stairDots k α (π y) 1 (σ i) m [] [] * longCross k α (π y) 1 (σ i) m [] [] ∈
      ideal k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
        (fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y) (π y)
        (List.replicate m (1, σ i)) (List.replicate m (1, σ i))) ∧
    ((colourDiagramMap hσ hroot hco hQ0 hQs deg).hom y
          ((downwardMap (fun i j => Q (σ i) (σ j)) hdeg).onDiagrams y
            (Canon.QuiverHecke.dividedIdempotent k degB i m)) -
        ((-1 : k) ^ m.choose 2) •
          (stairDots k α (π y) (-1) (σ i) m [] [] * longCross k α (π y) (-1) (σ i) m [] []) ∈
      ideal k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
        (fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y) (π y)
        (List.replicate m (-1, σ i)) (List.replicate m (-1, σ i))) := by
  let Φ := colourDiagramMap hσ hroot hco hQ0 hQs deg
  let U := upwardMap (fun i j => Q (σ i) (σ j)) hdeg
  let D := downwardMap (fun i j => Q (σ i) (σ j)) hdeg
  have hB := (Canon.QuiverHecke.isNilHeckeStrand (deg := degB) (Q := fun i j => Q (σ i) (σ j))
    (fun j => hQ0 (σ j)) i).staircaseLongest_congr_prod PUnit.unit m
  constructor
  · have hl : (List.map U.letter (List.replicate m i)).map Φ.letter =
        List.replicate m (1, σ i) := by
      simp [U, Φ, colourDiagramMap, upwardMap, toLetter]
    have he : Φ.hom y (U.onDiagrams y
        (((List.range m).map fun r => (Canon.QuiverHecke.quiver degB).onStrands k i (.dot i) 1 m r
            ^ (m - 1 - r)).prod *
          ((List.range m).reverse.map fun j => ((List.range j).map
            ((Canon.QuiverHecke.quiver degB).onStrands k i (.cross i i) 2 m)).prod).prod)) =
        (stairDots k α (π y) 1 (σ i) m [] [] * longCross k α (π y) 1 (σ i) m [] []) := by
      rw [map_mul, map_mul, map_list_prod,
        map_list_prod, map_list_prod, map_list_prod, stairDots, longCross]
      simp only [List.map_map]
      congr 2
      · refine List.map_congr_left fun r hr => ?_
        simp only [Function.comp_apply, map_pow]
        rw [(hom_upwardMap_onStrands hdeg hσ hroot hco hQ0 hQs y i m r).1 (List.mem_range.1 hr)]
        simp
      · refine List.map_congr_left fun j hj => ?_
        simp only [Function.comp_apply, map_list_prod, List.map_map]
        congr 1
        refine List.map_congr_left fun r hr => ?_
        simp only [Function.comp_apply]
        rw [(hom_upwardMap_onStrands hdeg hσ hroot hco hQ0 hQs y i m r).2 (by
          have := List.mem_range.1 hr
          have := List.mem_range.1 (List.mem_reverse.1 hj)
          omega)]
        simp
    have h1 := Φ.mem_ideal y _ _ _ ((Canon.TwoKacMoody.respects_upwardMap (R := R)
        (Q := fun i j => Q (σ i) (σ j)) hdeg).congr (lam := y) hB)
    rw [map_sub, he, hl] at h1
    exact h1
  · have hl : (List.map D.letter (List.replicate m i)).map Φ.letter =
        List.replicate m ((-1), σ i) := by
      simp [D, Φ, colourDiagramMap, downwardMap, toLetter]
    have he : Φ.hom y (D.onDiagrams y
        (((List.range m).map fun r => (Canon.QuiverHecke.quiver degB).onStrands k i (.dot i) 1 m r
            ^ (m - 1 - r)).prod *
          ((List.range m).reverse.map fun j => ((List.range j).map
            ((Canon.QuiverHecke.quiver degB).onStrands k i (.cross i i) 2 m)).prod).prod)) =
        ((-1 : k) ^ m.choose 2) • (stairDots k α (π y) (-1) (σ i) m [] [] * longCross k α (π y)
            (-1) (σ i) m [] []) := by
      rw [← mul_smul_comm, longCross, ← longProd_neg, map_mul, map_mul, map_list_prod,
        map_list_prod, map_list_prod, map_list_prod, stairDots]
      simp only [List.map_map]
      congr 2
      · refine List.map_congr_left fun r hr => ?_
        simp only [Function.comp_apply, map_pow]
        rw [(hom_downwardMap_onStrands hdeg hσ hroot hco hQ0 hQs y i m r).1 (List.mem_range.1 hr)]
        simp
      · refine List.map_congr_left fun j hj => ?_
        simp only [Function.comp_apply, map_list_prod, List.map_map]
        congr 1
        refine List.map_congr_left fun r hr => ?_
        simp only [Function.comp_apply]
        rw [(hom_downwardMap_onStrands hdeg hσ hroot hco hQ0 hQs y i m r).2 (by
          have := List.mem_range.1 hr
          have := List.mem_range.1 (List.mem_reverse.1 hj)
          omega)]
        simp
    have h1 := Φ.mem_ideal y _ _ _ ((Canon.TwoKacMoody.respects_downwardMap (R := R)
        (Q := fun i j => Q (σ i) (σ j)) hdeg
      fun i j => hQs (σ i) (σ j)).congr (lam := y) hB)
    rw [map_sub, he, hl] at h1
    exact h1

include hdeg in
/-- The image of the idempotent of a divided power in the slice presentation absorbs, and is
absorbed by, the staircase followed by the crossing of all the strands with the sign of the
block. -/
theorem dividedIdempotent_image_absorb (y : Y) (s : Canon.SignedIndex J) (m : ℕ) :
    let c := colourLetter σ (toLetter s)
    let E := (colourDiagramMap hσ hroot hco hQ0 hQs deg).hom y
      (Canon.TwoKacMoody.dividedIdempotent k R deg (fun i j => Q (σ i) (σ j)) s m)
    let d := (if c.1 = 1 then (1 : k) else (-1) ^ m.choose 2) •
        (stairDots k α (π y) c.1 c.2 m [] [] * longCross k α (π y) c.1 c.2 m [] [])
    E * d - E ∈ ideal k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
        (fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y) (π y)
        (List.replicate m c) (List.replicate m c) ∧
      d * E - d ∈ ideal k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
        (fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y) (π y)
        (List.replicate m c) (List.replicate m c) := by
  intro c E d
  let Φ := colourDiagramMap hσ hroot hco hQ0 hQs deg
  have hl : (List.replicate m s).map Φ.letter = List.replicate m c := List.map_replicate ..
  have hE : E ∈ cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
      (π y) (List.replicate m c) (List.replicate m c) := hl ▸ Φ.mem_cells y _ _ _
    (Canon.GradedTwoQuiver.homogeneousDiagrams_le _ _ _ _
      (Canon.TwoKacMoody.dividedIdempotent_mem hdeg.balanced y s m))
  have mem : ∀ {a b}, (Canon.TwoKacMoody.presentation R deg fun i j => Q (σ i) (σ j)).Congr y
      (List.replicate m s) (List.replicate m s) a b →
      Φ.hom y a - Φ.hom y b ∈ ideal k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
        (Gen.cod (invCod h)) (fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y) (π y)
        (List.replicate m c) (List.replicate m c) := fun {a b} e => by
    rw [← map_sub]
    exact hl ▸ Φ.mem_ideal y _ _ _ e
  have hd : (if c.1 = 1 then (1 : k) else (-1) ^ m.choose 2) •
      (stairDots k α (π y) c.1 c.2 m [] [] * longCross k α (π y) c.1 c.2 m [] []) ∈
      cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
        (π y) (List.replicate m c) (List.replicate m c) :=
    Submodule.smul_mem _ _ (mul_mem_cells
      (by simpa using stairDots_mem_cells (k := k) (α := α) (π y) c.1 c.2 m [] [])
      (by simpa using longCross_mem_cells (k := k) (α := α) (π y) c.1 c.2 m [] []))
  suffices ∃ (D : (Canon.TwoKacMoody.quiver R deg).DiagramAlgebra k),
      Φ.hom y D - (if c.1 = 1 then (1 : k) else (-1) ^ m.choose 2) •
        (stairDots k α (π y) c.1 c.2 m [] [] * longCross k α (π y) c.1 c.2 m [] []) ∈
        ideal k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
          (fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y) (π y)
          (List.replicate m c) (List.replicate m c) ∧
      (Canon.TwoKacMoody.presentation R deg fun i j => Q (σ i) (σ j)).Congr y
        (List.replicate m s) (List.replicate m s)
        (Canon.TwoKacMoody.dividedIdempotent k R deg (fun i j => Q (σ i) (σ j)) s m * D)
        (Canon.TwoKacMoody.dividedIdempotent k R deg (fun i j => Q (σ i) (σ j)) s m) ∧
      (Canon.TwoKacMoody.presentation R deg fun i j => Q (σ i) (σ j)).Congr y
        (List.replicate m s) (List.replicate m s)
        (D * Canon.TwoKacMoody.dividedIdempotent k R deg (fun i j => Q (σ i) (σ j)) s m) D by
    obtain ⟨D, hD, h₁, h₂⟩ := this
    have e₁ := mem h₁
    have e₂ := mem h₂
    rw [map_mul] at e₁ e₂
    refine ⟨?_, ?_⟩
    · have := sub_mem e₁ (mul_mem_ideal_of_mem_cells' hE hD)
      refine cast ?_ this
      congr 1
      rw [mul_sub]
      abel
    · have := add_mem (sub_mem e₂ (mul_mem_ideal_of_mem_cells hD hE)) hD
      refine cast ?_ this
      congr 1
      rw [sub_mul]
      abel
  cases s with
  | pos i =>
    refine ⟨(upwardMap (fun i j => Q (σ i) (σ j)) hdeg).onDiagrams y
      (Canon.QuiverHecke.dividedIdempotent k degB i m), ?_, ?_, ?_⟩
    · simpa [c, toLetter, colourLetter] using
        (sub_hom_strandsMap_mem_ideal hdeg hσ hroot hco hQ0 hQs y i m).1
    all_goals
      rw [Canon.TwoKacMoody.upwardMap_dividedIdempotent]
      exact Canon.TwoKacMoody.isIdempotent_dividedIdempotentPos y i m (hQ0 (σ i))
  | neg i =>
    refine ⟨(downwardMap (fun i j => Q (σ i) (σ j)) hdeg).onDiagrams y
      (Canon.QuiverHecke.dividedIdempotent k degB i m), ?_, ?_, ?_⟩
    · simpa [c, toLetter, colourLetter] using
        (sub_hom_strandsMap_mem_ideal hdeg hσ hroot hco hQ0 hQs y i m).2
    · exact (Canon.TwoKacMoody.downwardMap_dividedIdempotent hdeg y i m (hQ0 (σ i))).2
    · exact (Canon.TwoKacMoody.downwardMap_dividedIdempotent hdeg y i m (hQ0 (σ i))).1

end KacMoody.RouquierBridge
