/-
The values of pure braids of diagrams.
-/
import Canon.Lemmas.Braid.PureInclusion
import Canon.Lemmas.FiniteTypeFoundations.QTangle.BraidLeading
import Canon.Lemmas.FiniteTypeFoundations.QTangle.TwistBraid
import Canon.Lemmas.StrandChord.BraidRepStabilise

/-!
# Deep pure braids in diagrams

Straight strands added to a pure braid add strands without chords to its series, and conjugation
by a braid renames the strands in the lowest term of a deep braid. A diagram of a pure braid has
the series of the braid between two elements that begin with `1`.

## Main results

* `FiniteTypeFoundations.strandsValue_inclLE`: straight strands.
* `FiniteTypeFoundations.component_strandsValue_conj`: conjugates.
* `FiniteTypeFoundations.QTangleDecomposition.exists_strands_pure`: diagrams of pure braids.
-/

noncomputable section

namespace FiniteTypeFoundations

open Kontsevich StrandChord StrandChord.MonomialCoherence Braid BraidGroup SemidirectProduct
open StrandChord.SlicedPlat
open StrandChord.CompletedChordAlgebra (pull glue)

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)} {n N : ℕ}

/-- Straight strands carry no chord. -/
theorem strandsValue_inclLE (hΦ : IsAssociator R Φ) (h : n ≤ N) (p : ↥(PureBraidGroup n)) :
    strandsValue hΦ N (PureBraidGroup.inclLE h p) =
      pullU R (firstStrands N n) (strandsValue hΦ n p) := by
  induction N, h using Nat.le_induction with
  | base =>
    rw [PureBraidGroup.inclLE_self, MonoidHom.id_apply, show firstStrands n n = some from
      funext fun c => by simp [firstStrands], pullU_some]
  | succ N h ih =>
    rw [PureBraidGroup.inclLE_succ_apply h, strandsValue_apply, PureBraidGroup.coe_inclSucc]
    refine (left_braidRepOfPair_inclSucc hΦ.isBraidingPair N _).trans ?_
    refine (congrArg (pullU R (BraidRep.addLast N)) ih).trans (pullU_pullU_eq R _ _ _ (fun c => ?_) _)
    unfold BraidRep.addLast firstStrands
    by_cases h1 : c.val < n
    · simp [h1, h1.trans_le h]
    · by_cases h2 : c.val < N <;> simp [h1, h2]

/-- The conjugate of a pure braid by a braid. -/
def pureConj (g : BraidGroup n) (p : ↥(PureBraidGroup n)) : ↥(PureBraidGroup n) :=
  ⟨g * p * g⁻¹, Subgroup.Normal.conj_mem inferInstance _ p.2 g⟩

/-- **Conjugation renames the strands of the lowest term.** -/
theorem component_strandsValue_conj (hΦ : IsAssociator R Φ) (g : BraidGroup n) {a : ℕ}
    {p : ↥(PureBraidGroup n)} (hp : p ∈ pureLCS n a) :
    ((strandsValue hΦ n (pureConj g p) : CompletedChordAlgebra R (Fin n)) - 1 ∈
        GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin n)) (a + 1)) ∧
      GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) (a + 1)
          ((strandsValue hΦ n (pureConj g p) : CompletedChordAlgebra R (Fin n)) - 1) =
        ChordAlgebra.pull R (fun c => some ((toPerm n g).symm c))
          (GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) (a + 1)
            ((strandsValue hΦ n p : CompletedChordAlgebra R (Fin n)) - 1)) := by
  have hright : ∀ β, (braidRep hΦ n β).right = toPerm n β :=
    right_braidRepOfPair hΦ.isBraidingPair n
  have hge := GradedCompletion.sub_one_mem_degreeGE_of_mem_lowerCentralSeries
    (component_zero_strandsValue (n := n) hΦ) a hp
  set A := (braidRep hΦ n g).left with hA
  set P := permAut R (Fin n) (toPerm n g) (strandsValue hΦ n p) with hP
  have e : strandsValue hΦ n (pureConj g p) = A * P * A⁻¹ := by
    rw [strandsValue_apply]
    simp [pureConj, map_mul, map_inv, hright, PureBraidGroup.mem_iff.mp p.2, hA, hP,
      strandsValue_apply, mul_assoc]
  have hcomp : ∀ d, GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) d
      ((P : CompletedChordAlgebra R (Fin n)) - 1) =
        ChordAlgebra.pull R (fun c => some ((toPerm n g).symm c))
          (GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) d
            ((strandsValue hΦ n p : CompletedChordAlgebra R (Fin n)) - 1)) := fun d => by
    rw [show (P : CompletedChordAlgebra R (Fin n)) - 1 =
        pull R (fun c => some ((toPerm n g).symm c))
          ((strandsValue hΦ n p : CompletedChordAlgebra R (Fin n)) - 1) by
      rw [map_sub, map_one]; rfl, CompletedChordAlgebra.component_pull]
  have hPge : (P : CompletedChordAlgebra R (Fin n)) - 1 ∈
      GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin n)) (a + 1) := by
    rw [GradedCompletion.mem_degreeGE] at hge ⊢
    intro d hd
    rw [hcomp, hge d hd, map_zero]
  have hsub : (strandsValue hΦ n (pureConj g p) : CompletedChordAlgebra R (Fin n)) - 1 =
      (A : CompletedChordAlgebra R (Fin n)) * ((P : CompletedChordAlgebra R (Fin n)) - 1) *
        (A⁻¹ : (CompletedChordAlgebra R (Fin n))ˣ) := by
    rw [e, mul_sub, sub_mul, mul_one, Units.mul_inv, Units.val_mul, Units.val_mul]
  have hA0 := BraidRep.component_zero_val_left_braidRep hΦ n g
  rw [hsub]
  refine ⟨GradedCompletion.mem_degreeGE.mpr fun d hd => ?_, ?_⟩
  · rw [GradedCompletion.mem_degreeGE] at hPge
    rw [GradedCompletion.component_mul, Finset.sum_eq_zero]
    intro q hq
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
    rw [GradedCompletion.component_mul, Finset.sum_eq_zero, zero_mul]
    intro r hr
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hr
    rw [hPge r.2 (by omega), mul_zero]
  · rw [GradedCompletion.component_mul_mul_of_component_zero hA0
      (GradedCompletion.component_zero_of_mul_eq_one A.mul_inv hA0) hPge, hcomp]

/-- The constant term of the element that re-brackets a word is `1`. -/
theorem component_zero_wordComb (hΦ : IsAssociator R Φ) (w : NonAssocWord Bool) :
    GradedCompletion.component (ChordAlgebra.degreePart R (Fin N)) 0
      (wordComb hΦ N w : CompletedChordAlgebra R (Fin N)) = 1 := by
  have key : ∀ (u : FreeMagma Unit) (k : ℕ),
      GradedCompletion.component (ChordAlgebra.degreePart R (Fin N)) 0
        (comb hΦ N 0 u k : CompletedChordAlgebra R (Fin N)) = 1 := by
    intro u
    induction u using FreeMagma.recOnMul with
    | ih1 x => exact fun k => GradedCompletion.component_zero_one
    | ih2 a b iha ihb =>
      intro k
      rw [comb_mul, Units.val_mul, Units.val_mul,
        GradedCompletion.component_zero_mul, GradedCompletion.component_zero_mul, iha, ihb,
        mul_one, mul_one]
      change GradedCompletion.component _ 0 (pull R _ hΦ.unit.val) = 1
      rw [CompletedChordAlgebra.component_pull, hΦ.val_unit, hΦ.component_zero, map_one]
  unfold wordComb MonomialCoherence.combWord
  generalize Level.unsigned w = u
  induction u using WithOne.recOneCoe with
  | one => exact GradedCompletion.component_zero_one
  | coe u => exact key u 0

namespace QTangleDecomposition

variable {X : Type} [DecidableEq X] {D : QTangleDecomposition X}

/-- **The value of the diagram of a pure braid.** -/
theorem exists_strands_pure [NeZero N] (hΦ : IsAssociator R Φ) (hD : IsBraidWord D.slabWord)
    (hN : (Level.signList D.top).length = N) (p : ↥(PureBraidGroup N))
    (hp : wordBraid (σNat N) D.slabWord = (p : BraidGroup N)) :
    ∃ e : Fin N ≃ X, (∀ a, D.closed (e a) = false ∧
        D.entryPlace (e a) = (!D.isUp (0, (a : ℕ)), (a : ℕ)) ∧
        D.exitPlace (e a) = (D.isUp (0, (a : ℕ)), (a : ℕ))) ∧
      D.compositeValue Φ = glue R (fun a => (e a, 0)) (fun a => !D.isUp (0, (a : ℕ)))
        ((wordComb hΦ N D.top * strandsValue hΦ N p * (wordComb hΦ N D.bottom)⁻¹ :
          (CompletedChordAlgebra R (Fin N))ˣ) : CompletedChordAlgebra R (Fin N)) := by
  have hprod := prod_stepEl_levels hΦ N (ls := D.levels) (t := D.top) (b := D.bottom) D.joins
    (fun l hl => isBraidWord_levelSlab hD hl) hN.le
  rw [show (D.levels.map fun l => (levelSlab l).toList).reverse.flatten = D.slabWord from rfl,
    hp] at hprod
  have hright : (braidRep hΦ N (p : BraidGroup N)).right = 1 :=
    (right_braidRepOfPair hΦ.isBraidingPair N _).trans (PureBraidGroup.mem_iff.mp p.2)
  have hpure : (D.levels.map fun l : Level => l.shape.stepPerm N [] [] 0).prod = 1 := by
    have h := congrArg rightHom hprod
    simp only [map_mul, map_inv, rightHom_eq_right, right_inl, hright, map_list_prod,
      List.map_map, inv_one, mul_one] at h
    rw [← h]
    refine congrArg List.prod (List.map_congr_left fun l _ => ?_)
    simp [Level.Shape.stepEl]
  obtain ⟨e, he, hv⟩ := exists_strands hD hN hΦ hpure
  refine ⟨e, he, hv.trans (congrArg (glue R _ _) ?_)⟩
  rw [hprod]
  simp [strandsValue_apply, hright]

end QTangleDecomposition

end FiniteTypeFoundations

end
