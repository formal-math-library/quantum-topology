/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.ClosedRim
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.RimFactors
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.OuterMiddles
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.Union
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Weights.CollarNames

/-!
# The middles of the rim on the outer end of a collar

Over the triangles of the rim at a coupon the middles on the outer end of its collar are named
middles of the collar or, at the halves of the slits, middles on the inner end.  So labels and
states that agree with values on the collar give as cells on a sheet those of the outer end.

## Main definitions

* `FurtherProofs.HQFTComparison.outerSide`, `outerMiddle`: the middles.

## Main results

* `FurtherProofs.HQFTComparison.sheetCells_eq_outerCells`: the cells on a sheet.
-/

open Set Function CategoryTheory TensorCat DefectTQFT DefectTQFT.TetraSystem HQFT
open FieldTheoryResults FieldTheoryResults.SurgeryHQFT HQFTExterior FieldTheoryResults.CutExterior FieldTheoryResults.PinchCollar

universe w w' v' v u

noncomputable section

namespace FurtherProofs.HQFTComparison

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}
  (Q : SurgeryPresentation P) (c : Fin P.graph.coupons)

/-- The middle over a side of a triangle of the rim, on the outer end of a collar. -/
abbrev outerSide (i : SideIndex P.graph c) : ((Q.layout.segment c).doublePattern Q.word).Space :=
  outerTriangle Q ⟨c, i.1, i.2.1, i.2.2.1⟩
    (edgeMiddle (i.2.2.2.succAbove 0) (i.2.2.2.succAbove 1))

/-- The middle over a triangle of the rim, on the outer end of a collar. -/
abbrev outerMiddle (i : Bool × Fin (P.graph.size c) × Fin 4) :
    ((Q.layout.segment c).doublePattern Q.word).Space :=
  outerTriangle Q ⟨c, i.1, i.2.1, i.2.2⟩ stdSimplex.barycenter

/-- A middle over a side of the rim is one of an edge of the collar. -/
theorem outerSide_mem_edgeCentres (i : SideIndex P.graph c) :
    outerSide Q c i ∈ (Q.layout.collarOf c).edgeCentres := by
  set d := (Q.layout.segment c).doubleIndex (rimCell Q ⟨c, i.1, i.2.1, i.2.2.1⟩)
  convert (Q.layout.collarOf c).sideCentre_mem
    (((Q.layout.segment c).doublePattern Q.word).outerFace id d) i.2.2.2 using 1
  unfold sideCentre edgeCentre
  rw [← map_edgeMiddle]
  refine Eq.trans ?_ (((Q.layout.segment c).doublePattern Q.word).cell_outerFace id d _).symm
  exact congrArg (((Q.layout.segment c).doublePattern Q.word).outer ·)
    (DFunLike.congr_fun ((Q.layout.segment c).doublePattern_tri Q.word _) _).symm

/-- A middle over a triangle of the rim is one of a face of the collar. -/
theorem outerMiddle_mem_faceCentres (i : Bool × Fin (P.graph.size c) × Fin 4) :
    outerMiddle Q c i ∈ (Q.layout.collarOf c).faceCentres := by
  set d := (Q.layout.segment c).doubleIndex (rimCell Q ⟨c, i.1, i.2.1, i.2.2⟩)
  refine (Q.layout.collarOf c).mem_faceCentres.2
    ⟨(((Q.layout.segment c).doublePattern Q.word).outerFace id d).1,
      (((Q.layout.segment c).doublePattern Q.word).outerFace id d).2, ?_⟩
  refine (((Q.layout.segment c).doublePattern Q.word).cell_outerFace id d _).trans ?_
  exact congrArg (((Q.layout.segment c).doublePattern Q.word).outer ·)
    (DFunLike.congr_fun ((Q.layout.segment c).doublePattern_tri Q.word _) _)

/-- A side of the rim on the outer end, by the opposite corner. -/
theorem outerSide_eq (b : Bool) (j : Fin (P.graph.size c)) (m : Fin 4) (l : Fin 3) :
    outerSide Q c (b, j, m, l) = ((Q.layout.segment c).doublePattern Q.word).outer
      ((Q.layout.segment c).doubleTri Q.word ((j, sideCell m), !b)
        (stdSimplex.map l.succAbove stdSimplex.barycenter)) := by
  refine congrArg (fun q => ((Q.layout.segment c).doublePattern Q.word).outer
    ((Q.layout.segment c).doubleTri Q.word ((j, sideCell m), !b) q)) ?_
  show edgeMiddle (l.succAbove 0) (l.succAbove 1) = _
  rw [← map_edgeMiddle, edgeMiddle, stdSimplex.map_comp_apply]
  exact congrArg (fun g => stdSimplex.map g stdSimplex.barycenter)
    (funext fun a => by fin_cases a <;> rfl)

/-- **The sides of the halves of the gaps of a slot on the outer end.** -/
theorem outerSide_half (b : Bool) (j : Fin (P.graph.size c)) :
    let s := Q.layout.segment c
    (∀ v : Bool, outerSide Q c (b, j, bif v then 3 else 0, 0) =
        s.edgePoint Q.word (.inr (.inl ((j, v, !b), true)))) ∧
      (∀ v : Bool, outerSide Q c (b, j, bif v then 3 else 0, 2) =
        s.edgePoint Q.word (.inr (.inl ((j, v, !b), false)))) ∧
      ∀ v : Bool, outerSide Q c (b, j, bif v then 3 else 0, 1) =
        s.edgePoint Q.word
          (.inr (.inr (s.gapAt (!b) (bif v then Fin.succ j else Fin.castSucc j), true))) := by
  intro s
  refine ⟨fun v => ?_, fun v => ?_, fun v => ?_⟩
  all_goals rw [outerSide_eq]; cases v
  exacts [(s.outer_halfSide Q.word (j, false, !b)).1, (s.outer_halfSide Q.word (j, true, !b)).1,
    (s.outer_halfSide Q.word (j, false, !b)).2.1, (s.outer_halfSide Q.word (j, true, !b)).2.1,
    (s.outer_halfSide Q.word (j, false, !b)).2.2, (s.outer_halfSide Q.word (j, true, !b)).2.2]

/-- **The halves of the slit of a slot on the outer end** are those on the inner end. -/
theorem outerSide_slit (b : Bool) (j : Fin (P.graph.size c)) :
    let s := Q.layout.segment c
    outerSide Q c (b, j, 1, 2) = s.innerSide Q.word ((j, .inl true), !b) 2 ∧
      outerSide Q c (b, j, 2, 0) = s.innerSide Q.word ((j, .inl false), !b) 0 := by
  intro s
  constructor <;> rw [outerSide_eq]
  exacts [s.outer_slitSide Q.word j true (!b), s.outer_slitSide Q.word j false (!b)]

/-- **The middles of the triangles of a slot on the outer end.** -/
theorem outerMiddle_eq (b : Bool) (j : Fin (P.graph.size c)) (m : Fin 4) :
    let s := Q.layout.segment c
    outerMiddle Q c (b, j, m) = s.facePoint Q.word
      (![.inr (.inl (j, false, !b)), .inl ((j, .inl true), !b), .inl ((j, .inl false), !b),
        .inr (.inl (j, true, !b))] m) := by
  intro s
  fin_cases m
  exacts [s.outer_halfMiddle Q.word (j, false, !b), s.outer_slitMiddle Q.word j true (!b),
    s.outer_slitMiddle Q.word j false (!b), s.outer_halfMiddle Q.word (j, true, !b)]

variable {J I₀ : Type*} {χ' : P.bare.W → J} {s' : P.bare.W → I₀}
  {μ : ((Q.layout.segment c).doublePattern Q.word).Space → J}
  {r : ((Q.layout.segment c).doublePattern Q.word).Space → I₀}
  (hμ : ∀ b i m l, χ' (cellSide P.graph c b i m (l.succAbove 0) (l.succAbove 1)) =
    μ (outerSide Q c (b, i, m, l)))
  (hr : ∀ b i m, s' (cellMiddle P.graph c b i m) = r (outerMiddle Q c (b, i, m)))

include hμ hr in
/-- **The cells on a sheet of the rim** are those on the outer end of the collar. -/
theorem sheetCells_eq_outerCells (b : Bool) :
    sheetCells P.graph c b χ' s' = List.ofFn ((Q.layout.segment c).outerCells
      (μ ∘ (Q.layout.segment c).edgePoint Q.word) (r ∘ (Q.layout.segment c).facePoint Q.word)
      (!b)) := by
  let s := Q.layout.segment c
  have hs : ∀ (v : Bool) (j : Fin (P.graph.size c)),
      χ' (cellSide P.graph c b j (bif v then 3 else 0) 1 2) =
          μ (s.edgePoint Q.word (.inr (.inl ((j, v, !b), true)))) ∧
        χ' (cellSide P.graph c b j (bif v then 3 else 0) 0 1) =
          μ (s.edgePoint Q.word (.inr (.inl ((j, v, !b), false)))) ∧
        χ' (cellSide P.graph c b j (bif v then 3 else 0) 0 2) =
          μ (s.edgePoint Q.word
            (.inr (.inr (s.gapAt (!b) (bif v then Fin.succ j else Fin.castSucc j), true)))) :=
    fun v j => ⟨(hμ b j _ 0).trans (congrArg μ ((outerSide_half Q c b j).1 v)),
      (hμ b j _ 2).trans (congrArg μ ((outerSide_half Q c b j).2.1 v)),
      (hμ b j _ 1).trans (congrArg μ ((outerSide_half Q c b j).2.2 v))⟩
  refine congrArg List.ofFn (funext fun j => ?_)
  have h₀ := hs false j
  have h₃ := hs true j
  simp only [cond_true, cond_false] at h₀ h₃
  simp only [h₀.1, h₀.2.1, h₃.1, h₃.2.1, h₃.2.2, hr, outerMiddle_eq]
  refine congrArg (CouponRows.Cell.mk _ _ _ _ _) (funext fun m => ?_)
  fin_cases m <;> rfl

include hμ in
/-- The first and the last side of a sheet are those at the ends of the segment. -/
theorem firstSide_lastSide_eq :
    let s := Q.layout.segment c
    χ' (firstSide P.graph c false) = μ (s.edgePoint Q.word (.inr (.inr (s.gapAt true 0, true)))) ∧
      χ' (lastSide P.graph c false) =
        μ (s.edgePoint Q.word (.inr (.inr (s.gapAt true (Fin.last s.size), true)))) := by
  intro s
  constructor
  · refine (hμ false ⟨0, P.graph.size_pos c⟩ 0 1).trans (congrArg μ ?_)
    exact ((outerSide_half Q c false ⟨0, P.graph.size_pos c⟩).2.2 false)
  · refine (hμ false _ 3 1).trans (congrArg μ ?_)
    refine (((outerSide_half Q c false
      ⟨P.graph.size c - 1, Nat.sub_one_lt (P.graph.size_pos c).ne'⟩).2.2 true)).trans ?_
    refine congrArg (fun i => s.edgePoint Q.word (.inr (.inr (s.gapAt true i, true)))) ?_
    exact Fin.ext (Nat.succ_pred_eq_of_pos (P.graph.size_pos c))

end FurtherProofs.HQFTComparison

end
