/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.InnerFactor
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.OuterSides
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.InnerMatch
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.KernelModel
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Weights.CollarFactor

/-!
# The factors of a coupon at the two ends of its collar

With labels and states of finitely many degrees on a collar, those on its inner end the values of
the squeezed book, the factor of the coupon there and the factor on the rim at the outer end are
the conditions and dimensions of its arcs times weights of morphisms of slits on the cells.

## Main definitions

* `FurtherProofs.HQFTComparison.slitConds`: the conditions and dimensions of the arcs.
* `FurtherProofs.HQFTComparison.outerFactor`: the factor at the outer end.

## Main results

* `FurtherProofs.HQFTComparison.innerFactor_eq_slotsFactor`: the inner end.
* `FurtherProofs.HQFTComparison.eq_slotsFactor_of_partFactor`: the outer end.
-/

open Set Function CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open DefectTQFT DefectTQFT.TetraSystem
open FieldTheoryResults.RimSystem FieldTheoryResults.PinchCollar
open scoped Classical

universe w w' v' v u

noncomputable section

namespace FurtherProofs.HQFTComparison

open FieldTheoryResults.SurgeryHQFT FieldTheoryResults.CutExterior FieldTheoryResults.CouponRows FieldTheoryResults.CouponWeights
open HQFT HQFT.StateSum TensorCat.Grading TensorCat.Grading.GCentre DefectTQFT.SurgeryHQFT
open CenterInduction Pivotal CategoryTheory.Semisimple
open CategoryTheory.PivotalCategoryB (categoryDim)
open _root_.StateSum (scalarTraceForm)

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} (hγ : γ.IsGFusion k) (R : Reps k γ)
  [IsIdempotentComplete C]
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A} {φ : FundamentalGroup.Concat X x ≃* G}
  (dec : ∀ (a : G) (A : γ.GCentre),
    (Crossing.structure' hγ.anchor cr).grading.component a A → ColourSplit R a A)
  {P : Filling (Crossing.structure' hγ.anchor cr) φ} (Q : SurgeryPresentation P)
  (κ : Choices hγ R dec P)

/-- The conditions of the arcs that end at a coupon, and the conditions and dimensions of those
that start there, for labels on the squeezed book. -/
def slitConds (χ : Q.layout.squeezedSet → R.Label) (c : Fin P.graph.coupons) : k :=
  (∏ j : Fin (P.graph.size c),
    if χ (cutSide hγ Q c ((j, .inl true), false) 2) =
          upperAt hγ R dec P κ (sideArc P.graph c true j) ∧
        χ (cutSide hγ Q c ((j, .inl false), false) 0) =
          lowerAt hγ R dec P κ (sideArc P.graph c true j) then (1 : k)
    else 0) *
  ∏ j : Fin (P.graph.size c),
    if χ (cutSide hγ Q c ((j, .inl true), true) 2) = upperAt hγ R dec P κ ⟨c, j⟩ ∧
        χ (cutSide hγ Q c ((j, .inl false), true) 0) = lowerAt hγ R dec P κ ⟨c, j⟩ then
      categoryDim k (R.S 1) ^ 2 *
        (R.weight (upperAt hγ R dec P κ ⟨c, j⟩) * R.weight (lowerAt hγ R dec P κ ⟨c, j⟩))⁻¹
    else 0

omit [IsAdditiveSpherical k C]
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)] in
/-- **Values at middles of edges of one image agree** when those on the inner end are values on the
squeezed book: off the inner end the collar is one-to-one. -/
theorem eq_of_couponCollar_eq {J : Type*} {c : Fin P.graph.coupons}
    {μ : ((Q.layout.segment c).doublePattern Q.word).Space → J} {val : Q.layout.squeezedSet → J}
    (hμ : ∀ d l, μ ((Q.layout.segment c).innerSide Q.word d l) = val (cutSide hγ Q c d l))
    {v v' : ((Q.layout.segment c).doublePattern Q.word).Space}
    (hv : v ∈ (Q.layout.collarOf c).edgeCentres) (hv' : v' ∈ (Q.layout.collarOf c).edgeCentres)
    (he : couponCollar Q c v = couponCollar Q c v') : μ v = μ v' := by
  let seg := Q.layout.segment c
  by_cases hi : v ∈ Q.layout.collarInner c
  swap
  · rw [eq_of_heq (Sigma.mk.inj (Q.layout.sigma_eq_of_notMem_collarInner hi he)).2]
  by_cases hi' : v' ∈ Q.layout.collarInner c
  swap
  · rw [eq_of_heq (Sigma.mk.inj (Q.layout.sigma_eq_of_notMem_collarInner hi' he.symm)).2]
  rcases (seg.mem_edgeCentres_iff Q.word v).1 hv with ⟨y, rfl⟩ | ⟨d, l, rfl⟩
  · exact absurd hi (seg.edgePoint_height_ne_zero Q.word y)
  rcases (seg.mem_edgeCentres_iff Q.word v').1 hv' with ⟨y, rfl⟩ | ⟨d', l', rfl⟩
  · exact absurd hi' (seg.edgePoint_height_ne_zero Q.word y)
  refine (hμ d l).trans ((congrArg val (Subtype.ext ?_)).trans (hμ d' l').symm)
  exact (Q.layout.collar_innerSide c d l).symm.trans
    (he.trans (Q.layout.collar_innerSide c d' l'))

omit [IsAdditiveSpherical k C]
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)] in
/-- The same at middles of faces. -/
theorem eq_of_couponCollar_eq_middle {I : Type*} {c : Fin P.graph.coupons}
    {r : ((Q.layout.segment c).doublePattern Q.word).Space → I} {val : Q.layout.squeezedSet → I}
    (hr : ∀ d, r ((Q.layout.segment c).innerMiddle Q.word d) = val (cutMiddle hγ Q c d))
    {v v' : ((Q.layout.segment c).doublePattern Q.word).Space}
    (hv : v ∈ (Q.layout.collarOf c).faceCentres) (hv' : v' ∈ (Q.layout.collarOf c).faceCentres)
    (he : couponCollar Q c v = couponCollar Q c v') : r v = r v' := by
  let seg := Q.layout.segment c
  by_cases hi : v ∈ Q.layout.collarInner c
  swap
  · rw [eq_of_heq (Sigma.mk.inj (Q.layout.sigma_eq_of_notMem_collarInner hi he)).2]
  by_cases hi' : v' ∈ Q.layout.collarInner c
  swap
  · rw [eq_of_heq (Sigma.mk.inj (Q.layout.sigma_eq_of_notMem_collarInner hi' he.symm)).2]
  rcases (seg.mem_faceCentres_iff Q.word v).1 hv with ⟨y, rfl⟩ | ⟨d, rfl⟩
  · exact absurd hi (seg.facePoint_height_ne_zero Q.word y)
  rcases (seg.mem_faceCentres_iff Q.word v').1 hv' with ⟨y, rfl⟩ | ⟨d', rfl⟩
  · exact absurd hi' (seg.facePoint_height_ne_zero Q.word y)
  refine (hr d).trans ((congrArg val (Subtype.ext ?_)).trans (hr d').symm)
  exact (Q.layout.collar_innerMiddle c d).symm.trans
    (he.trans (Q.layout.collar_innerMiddle c d'))

variable {R} in
omit [IsIdempotentComplete C]
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)] in
/-- A label of the finite family is itself there. -/
theorem finLabel_incl {F : Finset G} (j₀ j : R.FinLabel F) :
    finLabel R F j₀ (R.incl F j) = j := by
  rw [finLabel, dif_pos (show (R.incl F j).1 ∈ F from j.1.2)]
  rfl

variable {F : Finset G} (hF : ∀ a, (upperAt hγ R dec P κ a).1 ∈ F ∧ (lowerAt hγ R dec P κ a).1 ∈ F)
  (c : Fin P.graph.coupons) {N : ℕ}

/-- The factor of a coupon, read at the outer end of its collar. -/
def outerFactor (μ : ((Q.layout.segment c).doublePattern Q.word).Space → R.FinLabel F)
    (r : ((Q.layout.segment c).doublePattern Q.word).Space → Fin N) : k :=
  let L := (Q.layout.segment c).topLayer (μ ∘ (Q.layout.segment c).edgePoint Q.word)
    (r ∘ (Q.layout.segment c).facePoint Q.word)
  slotsFactor R.isRepresentative (fun j => R.finTraceDual j)
    (fun a b e (i : Fin N) => R.B (R.incl F a) (R.incl F b) (R.incl F e) i)
    (fun a b e (i : Fin N) => R.B' (R.incl F a) (R.incl F b) (R.incl F e) i)
    (deg := _root_.StateSum.Graded.labelDeg F)
    (_root_.StateSum.Graded.isLabelFamily_label R.isRepresentative F).mem
    (couponMate hγ R dec P κ F hF c) L.first (L.sides false (Fin.last _)) (L.list false)
    (L.list true)

variable {μ : ((Q.layout.segment c).doublePattern Q.word).Space → R.FinLabel F}
  {r : ((Q.layout.segment c).doublePattern Q.word).Space → Fin N}
  {χ : Q.layout.squeezedSet → R.Label} {s : Q.layout.squeezedSet → ℕ}
  (hμ : ∀ d l, R.incl F (μ ((Q.layout.segment c).innerSide Q.word d l)) =
    χ (cutSide hγ Q c d l))
  (hr : ∀ d, (r ((Q.layout.segment c).innerMiddle Q.word d) : ℕ) = s (cutMiddle hγ Q c d))

set_option maxHeartbeats 800000 in
include hμ hr in
/-- **The factor on the squeezed book** is that of the inner end. -/
theorem innerFactor_eq_slotsFactor :
    innerFactor hγ R dec Q κ F hF χ s c = slitConds hγ R dec Q κ χ c *
      slotsFactor R.isRepresentative (fun j => R.finTraceDual j)
        (fun a b e (i : Fin N) => R.B (R.incl F a) (R.incl F b) (R.incl F e) i)
        (fun a b e (i : Fin N) => R.B' (R.incl F a) (R.incl F b) (R.incl F e) i)
        (deg := _root_.StateSum.Graded.labelDeg F)
        (_root_.StateSum.Graded.isLabelFamily_label R.isRepresentative F).mem
        (movedMate hγ R dec P κ F hF (Q.shift c) c)
        ((Q.layout.segment c).innerFirst Q.word μ)
        (μ ((Q.layout.segment c).innerGap Q.word false (Fin.last (Q.layout.segment c).size)))
        (List.ofFn ((Q.layout.segment c).innerCells Q.word μ r false))
        (List.ofFn ((Q.layout.segment c).innerCells Q.word μ r true)) := by
  let seg := Q.layout.segment c
  let j₀ : R.FinLabel F := lowerIn hγ R dec P κ F hF ⟨c, 0, P.graph.size_pos c⟩
  have hcell : ∀ d l, finLabel R F j₀ (χ (cutSide hγ Q c d l)) =
      μ (seg.innerSide Q.word d l) := fun d l => by rw [← hμ, finLabel_incl]
  have hsheet : ∀ e, cutSheet hγ Q (fun p => finLabel R F j₀ (χ p)) s c e =
      (List.ofFn (seg.innerCells Q.word μ r e)).map (Cell.mapState Fin.val) := fun e => by
    rw [cutSheet, List.map_ofFn]
    refine congrArg List.ofFn (funext fun j => ?_)
    simp only [hcell]
    refine congrArg (FieldTheoryResults.CouponRows.Cell.mk _ _ _ _ _) (funext fun m => ?_)
    refine (hr _).symm.trans (congrArg (fun d => (r (seg.innerMiddle Q.word d) : ℕ)) ?_)
    fin_cases m <;> rfl
  have hweights : ((cutSheet hγ Q χ s c true).map fun y => R.weight y.cut) =
      (List.ofFn (seg.innerCells Q.word μ r true)).map fun y =>
        scalarTraceForm k (_root_.StateSum.Graded.label R.S F y.cut) (𝟙 _) := by
    rw [cutSheet, List.map_ofFn, List.map_ofFn]
    exact congrArg List.ofFn (funext fun j =>
      (congrArg R.weight (hμ _ _).symm).trans (R.weight_eq_scalarTraceForm _))
  have hlast : μ (seg.innerSide Q.word
      ((⟨seg.size - 1, Nat.sub_one_lt seg.size_pos.ne'⟩, .inr true), true) 1) =
      μ (seg.innerGap Q.word false (Fin.last seg.size)) := by
    rw [seg.innerGap_last Q.word false true, show Fin.last seg.size =
      (⟨seg.size - 1, Nat.sub_one_lt seg.size_pos.ne'⟩ : Fin seg.size).succ from
      Fin.ext (Nat.succ_pred_eq_of_pos seg.size_pos).symm]
    rfl
  rw [innerFactor, hweights, hsheet false, hsheet true, hcell, hcell, hlast]
  refine (mul_assoc _ _ _).trans (congrArg₂ (· * ·) rfl ?_)
  refine Eq.trans ?_ (segPairing_mul_inv_cuts R.isRepresentative (fun j => R.finTraceDual j)
    (_root_.StateSum.Graded.isLabelFamily_label R.isRepresentative F).mem
    (upperIn hγ R dec P κ F hF) (lowerIn hγ R dec P κ F hF) P.colouring.inputs P.colouring.outputs
    Q.shift (fun c => movedMate hγ R dec P κ F hF (Q.shift c) c) c _ _ _ _)
  exact congrArg₂ (· * ·) (segPairing_states _ _ _ _ _ _ _ _ _ _ _ _ _ Fin.val c _ _ _ _).symm rfl

set_option maxHeartbeats 800000 in
include hμ hr in
/-- **The factor on the rim** at the outer end, for a function with its values there. -/
theorem eq_slotsFactor_of_partFactor (hin : ∀ j, (P.colouring.inElem c j)⁻¹ ∈ F)
    (f : (((Q.layout.segment c).doublePattern Q.word).Space → R.Label) →
      (((Q.layout.segment c).doublePattern Q.word).Space → ℕ) → k)
    (hf : ∀ χ s, (∀ i i', couponCollar Q c (outerSide Q c i) = couponCollar Q c (outerSide Q c i') →
          χ (outerSide Q c i) = χ (outerSide Q c i')) →
        (∀ i i', couponCollar Q c (outerMiddle Q c i) = couponCollar Q c (outerMiddle Q c i') →
          s (outerMiddle Q c i) = s (outerMiddle Q c i')) →
        ∃ (χ' : P.bare.W → R.Label) (s' : P.bare.W → ℕ),
          (∀ b i m l, χ' (cellSide P.graph c b i m (l.succAbove 0) (l.succAbove 1)) =
            χ (outerSide Q c (b, i, m, l))) ∧
          (∀ b i m, s' (cellMiddle P.graph c b i m) = s (outerMiddle Q c (b, i, m))) ∧
          f χ s = partFactor hγ R dec P κ χ' s' c) :
    f (fun v => R.incl F (μ v)) (fun v => (r v : ℕ)) =
      slitConds hγ R dec Q κ χ c * outerFactor hγ R dec Q κ hF c μ r := by
  let seg := Q.layout.segment c
  obtain ⟨χ', s', hχ', hs', hfe⟩ := hf (fun v => R.incl F (μ v)) (fun v => (r v : ℕ))
    (fun i i' he => eq_of_couponCollar_eq hγ Q (μ := fun v => R.incl F (μ v)) (val := χ) hμ
      (outerSide_mem_edgeCentres Q c i) (outerSide_mem_edgeCentres Q c i') he)
    fun i i' he => eq_of_couponCollar_eq_middle hγ Q (r := fun v => (r v : ℕ)) (val := s) hr
      (outerMiddle_mem_faceCentres Q c i) (outerMiddle_mem_faceCentres Q c i') he
  let j₀ : R.FinLabel F := lowerIn hγ R dec P κ F hF ⟨c, 0, P.graph.size_pos c⟩
  have hμ' : ∀ b i m l, finLabel R F j₀
      (χ' (cellSide P.graph c b i m (l.succAbove 0) (l.succAbove 1))) =
        μ (outerSide Q c (b, i, m, l)) := fun b i m l => by rw [hχ', finLabel_incl]
  have hdegF : ∀ b j m (l l' : Fin 3), l < l' → (χ' (cellSide P.graph c b j m l l')).1 ∈ F := by
    intro b j m l l' hl
    obtain ⟨i, rfl, rfl⟩ : ∃ i : Fin 3, i.succAbove 0 = l ∧ i.succAbove 1 = l' := by
      revert l l'
      decide
    rw [hχ']
    exact (μ _).1.2
  have hslit : ∀ (b : Bool) (j : Fin (P.graph.size c)),
      χ' (cellSide P.graph c b j 1 0 1) = χ (cutSide hγ Q c ((j, .inl true), !b) 2) ∧
      χ' (cellSide P.graph c b j 2 1 2) = χ (cutSide hγ Q c ((j, .inl false), !b) 0) := by
    intro b j
    constructor
    · refine (hχ' b j 1 2).trans ?_
      rw [(outerSide_slit Q c b j).1, hμ]
    · refine (hχ' b j 2 0).trans ?_
      rw [(outerSide_slit Q c b j).2, hμ]
  obtain ⟨hfirst, hlast⟩ := firstSide_lastSide_eq Q c (χ' := fun p => finLabel R F j₀ (χ' p)) hμ'
  let L := seg.topLayer (μ ∘ seg.edgePoint Q.word) (r ∘ seg.facePoint Q.word)
  have hsheet : ∀ b, sheetCells P.graph c b (fun p => finLabel R F j₀ (χ' p)) s' =
      (L.list (!b)).map (Cell.mapState Fin.val) := fun b => by
    rw [sheetCells_eq_outerCells Q c (χ' := fun p => finLabel R F j₀ (χ' p))
      (r := fun v => (r v : ℕ)) hμ' hs' b, Layer.list, List.map_ofFn]
    exact congrArg List.ofFn (funext fun j => congrArg (FieldTheoryResults.CouponRows.Cell.mk _ _ _ _ _)
      (funext fun m => by fin_cases m <;> rfl))
  have hweights : ((sheetCells P.graph c false χ' s').map fun y => R.weight y.cut) =
      (L.list true).map fun y =>
        scalarTraceForm k (_root_.StateSum.Graded.label R.S F y.cut) (𝟙 _) := by
    rw [sheetCells_eq_outerCells Q c (μ := fun v => R.incl F (μ v)) (r := fun v => (r v : ℕ))
      hχ' hs' false, Layer.list, List.map_ofFn, List.map_ofFn]
    exact congrArg List.ofFn (funext fun j => R.weight_eq_scalarTraceForm _)
  rw [hfe, partFactor, couponFactor_eq hγ R dec κ F hF c hin χ' s' hdegF j₀, hweights,
    ← mul_assoc, couponPairing, hsheet false, hsheet true]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (Finset.prod_congr rfl fun j _ => ?_)
    (Finset.prod_congr rfl fun j _ => ?_)) ?_
  · rw [(hslit true j).1, (hslit true j).2]
    rfl
  · rw [arcFactor, slitSide, slitSide, cond_true, cond_false, (hslit false j).1,
      (hslit false j).2]
    rfl
  have hL : L.sides false (Fin.last seg.size) =
      μ (seg.edgePoint Q.word (.inr (.inr (seg.gapAt true (Fin.last seg.size), true)))) := by
    rw [seg.sides_topLayer]
    exact congrArg (fun g => μ (seg.edgePoint Q.word (.inr (.inr (g, true)))))
      (seg.gapAt_end false true (by simp))
  rw [hfirst, hlast, ← hL]
  refine Eq.trans ?_ (segPairing_mul_inv_cuts R.isRepresentative (fun j => R.finTraceDual j)
    (_root_.StateSum.Graded.isLabelFamily_label R.isRepresentative F).mem
    (upperIn hγ R dec P κ F hF) (lowerIn hγ R dec P κ F hF) P.colouring.inputs P.colouring.outputs
    (fun _ => 1) (couponMate hγ R dec P κ F hF) c L.first (L.sides false (Fin.last seg.size))
    (L.list false) (L.list true))
  exact congrArg₂ (· * ·) (segPairing_states _ _ _ _ _ _ _ _ _ _ _ _ _ Fin.val c _ _ _ _).symm rfl

end FurtherProofs.HQFTComparison

end
