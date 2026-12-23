/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Coupons.CutValue
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Coupons.InnerRimFunctional
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Coupons.RepsLevel
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.VertexCount
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.PartDegrees
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.Glued
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.RepsSum
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.SplitExists
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rows.CornerLabels

/-!
# The squeezed book of a presentation has its value

In a large enough finite set of degrees the state sum of the squeezed book of a presentation with
the factors of the coupons at its free faces is the value of the presentation: the vertices give
back the powers of the dimension of the factors and of the value over the rim.

## Main results

* `FurtherProofs.HQFTComparison.stageDegree_eq_of_sideCentre_eq`: the degrees at the cut.
* `FurtherProofs.HQFTComparison.exists_cutValue`: the value.
-/

open Set Function CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open TensorCat.Grading TensorCat.Grading.GCentre CenterInduction Pivotal
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages HQFT HQFT.StateSum
open FieldTheoryResults.RimSystem FieldTheoryResults.SurgeryHQFT FieldTheoryResults.CutExterior FieldTheoryResults.CutBook
open FieldTheoryResults.CouponRows (exists_degrees_model)
open _root_.StateSum (scalarTraceForm scalarTraceForm_comp_comm)
open CategoryTheory.PivotalCategoryB (scalarDim categoryDim)
open scoped Classical

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing
attribute [local instance] Layout.t2Space_openBook Layout.t2Space_rectsBook

universe w w' v' v u

noncomputable section

namespace FurtherProofs.HQFTComparison

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] [IsIdempotentComplete C] [HasFiniteBiproducts C] [IsAlgClosed k]
  {γ : Grading G C} {hγ : γ.IsGFusion k} {R : Reps k γ} [Nonempty R.Label]
  {φ : FundamentalGroup.Concat X x ≃* G}
  {dec : ∀ (a : G) (A : γ.GCentre),
    (Crossing.structure' hγ.anchor fun g A =>
      Crossing.ofAnchor (hγ.anchor g) A).grading.component a A → ColourSplit R a A}
  {P : Filling (Crossing.structure' hγ.anchor fun g A => Crossing.ofAnchor (hγ.anchor g) A) φ}

omit [IsAdditiveSpherical k C] [HasFiniteBiproducts C] [IsAlgClosed k] [Nonempty R.Label] in
/-- Sides at the cut of the squeezed book with one middle have one degree. -/
theorem stageDegree_eq_of_sideCentre_eq (Q : SurgeryPresentation P)
    (ρ : PathDegree (DefectTQFT.SurgeryHQFT.OpenBook.CutBook Q.word Q.layout.rects) G)
    ⦃a b : Fin (turnedLayering Q.word).flips × Fin 4⦄ ⦃l l' : Fin 3⦄
    (e : Q.layout.cutPart.sideCentre a l = Q.layout.cutPart.sideCentre b l') :
    Q.layout.isCutMap_segmentDepth.stageDegree (isBookMap_turnedBook Q.word)
        (ρ.comap Q.layout.cutIncl)
        ((turnedLayering Q.word).stageOf a).1 ((turnedLayering Q.word).stageOf a).2
        (l.succAbove 0) (l.succAbove 1) =
      Q.layout.isCutMap_segmentDepth.stageDegree (isBookMap_turnedBook Q.word)
        (ρ.comap Q.layout.cutIncl)
        ((turnedLayering Q.word).stageOf b).1 ((turnedLayering Q.word).stageOf b).2
        (l'.succAbove 0) (l'.succAbove 1) := by
  obtain ⟨U, e', hU, hpart, -⟩ := Q.layout.exists_glued_bookCollarSystem
  rw [← Q.layout.isCutMap_segmentDepth.deg_edge_atSide _ _ ((turnedLayering Q.word).stageOf_le a)
      (atSide_stageOf _ _ a),
    ← Q.layout.isCutMap_segmentDepth.deg_edge_atSide _ _ ((turnedLayering Q.word).stageOf_le b)
      (atSide_stageOf _ _ b)]
  exact hpart.deg_edge_eq (ρ := ρ) (fun _ => rfl) hU
    (Fin.strictMono_succAbove _ (Fin.strictMono_succAbove _ Fin.zero_lt_one))
    (Fin.strictMono_succAbove _ (Fin.strictMono_succAbove _ Fin.zero_lt_one)) e

/-- **The state sum of the squeezed book of a presentation with the factors of the coupons is the
value**, in every large enough finite set of degrees. -/
theorem exists_cutValue (hc : categoryDim k (R.S 1) ≠ 0) (Q : SurgeryPresentation P)
    (ρ : PathDegree (DefectTQFT.SurgeryHQFT.OpenBook.CutBook Q.word Q.layout.rects) G)
    (hfront : IsRowLabelledAt Q.word (ρ.comap (pageFront Q.word Q.layout.rects))
      (fun i => (Q.topAt i).1) Q.slotDegree)
    (hback : IsRowLabelledAt Q.word (ρ.comap (pageBack Q.word Q.layout.rects))
      (fun i => (Q.bottomAt i).1)
        fun j => Q.slotDegree ((Braid.strandPerm Q.word).symm j))
    (N : G → ℕ) (Rep : ∀ a, Fin (N a) → γ.GCentre)
    (hR : ∀ a, (Crossing.structure' hγ.anchor fun g A =>
      Crossing.ofAnchor (hγ.anchor g) A).grading.IsRepresentativeSimples k a (Rep a)) :
    letI := Grading.GCentre.rightRigid γ
    letI := Grading.GCentre.pivotal γ
    ∃ F₀ : Finset G, ∀ F, F₀ ⊆ F → (∀ g ∈ F, g⁻¹ ∈ F) →
      ∀ hF : ∀ (κ : Choices hγ R dec P) a,
        (upperAt hγ R dec P κ a).1 ∈ F ∧ (lowerAt hγ R dec P κ a).1 ∈ F,
      systemSumWith (ρ.comap Q.layout.cutIncl) Q.layout.cutPart R.gp R.gn R.labelsOfDegree
          (fun a b e => Finset.range (R.rank a b e)) R.weight (categoryDim k (R.S 1))
          (fun χ s => ∑ κ, ∏ c, innerFactor hγ R dec Q κ F (hF κ) χ s c) =
        Q.value (categoryDim k (R.S 1)) N Rep fun a => (hR a).mem := by
  let _ := Grading.GCentre.rightRigid γ
  let _ := Grading.GCentre.pivotal γ
  have : IsSpherical C := (inferInstance : IsAdditiveSpherical k C).toIsSpherical
  set T := Q.layout.cutPart
  set ρ' := ρ.comap Q.layout.cutIncl
  obtain ⟨F₁, hE, h₁, -, hT, hlev⟩ := exists_degrees_model R
    (turnedEdge ρ (Q.layout.isCutMap Q.layout.segmentDepth_mem
      Q.layout.segmentDepth_eq_zero_iff))
    (((T.edgeCentres.image fun p => colourDeg ρ' T p) ∪
      Finset.univ.image fun a : P.graph.Arc => (P.colouring.degree a)⁻¹) ∪
      ((Finset.univ.image fun c : Fin Q.components => (Q.linkDegree c)⁻¹) ∪
        Finset.univ.image fun m : Fin 6 => Q.classDegree ρ (.inl m)))
    P.drawnInputs P.drawnOutputs Q.shift
    (fun c => (Sum.elim P.colouring.degree Q.linkDegree c)⁻¹) (fun _ => 1)
    (rowRim fun m => Q.classDegree ρ (.inl m)) Q.segments
  refine ⟨F₁, fun F hsub hinv hF => ?_⟩
  have hmem : ∀ p ∈ T.edgeCentres, colourDeg ρ' T p ∈ F := fun p hp =>
    hsub (hE (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp))))
  have hone : (1 : G) ∈ F := hsub h₁
  have hA : ∀ (a : P.graph.Arc) (l : (arcSplit hγ R dec P a).ι),
      ((arcSplit hγ R dec P a).hi l).1 ∈ F ∧ ((arcSplit hγ R dec P a).lo l).1 ∈ F := fun a l => by
    rw [(arcSplit hγ R dec P a).deg_hi, (arcSplit hγ R dec P a).deg_lo]
    exact ⟨hsub (hE (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ a))))), hone⟩
  -- labels and states of the set
  set D := categoryDim k (R.S 1)
  have hD : D = ∑ i, scalarDim k (R.S 1 i) ^ 2 := by
    show categoryDim k (R.S 1) = _
    rw [PivotalCategoryB.categoryDim, finsum_eq_sum_of_fintype]
  have : Nonempty (R.FinLabel F) := by
    by_contra h
    rcases Nat.eq_zero_or_pos (R.n 1) with h0 | h0
    · refine hc (hD.trans (Finset.sum_eq_zero fun i _ => ?_))
      exact absurd i.isLt (by omega)
    · exact h ⟨⟨⟨1, hone⟩, ⟨0, h0⟩⟩⟩
  obtain ⟨N₀, hN₀⟩ := R.exists_rank_le F
  set M := N₀ + 1
  have hN : ∀ a b c : R.FinLabel F, R.rank (R.incl F a) (R.incl F b) (R.incl F c) ≤ M :=
    fun a b c => (hN₀ a b c).trans (Nat.le_succ _)
  let ll : Fin (R.n 1) → R.FinLabel F := fun i => ⟨⟨1, hone⟩, i⟩
  have hlk : ∀ c, (Q.linkDegree c)⁻¹ ∈ F := fun c =>
    hsub (hE (Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ c)))))
  let lu : ∀ c, Fin (R.n (Q.linkDegree c)⁻¹) → R.FinLabel F := fun c i => ⟨⟨_, hlk c⟩, i⟩
  have hlab : ∀ (g : G) (hg : g ∈ F) (j : R.FinLabel F),
      _root_.StateSum.Graded.labelDeg F j = g ↔ ∃ i, (⟨⟨g, hg⟩, i⟩ : R.FinLabel F) = j := by
    refine fun g hg j => ⟨?_, ?_⟩
    · rintro rfl
      exact ⟨j.2, rfl⟩
    · rintro ⟨i, rfl⟩
      rfl
  have hsum : systemSumWith ρ' T R.gp R.gn R.labelsOfDegree
      (fun a b e => Finset.range (R.rank a b e)) R.weight D
      (fun χ s => ∑ κ, ∏ c, innerFactor hγ R dec Q κ F (hF κ) χ s c) = _ :=
    systemSumWith_incl R hN ρ' T hmem D _ fun χ χ' s s' h h' => by
      refine Finset.sum_congr rfl fun κ _ => Finset.prod_congr rfl fun c _ => ?_
      have hχ : ∀ d l, χ (cutSide hγ Q c d l) = χ' (cutSide hγ Q c d l) := fun d l =>
        h (Finset.mem_coe.2 (TetraSystem.sideCentre_mem _ _ _))
      have hs : ∀ d, s (cutMiddle hγ Q c d) = s' (cutMiddle hγ Q c d) := fun d =>
        h' (Finset.mem_coe.2 (T.mem_faceCentres.2 ⟨_, _, rfl⟩))
      simp only [innerFactor, cutSheet, hχ, hs]
  rw [hsum]
  simp only [sum_prod_innerFactor_incl]
  have hmain := Q.systemSumWith_layout_eq_value R.isRepresentative hγ.anchor
    (fun g A => Crossing.ofAnchor (hγ.anchor g) A)
    (fun j => R.finTraceDual j) (_root_.StateSum.Graded.isLabelFamily_label R.isRepresentative F)
    (scalarDim_reps_ne_zero hγ R)
    (fun a b c (i : Fin M) => R.B (R.incl F a) (R.incl F b) (R.incl F c) i)
    (fun a b c (i : Fin M) => R.B' (R.incl F a) (R.incl F b) (R.incl F c) i)
    (L := fun a => (arcSplit hγ R dec P a).ι)
    (hiA := fun a l => ⟨⟨_, (hA a l).1⟩, ((arcSplit hγ R dec P a).hi l).2⟩)
    (loA := fun a l => ⟨⟨_, (hA a l).2⟩, ((arcSplit hγ R dec P a).lo l).2⟩)
    (fun a l => (arcSplit hγ R dec P a).p l) (fun a l => (arcSplit hγ R dec P a).q l) hγ
    (fun g i => PivotalCategoryB.rightTrace_leftDualPairing_id_of_isSpherical k hγ.unit_end _)
    (fun a l => ⟨(arcSplit hγ R dec P a).deg_hi l, (arcSplit hγ R dec P a).deg_lo l⟩)
    Q.layout.segmentDepth_mem Q.layout.segmentDepth_eq_zero_iff ρ
    (fun a b l l' _ _ e => stageDegree_eq_of_sideCentre_eq Q ρ e) hfront hback
    (col := fun g => Finset.univ.filter fun l : R.FinLabel F =>
      _root_.StateSum.Graded.labelDeg F l = g) (fun _ => rfl)
    (st := fun a b c => Finset.univ.filter fun i : Fin M =>
      (i : ℕ) < R.rank (R.incl F a) (R.incl F b) (R.incl F c))
    (FieldTheoryResults.CouponRows.deg_eq_mul_of_mem_states R) (R.isStateBases_model hN)
    (FieldTheoryResults.CouponRows.B_eq_zero_of_notMem R) (R.covers_inv hinv)
    (fun _ _ f g => scalarTraceForm_comp_comm k f g)
    (fun y y' h => Reps.finLabel_separates hγ y y' h)
    (fun j => _root_.StateSum.Graded.tr_id_ne_zero
      (_root_.StateSum.Graded.isLabelFamily_label R.isRepresentative F) hγ j)
    (fun j => _root_.StateSum.scalarTraceForm_id (k := k) hγ.unit_end _)
    (H := (· ∈ F)) (FieldTheoryResults.SurgeryHQFT.cornerCompleteOn_label R hinv hN _ fun _ => rfl)
    (fun i a b => hsub (hT i a b))
    (fun W _ f _ a => FieldTheoryResults.CouponRows.isUndoneAt_model R hN hγ hinv
      (T := turnedEdge ρ (Q.layout.isCutMap Q.layout.segmentDepth_mem
        Q.layout.segmentDepth_eq_zero_iff) a)
      (fun i j l => PathDegree.deg_edge_trans _ _ _ _ _ _) (fun i j => hsub (hT a i j)) f)
    (fun hi lo r hh hl hr => hlev hsub hi lo (rowRim r) hh hl (hr _) (hr _)
      (hr _) (hr _) (hr _))
    (fun m => _root_.StateSum.Graded.covers_label R.isRepresentative F
      (hsub (hE (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ m)))))))
    (ll := ll) (lu := lu) (hlab 1 hone) (fun i i' e => by simpa [ll] using e) (fun _ => rfl)
    (fun c => hlab _ (hlk c)) (fun c i i' e => by simpa [lu] using e) (fun _ _ => rfl)
    (DefectTQFT.SurgeryHQFT.isGModular_gCentre hγ (R.isRepresentative 1) (hD ▸ hc)
      fun g A => Crossing.ofAnchor (hγ.anchor g) A)
    (hD ▸ hc) hR (fun a => (arcSplit hγ R dec P a).sum_p_q)
    (fun a l => (arcSplit hγ R dec P a).p_q_p l) (fun a l => (arcSplit hγ R dec P a).q_p_q l)
    D (D ^ (2 * Fintype.card P.graph.Arc))
    (innerRim hγ R dec Q hF)
    (isCouponFunctional_innerRim hγ R dec Q hA Q.layout.segmentDepth_mem
      Q.layout.segmentDepth_eq_zero_iff ρ _ _)
  refine hmain.trans ?_
  simp only [← hD]
  rw [Q.card_vertexPoints_cutSystem Q.layout.segmentDepth_mem Q.layout.segmentDepth_eq_zero_iff,
    ← mul_assoc, ← mul_assoc, mul_assoc (D⁻¹ ^ _), ← pow_add,
    inv_pow, show 6 + 2 * Fintype.card P.graph.Arc + 2 * Q.components =
      2 * Fintype.card P.graph.Arc + (2 * Q.components + 6) by omega,
    inv_mul_cancel₀ (pow_ne_zero _ hc), one_mul]

end FurtherProofs.HQFTComparison

end
