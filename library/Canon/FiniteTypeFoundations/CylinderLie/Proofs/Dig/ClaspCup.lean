/-
The top arc of a clasp is a cup.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Dig.TopPart
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.SlotCap
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.WordStack
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Stacking.ClaspRow

/-!
# The top arc of a clasp

The top arcs of a surgery presentation present the top part of its tangle.  The top arc of a
clasp reads, in the shifted picture, as a single cup: it presents the slot cap of the unit braid.

## Main definitions and results

* `FiniteTypeFoundations.topArcs`, `FiniteTypeFoundations.IsSurgeryOn.topArcs`.
* `FiniteTypeFoundations.presentsClass_claspBottomTop_topPart`.
-/

open Set Function Real TangleB
open Autonomous.WordCat (Slab IsPath)
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations

open CylinderLie (leftBracketedWord length_word)

variable {g f k : ℕ}

/-- The top arcs of a framed tangle, with all its circles. -/
def topArcs (T : FramedTangleB (g + f) k) : FramedTangleB (g + 0) k where
  width := T.width
  height := T.height
  width_pos := T.width_pos
  height_pos := T.height_pos
  arc i := T.arc (Fin.castAdd f i)
  circle := T.circle
  arc_contDiff _ := T.arc_contDiff _
  circle_contDiff := T.circle_contDiff
  circle_periodic := T.circle_periodic
  arc_deriv_ne_zero _ := T.arc_deriv_ne_zero _
  circle_deriv_ne_zero := T.circle_deriv_ne_zero
  arc_injective _ _ t ht t' ht' e :=
    let h := T.arc_injective _ _ t ht t' ht' e
    ⟨Fin.castAdd_injective g f h.1, h.2⟩
  circle_injective := T.circle_injective
  arc_ne_circle _ := T.arc_ne_circle _
  arc_mem_openBox _ := T.arc_mem_openBox _
  circle_mem_openBox := T.circle_mem_openBox
  arc_zero_mem _ := T.arc_zero_mem _
  arc_one_mem _ := T.arc_one_mem _
  arcFrame i := T.arcFrame (Fin.castAdd f i)
  circleFrame := T.circleFrame
  arcFrame_not_tangent _ := T.arcFrame_not_tangent _
  arcFrame_zero _ := T.arcFrame_zero _
  arcFrame_one _ := T.arcFrame_one _
  arcFrame_contDiff _ := T.arcFrame_contDiff _
  circleFrame_not_tangent := T.circleFrame_not_tangent
  circleFrame_periodic := T.circleFrame_periodic
  circleFrame_contDiff := T.circleFrame_contDiff

/-- The top arcs present the top part. -/
theorem IsSurgeryOn.topArcs {S : FramedTangleB (g + f) k} {B : BottomTopTangle g f}
    (hS : IsSurgeryOn S B) :
    IsSurgeryOn (FiniteTypeFoundations.topArcs S) B.topPart := by
  obtain ⟨K, J, ⟨hK, hJ, hend, hmem, hJmem, hKi, hJi, hKJ⟩, h, ν, hh, hν, hcov, hrim, hparam,
    htube, hglue⟩ := hS
  let K' : ArcIndex g 0 → ℝ × ℂ → Space := fun a => K (a.map id Fin.elim0)
  refine ⟨K', J, ⟨fun a => ?_, hJ, fun a => ?_, fun a => hmem _, hJmem, ?_, hJi,
    fun a => hKJ _⟩, h, ν, hh, hν, hcov, hrim, hparam, fun q a => htube q _, hglue⟩
  · rcases a with i | i
    · exact hK (.inl i)
    · exact i.elim0
  · rcases a with i | i
    · exact hend (.inl i)
    · exact i.elim0
  · rintro ⟨a, x⟩ hx ⟨b, y⟩ hy e
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hKi (x₁ := (a.map id Fin.elim0, x))
      (x₂ := (b.map id Fin.elim0, y)) hx hy e)
    rcases a with i | i
    · rcases b with j | j
      · exact Prod.ext (congrArg Sum.inl (Sum.inl_injective h1)) h2
      · exact j.elim0
    · exact i.elim0

namespace Clasp

/-- The height of the lowest point of a top hook, in the box. -/
abbrev cupHeight : ℝ := -(3 / 20) + 1

theorem mem_jets_topArc {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} :
    j ∈ (topArcs (stageTangle 1)).toTangleB.jets ↔ ∃ T ∈ Icc (-6 : ℝ) 6, j = jet 0 T := by
  constructor
  · rintro (⟨i, t, ht, rfl⟩ | ⟨k, -⟩)
    · obtain rfl : i = 0 := Fin.ext (by omega)
      refine ⟨hookParam t, ?_, (jet_hookParam 0 t).symm⟩
      simp only [hookParam, mem_Icc]
      constructor <;> linarith [ht.1, ht.2]
    · exact k.elim0
  · rintro ⟨T, hT, rfl⟩
    refine Or.inl ⟨0, (T / 6 + 1) / 2, ⟨by linarith [hT.1], by linarith [hT.2]⟩, ?_⟩
    have e : hookParam ((T / 6 + 1) / 2) = T := by unfold hookParam; ring
    exact (congrArg (jet 0) e.symm).trans (jet_hookParam 0 _)

theorem isClearLevel_topArc (z : ℝ) : (topArcs (stageTangle 1)).toTangleB.IsClearLevel 0 2 z :=
  fun _ hj _ => ⟨((topArcs (stageTangle 1)).toTangleB.fst_mem_Ioo_of_mem_jets hj).1.ne',
    ((topArcs (stageTangle 1)).toTangleB.fst_mem_Ioo_of_mem_jets hj).2.ne⟩

theorem mem_levelJets_topArc {z : ℝ} {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hj : j ∈ (topArcs (stageTangle 1)).toTangleB.levelJets 0 2 z) :
    ∃ T, j = jet 0 T ∧ height T + 1 = z := by
  obtain ⟨T, -, rfl⟩ := mem_jets_topArc.1 hj.1
  exact ⟨T, rfl, by simpa [jet, sign_zero] using hj.2.1⟩

theorem exists_isLevelWord_topArc {z : ℝ} (hz : z ≠ cupHeight) :
    ∃ l, (topArcs (stageTangle 1)).toTangleB.IsLevelWord 0 2 z l := by
  refine exists_isLevelWord_of_finite (isClearLevel_topArc _) ?_ ?_ ?_
  · by_cases h : ∃ T, height T + 1 = z
    · obtain ⟨T₀, rfl⟩ := h
      refine ((toFinite {T₀, -T₀}).image (jet 0)).subset fun j hj => ?_
      obtain ⟨T, rfl, hT⟩ := mem_levelJets_topArc hj
      exact mem_image_of_mem _ (eq_or_eq_neg_of_height_eq (add_right_cancel hT))
    · refine finite_empty.subset fun j hj => ?_
      obtain ⟨T, -, hT⟩ := mem_levelJets_topArc hj
      exact h ⟨T, hT⟩
  · intro j hj
    obtain ⟨T, rfl, hT⟩ := mem_levelJets_topArc hj
    refine mul_ne_zero (by rw [sign_zero]; norm_num)
      (mul_ne_zero (deriv_height_ne_zero fun h0 => hz ?_) (by norm_num))
    rw [← hT, h0, height_zero]
  · intro j hj j' hj' hx
    obtain ⟨T, rfl, hT⟩ := mem_levelJets_topArc hj
    obtain ⟨T', rfl, hT'⟩ := mem_levelJets_topArc hj'
    simp only [jet, sign_zero, one_mul, add_left_inj] at hx
    rcases eq_or_eq_neg_of_height_eq (add_right_cancel (hT.trans hT'.symm)) with rfl | rfl
    · rfl
    · rcases lt_trichotomy T' 0 with h | h | h
      · have := horiz_neg_lt (neg_pos.2 h)
        rw [neg_neg] at this
        linarith
      · rw [h, neg_zero]
      · linarith [horiz_neg_lt h]

/-- The only level with a node carries a cup. -/
theorem isLayerAt_topArc :
    (topArcs (stageTangle 1)).toTangleB.IsLayerAt 0 2 cupHeight ⟨[], .cup true, []⟩ := by
  have hm : jet 0 0 ∈ (topArcs (stageTangle 1)).toTangleB.jets :=
    mem_jets_topArc.2 ⟨0, by constructor <;> norm_num, rfl⟩
  have hx := (topArcs (stageTangle 1)).toTangleB.fst_mem_Ioo_of_mem_jets hm
  have honly : ∀ j, j ∈ (topArcs (stageTangle 1)).toTangleB.jets → j.1.2.2 = cupHeight →
      j = jet 0 0 := fun j hj hz => by
    obtain ⟨T, -, rfl⟩ := mem_jets_topArc.1 hj
    have e : height T = height 0 := by
      rw [height_zero]; simpa [jet, sign_zero] using hz
    rcases eq_or_eq_neg_of_height_eq e with rfl | rfl
    · rfl
    · rw [neg_zero]
  refine ⟨isClearLevel_topArc _, (jet 0 0).1.1, hx.1, hx.2, ?_,
    ⟨[], fun j => ⟨fun h => absurd h List.not_mem_nil, fun h => ?_⟩, List.Pairwise.nil,
      by simp, rfl⟩,
    ⟨[], fun j => ⟨fun h => absurd h List.not_mem_nil, fun h => ?_⟩, List.Pairwise.nil,
      by simp, rfl⟩⟩
  · have h := isTurn_zero 0
    rw [sign_zero, one_mul] at h
    obtain ⟨κ, t, ht, hq, h1, h2, h3, h4, hu⟩ := h
    obtain ⟨i, rfl⟩ : ∃ i, κ = Sum.inl i := by
      rcases κ with i | j
      exacts [⟨i, rfl⟩, j.elim0]
    obtain ⟨s, hs, e⟩ : ∃ s ∈ Icc (0 : ℝ) 1, jet 0 0 = (curve 0 1 s, deriv (curve 0 1) s) :=
      ⟨1 / 2, by constructor <;> norm_num,
        (congrArg (jet 0) (by norm_num [hookParam])).trans (jet_hookParam 0 (1 / 2))⟩
    have hc := hu (jet 0 0) (mem_jets_stageTangle.2 ⟨0, 0, by constructor <;> norm_num, rfl⟩)
      (by simp [proj, jet, height_zero, sign_zero])
    obtain ⟨hi, -⟩ := (stageTangle 1).arc_injective 0 i s hs t ht
      ((congrArg Prod.fst e).symm.trans hc)
    subst hi
    exact ⟨Sum.inl 0, t, ht, hq, h1, h2, h3, h4, fun j hj => hu j (by
      obtain ⟨T, hT, rfl⟩ := mem_jets_topArc.1 hj
      exact mem_jets_stageTangle.2 ⟨0, T, hT, rfl⟩)⟩
  · obtain ⟨h1, h2, -, h4⟩ := h
    rw [honly j h1 h2] at h4
    exact absurd h4 (lt_irrefl _)
  · obtain ⟨h1, h2, h3, -⟩ := h
    rw [honly j h1 h2] at h3
    exact absurd h3 (lt_irrefl _)

/-- **The word of the top arc of the shifted clasp is a cup.** -/
theorem isMorseWord_topArc :
    (topArcs (stageTangle 1)).toTangleB.IsMorseWord [⟨[], .cup true, []⟩] := by
  refine isWordIn_of_forall₂_isLayerAt (zs := [cupHeight]) (List.pairwise_singleton _ _) ?_
    (List.Forall₂.cons isLayerAt_topArc List.Forall₂.nil) fun z _ hz => ?_
  · intro z hz
    rw [List.mem_singleton] at hz
    simp only [cupHeight] at hz
    show 0 < z ∧ z < 2
    constructor <;> linarith
  · exact exists_isLevelWord_topArc fun h => hz (List.mem_singleton.2 h)

theorem isBlackboard_topArc : (topArcs (stageTangle 1)).IsBlackboard :=
  ⟨fun _ => isBlackboard_stageTangle.1 _, fun j => j.elim0⟩

/-- The top arc of the clasp is isotopic to that of the shifted one. -/
theorem freeEndIsotopic_topArc {S : FramedTangleB (1 + 1) 0} (hw : S.width = 2)
    (hh : S.height = 2)
    (hS : S.arc 0 =
      fun t => Knot.coords3 (claspCore (.inl (0 : Fin 1) : ArcIndex 1 1) t) + (1, 0, 1))
    (hF : S.arcFrame 0 = fun t => Knot.coords3 (claspFrame (.inl (0 : Fin 1) : ArcIndex 1 1) t)) :
    (topArcs S).FreeEndIsotopic (topArcs (stageTangle 1)) := by
  have hFs : FramedTangleB.IsSmoothFamily fun s => topArcs (stageTangle s) :=
    ⟨⟨fun _ => rfl, fun _ => rfl, fun i => contDiff_curve _, fun j => j.elim0⟩,
      fun i => contDiff_frame _, fun j => j.elim0⟩
  have hu : stageOf 0 = 0 := smoothTransition.zero
  have hs : sign 0 = faceSign (.inl (0 : Fin 1) : ArcIndex 1 1) :=
    (sign_eq_faceSign (.inl 0 : ArcIndex 1 1))
  refine ⟨topArcs S, FramedTangleB.IsRescaling.refl _, _, hFs, ?_, FramedTangleB.IsReparam.refl _⟩
  refine ⟨Equiv.refl _, Equiv.refl _, fun _ t => t, fun j => j.elim0,
    ⟨hw, hh, fun i => ⟨TangleB.isIncrDiffeo_id, rfl, rfl, fun t _ => ?_⟩, fun j => j.elim0⟩,
    fun i t _ => ?_, fun j => j.elim0⟩
  · obtain rfl : i = 0 := Fin.ext (by omega)
    show curve 0 0 t = S.arc 0 t
    rw [hS]
    simp [curve, hs, hu, horiz, depth, height, claspCore, claspTube, handlePoint,
      hookSize, pair, faceSign, Clasp.angle, phase, Knot.coords3]
    ring_nf
    simp
  · obtain rfl : i = 0 := Fin.ext (by omega)
    show frame 0 0 t = S.arcFrame 0 t
    rw [hF]
    simp [frame, hs, hu, claspFrame, faceSign, Clasp.angle, phase, Knot.coords3]
    ring_nf

end Clasp

/-- **The top part of a clasp presents the slot cap of the unit braid.** -/
theorem presentsClass_claspBottomTop_topPart {X : LagrangianClass 1 0} (hX : IsSlotCap 1 X) :
    (claspBottomTop 1).topPart.PresentsClass X.1 := by
  obtain ⟨S, hS, hC⟩ := exists_isClaspTangle 1
  have hP := (isSurgeryPresentation_claspBottomTop hS).topArcs
  obtain ⟨M, hM⟩ := (claspBottomTop 1).topPart.exists_presents
  have hK : IsPresentedClass (topArcs S) (CobordismClass.mk M) := ⟨_, M, hP, hM, rfl⟩
  have hlev : ∀ z : ℝ, z ≤ 1 / 2 ∨ 3 / 2 ≤ z → z ≠ Clasp.cupHeight := fun z hz h => by
    simp only [Clasp.cupHeight] at h
    rcases hz with hz | hz <;> linarith
  obtain ⟨T', hb', hv, hiso, hkeep⟩ := exists_verticalEnds Clasp.isBlackboard_topArc
    (lo := 1 / 2) (hi := 3 / 2) (by norm_num)
    (show (3 / 2 : ℝ) < 2 by norm_num)
    ⟨[], [], List.Pairwise.nil, by simp, List.Forall₂.nil, rfl, fun z hz _ =>
      ⟨Clasp.exists_isLevelWord_topArc (hlev z (Or.inl hz.2)), by simp⟩⟩
    ⟨[], [], List.Pairwise.nil, by simp, List.Forall₂.nil, rfl, fun z hz _ =>
      ⟨Clasp.exists_isLevelWord_topArc (hlev z (Or.inr hz.1)), by simp⟩⟩
  have hW : T'.toTangleB.IsMorseWord [⟨[], .cup true, []⟩] :=
    hkeep [] _ (by simp) Clasp.isMorseWord_topArc
  have hT' : (topArcs S).FreeEndIsotopic T' :=
    (Clasp.freeEndIsotopic_topArc hC.1 hC.2.1 (hC.2.2 (.inl 0)).1 (hC.2.2 (.inl 0)).2).trans
      (hiso 0 _ T' (QTangleDecomposition.isShifted_zero _) (QTangleDecomposition.isShifted_zero T'))
  have hclass := (FramedHom.stacking.isClassOf_wordClass_of_isBlackboard hb' hv
    hW).of_freeEndIsotopic hT'.symm
  obtain ⟨D, hD, ht, hb⟩ := QTangleDecomposition.exists_presents_boundary hP (leftBracketedWord 1)
    (leftBracketedWord 0) (length_word 1) (length_word 0)
  have hb0 : boundarySigns D.bottom = ([] : List Bool) := by
    rw [hb, boundarySigns_bulletWord, length_word]; rfl
  have ht1 : boundarySigns D.top = pairSigns 1 := by
    rw [ht, boundarySigns_bulletWord, length_word]; rfl
  have hp : IsPath [] D.slabWord (pairSigns 1) := hb0 ▸ ht1 ▸ D.isPath_slabWord
  have hW1 : IsPath [] (cupSlabs 1) (pairSigns 1) := isPath_cupSlabs 1
  have hD' : (FramedHom.stacking.wordClass D.slabWord hp).IsClassOf (topArcs S) :=
    (show ∀ (a b : List Bool) (_ : boundarySigns D.bottom = a) (_ : boundarySigns D.top = b)
        (h : IsPath a D.slabWord b),
          (FramedHom.stacking.wordClass D.slabWord h).IsClassOf (topArcs S) by
      rintro a b rfl rfl h
      exact hD.isClassOf_slabWord) _ _ hb0 ht1 hp
  obtain ⟨ea, eb⟩ := isPath_unique (List.cons_ne_nil _ _) hW1 hW.isPath
  have hU : (FramedHom.stacking.wordClass (cupSlabs 1) hW1).IsClassOf (topArcs S) :=
    (show ∀ (a b : List Bool) (_ : a = T'.toTangleB.botWord) (_ : b = T'.toTangleB.topWord)
        (h : IsPath a (cupSlabs 1) b),
          (FramedHom.stacking.wordClass (cupSlabs 1) h).IsClassOf (topArcs S) by
      rintro a b rfl rfl h
      exact hclass) _ _ ea eb hW1
  have hword : PresentsWord (pairSigns 0) (pairSigns 1) (cupSlabs 1) (CobordismClass.mk M) :=
    ⟨0, topArcs S, D, hP.hasStandardEnds, hD, hK, hb0, hp, hW1,
      FramedHom.stacking.ofWord_eq_of_wordClass_eq _ _ hp hW1 (hD'.eq hU)⟩
  obtain ⟨v, -, hX⟩ := hX
  obtain rfl : v = [] := List.eq_nil_iff_forall_not_mem.2 fun x _ => x.1.elim0
  rw [IsPlatClass, platSlabs_zero] at hX
  exact ⟨M, hM, hword.eq_of_ofWord_eq hX fun _ _ => RibbonCat.ofWord_congr rfl _ _⟩

end FiniteTypeFoundations

end
