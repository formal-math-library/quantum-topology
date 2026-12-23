import Canon.CobordismLow.DimensionTwo.Proofs.Slices.ElbowLists

/-!
# The lower elbow

The lower half of the cut circle runs from no point to the two points of the middle.  With the
stereographic coordinate from the upper pole as colour it is an open coloured curve, whose lists
of crossings are the cup between the two points.

## Main definitions

* `CobordismLow.Slices.openLowerVertex`, `openLowerEnds`: the lower elbow and its two ends.

## Main results

* `CobordismLow.Slices.map_lowerElbow_target`: it ends in the fold of the two points.
* `CobordismLow.Slices.map_circleVertex_lower`: the lower edge of a coloured circle.
* `CobordismLow.Slices.recolour_lowerEnds`: the points in the colours of a circle.
* `CobordismLow.Slices.lists_crossingFamily_lowerElbow`: its lists are the cup.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow.DimensionOne (openFieldBord HasNoCompactPiece IsCrossing crossingPos
  mem_crossingPts crossingFamily)

noncomputable section

namespace CobordismLow.Slices

variable {Y : Type} [TopologicalSpace Y]

/-- The lower elbow coloured by its stereographic coordinate. -/
abbrev lowerElbow : StructuredFamily (fieldStructure (colouredFrameType ℝ)) 1 (fun _ ↦ 1) ⦋0⦌ :=
  halfElbow 0

/-- The lower elbow has no compact piece. -/
theorem hasNoCompactPiece_lowerElbow : HasNoCompactPiece lowerElbow.family :=
  hasNoCompactPiece_shortEdge 0

/-- A point of the middle of the circle lies on the circle. -/
theorem mem_circlePart_of_mem_lineMiddle {p : Point 1 (⦋0⦌ : SimplexCategory).len}
    (hp : p ∈ lineMiddle.family.total) : p ∈ circlePart 0 := by
  obtain ⟨β, hb, γ, -, h⟩ := mem_iUnion.1 hp
  simp only [TopologicalSimplex.map_id, ContinuousMap.id_apply] at h
  exact (mem_total_lineElbow.1 (lineElbow.family.mem_total_of_mem_part h)).2

/-- A point of the middle is below the upper pole. -/
theorem one_sub_ne_zero_of_mem_lineMiddle {p : Point 1 (⦋0⦌ : SimplexCategory).len}
    (hp : p ∈ lineMiddle.family.total) : 1 - poleSign 0 * p.1.2 0 ≠ 0 := by
  obtain ⟨-, h⟩ := lineMiddle.family.isBordismFamily_total.mem_box p hp 0
  change p.1.2 0 < 5 / 2 * ((1 + 0 : ℕ) : ℝ) - 2 at h
  norm_num at h
  norm_num [poleSign]
  linarith

/-- The two middle points, coloured by the coordinate along the lower elbow. -/
def lowerMiddle : StructuredFamily (fieldStructure (colouredFrameType ℝ)) 1 (fun _ ↦ 0) ⦋0⦌ :=
  ⟨lineMiddle.family, onCircle (a := ⦋0⦌) (fun _ hp ↦ mem_circlePart_of_mem_lineMiddle hp)
    (fun p hp ↦ by
      have h : circleTangent ((p.1, TopologicalSimplex.map (𝟙 ⦋0⦌) p.2) : Point 1 _) ∈
          verticalTangent lineMiddle.family.total p :=
        ((lineMiddle.str : TangentField (colouredFrameType ℝ) _).isAdmissible ⟨p, hp⟩).1.2 0
      rwa [Canon.TopologicalSimplex.map_id] at h)
    ⟨fun p ↦ p.1.1.1 0 / (1 - poleSign 0 * p.1.1.2 0),
      (by fun_prop : Continuous fun p : lineMiddle.family.total ↦ p.1.1.1 0).div (by fun_prop)
        fun p ↦ one_sub_ne_zero_of_mem_lineMiddle p.2⟩⟩

/-- The two targets of the lower elbow, with a label each. -/
def lowerEnds : StructuredFamily (fieldStructure (colouredFrameType ℝ)) 2 (fun _ ↦ 0) ⦋0⦌ :=
  ⟨Opens.relabelFamily lineMiddle.family lineSide sideLabel isLocallyConstant_lineSide,
    (fieldStructure (colouredFrameType ℝ)).pull
      (Opens.isOpenPullback_relabelFamily isLocallyConstant_lineSide) lowerMiddle.str⟩

/-- The lower elbow among the open curves. -/
abbrev openLowerVertex :
    ((openFieldBord (colouredFrameType ℝ)).obj (DimensionOne.Index.mk 1 1)) _⦋0⦌ :=
  ⟨lowerElbow, hasNoCompactPiece_lowerElbow⟩

/-- Its two ends among the open curves. -/
abbrev openLowerEnds :
    ((openFieldBord (colouredFrameType ℝ)).obj (DimensionOne.Index.mk 2 0)) _⦋0⦌ :=
  ⟨lowerEnds, hasNoCompactPiece_lineEnds⟩

/-- **The lower elbow ends in the fold of its two ends.** -/
theorem map_lowerElbow_target :
    ((Opens.fieldBord (colouredFrameType ℝ)).map (DimensionOne.endArrow 0)).app _
        openLowerVertex.1 =
      ((Opens.fieldBord (colouredFrameType ℝ)).map DimensionOne.foldTwo).app _ openLowerEnds.1 := by
  have h := congrArg StructuredFamily.family map_lineElbow_source
  rw [Opens.fieldBord_map_apply, Opens.fieldBord_map_apply] at h ⊢
  have hl : lowerEnds.family = lineEnds.family := rfl
  refine StructuredFamily.eq_of_value_eq (Eq.trans ?_
    (h.trans (congrArg (fun F ↦ BordismFamily.reindex F _ _ _) hl.symm))) fun _ _ _ ↦ rfl
  refine BordismFamily.ext (funext fun i ↦ ?_) (funext fun β ↦ Set.ext fun p ↦ ?_)
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    refine IntervalFamily.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_) <;> fin_cases j <;> rfl
  show (timeParam p ∈ _ ∧ ∃ γ, _) ↔ (timeParam p ∈ _ ∧ ∃ γ, _)
  simp only [TopologicalSimplex.map_id, ContinuousMap.id_apply]
  have hbounds : ∀ t : ℝ, 5 / 2 * ((0 + 1 : ℕ) : ℝ) - 3 < t ∧ t < 5 / 2 * ((0 + 1 : ℕ) : ℝ) - 2 →
      (5 / 2 * ((1 + 0 : ℕ) : ℝ) - 3 < t ∧ t < 5 / 2 * ((1 + 0 : ℕ) : ℝ) - 2) ∧
      (5 / 2 * ((1 + 0 : ℕ) : ℝ) - 3 < t ∧ t < 5 / 2 * ((1 + 1 : ℕ) : ℝ) - 2) ∧
      5 / 2 * ((0 + 0 : ℕ) : ℝ) - 3 < t ∧ t < 5 / 2 * ((0 + 1 : ℕ) : ℝ) - 2 := fun t h ↦ by
    norm_num at h ⊢
    refine ⟨h, ⟨h.1, ?_⟩, ?_, h.2⟩ <;> linarith
  constructor <;> rintro ⟨hbox, γ, hγ, -, δ, hδ, hp⟩ <;>
    refine ⟨?_, γ, hγ, ?_, δ, hδ, hp⟩ <;> intro i <;>
    obtain rfl : i = 0 := Subsingleton.elim _ _
  exacts [(hbounds _ (hbox 0)).1, (hbounds _ (hbox 0)).2.1, hbox 0, (hbounds _ (hbox 0)).2.2]

/-- **The lower edge of a coloured circle is the lower elbow with the colours along it.** -/
theorem map_circleVertex_lower (g : C(UnitCircle, Y)) :
    ((Opens.fieldBord (colouredFrameType Y)).map
        (((𝟙 _, Quiver.Hom.op fun _ ↦ SimplexCategory.Hom.mk (shortEdge 0)) :
          DimensionOne.Index.mk 1 2 ⟶ DimensionOne.Index.mk 1 1))).app _ (circleVertex g) =
      ((recolour (g.comp (circlePoint 0))).app _).app (op ⦋0⦌) openLowerVertex.1 := by
  rw [Opens.fieldBord_map_apply]
  refine Eq.trans ?_ ((reindex_circleColoured (a := ⦋0⦌)
    (g.comp ⟨Prod.snd, continuous_snd⟩) 0).trans rfl)
  congr 1

/-- **The ends of the two elbows have the same colours on a coloured circle.** -/
theorem recolour_lowerEnds (g : C(UnitCircle, Y)) :
    ((recolour (g.comp (circlePoint 0))).app _).app (op ⦋0⦌) openLowerEnds.1 =
      ((recolour (g.comp (circlePoint 1))).app _).app (op ⦋0⦌) lineEndsVertex := by
  refine StructuredFamily.eq_of_value_eq (show lowerEnds.family = lineEnds.family from rfl) fun p hp hp' ↦ ?_
  have hm : p ∈ lineMiddle.family.total := mem_total_lineEnds.1 hp
  have hc := mem_circlePart_of_mem_lineMiddle hm
  have hu : 1 - poleSign 1 * p.1.2 0 ≠ 0 := by
    have h := (lineMiddle.family.isBordismFamily_total.mem_box p hm 0).1
    change 5 / 2 * ((1 + 0 : ℕ) : ℝ) - 3 < p.1.2 0 at h
    norm_num at h
    norm_num [poleSign]
    linarith
  refine Prod.ext (funext fun _ ↦ ?_) ?_
  · show circleTangent p = circleTangent (p.1, TopologicalSimplex.map (𝟙 ⦋0⦌) p.2)
    rw [TopologicalSimplex.map_id]
    rfl
  · show g (circlePoint 0 (p.1.1 0 / (1 - poleSign 0 * p.1.2 0))) =
      g (circlePoint 1 (p.1.1 0 / (1 - poleSign 1 * p.1.2 0)))
    rw [circlePoint_div (x := p.1.1 0) (t := p.1.2 0) hc.2 (one_sub_ne_zero_of_mem_lineMiddle hm),
      circlePoint_div (x := p.1.1 0) (t := p.1.2 0) hc.2 hu]

open DimensionOne.Lists in
/-- **The lists of the lower elbow are one list, the cup.** -/
theorem lists_crossingFamily_lowerElbow (φ : Framing lowerElbow.family.total)
    (hφ : ∀ p, φ.vec p 0 = circleTangent p.1) (s) (β : Fin 1) :
    (crossingFamily hasNoCompactPiece_lowerElbow φ s).lists β =
      {[downAt 1 (sideName false), upAt 1 (sideName true)]} := by
  have hmid : ∀ j : Fin 2,
      (lowerElbow.family.intervals 0).midTime j s = 5 / 2 * (j : ℝ) - 5 / 2 := by
    intro j
    show (5 / 2 * ((0 + (j : ℕ) : ℕ) : ℝ) - 3 + (5 / 2 * ((0 + (j : ℕ) : ℕ) : ℝ) - 2)) / 2 = _
    push_cast
    ring
  have key : ∀ p : Pt 1, IsCrossing lowerElbow.family φ s p ↔
      p = upAt 1 (sideName true) ∨ p = downAt 1 (sideName false) := by
    rintro ⟨⟨j, b⟩, x⟩
    fin_cases j
    · refine iff_of_false (fun h ↦ ?_) (by simp)
      obtain ⟨-, -, h1⟩ := mem_total_shortEdge.1 h.1
      change x 0 ^ 2 + (lowerElbow.family.intervals 0).midTime 0 s ^ 2 = 1 at h1
      rw [hmid] at h1
      norm_num at h1
      nlinarith
    · refine (isCrossing_circle_iff (σ := lowerElbow.family) hφ (p := ((1, b), x))
        ((hmid 1).trans (by simp))
        (mem_total_shortEdge.trans
          (and_iff_right (DimensionOne.mid_mem_box lowerElbow.family 1 s)))).trans ?_
      cases b <;> simp
  have h := hasNoCompactPiece_lowerElbow.isPrecedence (φ := φ) (s := s)
  have hu := (key _).2 (Or.inl rfl)
  have hd := (key _).2 (Or.inr rfl)
  have hb : DimensionOne.Before lowerElbow.family φ s (downAt 1 (sideName false))
      (upAt 1 (sideName true)) := by
    obtain ⟨q, hq⟩ := (h.exists_after_iff _ ((mem_crossingPts ..).2 hd)).2
      (by simp [Mark.out, IsEnd])
    rcases (key q).1 ((mem_crossingPts ..).1 (h.mem hq).2) with rfl | rfl
    · exact hq
    · exact absurd hq (h.irrefl _)
  have e := crossingFamily_eq_ofVec hasNoCompactPiece_lowerElbow
    (v := ![[downAt 1 (sideName false), upAt 1 (sideName true)]])
    (hv := Fin.forall_fin_one.2 ⟨⟨2, 2, by decide, by decide, rfl, rfl, rfl⟩, rfl⟩)
    (hs := by simp [site, sideName_injective.ne (by decide : false ≠ true)])
    (φ := φ) (s := s) (fun β ↦ ?_) fun p hp ↦ ⟨0, by simpa [or_comm] using (key p).1 hp⟩
  · rw [e]
    obtain rfl : β = 0 := Subsingleton.elim _ _
    rfl
  obtain rfl : β = 0 := Subsingleton.elim _ _
  refine ⟨⟨by simp, fun p hp ↦ ?_, by simpa using hb, fun p _ q hq ↦ ?_⟩, fun p hp ↦ ?_⟩
  · exact (mem_crossingPts ..).2 ((key p).2 (by simpa [or_comm] using hp))
  · have hq' := (mem_crossingPts ..).1 (hq.elim (fun e ↦ (h.mem e).2) fun e ↦ (h.mem e).1)
    simpa [or_comm] using (key q).1 hq'
  · obtain ⟨β, hβ⟩ := Option.isSome_iff_exists.1
      (h.isSome_label p ((mem_crossingPts ..).2 ((key p).2 (by simpa [or_comm] using hp))))
    rw [hβ]
    exact congrArg some (Subsingleton.elim _ _)

end CobordismLow.Slices
