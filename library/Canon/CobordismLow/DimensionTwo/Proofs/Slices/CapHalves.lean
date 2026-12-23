import Canon.CobordismLow.DimensionTwo.Proofs.Assembly.Steps
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CapBoundary
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CoverPoints

/-!
# The two halves of the colours of the cap

The colours of the boundary of a cap go once round the origin.  The directions off either of two
opposite rays form two contractible open sets covering them, meeting in two half planes; the
colours of the upper elbow lie in the first set, those of the lower one in the second, and those of
the two ends in one half plane each.

## Main definitions

* `CobordismLow.Slices.upperDirections`, `lowerDirections`: the two sets.
* `CobordismLow.Slices.restrictColour σ h`: a coloured family whose colours lie in a set, as one
  coloured by it.
* `CobordismLow.Slices.capUpperPairing`, `capEnds`: the upper elbow and its ends in the two sets.

## Main results

* `CobordismLow.Slices.contractibleSpace_upperDirections`, `contractibleSpace_lowerDirections`.
* `CobordismLow.Slices.capEnds_upper`: the ends are those of the upper elbow.
-/

open CategoryTheory Limits Simplicial Opposite Set Canon.Bordism HigherCat

noncomputable section

namespace CobordismLow.Slices

/-- The directions off the negative first axis. -/
def upperDirections : Set Directions := {b | 0 < b.1 0 ∨ b.1 1 ≠ 0}

/-- The directions off the positive first axis. -/
def lowerDirections : Set Directions := {b | b.1 0 < 0 ∨ b.1 1 ≠ 0}

/-- Both sets are open. -/
theorem isOpen_upperDirections : IsOpen upperDirections :=
  (isOpen_lt continuous_const ((continuous_apply 0).comp continuous_subtype_val)).union
    (isOpen_ne_fun ((continuous_apply 1).comp continuous_subtype_val) continuous_const)

/-- Both sets are open. -/
theorem isOpen_lowerDirections : IsOpen lowerDirections :=
  (isOpen_lt ((continuous_apply 0).comp continuous_subtype_val) continuous_const).union
    (isOpen_ne_fun ((continuous_apply 1).comp continuous_subtype_val) continuous_const)

/-- The two sets cover the directions. -/
theorem lower_union_upperDirections : lowerDirections ∪ upperDirections = univ := by
  refine eq_univ_of_forall fun b ↦ ?_
  by_cases h : b.1 1 = 0
  · have h0 : b.1 0 ≠ 0 := fun h0 ↦ b.2 (funext (Fin.forall_fin_two.2 ⟨h0, h⟩))
    exact h0.lt_or_gt.imp Or.inl Or.inl
  · exact Or.inl (Or.inr h)

/-- A set of the plane without the origin, as a set of directions, is contractible when it is
star-shaped. -/
theorem contractibleSpace_directions {e : ℝ} (he : e ≠ 0) :
    ContractibleSpace {b : Directions // 0 < e * b.1 0 ∨ b.1 1 ≠ 0} := by
  let s : Set (Fin 2 → ℝ) := {b | 0 < e * b 0 ∨ b 1 ≠ 0}
  have hs : StarConvex ℝ ![e, 0] s := by
    intro y hy a b ha hb hab
    have h0 : (a • ![e, 0] + b • y) 0 = a * e + b * y 0 := by simp
    have h1 : (a • ![e, 0] + b • y) 1 = b * y 1 := by simp
    show 0 < e * (a • ![e, 0] + b • y) 0 ∨ (a • ![e, 0] + b • y) 1 ≠ 0
    rw [h0, h1]
    have hee : 0 < e * e := mul_self_pos.2 he
    rcases eq_or_lt_of_le hb with rfl | hb'
    · left
      obtain rfl : a = 1 := by linarith
      simpa using hee
    · rcases hy with hy | hy
      · left
        nlinarith [mul_pos hb' hy, mul_nonneg ha hee.le]
      · exact Or.inr (mul_ne_zero hb'.ne' hy)
  have : ContractibleSpace s := hs.contractibleSpace
    ⟨![e, 0], Or.inl (by simpa using mul_self_pos.2 he)⟩
  let E : {b : Directions // 0 < e * b.1 0 ∨ b.1 1 ≠ 0} ≃ₜ s :=
    { toFun := fun b ↦ ⟨b.1.1, b.2⟩
      invFun := fun b ↦ ⟨⟨b.1, fun h ↦ by
        have hb : 0 < e * b.1 0 ∨ b.1 1 ≠ 0 := b.2
        simp [h] at hb⟩, b.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  exact E.toHomotopyEquiv.contractibleSpace

/-- The upper set is contractible. -/
theorem contractibleSpace_upperDirections : ContractibleSpace upperDirections := by
  have e : upperDirections = {b | 0 < 1 * b.1 0 ∨ b.1 1 ≠ 0} := by simp [upperDirections]
  rw [e]
  exact contractibleSpace_directions one_ne_zero

/-- The lower set is contractible. -/
theorem contractibleSpace_lowerDirections : ContractibleSpace lowerDirections := by
  have e : lowerDirections = {b | 0 < -1 * b.1 0 ∨ b.1 1 ≠ 0} := by simp [lowerDirections]
  rw [e]
  exact contractibleSpace_directions (neg_ne_zero.2 one_ne_zero)

variable {X : Type} [TopologicalSpace X] {U : Set X} {m : ℕ} {k : Fin 1 → ℕ} {a : SimplexCategory}

/-- A coloured family whose colours lie in a set, as one coloured by the set. -/
def restrictColour (σ : StructuredFamily (fieldStructure (colouredFrameType X)) m k a)
    (h : ∀ p, (Opens.value (D := colouredFrameType X) σ p).2 ∈ U) :
    StructuredFamily (fieldStructure (colouredFrameType U)) m k a :=
  ⟨σ.family, ({
    value := fun p ↦ ((Opens.value (D := colouredFrameType X) σ p).1, ⟨_, h p⟩)
    continuous_value := (σ.2 : TangentField (colouredFrameType X) _).continuous_value.fst.prodMk
      ((σ.2 : TangentField (colouredFrameType X) _).continuous_value.snd.subtype_mk h)
    isAdmissible := fun p ↦
      ⟨((σ.2 : TangentField (colouredFrameType X) _).isAdmissible p).1, trivial⟩ } :
    TangentField (colouredFrameType U) σ.family.total)⟩

/-- Read in the whole space it is the family. -/
theorem recolour_restrictColour {d : Local.Index 1} {L : SimplexCategoryᵒᵖ}
    (σ : ((Opens.fieldBord (colouredFrameType X)).obj d).obj L)
    (h : ∀ p, (Opens.value (D := colouredFrameType X) σ p).2 ∈ U) :
    ((recolour (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X))).app d).app L
      (restrictColour (σ : StructuredFamily (fieldStructure (colouredFrameType X)) _ _ L.unop) h) =
      σ :=
  StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ rfl

/-- The colours of the upper elbow lie in the upper set. -/
theorem capColour_circlePoint_mem (r : ℝ) :
    (capColour.comp (circlePoint 1)) r ∈ upperDirections := by
  by_cases h : (circlePoint 1 r).1.1 = 0
  · left
    show 0 < (circlePoint 1 r).1.2
    have hne := circlePoint_snd_ne 1 r
    have hc := (circlePoint 1 r).2
    rw [h] at hc
    simp [poleSign] at hne
    rcases sq_eq_one_iff.1 (by linarith : (circlePoint 1 r).1.2 ^ 2 = 1) with e | e
    · linarith
    · exact absurd e hne
  · exact Or.inr h

/-- The colours of the upper elbow. -/
def upperColour : C(ℝ, upperDirections) :=
  ⟨fun r ↦ ⟨_, capColour_circlePoint_mem r⟩,
    Continuous.subtype_mk (capColour.comp (circlePoint 1)).continuous _⟩

/-- The upper elbow with the colours of the cap. -/
def capUpperPairing :
    DimensionOne.dualBase ⟶ Opens.fieldBord (colouredFrameType upperDirections) :=
  linePairing ≫ recolour upperColour

/-- The ends of the upper elbow with the colours of the cap. -/
def capEndsFamily :
    StructuredFamily (fieldStructure (colouredFrameType Directions)) 2 (fun _ ↦ 0) ⦋0⦌ :=
  ((recolour (capColour.comp (circlePoint 1))).app (DimensionOne.Index.mk 2 0)).app (op ⦋0⦌)
    lineEndsVertex

/-- The colours of the ends lie in both sets. -/
theorem capEndsFamily_mem (p) :
    (Opens.value (D := colouredFrameType Directions) capEndsFamily p).2 ∈
      lowerDirections ∩ upperDirections := by
  obtain ⟨q, hq⟩ := p
  have hm : q ∈ lineMiddle.family.total := by
    obtain ⟨h, -⟩ := (Opens.isOpenPullback_relabelFamily (σ := lineMiddle.family)
      (φ := sideLabel) isLocallyConstant_lineSide) q hq
    simpa using h
  have hne := ne_zero_of_mem_lineMiddle hm
  set r : ℝ := q.1.1 0 / (1 - poleSign 1 * q.1.2 0)
  have hx : (circlePoint 1 r).1.1 ≠ 0 := by
    have hc : q ∈ ((circleCurve _).reindex some (fun _ ↦ shortEdge 1) (𝟙 _)).total := by
      have h := ((lineElbow.family.isOpenPullback_reindex some
        (fun _ ↦ (SimplexCategory.δ (n := 0) 1).toOrderHom) (𝟙 _)) q hm).1
      simp only [Canon.TopologicalSimplex.map_id] at h
      exact h
    rw [circlePoint_div (mem_circlePart_of_mem_reindex hc).2 (poleSign_mul_ne_one hc)]
    exact hne
  exact ⟨Or.inr hx, Or.inr hx⟩

/-- The two ends of the upper elbow with the colours of the cap, in both sets. -/
def capEnds :
    Local.corep (DimensionOne.Index.mk 2 0) ⨿ Local.corep (DimensionOne.Index.mk 0 0) ⟶
      Opens.fieldBord (colouredFrameType (lowerDirections ∩ upperDirections : Set Directions)) :=
  coprod.desc
    (elementMap (F := Opens.fieldBord (colouredFrameType (lowerDirections ∩ upperDirections :
      Set Directions))) (d := DimensionOne.Index.mk 2 0)
      (restrictColour capEndsFamily capEndsFamily_mem))
    (elementMap (F := Opens.fieldBord (colouredFrameType (lowerDirections ∩ upperDirections :
      Set Directions))) (d := DimensionOne.Index.mk 0 0)
      (restrictColour (((recolour (capColour.comp (circlePoint 1))).app _).app (op ⦋0⦌)
        lineUnitVertex) fun p ↦ (mem_iUnion.1 p.2).choose.elim0))

/-- **The ends are those of the upper elbow.** -/
theorem capEnds_upper :
    capEnds ≫ recolour (interRight lowerDirections upperDirections) =
      pushout.inr _ _ ≫ capUpperPairing := by
  have e : pushout.inr _ _ ≫ capUpperPairing =
      coprod.desc (elementMap lineEndsVertex) (elementMap lineUnitVertex) ≫ recolour upperColour :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (pushout.inr_desc _ _ _))
  rw [e]
  refine coprod.hom_ext ?_ ?_
  all_goals
    simp only [capEnds, coprod.inl_desc_assoc, coprod.inr_desc_assoc]
    exact (Local.elementMap_comp _ _).trans
      ((congrArg elementMap (StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ rfl)).trans
        (Local.elementMap_comp _ _).symm)

end CobordismLow.Slices
