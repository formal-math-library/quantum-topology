import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CapEdges
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CircleSides

/-!
# The lower elbow in the lower set

The colours of the cap, turned back above the middle, lie in the lower set.  They are those of
the cap on the lower elbow and at the middle, so the value of the left part at the left short edge
is that lower elbow, and the ends of the upper elbow are its two points.

## Main definitions

* `CobordismLow.Slices.lowerCircle`: the colours.

## Main results

* `CobordismLow.Slices.cellValue_lowerSides`: the left short edge.
* `CobordismLow.Slices.capEnds_lower`: the two points.
-/

open CategoryTheory Limits Simplicial Opposite Set HigherCat Canon.Bordism
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (Index pairIndex part part_mono cornerLeft cornerSides cornerLeft_le
  cornerSides_le)
open Canon (mapSpace)

noncomputable section

namespace CobordismLow.Slices

/-- The turned second coordinate. -/
def turnedBack (t : ℝ) : ℝ := min t (2 - 3 * t)

/-- **The colours of the cap turned back above the middle.** -/
def lowerCircle : C(UnitCircle, lowerDirections) :=
  ⟨fun v ↦ ⟨⟨![turnedBack v.1.2, v.1.1], fun h ↦ by
      have h₁ : v.1.1 = 0 := congrFun h 1
      have h₀ : turnedBack v.1.2 = 0 := congrFun h 0
      have hv := v.2
      rw [h₁] at hv
      rcases sq_eq_one_iff.1 (by linarith : v.1.2 ^ 2 = 1) with e | e <;>
        rw [turnedBack, e] at h₀ <;> norm_num at h₀⟩, by
      by_cases h : v.1.1 = 0
      · left
        show turnedBack v.1.2 < 0
        have hv := v.2
        rw [h] at hv
        rcases sq_eq_one_iff.1 (by linarith : v.1.2 ^ 2 = 1) with e | e <;>
          rw [turnedBack, e] <;> norm_num
      · exact Or.inr h⟩,
    by
      refine (Continuous.subtype_mk ?_ _).subtype_mk _
      refine continuous_pi (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
      · simp only [Matrix.cons_val_zero, turnedBack]
        fun_prop
      · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        fun_prop⟩

/-- Below the middle the colours are those of the cap. -/
theorem lowerCircle_eq (v : UnitCircle) (h : v.1.2 ≤ 1 / 2) : (lowerCircle v).1 = capColour v :=
  Subtype.ext (funext (Fin.forall_fin_two.2 ⟨min_eq_left (by linarith), rfl⟩))

/-- A family on an elbow below the middle has the colours of the cap. -/
theorem recolour_lowerCircle (j : Fin 2) {d : DimensionOne.Index}
    (σ : ((Opens.fieldBord (colouredFrameType ℝ)).obj d) _⦋0⦌)
    (hσ : ∀ p, (circlePoint j (Opens.value (D := colouredFrameType ℝ) σ p).2).1.2 ≤ 1 / 2) :
    ((recolour (partColours lowerDirections)).app d).app (op ⦋0⦌)
        (((recolour (lowerCircle.comp (circlePoint j))).app d).app (op ⦋0⦌) σ) =
      ((recolour (capColour.comp (circlePoint j))).app d).app (op ⦋0⦌) σ :=
  StructuredFamily.eq_of_value_eq rfl fun p hp _ ↦
    Prod.ext rfl (lowerCircle_eq _ (hσ ⟨p, hp⟩))

/-- The lower elbow stays below the middle. -/
theorem circlePoint_value_lowerElbow (p) :
    (circlePoint 0 (Opens.value (D := colouredFrameType ℝ) lowerElbow p).2).1.2 ≤ 1 / 2 := by
  obtain ⟨p, hp⟩ := p
  obtain ⟨hb, hc⟩ := mem_total_shortEdge.1 hp
  obtain ⟨-, hh⟩ := hb 0
  change p.1.2 0 < 5 / 2 * ((0 + 1 : ℕ) : ℝ) - 2 at hh
  norm_num at hh
  show (circlePoint 0 (p.1.1 0 / (1 - poleSign 0 * p.1.2 0))).1.2 ≤ 1 / 2
  rw [circlePoint_div (x := p.1.1 0) (t := p.1.2 0) hc.2
    (by norm_num [poleSign]; linarith)]
  exact hh.le

/-- The points of the middle stay below the middle. -/
theorem circlePoint_value_lowerEnds (p) :
    (circlePoint 0 (Opens.value (D := colouredFrameType ℝ) lowerEnds p).2).1.2 ≤ 1 / 2 := by
  obtain ⟨p, hp⟩ := p
  have hm : p ∈ lineMiddle.family.total := mem_total_lineEnds.1 hp
  have hh := (lineMiddle.family.isBordismFamily_total.mem_box p hm 0).2
  change p.1.2 0 < 5 / 2 * ((1 + 0 : ℕ) : ℝ) - 2 at hh
  norm_num at hh
  show (circlePoint 0 (p.1.1 0 / (1 - poleSign 0 * p.1.2 0))).1.2 ≤ 1 / 2
  rw [circlePoint_div (x := p.1.1 0) (t := p.1.2 0) (mem_circlePart_of_mem_lineMiddle hm).2
    (one_sub_ne_zero_of_mem_lineMiddle hm)]
  exact hh.le

/-- The lower edge of the cut circle, as cells. -/
theorem circleRead_comp_left :
    circleRead ≫ forgetLast.map (clipTop ≫ pairFace
        (SimplexCategory.mkOfLe (n := 3) 1 2 (by decide)) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)) =
      ((𝟙 _, Quiver.Hom.op fun _ ↦ SimplexCategory.Hom.mk (shortEdge 0)) :
          DimensionOne.Index.mk 1 2 ⟶ DimensionOne.Index.mk 1 1) ≫ cellRead 1 1 := by
  refine Prod.ext ?_ (Quiver.Hom.unop_inj (funext fun i ↦ SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun x ↦ ?_))))
  · rfl
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    fin_cases x <;> rfl

/-- **The left short edge of the left part is the lower elbow.** -/
theorem cellValue_lowerSides {Z : Local.Diagram 2}
    (u : colouredFields lowerDirections ⟶ Z) :
    cellValue ((mapSpace.precomp lowerSides Z).app (op ⦋0⦌) (mapSpace.ofHom u))
        (SimplexCategory.mkOfLe (n := 3) 1 2 (by decide)) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)
        pairFace_mem_cornerLeft =
      curveCell u (((recolour (lowerCircle.comp (circlePoint 0))).app _).app (op ⦋0⦌)
        openLowerVertex.1) := by
  let d := Index.mk 1 (DimensionTwo.DualPart.cellIndex 1 0)
  let f := pairFace (SimplexCategory.mkOfLe (n := 3) 1 2 (by decide))
    (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)
  let e₀ : ((part cornerLeft).toDiagram.obj d) _⦋0⦌ := ⟨f, pairFace_mem_cornerLeft⟩
  suffices key : (lowerSides.app d).app (op ⦋0⦌) e₀ =
      ((Opens.fieldBord (colouredFrameType lowerDirections)).map (cellRead 1 1)).app (op ⦋0⦌)
        (((recolour (lowerCircle.comp (circlePoint 0))).app _).app (op ⦋0⦌) openLowerVertex.1) from
    congrArg ((u.app d).app (op ⦋0⦌)) key
  refine recolour_partColours_injective d (op ⦋0⦌) ?_
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
    ((recolour (partColours lowerDirections)).naturality (cellRead 1 1)) (op ⦋0⦌))
      (((recolour (lowerCircle.comp (circlePoint 0))).app _).app (op ⦋0⦌) openLowerVertex.1)).symm
  show _ = ((Opens.fieldBord (colouredFrameType Directions)).map (cellRead 1 1)).app (op ⦋0⦌)
    (((recolour (partColours lowerDirections)).app _).app (op ⦋0⦌)
      (((recolour (lowerCircle.comp (circlePoint 0))).app _).app (op ⦋0⦌) openLowerVertex.1))
  rw [recolour_lowerCircle 0 _ circlePoint_value_lowerElbow, ← map_circleVertex_lower]
  have hc : ∀ e : ((part cornerLeft).toDiagram.obj d) _⦋0⦌,
      ((Functor.whiskerLeft forgetLast (recolour (partColours lowerDirections))).app d).app
          (op ⦋0⦌) ((lowerSides.app d).app (op ⦋0⦌) e) =
        ((Local.Sub.homOfLE (part_mono cornerLeft_le) ≫ circleSides).app d).app (op ⦋0⦌) e :=
    fun e ↦ by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
        lowerSides_comp_recolour d) (op ⦋0⦌)) e
      rw [NatTrans.comp_app, NatTrans.comp_app_apply] at h
      exact h
  refine (hc e₀).trans ?_
  refine (sidesAt_app circleEdge (plainExtension circleEdge)
    (map_topTriangle_plainExtension circleEdge) map_constEnd_circleEdge (d := d) (l := op ⦋0⦌)
      ⟨f, cornerSides_le (cornerLeft_le pairFace_mem_cornerLeft)⟩).trans ?_
  unfold sidesValue
  have htop : OnTop f := fun x ↦ by fin_cases x; rfl
  rw [if_pos htop]
  show ((Opens.fieldBord (colouredFrameType Directions)).map (forgetLast.map (clipTop ≫ f))).app _
      (((colouredFields Directions).obj (Index.mk 1 cutEdgeIndex)).map
        (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op circleEdge) = _
  rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, Functor.map_id_apply,
    circleEdge, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ← Functor.map_comp,
    ← Functor.map_comp, circleRead_comp_left]

/-- **The ends of the upper elbow are the two points of the lower one.** -/
theorem capEnds_lower {d : DimensionOne.Index} (g : DimensionOne.Index.mk 2 0 ⟶ d) :
    (((capEnds ≫ recolour (interLeft lowerDirections upperDirections)).app d).app (op ⦋0⦌))
        (((coprod.inl : Local.corep (DimensionOne.Index.mk 2 0) ⟶
          Local.corep (DimensionOne.Index.mk 2 0) ⨿ Local.corep (DimensionOne.Index.mk 0 0)).app
            d).app (op ⦋0⦌) g) =
      ((Opens.fieldBord (colouredFrameType lowerDirections)).map g).app (op ⦋0⦌)
        (((recolour (lowerCircle.comp (circlePoint 0))).app _).app (op ⦋0⦌) openLowerEnds.1) := by
  have e : coprod.inl ≫ capEnds ≫ recolour (interLeft lowerDirections upperDirections) =
      elementMap (((recolour (lowerCircle.comp (circlePoint 0))).app _).app (op ⦋0⦌)
        openLowerEnds.1) := by
    rw [capEnds, coprod.inl_desc_assoc]
    refine (Local.elementMap_comp _ _).trans (congrArg elementMap ?_)
    refine Opens.fieldBordMap_injective (D := colouredFrameType lowerDirections)
      (E := colouredFrameType Directions)
      ⟨fun v ↦ (v.1, partColours lowerDirections v.2),
        continuous_fst.prodMk ((partColours lowerDirections).continuous.comp continuous_snd)⟩
      (fun _ _ h ↦ ⟨h.1, trivial⟩) (fun v w e ↦ by
        obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (show (v.1, partColours lowerDirections v.2) =
          (w.1, partColours lowerDirections w.2) from e)
        exact Prod.ext h₁ (Subtype.ext h₂)) ?_
    change ((recolour (partColours lowerDirections)).app _).app (op ⦋0⦌) _ =
      ((recolour (partColours lowerDirections)).app _).app (op ⦋0⦌) _
    rw [recolour_lowerCircle 0 _ circlePoint_value_lowerEnds, recolour_lowerEnds]
    exact StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ rfl
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app e d) (op ⦋0⦌))
    g).trans ?_
  show ((Opens.fieldBord (colouredFrameType lowerDirections)).map g).app (op ⦋0⦌)
    (((Opens.fieldBord (colouredFrameType lowerDirections)).obj (DimensionOne.Index.mk 2 0)).map
      (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op _) = _
  rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, Functor.map_id_apply]

end CobordismLow.Slices
