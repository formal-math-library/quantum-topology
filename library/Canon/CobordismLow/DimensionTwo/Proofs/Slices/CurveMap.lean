import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Evaluation

/-!
# Bordisms without critical points as products of their slices

Coloured curves map to the labelled surfaces without critical points by taking products with the
interval and labels zero, and each such surface is joined to the image of its slice.

## Main definitions

* `CobordismLow.Slices.curveMap`: coloured curves as surfaces without critical points.

## Main results

* `CobordismLow.Slices.π₀_mk_eq_curveMap`: a bordism lies in the component of its slice.
* `CobordismLow.Slices.family_curveSlice`, `value_curveSlice`: the curve and its values.
-/

open CategoryTheory Simplicial Opposite HigherCat Canon.Bordism
open CobordismLow.DimensionTwo

noncomputable section

namespace CobordismLow.Slices

/-- Coloured curves as labelled surfaces without critical points, with labels zero. -/
def curveMap : forgetLast ⋙ Opens.fieldBord (colouredFrameType Directions) ⟶
    Generation.noCriticalSub.toDiagram :=
  toRegular ≫ zeroRegular ≫ Local.Sub.homOfLE criticalSub_false_eq.ge

/-- A bordism without critical points of the last time and labels, forgotten and sliced. -/
def curveSlice (d : Local.Index 2) :
    Generation.noCriticalSub.toDiagram.obj d ⟶
      (Opens.fieldBord (colouredFrameType Directions)).obj (forgetLast.obj d) :=
  (Local.Sub.homOfLE criticalSub_false_eq.le).app d ≫ forgetRegular.app d ≫ ofRegular d

/-- The inclusions of equal subdiagrams are inverse. -/
theorem homOfLE_comp_homOfLE {X : Local.Diagram 2} {A B : Local.Sub X} (h : A ≤ B) (h' : B ≤ A) :
    Local.Sub.homOfLE h ≫ Local.Sub.homOfLE h' = 𝟙 _ := by
  rw [Local.Sub.homOfLE_comp]
  rfl

/-- The products with the interval are weak equivalences onto the bordisms without critical
points. -/
theorem isWeakEquivalence_curveMap_app (d : Local.Index 2) :
    Canon.IsWeakEquivalence (curveMap.app d) := by
  have hle : IsIso (Local.Sub.homOfLE criticalSub_false_eq.ge) :=
    ⟨_, homOfLE_comp_homOfLE _ criticalSub_false_eq.le, homOfLE_comp_homOfLE _ _⟩
  have h₁ : Canon.IsWeakEquivalence (toRegular.app d) :=
    (Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_toRegular_app d)
  have h₂ : Canon.IsWeakEquivalence (zeroRegular.app d) := by
    refine (Canon.IsWeakEquivalence.comp_iff_left (g := forgetRegular.app d)
      ((Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_forgetRegular_app d))).1 ?_
    rw [← NatTrans.comp_app, zeroRegular_comp_forgetRegular]
    exact Canon.IsWeakEquivalence.of_isIso _
  exact h₁.comp (h₂.comp (Canon.IsWeakEquivalence.of_isIso _))

/-- Slicing inverts the products with the interval. -/
theorem curveMap_app_comp_curveSlice (d : Local.Index 2) :
    curveMap.app d ≫ curveSlice d = 𝟙 _ := by
  have e : curveMap ≫ Local.Sub.homOfLE criticalSub_false_eq.le ≫ forgetRegular = toRegular := by
    rw [curveMap, Category.assoc, Category.assoc, ← Category.assoc (Local.Sub.homOfLE _),
      homOfLE_comp_homOfLE, Category.id_comp, zeroRegular_comp_forgetRegular, Category.comp_id]
  show curveMap.app d ≫ (Local.Sub.homOfLE _).app d ≫ forgetRegular.app d ≫ ofRegular d = 𝟙 _
  rw [← toRegular_app_comp_ofRegular d, ← e]
  simp only [NatTrans.comp_app, Category.assoc]

/-- The slices are weak equivalences. -/
theorem isWeakEquivalence_curveSlice (d : Local.Index 2) :
    Canon.IsWeakEquivalence (curveSlice d) :=
  (Canon.IsWeakEquivalence.comp_iff_right (isWeakEquivalence_curveMap_app d)).1
    (curveMap_app_comp_curveSlice d ▸ Canon.IsWeakEquivalence.of_isIso _)

/-- **A bordism without critical points lies in the component of the product of its slice with
the interval.** -/
theorem π₀_mk_eq_curveMap (d : Local.Index 2)
    (z : (Generation.noCriticalSub.toDiagram.obj d) _⦋0⦌) :
    SSet.π₀.mk z = SSet.π₀.mk ((curveMap.app d).app (op ⦋0⦌) ((curveSlice d).app (op ⦋0⦌) z)) := by
  obtain ⟨c, hc⟩ := (isWeakEquivalence_curveMap_app d).bijective_mapπ₀.2 (.mk z)
  obtain ⟨c, rfl⟩ := c.mk_surjective
  rw [SSet.mapπ₀_mk] at hc
  have h := congrArg (SSet.mapπ₀ (curveSlice d ≫ curveMap.app d)) hc
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
  rw [← NatTrans.comp_app_apply, ← Category.assoc, curveMap_app_comp_curveSlice,
    Category.id_comp] at h
  exact hc.symm.trans h

variable {d : Local.Index 2} {L : SimplexCategoryᵒᵖ}

/-- A labelled bordism without critical points has no critical points once labels are forgotten. -/
theorem isRegular_of_mem (z : (Generation.noCriticalSub.toDiagram.obj d).obj L) :
    IsRegular (z.1 : StructuredFamily (fieldStructure Framed.labelType)
        (Bridge.toCanonGamma.obj d.1).card
      (fun i ↦ (d.2.unop i).len) L.unop).family :=
  (hasCriticalPointsIn_false_iff _).1 z.2

/-- The curve of a bordism is the cut at the middle level. -/
theorem family_curveSlice (z : (Generation.noCriticalSub.toDiagram.obj d).obj L) :
    StructuredFamily.family ((curveSlice d).app L z : StructuredFamily
        (fieldStructure (colouredFrameType Directions)) (Bridge.toCanonGamma.obj d.1).card
            (fun i : Fin 1 ↦ (d.2.unop i.castSucc).len)
        L.unop) =
      sliceFamily (z.1 : StructuredFamily (fieldStructure Framed.labelType)
          (Bridge.toCanonGamma.obj d.1).card
        (fun i ↦ (d.2.unop i).len) L.unop).family (isRegular_of_mem z) := by
  have h : ∀ (τ τ' : BordismFamily 2 (Bridge.toCanonGamma.obj d.1).card
      (fun i ↦ (d.2.unop i).len) L.unop.len) (h : IsRegular τ)
      (h' : IsRegular τ') (_ : τ = τ'), sliceFamily τ h = sliceFamily τ' h' := by
    rintro τ _ h h' rfl
    rfl
  exact h _ _ ((forgetRegular.app d).app L
    ((Local.Sub.homOfLE criticalSub_false_eq.le).app d |>.app L z)).2 (isRegular_of_mem z)
      (fst_framesIso_inv ((Framed.forgetLabels.app d).app L z.1))

/-- The vector and the colour of the curve of a bordism are read from its frame. -/
theorem value_curveSlice (z : (Generation.noCriticalSub.toDiagram.obj d).obj L)
    (p : (StructuredFamily.family ((curveSlice d).app L z : StructuredFamily
      (fieldStructure (colouredFrameType Directions)) (Bridge.toCanonGamma.obj d.1).card
          (fun i : Fin 1 ↦ (d.2.unop i.castSucc).len)
      L.unop)).total)
    (q : (z.1 : StructuredFamily (fieldStructure Framed.labelType)
        (Bridge.toCanonGamma.obj d.1).card
      (fun i ↦ (d.2.unop i).len) L.unop).family.total)
    (hq : q.1 = levelPoint (middle (z.1 : StructuredFamily (fieldStructure Framed.labelType)
        (Bridge.toCanonGamma.obj d.1).card
      (fun i ↦ (d.2.unop i).len) L.unop).family.intervals) p.1) :
    (Opens.value (D := colouredFrameType Directions) ((curveSlice d).app L z) p).1 0 =
        sliceVector (Opens.value (D := Framed.labelType) z.1 q).1 ∧
      (Opens.value (D := colouredFrameType Directions) ((curveSlice d).app L z) p).2.1 =
        fun i ↦ ((Opens.value (D := Framed.labelType) z.1 q).1 i).2 1 := by
  set x := (Framed.forgetLabels.app d).app L z.1
  have hv : ∀ (y : StructuredFamily (fieldStructure (frameType 2 2))
      (Bridge.toCanonGamma.obj d.1).card
      (fun i ↦ (d.2.unop i).len) L.unop) (_ : y = x) (r : y.family.total)
      (_ : r.1 = q.1), Opens.value y r = (Opens.value (D := Framed.labelType) z.1 q).1 := by
    rintro y rfl r hr
    obtain rfl : r = q := Subtype.ext hr
    rfl
  set w := (framesIso.inv.app d).app L x
  have hw : IsRegular (w : StructuredFamily (framingStructure 2) (Bridge.toCanonGamma.obj d.1).card
      (fun i ↦ (d.2.unop i).len) L.unop).family :=
    ((forgetRegular.app d).app L ((Local.Sub.homOfLE criticalSub_false_eq.le).app d |>.app L z)).2
  let r := levelBase hw p
  have hr : r.1 = q.1 := by
    rw [hq]
    show levelPoint (middle _) p.1 = _
    rw [show (w : StructuredFamily (framingStructure 2) (Bridge.toCanonGamma.obj d.1).card
      (fun i ↦ (d.2.unop i).len) L.unop).family = _ from fst_framesIso_inv x]
    rfl
  have key : ((w : StructuredFamily (framingStructure 2) (Bridge.toCanonGamma.obj d.1).card
      (fun i ↦ (d.2.unop i).len) L.unop).str : Framing _).vec r =
        (Opens.value (D := Framed.labelType) z.1 q).1 :=
    hv ((framesIso.hom.app d).app L w)
      (congrArg (fun t : Opens.fieldBord (frameType 2 2) ⟶ Opens.fieldBord (frameType 2 2) ↦
        (t.app d).app L x) framesIso.inv_hom_id) r hr
  exact ⟨congrArg sliceVector key, congrArg (fun v i ↦ (v i).2 1) key⟩

end CobordismLow.Slices
