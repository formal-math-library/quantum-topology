import Canon.CobordismLow.DimensionOne.Proofs.Cells.BaseFamilies
import Canon.CobordismLow.DimensionOne.Proofs.Cells.OuterMap
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.PairingClass

/-!
# The two pairing data among the lists

The last edges of the outer cells are of two kinds: the cap, and the cap beside a rising strand.
Each gives a map of the outer cell of least dimension to the straight components and caps, whose
point and edge are the two families it is made of; the cap alone restricts the pairing.

## Main definitions

* `CobordismLow.DimensionOne.Cells.baseToBase`: the pairing among straight components and caps.
* `CobordismLow.DimensionOne.Cells.capDatum`, `capStrandDatum`: the two pairing data.

## Main results

* `CobordismLow.DimensionOne.Cells.cellPoint_outerMap`, `cellEdge_outerMap`: their point and
  their edge.
* `CobordismLow.DimensionOne.Cells.cellPoint_capDatum`, `cellEdge_capDatum`: the cap datum is the
  pairing.
-/

open CategoryTheory Simplicial Opposite HigherCat

namespace CobordismLow.DimensionOne.Cells

open Local

open Lists

/-! ### Maps of the outer cell of least dimension -/

section OuterMap

variable {n : ℕ} {d : Index} {P : Family 1 (n + 1)} {U : Family 2 n}
  {u : Index.mk 2 (n + 1) ⟶ d}

/-- Where both labels agree the value is the image of the first family. -/
theorem outerFamily_of_labels_eq
    (hPU : P.pull some (Lists.faceMap (Fin.last (n + 1))) = U.pull foldLabels OrderHom.id)
    (hu : homLabels u 0 = homLabels u 1) :
    outerFamily P U u = P.pull (fun _ ↦ homLabels u 0) (homLevels u) := by
  by_cases h : ∃ x, homLevels u x = Fin.last (n + 1)
  · exact outerFamily_of_meets h
  obtain ⟨θ, hθ⟩ := exists_comp_faceMap (homLevels u) fun x hx ↦ h ⟨x, hx⟩
  have e := congrArg (fun F : Family 1 n ↦ F.pull (fun _ ↦ homLabels u 0) θ) hPU
  simp only [Family.pull_pull] at e
  rw [outerFamily_of_eq hθ, hθ]
  refine Eq.trans ?_ e.symm
  refine congrArg (fun φ ↦ U.pull φ θ) (funext fun β ↦ ?_)
  fin_cases β
  · rfl
  · exact hu.symm

end OuterMap

section Zero

variable {P : Family 1 1} {U : Family 2 0}
  (hPU : P.pull some (Lists.faceMap (Fin.last (0 + 1))) = U.pull foldLabels OrderHom.id)

/-- The point of a map of the outer cell of least dimension is its second family. -/
theorem cellPoint_outerMap : cellPoint ≫ outerMap P U hPU = corepAt (familyVertex U) := by
  ext d l u
  refine Eq.trans ?_ (app_constAt (X := listsDiagram) u (familyVertex U) l).symm
  refine Eq.trans (b := constAt (X := listsDiagram) (d := d) (ComposableArrows.mk₀ _) l) rfl
    (congrArg (fun t ↦ constAt (X := listsDiagram) t l) (ComposableArrows.ext₀ ?_))
  change outerFamily P U _ = U.pull (Lists.labelMap u.1) (u.2.unop 0).toOrderHom
  refine (outerFamily_of_eq (θ := ⟨fun _ ↦ 0, monotone_const⟩)
    (OrderHom.ext _ _ (funext fun x ↦ rfl))).trans ?_
  exact congrArg₂ (fun φ θ ↦ U.pull φ θ) (congrArg Lists.labelMap (Category.id_comp u.1))
    (OrderHom.ext _ _ (funext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _))

/-- The edge of a map of the outer cell of least dimension is its first family. -/
theorem cellEdge_outerMap : cellEdge ≫ outerMap P U hPU = corepAt (familyVertex P) := by
  ext d l u
  refine Eq.trans ?_ (app_constAt (X := listsDiagram) u (familyVertex P) l).symm
  refine Eq.trans (b := constAt (X := listsDiagram) (d := d) (ComposableArrows.mk₀ _) l) rfl
    (congrArg (fun t ↦ constAt (X := listsDiagram) t l) (ComposableArrows.ext₀ ?_))
  change outerFamily P U _ = P.pull (Lists.labelMap u.1) (u.2.unop 0).toOrderHom
  refine (outerFamily_of_labels_eq hPU rfl).trans ?_
  refine congrArg₂ (fun φ θ ↦ P.pull φ θ) (funext fun j ↦ ?_)
    (OrderHom.ext _ _ (funext fun x ↦ ?_))
  · obtain rfl := Subsingleton.elim j 0
    rfl
  · change withApex _ (vertexMap u x) = _
    generalize e : vertexMap u x = y
    fin_cases y <;> exact e.symm

end Zero

/-! ### The pairing and the two data -/

/-- The cap starts at the fold of the pair of points. -/
theorem capTop_face : (capFamily posName_ne_negName).pull some
    (Lists.faceMap (Fin.last (0 + 1))) = pointPair.pull foldLabels OrderHom.id :=
  Family.pull_ofVec_eq_pull_ofVec (Fin.forall_fin_one.2 rfl)

/-- A cap and a strand with one label. -/
noncomputable abbrev strandCell : Family 1 1 :=
  (upUpper posName_ne_negName posName_ne_strandName negName_ne_strandName).pull
    foldLabels OrderHom.id

/-- Three points, the first alone with its label. -/
noncomputable abbrev strandPoints : Family 2 0 :=
  (upPoints posName_ne_negName posName_ne_strandName negName_ne_strandName).pull
    (Lists.labelMap (SegalGamma.ofFun ![1, 2, 2])) OrderHom.id

/-- The cap and the strand start at their three points. -/
theorem strandTop_face : strandCell.pull some (Lists.faceMap (Fin.last (0 + 1))) =
    strandPoints.pull foldLabels OrderHom.id := by
  rw [strandCell, strandPoints, Family.pull_pull, Family.pull_pull]
  exact Family.pull_ofVec_eq_pull_ofVec (Fin.forall_fin_one.2 rfl)

/-- Families over one level lie in the base class. -/
theorem baseClass_mem_zero {m : ℕ} (F : Family m 0) : baseClass.Mem F := fun i l hl ↦ by
  refine LowerSet.mem_Iic_iff.2 (le_trans (le_of_eq (stage_eq_of_turns_eq_nil ?_))
    (mkStage_zero_le _))
  cases ht : turns l with
  | nil => rfl
  | cons x r =>
    have := (shape_eq_word (F.isList i l hl)).1.mem_bounds (s := x) (by simp [ht])
    omega

/-- The cap lies in the base class. -/
theorem baseClass_mem_cap : baseClass.Mem (capFamily posName_ne_negName) :=
  pairClass_le_baseClass _ (Or.inl ⟨some, OrderHom.id, ⟨eqToHom Family.pull_id⟩⟩)

/-- The cap and the strand lie in the base class. -/
theorem baseClass_mem_strandCell : baseClass.Mem strandCell := by
  refine baseClass.mem_pull _ _ fun i l hl ↦ LowerSet.mem_Iic_iff.2 ?_
  obtain rfl := Finset.mem_singleton.1 hl
  fin_cases i
  · exact le_of_eq rfl
  · exact mkStage_zero_le _

/-- The cap as a pairing datum. -/
noncomputable def capDatum : (outerCell 0).toDiagram ⟶ baseClass.sub.toDiagram :=
  Sub.lift (outerMap _ _ capTop_face) _ fun _ ↦
    mem_outerFamily baseClass_mem_cap (baseClass_mem_zero pointPair)

/-- The cap beside a rising strand as a pairing datum. -/
noncomputable def capStrandDatum : (outerCell 0).toDiagram ⟶ baseClass.sub.toDiagram :=
  Sub.lift (outerMap _ _ strandTop_face) _ fun _ ↦
    mem_outerFamily baseClass_mem_strandCell (baseClass_mem_zero strandPoints)

/-- The cap datum among the lists. -/
theorem capDatum_ι : capDatum ≫ baseClass.sub.ι = outerMap _ _ capTop_face :=
  rfl

/-- The datum of the cap and strand among the lists. -/
theorem capStrandDatum_ι : capStrandDatum ≫ baseClass.sub.ι = outerMap _ _ strandTop_face :=
  rfl

/-- The pairing among straight components and caps. -/
noncomputable def baseToBase : dualBase ⟶ baseClass.sub.toDiagram :=
  baseToPairs ≫ Sub.homOfLE (FamilyClass.sub_mono pairClass_le_baseClass)

/-- The pairing among straight components and caps is the pairing in the lists. -/
theorem baseToBase_ι : baseToBase ≫ baseClass.sub.ι = baseToList :=
  (Category.assoc _ _ _).trans
    ((congrArg (baseToPairs ≫ ·) (Sub.homOfLE_ι _)).trans baseToPairs_ι)

/-- The point of the cap datum is the two points of the pairing. -/
theorem cellPoint_capDatum : cellPoint ≫ capDatum = dualBase.points ≫ baseToBase := by
  refine (cancel_mono baseClass.sub.ι).1 ?_
  rw [Category.assoc, capDatum_ι, cellPoint_outerMap, Category.assoc, baseToBase_ι,
    points_baseToList]

/-- The edge of the cap datum is the arrow of the pairing. -/
theorem cellEdge_capDatum : cellEdge ≫ capDatum = dualBase.arrow ≫ baseToBase := by
  refine (cancel_mono baseClass.sub.ι).1 ?_
  rw [Category.assoc, capDatum_ι, cellEdge_outerMap, Category.assoc, baseToBase_ι,
    arrow_baseToList]

end CobordismLow.DimensionOne.Cells
