import Canon.CobordismProgram.Wall.Proofs.Strands.Relabel

/-!
# The sheets of a family of labelled graphs

The sheets of the family of finitely many labelled maps are the maps, with their labels.  So when
the classes of the maps are known, labelling the family by classes relabels the maps.

## Main definitions

* `CobordismProgram.Strands.Curves.sheetOf C i`: a map as a sheet.

## Main results

* `CobordismProgram.Strands.IsStrandFamily.sheetClass_eq`: classes from signs.
* `CobordismProgram.Strands.family_classCurves`: classes of the family of labelled maps.
-/

open CategoryTheory Set Canon Canon.Bordism

noncomputable section

namespace CobordismProgram.Strands

variable {m : ℕ} {k : Fin 1 → ℕ} {a : SimplexCategory}

/-- The class of a sheet is known from its signs at the middles of the intervals. -/
theorem IsStrandFamily.sheetClass_eq {σ : StructuredFamily (fieldStructure (frameType 1 1)) m k a}
    (hσ : IsStrandFamily σ) {f : C(span σ.family.intervals, ℕ → ℝ)} (hf : IsSheetOf σ f)
    {c : Fin (k 0 + 2)}
    (h : ∀ j : Fin (k 0 + 1), height σ f ((σ.family.intervals 0).mid j (stdSimplex.vertex 0))
      (stdSimplex.vertex 0) < 0 ↔ j.val < c.val) :
    sheetClass σ f = c := by
  have key : ∀ j : Fin (k 0 + 1), j.val < (sheetClass σ f).val ↔ j.val < c.val := fun j ↦
    (hσ.height_mid_neg_iff_lt hf j).symm.trans (h j)
  have := (sheetClass σ f).isLt
  have := c.isLt
  rcases lt_trichotomy (sheetClass σ f).val c.val with h | h | h
  · exact absurd ((key ⟨(sheetClass σ f).val, by omega⟩).2 h) (lt_irrefl _)
  · exact Fin.ext h
  · exact absurd ((key ⟨c.val, by omega⟩).1 h) (lt_irrefl _)

namespace Curves

variable (C : Curves m k a.len)

/-- A map as a sheet of the family. -/
def sheetOf (i : C.Idx) : Sheet C.family :=
  ⟨⟨fun q ↦ C.map i q.1, (C.isGraphData.continuousOn i).comp_continuous continuous_subtype_val
    fun q ↦ q.2⟩, ⟨fun q ↦ C.total_bordism.symm.le (sheetPoint_mem_graphs (mem_univ i) q.2)⟩⟩

/-- The sheet of a map is the map over the box. -/
theorem onPlane_sheetOf (i : C.Idx) {q : ℝ × TopologicalSimplex a.len} (hq : q ∈ span C.grid) :
    onPlane (C.sheetOf i).1 q = C.map i q :=
  onPlane_apply _ hq

/-- Every sheet is that of a map. -/
theorem surjective_sheetOf : Function.Surjective C.sheetOf := fun f ↦ by
  have hq := centre_mem_span C.grid (stdSimplex.vertex 0)
  obtain ⟨i, -, e⟩ := (C.total_bordism.le (f.2.sheetPoint_mem hq)).2
  exact ⟨i, Sheet.eq_of_apply_eq C.isIncreasing_family hq ((C.onPlane_sheetOf i hq).trans e)⟩

/-- The label of the sheet of a map. -/
theorem sheetLabel_sheetOf (i : C.Idx) : sheetLabel (C.sheetOf i) = C.label i := by
  have hq := centre_mem_span C.grid (stdSimplex.vertex 0)
  refine sheetLabel_eq (C.sheetOf i)
    (q := (centre C.grid (stdSimplex.vertex 0), stdSimplex.vertex 0))
    hq (C.mem_part_iff.2 ⟨hq, i, rfl, ?_⟩)
  exact (C.onPlane_sheetOf i hq).symm

/-- The scale of the sheet of a map. -/
theorem sheetScale_sheetOf (i : C.Idx) {q : ℝ × TopologicalSimplex a.len} (hq : q ∈ span C.grid) :
    sheetScale (C.sheetOf i) q = C.scale i q := by
  rw [sheetScale_of_mem _ hq]
  refine (C.frame_time ⟨_, (C.sheetOf i).2.sheetPoint_mem hq⟩).trans ?_
  rw [C.index_eq ⟨_, (C.sheetOf i).2.sheetPoint_mem hq⟩ (i := i) (C.onPlane_sheetOf i hq).symm]
  rfl

end Curves

/-- **Classes of a family of labelled maps**: the maps relabelled by their classes. -/
theorem family_classCurves {C : Curves m k a.len} (hσ : IsStrandFamily C.family)
    {cls : C.Idx → Fin (k 0 + 2)} (hcls : ∀ i, sheetClass C.family (C.sheetOf i).1 = cls i) :
    (classCurves hσ).family = (C.relabel fun i ↦ finProdFinEquiv (C.label i, cls i)).family := by
  refine (Curves.family_congr
    (C := C.relabel fun i ↦ finProdFinEquiv (C.label i, cls i))
    (C' := classCurves hσ) rfl C.sheetOf C.surjective_sheetOf
    (fun i ↦ ?_) (fun i q hq ↦ C.onPlane_sheetOf i hq) fun i q hq ↦ C.sheetScale_sheetOf i hq).symm
  exact congrArg finProdFinEquiv (Prod.ext (C.sheetLabel_sheetOf i) (hcls i))

end CobordismProgram.Strands
