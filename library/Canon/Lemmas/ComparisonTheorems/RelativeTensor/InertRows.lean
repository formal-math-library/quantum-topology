import Canon.Lemmas.ComparisonTheorems.RelativeTensor.RowChains
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.IntervalUnions

/-!
# Inert morphisms of rows of intervals

An inert morphism of cellular objects forgets the first and the last steps.  A row of intervals over
its source has a morphism over it that forgets the intervals of these steps and keeps the others, so
that the family of the intervals is sent to its subfamily.

## Main results

* `ComparisonTheorems.IntervalModules.IntervalRow.exists_isCoCartesianEdge_toFam`
-/

universe u

open CategoryTheory Opposite SSet Simplicial Set
open InfinityCat FurtherNotions.GluedExcision FactorizationHomology

namespace ComparisonTheorems.IntervalModules.IntervalRow

/-- There is a row over every cellular object. -/
theorem exists_cells_eq (X : DeltaN.CellOver.{u + 1} DeltaN.two) :
    ∃ r : IntervalRow.{u}, r.cells = X := by
  obtain ⟨⟨c, hc⟩⟩ := (isContractible_nerve_chainLift.{u}
    (ComposableArrows.mk₀ (ULiftHom.objUp (op X)))).1
  exact ⟨ULiftHom.objDown (c.obj 0), congrArg (fun X => (ULiftHom.objDown X).unop)
    (Functor.congr_obj hc 0)⟩

/-- An inert morphism sends each step to a step. -/
theorem exists_cell_of_isInert {X Y : DeltaN.{u} 1} {f : X ⟶ Y} (hf : DeltaN.IsInert f)
    (d : DeltaN.Cell X.shape) : ∃ c : DeltaN.Cell Y.shape,
      (f 0).toOrderHom (d 0).castSucc = (c 0).castSucc ∧
        (f 0).toOrderHom (d 0).succ = (c 0).succ := by
  have h₀ := hf 0 (d 0).castSucc
  have h₁ := hf 0 (d 0).succ
  refine ⟨toCell ⟨(f 0).toOrderHom (d 0).castSucc, ?_⟩, rfl, Fin.ext (h₁.trans ?_)⟩
  · have : ((f 0).toOrderHom (d 0).succ : ℕ) < (Y.shape 0).len + 1 := Fin.is_lt _
    simp only [Fin.val_castSucc, Fin.val_succ] at h₀ h₁
    omega
  · change _ = ((f 0).toOrderHom (d 0).castSucc : ℕ) + 1
    rw [h₀]
    rfl

/-- **Inert morphisms of rows.**  Every inert morphism of cellular objects comes from a morphism of
rows that keeps the intervals of the steps that it does not forget. -/
theorem exists_isCoCartesianEdge_toFam (r : IntervalRow.{u})
    {Y : DeltaN.CellOver.{u + 1} DeltaN.two} (f : Y ⟶ r.cells) (hf : DeltaN.IsInert f.hom.left) :
    ∃ (s : IntervalRow.{u}) (g : r ⟶ s),
      ComposableArrows.mk₁ (toCells.map g) = ComposableArrows.mk₁ f.op ∧
        IsCoCartesianEdge (IntervalOp.proj.{u} (Icc (-1) 1))
          (ComposableArrows.mk₁ (toFam.map g)) := by
  choose κ h₀ h₁ using exists_cell_of_isInert hf
  have hcut : ∀ c d, DeltaN.cutCell f.hom.left c = some d ↔ c = κ d := fun c d => by
    rw [DeltaN.cutCell_eq_some_iff]
    constructor
    · intro h
      have := h 0
      rw [h₀, h₁] at this
      rw [← toCell_zero c, ← toCell_zero (κ d)]
      exact congrArg toCell (le_antisymm (Fin.succ_le_succ_iff.1 this.2)
        (Fin.castSucc_le_castSucc_iff.1 this.1))
    · rintro rfl k
      obtain rfl := Subsingleton.elim k 0
      exact ⟨(h₀ d).le, (h₁ d).ge⟩
  have hw : ∀ i, (Y.obj.hom 0).toOrderHom i =
      (r.cells.obj.hom 0).toOrderHom ((f.hom.left 0).toOrderHom i) := fun i =>
    congrArg (fun φ : Y.obj.left ⟶ DeltaN.of DeltaN.two => (φ 0).toOrderHom i) (Over.w f.hom).symm
  let s : IntervalRow.{u} := ⟨⟨Y, fun d => r.part (κ d)⟩, fun d => by
    have := r.2.1 (κ d)
    rwa [← h₀, ← h₁, ← hw, ← hw] at this, fun d d' hd => r.2.2 _ _ (by
      have := (f.hom.left 0).toOrderHom.monotone (show (d 0).succ ≤ (d' 0).castSucc from hd)
      rwa [h₀, h₁] at this)⟩
  refine ⟨s, ⟨f, fun c d h => ((hcut c d).1 h ▸ subset_rfl : r.part c ⊆ r.part (κ d))⟩, rfl,
    IntervalOp.Fam.isCoCartesianEdge_of_mem_eq _ fun j => ?_⟩
  refine subset_antisymm (fun x hx => mem_iUnion₂.2
    ⟨DeltaN.cellEquiv r.shape (κ ((DeltaN.cellEquiv s.shape).symm j)), ?_, ?_⟩)
      (iUnion₂_subset fun i hi => ?_)
  · exact Option.map_eq_some_iff.2 ⟨_, (hcut _ _).2 (Equiv.symm_apply_apply _ _),
      Equiv.apply_symm_apply _ _⟩
  · exact (congrArg (fun c => x ∈ r.part c) (Equiv.symm_apply_apply _ _)).mpr hx
  · obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 hi
    exact (congrArg₂ (fun c d => r.part c ⊆ r.part (κ d)) ((hcut _ _).1 hd)
      (Equiv.symm_apply_apply _ _)).mpr subset_rfl

end ComparisonTheorems.IntervalModules.IntervalRow
