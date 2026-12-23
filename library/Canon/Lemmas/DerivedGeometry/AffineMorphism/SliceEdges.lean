import Canon.Lemmas.DerivedGeometry.AffineMorphism.With
import Canon.Lemmas.InfinityCat.Filtered.LeftKan

/-!
# Edges of slices from triangles

An edge of the slice under an object is the same as an edge between the images of its ends that
forms a triangle with the arrows they carry.

## Main results

* `DerivedGeometry.exists_edge_of_compStruct_slicePointEdge`: edges of slices from triangles.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat

namespace DerivedGeometry

/-- A triangle on the arrows of two objects of a slice comes from an edge between them. -/
theorem exists_edge_of_compStruct_slicePointEdge {X : SSet.{u}} [Quasicategory X] {a : X _⦋0⦌}
    {x x' : (altSlice (SSet.const a : Δ[0] ⟶ X)) _⦋0⦌}
    {d : Edge ((altSlice.forget (SSet.const a : Δ[0] ⟶ X)).app _ x)
      ((altSlice.forget (SSet.const a : Δ[0] ⟶ X)).app _ x')}
    (t : Edge.CompStruct (slicePointEdge x) d (slicePointEdge x')) :
    ∃ l : Edge x x', (altSlice.forget (SSet.const a : Δ[0] ⟶ X)).app _ l.edge = d.edge := by
  let σ := altSlice.forget (SSet.const a : Δ[0] ⟶ X)
  have hσ : leftFibrations σ := altSlice.leftFibrations_forget _
  have hid := HomInitial.isStronglyInitial_identity a
  obtain ⟨α⟩ := hid.nonempty_edge x
  obtain ⟨β⟩ := hid.nonempty_edge x'
  have ha := SSet.yonedaEquiv_const a
  obtain ⟨τ⟩ := (TwoCells.nonempty_compStruct_iff ((α.map σ).ofEq ha rfl) d
    ((β.map σ).ofEq ha rfl)).2 (by
      rw [← homMk_slicePointEdge α _ rfl, ← homMk_slicePointEdge β _ rfl]
      exact (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨t⟩)
  obtain ⟨s, hs₂, hs₁, hs⟩ := hσ.exists_triangle α.edge β.edge τ.simplex
    (α.src_eq.trans β.src_eq.symm) τ.d₂ τ.d₁
  refine ⟨Edge.mk ((altSlice (SSet.const a : Δ[0] ⟶ X)).δ 0 s) ?_ ?_, ?_⟩
  · exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) s).symm.trans
      ((congrArg ((altSlice (SSet.const a : Δ[0] ⟶ X)).δ 0) hs₂).trans α.tgt_eq)
  · exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl s).symm.trans
      ((congrArg ((altSlice (SSet.const a : Δ[0] ⟶ X)).δ 0) hs₁).trans β.tgt_eq)
  · change σ.app _ ((altSlice (SSet.const a : Δ[0] ⟶ X)).δ 0 s) = _
    rw [δ_naturality_apply, hs, τ.d₀]

end DerivedGeometry
