/-
A graph with one isolated vertex in the plane.
-/
import Canon.BordismPresentation.StringNet.Graph
import Canon.BordismPresentation.StringNet.Witnesses.Plane

/-!
# An isolated vertex

The graph that consists of the centre of the unit square, coloured by an endomorphism of the unit.
-/

universe v u

namespace BordismPresentation.StringNet.Dot

open CategoryTheory MonoidalCategory Set

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The centre of the square. -/
noncomputable def centre : ℂ := ⟨1 / 2, 1 / 2⟩

/-- The data of the isolated vertex. -/
noncomputable def data (f : 𝟙_ C ⟶ 𝟙_ C) : GraphData C ℂ where
  numVertices := 1
  numEdges := 0
  vertex _ := centre
  edge := Fin.elim0
  source := Fin.elim0
  target := Fin.elim0
  colour := Fin.elim0
  halfEdges _ := []
  vertexColour _ := f

/-- In the square the graph is a star without legs. -/
theorem isStar_data (f : 𝟙_ C ⟶ 𝟙_ C) :
    (data f).IsStar id unitSquare (0 : Fin 1) centre [] := by
  refine ⟨?_, by simp, rfl, rfl, fun i a z hi => absurd (List.getElem?_eq_some_iff.1 hi).1 (Nat.not_lt_zero _),
    fun w _ => Subsingleton.elim (α := Fin 1) _ _, fun e => e.elim0⟩
  rw [unitSquare, Complex.interior_reProdIm, interior_Icc]
  exact ⟨⟨by norm_num [centre], by norm_num [centre]⟩, by norm_num [centre], by norm_num [centre]⟩

/-- The isolated vertex as a coloured graph in a part that contains the square. -/
noncomputable def graph (f : 𝟙_ C ⟶ 𝟙_ C) {U : Set ℂ} (hU : unitSquare ⊆ U) :
    ColouredGraph C planeOrientation U where
  toGraphData := data f
  vertex_injective _ _ _ := Subsingleton.elim (α := Fin 1) _ _
  vertex_mem _ := by
    change centre ∈ U
    exact hU ⟨⟨by norm_num [centre], by norm_num [centre]⟩,
      by norm_num [centre], by norm_num [centre]⟩
  isPLPath e := e.elim0
  edge_zero e := e.elim0
  edge_one e := e.elim0
  edge_injOn e := e.elim0
  edge_mem e := e.elim0
  edge_disjoint e := e.elim0
  nodup_halfEdges _ := List.nodup_nil
  mem_halfEdges _ a := a.1.elim0
  star v := by
    have hv : v = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    subst hv
    exact ⟨id, isEmbeddedDisc_affine (AffineMap.id ℝ ℂ) (by simp) (fun z hz => hU hz),
      isStar_data f⟩

end BordismPresentation.StringNet.Dot
