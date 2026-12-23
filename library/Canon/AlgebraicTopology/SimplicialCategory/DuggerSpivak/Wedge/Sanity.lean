import Canon.AlgebraicTopology.SimplicialCategory.DuggerSpivak.Wedge

universe u

open CategoryTheory Limits MonoidalCategory Simplicial

namespace SSet

/-- Non-vacuity: every simplicial set has a necklace rigidification, with composition the wedge
of necklaces (`necklaceRigidification`). -/
theorem nonempty_duggerSpivakRigidification (X : SSet.{u}) :
    Nonempty (DuggerSpivakRigidification X) :=
  ⟨necklaceRigidification X⟩

/-- Non-vacuity at the point: `C_nec(Δ⁰)` exists. -/
theorem nonempty_duggerSpivakRigidification_stdSimplex_zero :
    Nonempty (DuggerSpivakRigidification (Δ[0] : SSet.{u})) :=
  ⟨necklaceRigidification _⟩

/-- In `necklaceRigidification X`, the composite of `(T, f)` and `(U, g)` has necklace `T ∨ U`:
its dimension is `N_T + N_U`. -/
theorem necklaceRigidification_comp_obj_left_N {X : SSet.{u}} {x y z : X _⦋0⦌}
    (a : NecklaceOver X x y) (b : NecklaceOver X y z) :
    (((necklaceRigidification X).comp x y z).obj (a, b)).left.N =
      (a.left : Necklace).N + (b.left : Necklace).N :=
  rfl

/-- The vertex `i` of `Δ²`, as an object of `C_nec(Δ²)`. -/
abbrev cNecStdSimplexTwoVertex (i : Fin 3) : CNec (Δ[2] : SSet.{u}) := stdSimplex.const 2 i _

/-- The one-bead necklace `Δ¹` (joins `{0, 1}`). -/
def edgeNecklaceOne : Necklace := ⟨1, Finset.univ, Finset.mem_univ _, Finset.mem_univ _⟩

/-- The edge `0 → 1` of `Δ²` (the face `δ 2`), as the one-bead necklace `Δ¹` over `Δ²`,
a vertex of `C_nec(Δ²)(0, 1)`. -/
noncomputable def cNecStdSimplexTwoEdge01 :
    (cNecStdSimplexTwoVertex.{u} 0 ⟶[SSet.{u}] cNecStdSimplexTwoVertex 1) _⦋0⦌ :=
  ComposableArrows.mk₀
    { left := edgeNecklaceOne, right := ⟨⟨⟩⟩
      hom := Bipointed.Hom.mk (Subcomplex.ι _ ≫ stdSimplex.map (SimplexCategory.δ 2))
        ((const_comp _ _).trans (congrArg const (stdSimplex.ext _ _ fun _ ↦ rfl)))
        ((const_comp _ _).trans (congrArg const (stdSimplex.ext _ _ fun _ ↦ rfl))) }

/-- The edge `1 → 2` of `Δ²` (the face `δ 0`), as the one-bead necklace `Δ¹` over `Δ²`,
a vertex of `C_nec(Δ²)(1, 2)`. -/
noncomputable def cNecStdSimplexTwoEdge12 :
    (cNecStdSimplexTwoVertex.{u} 1 ⟶[SSet.{u}] cNecStdSimplexTwoVertex 2) _⦋0⦌ :=
  ComposableArrows.mk₀
    { left := edgeNecklaceOne, right := ⟨⟨⟩⟩
      hom := Bipointed.Hom.mk (Subcomplex.ι _ ≫ stdSimplex.map (SimplexCategory.δ 0))
        ((const_comp _ _).trans (congrArg const (stdSimplex.ext _ _ fun _ ↦ rfl)))
        ((const_comp _ _).trans (congrArg const (stdSimplex.ext _ _ fun _ ↦ rfl))) }

/-- In `C_nec(Δ²)`, the composite of the edges `0 → 1` and `1 → 2` (each the one-bead necklace
`Δ¹`) is the spine necklace `⟨2, {0, 1, 2}⟩`: the joins of the second necklace are shifted
by `1`. -/
theorem cNec_stdSimplex_two_comp_edges :
    (((eComp SSet.{u} (cNecStdSimplexTwoVertex 0) (cNecStdSimplexTwoVertex 1)
      (cNecStdSimplexTwoVertex 2)).app _ (cNecStdSimplexTwoEdge01, cNecStdSimplexTwoEdge12)).obj
        0).left = (⟨2, Finset.univ, Finset.mem_univ _, Finset.mem_univ _⟩ : Necklace) := by
  have h : (edgeNecklaceOne.wedge edgeNecklaceOne).joins = Finset.univ := by decide
  exact (Necklace.mk.injEq ..).mpr ⟨rfl, heq_of_eq h⟩

end SSet
