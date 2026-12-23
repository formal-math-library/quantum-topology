/-
Orbifold theories from dual graphs, independence and absorption of cylinders.
-/
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.Removal.Exists
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DisjointUnion
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualUnion

/-!
# Existence of orbifold theories

An orbifold of a theory exists as soon as every triangulation with full ends has a dual graph,
the theory gives every dual foam the value of a dual graph, the state sum takes one value on each
bordism with triangulated ends, and that value absorbs cylinders on both sides.

## Main definitions

* `FieldTheoryResults.Orbifold.ReducesFoams D Z`: dual foams have values of dual graphs.

## Main results

* `FieldTheoryResults.Orbifold.isStateSum_of_eq_value`: consistency of such values.
* `FieldTheoryResults.Orbifold.exists_values`: independent state sums have values.
* `FieldTheoryResults.Orbifold.nonempty_orbifoldRTTheory`: the orbifold exists.
-/

open scoped Manifold
open CategoryTheory MonoidalCategory DGGPR DefectTQFT

noncomputable section

universe v u

namespace FieldTheoryResults.Orbifold

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {r : k} {D : SpecialOrbifoldDatum k θ}
  {Z : RTTheory k θ r}

variable (D Z) in
/-- The theory `Z` gives every ribbonisation of the foam dual to a triangulation the value of a dual
graph of the bordism. -/
def ReducesFoams : Prop :=
  ∀ {S S' : BordismB.ExtendedSurface} (W : BordismB.ExtendedBordismB S S')
    (τ : OrderedTriangulation S.surface) (τ' : OrderedTriangulation S'.surface)
    (t : BordismTriangulation W.toBordismB τ τ')
    (R : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W.toBordismB),
    D.IsRibbonisation t (fun _ => ⟨D.T, D.bimodule⟩) (D.discLabel t) (D.pointLabel t) R →
      ∃ (t' : BordismTriangulation W.toBordismB τ τ')
        (G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W.toBordismB),
        D.IsDualGraph t' G ∧ D.volumeFactor t • Z.map (graphCobordism W R) =
          D.volumeFactor t' • Z.map (graphCobordism W G)

variable (hG : ∀ {S S' : BordismB.ExtendedSurface} (W : BordismB S.surface S'.surface)
    (τ : OrderedTriangulation S.surface) (τ' : OrderedTriangulation S'.surface)
    (t : BordismTriangulation W τ τ'), t.IsFull →
    ∃ G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W,
      D.IsDualGraph t G)

include hG

/-- **Values computed by every dual graph and absorbing cylinders form a consistent state
sum.** -/
theorem isStateSum_of_eq_value (hfoam : ReducesFoams D Z) (V : StateValues D Z)
    (hV : ∀ {S S' : BordismB.ExtendedSurface} (W : BordismB.ExtendedBordismB S S')
      (τ : OrderedTriangulation S.surface) (τ' : OrderedTriangulation S'.surface)
      (t : BordismTriangulation W.toBordismB τ τ')
      (G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W.toBordismB),
      D.IsDualGraph t G → D.volumeFactor t • Z.map (graphCobordism W G) = V W τ τ')
    (hl : ∀ {S S' : BordismB.ExtendedSurface} (W : BordismB.ExtendedBordismB S S')
      (τ σ : OrderedTriangulation S.surface) (τ' : OrderedTriangulation S'.surface),
      V (trivialCylinder S) τ σ ≫ V W σ τ' = V W τ τ')
    (hr : ∀ {S S' : BordismB.ExtendedSurface} (W : BordismB.ExtendedBordismB S S')
      (τ : OrderedTriangulation S.surface) (σ τ' : OrderedTriangulation S'.surface),
      V W τ σ ≫ V (trivialCylinder S') σ τ' = V W τ τ') :
    IsStateSum D Z V where
  exists_triangulation S := nonempty_orderedTriangulation S.surface
  exists_dualGraph W τ τ' := by
    obtain ⟨t, ht⟩ := exists_bordismTriangulation W τ τ'
    exact ⟨t, hG W τ τ' t ht⟩
  exists_foam W τ τ' := by
    obtain ⟨t, -⟩ := exists_bordismTriangulation W τ τ'
    exact ⟨t, FurtherNotions.DualGraph.exists_isRibbonisation D t⟩
  map_foam W τ τ' t R hR := by
    obtain ⟨t', G, hG', e⟩ := hfoam W τ τ' t R hR
    rw [e, hV W τ τ' t' G hG']
  eq_value := hV
  cylinder_comp := hl
  comp_cylinder := hr
  exists_sum _ _ τ τ' := exists_union_dualSurface D τ τ'
  cylinder_sum τ σ τ' σ' τ'' σ'' hτ hσ h h' :=
    value_cylinder_sum V hG hV τ σ τ' σ' τ'' σ'' hτ hσ h h'
  dualSurface_empty := dualSurface_empty D
  cylinder_empty τ σ h h' := value_cylinder_empty V hV τ σ h h'

/-- A state sum that does not depend on the triangulation and the dual graph has values. -/
theorem exists_values
    (hind : ∀ {S S' : BordismB.ExtendedSurface} (W : BordismB.ExtendedBordismB S S')
      (τ : OrderedTriangulation S.surface) (τ' : OrderedTriangulation S'.surface)
      (t t' : BordismTriangulation W.toBordismB τ τ')
      (G G' : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W.toBordismB),
      D.IsDualGraph t G → D.IsDualGraph t' G' →
      D.volumeFactor t • Z.map (graphCobordism W G) =
        D.volumeFactor t' • Z.map (graphCobordism W G')) :
    ∃ V : StateValues D Z, ∀ {S S' : BordismB.ExtendedSurface}
      (W : BordismB.ExtendedBordismB S S') (τ : OrderedTriangulation S.surface)
      (τ' : OrderedTriangulation S'.surface) (t : BordismTriangulation W.toBordismB τ τ')
      (G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W.toBordismB),
      D.IsDualGraph t G → D.volumeFactor t • Z.map (graphCobordism W G) = V W τ τ' :=
  ⟨fun W τ τ' =>
    let h := exists_bordismTriangulation W.toBordismB τ τ'
    D.volumeFactor h.choose •
      Z.map (graphCobordism W (hG W.toBordismB τ τ' h.choose h.choose_spec).choose),
    fun W τ τ' t G hd => hind W τ τ' t _ G _ hd
      (hG W.toBordismB τ τ' _ (exists_bordismTriangulation W.toBordismB τ τ').choose_spec
        ).choose_spec⟩

/-- **The orbifold of a theory exists** when the state sum is independent of the triangulation
and of its dual graph and absorbs cylinders. -/
theorem nonempty_orbifoldRTTheory (hθ : TensorCat.IsModular k θ) (hfoam : ReducesFoams D Z)
    (hind : ∀ {S S' : BordismB.ExtendedSurface} (W : BordismB.ExtendedBordismB S S')
      (τ : OrderedTriangulation S.surface) (τ' : OrderedTriangulation S'.surface)
      (t t' : BordismTriangulation W.toBordismB τ τ')
      (G G' : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W.toBordismB),
      D.IsDualGraph t G → D.IsDualGraph t' G' →
      D.volumeFactor t • Z.map (graphCobordism W G) =
        D.volumeFactor t' • Z.map (graphCobordism W G'))
    (hcyl : ∀ V : StateValues D Z,
      (∀ {S S' : BordismB.ExtendedSurface} (W : BordismB.ExtendedBordismB S S')
        (τ : OrderedTriangulation S.surface) (τ' : OrderedTriangulation S'.surface)
        (t : BordismTriangulation W.toBordismB τ τ')
        (G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W.toBordismB),
        D.IsDualGraph t G → D.volumeFactor t • Z.map (graphCobordism W G) = V W τ τ') →
      (∀ {S S' : BordismB.ExtendedSurface} (W : BordismB.ExtendedBordismB S S')
        (τ σ : OrderedTriangulation S.surface) (τ' : OrderedTriangulation S'.surface),
        V (trivialCylinder S) τ σ ≫ V W σ τ' = V W τ τ') ∧
      ∀ {S S' : BordismB.ExtendedSurface} (W : BordismB.ExtendedBordismB S S')
        (τ : OrderedTriangulation S.surface) (σ τ' : OrderedTriangulation S'.surface),
        V W τ σ ≫ V (trivialCylinder S') σ τ' = V W τ τ') :
    Nonempty (OrbifoldRTTheory D Z) := by
  obtain ⟨V, hV⟩ := exists_values hG hind
  obtain ⟨hl, hr⟩ := hcyl V hV
  exact ⟨(isStateSum_of_eq_value hG hfoam V hV hl hr).theory hθ⟩

end FieldTheoryResults.Orbifold

end
