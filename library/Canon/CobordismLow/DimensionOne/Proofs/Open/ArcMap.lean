import Canon.CobordismLow.DimensionOne.Proofs.Open.ArcFamily
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.EdgeParam

/-!
# Arcs as maps into the open bordisms

Cut arcs over a space of parameters send each simplicial set whose simplices are read as maps of
topological simplices into that space to the open bordisms, naturally.  The boundary of a simplex
and a cylinder on it are read in this way.

## Main definitions

* `CobordismLow.DimensionOne.SimplexReading`: simplices read as maps into a space.
* `CobordismLow.DimensionOne.Arcs.IsCut.toOpenBord`: the map into the open bordisms.
* `CobordismLow.DimensionOne.BoundaryPoints`: the boundary of the topological simplex.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon.Bordism
open scoped unitInterval

namespace CobordismLow.DimensionOne

/-- The simplices of a simplicial set read as maps of topological simplices into a space,
naturally. -/
structure SimplexReading (K : SSet.{0}) (P : Type) [TopologicalSpace P] where
  /-- The map read off a simplex. -/
  read : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L → C(Canon.TopologicalSimplex L.unop.len, P)
  read_map : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L),
    read (K.map f x) = (read x).comp (Canon.TopologicalSimplex.map f.unop)

variable {P : Type} [TopologicalSpace P]

/-- The cylinder on a read simplicial set is read in the product with the interval. -/
noncomputable def SimplexReading.cylinder {K : SSet.{0}} (R : SimplexReading K P) :
    SimplexReading (K ⊗ Δ[1]) (P × I) where
  read _ x := (R.read x.1).prodMk (edgeParam x.2)
  read_map L L' f x := by
    change (R.read (K.map f x.1)).prodMk (edgeParam ((Δ[1] : SSet.{0}).map f x.2)) = _
    rw [R.read_map, edgeParam_map]
    rfl

/-- The points of the topological simplex with some coordinate zero. -/
abbrev BoundaryPoints (l : ℕ) : Type :=
  {t : Canon.TopologicalSimplex l // ∃ i, t.1 i = 0}

/-- The boundary points form a compact space. -/
instance compactSpace_boundaryPoints (l : ℕ) : CompactSpace (BoundaryPoints l) := by
  have : CompactSpace (Canon.TopologicalSimplex l) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (l + 1)))
  refine isCompact_iff_compactSpace.1 (IsClosed.isCompact ?_)
  have h : {t | ∃ i, (t : Canon.TopologicalSimplex l).1 i = 0} =
      ⋃ i, {t | (t : Canon.TopologicalSimplex l).1 i = 0} := by
    ext t
    simp
  change IsClosed {t | ∃ i, (t : Canon.TopologicalSimplex l).1 i = 0}
  rw [h]
  exact isClosed_iUnion_of_finite fun i ↦
    isClosed_eq ((continuous_apply i).comp continuous_subtype_val) continuous_const

/-- A simplex of the boundary misses some vertex. -/
theorem exists_forall_ne_of_mem_boundary {l : ℕ} {L : SimplexCategoryᵒᵖ}
    (x : (∂Δ[l] : SSet.{0}).obj L) :
    ∃ i, ∀ j, SSet.stdSimplex.objEquiv x.1 j ≠ i := by
  have hx : ¬ Function.Surjective (SSet.stdSimplex.asOrderHom x.1) := x.2
  obtain ⟨i, hi⟩ := not_forall.1 hx
  exact ⟨i, fun j h ↦ hi ⟨j, h⟩⟩

/-- The face of the boundary points onto which a simplex of the boundary maps. -/
noncomputable def boundaryPoint {l : ℕ} {L : SimplexCategoryᵒᵖ} (x : (∂Δ[l] : SSet.{0}).obj L) :
    C(Canon.TopologicalSimplex L.unop.len, BoundaryPoints l) :=
  ⟨fun s ↦ ⟨Canon.TopologicalSimplex.map (SSet.stdSimplex.objEquiv x.1) s, by
      obtain ⟨i, hi⟩ := exists_forall_ne_of_mem_boundary x
      refine ⟨i, ?_⟩
      change FunOnFinite.linearMap ℝ ℝ _ s.1 i = 0
      rw [FunOnFinite.linearMap_apply_apply]
      exact Finset.sum_eq_zero fun j hj ↦ absurd (Finset.mem_filter.1 hj).2 (hi j)⟩,
    ((Canon.TopologicalSimplex.map _).continuous).subtype_mk _⟩

/-- The simplices of the boundary read as maps onto faces. -/
noncomputable def boundaryReading (l : ℕ) :
    SimplexReading (∂Δ[l] : SSet.{0}) (BoundaryPoints l) where
  read _ x := boundaryPoint x
  read_map L L' f x := by
    refine ContinuousMap.ext fun s ↦ Subtype.ext ?_
    change Canon.TopologicalSimplex.map (f.unop ≫ SSet.stdSimplex.objEquiv x.1) s =
      Canon.TopologicalSimplex.map (SSet.stdSimplex.objEquiv x.1)
        (Canon.TopologicalSimplex.map f.unop s)
    rw [Canon.TopologicalSimplex.map_comp]
    rfl

namespace Arcs

variable {d : Index} {A : Arcs P d.1}
  {D : IntervalData P (d.2.unop 0).len}

/-- Cut arcs send a read simplicial set into the open bordisms. -/
noncomputable def IsCut.toOpenBord (hA : A.IsCut D) {K : SSet.{0}} (R : SimplexReading K P) :
    K ⟶ openBord.obj d where
  app L := ↾fun x ↦ ⟨hA.simplex (k := fun i ↦ (d.2.unop i).len) (R.read x),
    hA.hasNoCompactPiece_simplex _⟩
  naturality L L' f := by
    ext x
    exact Subtype.ext ((congrArg (fun g ↦ hA.simplex (k := fun i ↦ (d.2.unop i).len) g)
      (R.read_map f x)).trans (hA.simplex_comp_map _ f.unop))

end Arcs

end CobordismLow.DimensionOne
