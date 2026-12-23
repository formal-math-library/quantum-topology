/-
Coloured G-graphs in closed manifolds.
-/
import Canon.FurtherTheory.GraphHQFT.Gluing.Cobordism
import Canon.Lemmas.HQFT.CircleModels

/-!
# Coloured `G`-graphs in closed manifolds

A coloured `G`-graph in a closed manifold is a coloured `G`-cobordism from the empty surface to
itself.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredSurface.empty`: the empty coloured surface.
* `FurtherTheory.GraphHQFT.ColouredXGraph.toCobordism`: a graph in a closed manifold as a cobordism.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] (S : BraidedGCrossed k G C) (φ : FundamentalGroup.Concat X x ≃* G)

/-- The empty coloured surface. -/
def ColouredSurface.empty : ColouredSurface S φ :=
  .ofXManifold S φ (Model.emptyX X x 2)

instance : IsEmpty (ColouredSurface.empty S φ).M :=
  inferInstanceAs (IsEmpty PEmpty)

variable {S φ}

/-- An empty surface is the end of a coloured graph that has an empty end. -/
def ColouredSurface.EndIso.ofIsEmpty (M : ColouredSurface S φ) [IsEmpty M.M]
    (P : ColouredXGraph S φ) (o : Bool) [IsEmpty (endSurface P.space o).M] : M.EndIso P o where
  toDiffeomorph := ⟨.equivOfIsEmpty _ _, isEmptyElim, isEmptyElim⟩
  isPreserving := isEmptyElim
  image_basepoints := Subsingleton.elim _ _
  mem_marks := isEmptyElim
  tip a := isEmptyElim a.1
  apply_mark a := isEmptyElim a.1
  direction_eq a := isEmptyElim a.1
  sign_eq a := isEmptyElim a.1
  mapClass_eq := (Quotient.exists_rep P.mapClass).elim fun h hh =>
    (Quotient.exists_rep M.mapClass).elim fun g hg => ⟨⟨g, hg⟩, ⟨h, hh⟩, fun m => isEmptyElim m.1⟩
  colourIso {p} := isEmptyElim p.1.1
  colourIso_comp {p} := isEmptyElim p.1.1

/-- The ends of a closed manifold are empty. -/
theorem isEmpty_endSurface {W : HQFT.Cobordism.{0} 2} (h : (𝓡∂ (2 + 1)).boundary W.W = ∅)
    (o : Bool) : IsEmpty (endSurface W o).M := by
  rw [← W.range_union, union_empty_iff, range_eq_empty_iff, range_eq_empty_iff] at h
  cases o
  exacts [h.1, h.2]

/-- A coloured `G`-graph in a closed manifold as a coloured `G`-cobordism from the empty surface to
itself. -/
def ColouredXGraph.toCobordism (P : ColouredXGraph S φ)
    (h : (𝓡∂ (2 + 1)).boundary P.space.W = ∅) :
    ColouredCobordism (.empty S φ) (.empty S φ) where
  toColouredXGraph := P
  source := haveI := isEmpty_endSurface h false; .ofIsEmpty _ P false
  target := haveI := isEmpty_endSurface h true; .ofIsEmpty _ P true

end FurtherTheory.GraphHQFT
