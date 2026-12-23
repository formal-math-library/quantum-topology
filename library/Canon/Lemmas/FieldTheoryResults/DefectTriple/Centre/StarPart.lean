/-
The small families with the stars of the families that have points of both colours.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.StarLines

/-!
# The part of the stars

A small family that is neither one of algebra colours nor the module colour has a star, of
forgetting its module point and of the projection to it.  The stars and the vertices form a
part of the nerve of small families; a family on it and `L` that is given at the module colour,
pushed along `L` at the algebra colours and along the rays of the stars is an action on lines
(compare Lurie, *Higher algebra*, 4.2.2.9).

## Main definitions and results

* `FieldTheoryResults.DefectTriple.IsMixed`, `FieldTheoryResults.DefectTriple.mixedStar`.
* `FieldTheoryResults.DefectTriple.starPart`, with its vertices and rays.
* `FieldTheoryResults.DefectTriple.IsStarAction`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

open SplitFamily

/-- A small family with points of both colours. -/
def IsMixed (x : SmallFamily.{u}) : Prop :=
  ¬IsAlgebraFamily x.obj ∧ x ≠ smallModule

/-- A mixed family has a module point. -/
theorem IsMixed.exists_point {x : SmallFamily.{u}} (hx : IsMixed x) :
    ∃ i, i ∈ x.obj.obj.points.2 :=
  not_forall_not.1 hx.1

/-- The star of a mixed family. -/
def mixedStar (x : {x : SmallFamily.{u} // IsMixed x}) : Star.{u} 2 ⟶ nerve SmallFamily.{u} :=
  pointStar x.1 x.2.exists_point.choose_spec

/-- The vertices and the stars of the mixed families. -/
def starPart : (nerve SmallFamily.{u}).Subcomplex :=
  (⨆ x : SmallFamily.{u},
    Subcomplex.range (SSet.const (nerveEquiv.symm x) : Δ[0] ⟶ nerve SmallFamily.{u})) ⊔
    ⨆ x : {x : SmallFamily.{u} // IsMixed x}, Subcomplex.range (mixedStar x)

/-- The vertices are in the part. -/
theorem range_const_le_starPart (x : SmallFamily.{u}) :
    Subcomplex.range (SSet.const (nerveEquiv.symm x) : Δ[0] ⟶ nerve SmallFamily.{u}) ≤
      starPart :=
  (le_iSup (fun x : SmallFamily.{u} =>
    Subcomplex.range (SSet.const (nerveEquiv.symm x) : Δ[0] ⟶ nerve SmallFamily.{u})) x).trans
      le_sup_left

/-- The stars are in the part. -/
theorem range_mixedStar_le_starPart (x : {x : SmallFamily.{u} // IsMixed x}) :
    Subcomplex.range (mixedStar x) ≤ starPart :=
  (le_iSup (fun x => Subcomplex.range (mixedStar x)) x).trans le_sup_right

/-- A family, as a vertex of the part. -/
def starVertex (x : SmallFamily.{u}) : (starPart.{u} : SSet.{u}) _⦋0⦌ :=
  ⟨nerveEquiv.symm x, range_const_le_starPart x _
    ⟨stdSimplex.obj₀Equiv.symm 0, InfinityCat.const_app_vertex _ _⟩⟩

/-- A star, into the part. -/
def toStarPart (x : {x : SmallFamily.{u} // IsMixed x}) :
    Star.{u} 2 ⟶ (starPart.{u} : SSet.{u}) :=
  Subcomplex.lift (mixedStar x) (range_mixedStar_le_starPart x)

variable {L V : SSet.{u}} (q : V ⟶ NFin.{u}) (b : L ⟶ V)

/-- An action on the lines and stars: `b` at the module colour, coCartesian along `L` at the
algebra colours and along the rays at every vertex. -/
structure IsStarAction (f : (starPart.{u} : SSet.{u}) ⊗ L ⟶ V) : Prop where
  /-- The module colour. -/
  module : lift (SSet.const (starVertex smallModule)) (𝟙 L) ≫ f = b
  /-- The algebra colours. -/
  line : ∀ x : SmallFamily.{u}, IsAlgebraFamily x.obj → ∀ l : L _⦋1⦌,
    IsCoCartesianEdge q (f.app _ ((starPart : SSet.{u}).σ 0 (starVertex x), l))
  /-- The rays. -/
  ray : ∀ (x : {x : SmallFamily.{u} // IsMixed x}) (j : Fin 2) (h : L _⦋0⦌),
    IsCoCartesianEdge q (f.app _ ((toStarPart x).app _ (Star.rayEdge j).edge, L.σ 0 h))

end FieldTheoryResults.DefectTriple

end
