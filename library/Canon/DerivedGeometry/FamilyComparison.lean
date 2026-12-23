import Canon.DerivedGeometry.PointsFamily
import Canon.InfinityCat.Localization
import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
import Mathlib.CategoryTheory.Products.Basic

/-!
# Families of categories of operators compared with quasi-coherent sheaves

A category `T` over `Cᵒᵖ × Fin_*` has coCartesian maps as its pullbacks and tensor products.  It
computes the symmetric monoidal categories of quasi-coherent sheaves of a functor `G` from `C` to
prestacks when a single family of modules, over all pairs of a chain in `T` and dg points of the
values of `G`, restricts on each object `c` to a localisation with values in `QCoh (G c)` and
sends coCartesian maps to coCartesian edges.  As this is one map of simplicial sets, the
identifications of the pullbacks are coherent.

## Main definitions

* `DerivedGeometry.familyPairs pr G`: the pairs of a chain and dg points over the same chain.
* `DerivedGeometry.IsFamilyOver pr G Φ Λ`: a family restricts to functors on the fibres.
* `DerivedGeometry.IsFamilyComparison pr G W Φ Λ`: the comparison, whose functors are localisations.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {C : Type (u + 1)} [Category.{u} C]
  {T : Type (u + 1)} [Category.{u} T] (pr : T ⥤ Cᵒᵖ × FinPtd.{u + 1})
  (G : C ⥤ Prestack k)

/-- The map from the nerve of a category over `Cᵒᵖ × Fin_*` to pointed finite sets. -/
def operatorToNFin : nerve T ⟶ NFin.{u + 1} where
  app _ := ↾fun x => (x ⋙ pr ⋙ CategoryTheory.Prod.snd Cᵒᵖ FinPtd.{u + 1} :
    ComposableArrows FinPtd.{u + 1} _)
  naturality _ _ _ := rfl

/-- The map from the nerve of a category over `Cᵒᵖ × Fin_*` to the nerve of `Cᵒᵖ`. -/
abbrev operatorToBase : nerve T ⟶ nerve Cᵒᵖ :=
  nerveMap (pr ⋙ CategoryTheory.Prod.fst Cᵒᵖ FinPtd.{u + 1})

/-- The simplices of a category over `Cᵒᵖ × Fin_*` over one object `c`.

See more: standard textbooks -/
abbrev operatorFibre (c : C) : (nerve T).Subcomplex :=
  fibre (operatorToBase pr) (nerveEquiv.symm (op c))

/-- The pairs of a chain in `T` and a simplex of dg points over the same chain in `Cᵒᵖ`.

See more: standard textbooks -/
abbrev familyPairs : (nerve T ⊗ Prestack.pointsFamily G).Subcomplex :=
  fibreProduct (operatorToBase pr) (diagramMappingSimplex.base _)

/-- The simplices over `c` with dg points of `G c` give pairs. -/
theorem range_pairsOver_le (c : C) :
    Subcomplex.range (lift (snd (Prestack.dgPoints (G.obj c) : SSet.{u + 1})
        (operatorFibre pr c : SSet.{u + 1}) ≫ (operatorFibre pr c).ι)
      (fst _ _ ≫ diagramMappingSimplex.inclusion (G ⋙ Prestack.dgPointsFunctor k) c)) ≤
      familyPairs pr G := by
  rintro d _ ⟨⟨σ, t, ht⟩, rfl⟩
  obtain ⟨φ, hφ⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 ht
  exact hφ.symm.trans rfl

/-- The pairs over an object `c`. -/
def pairsOver (c : C) :
    (Prestack.dgPoints (G.obj c) : SSet.{u + 1}) ⊗ (operatorFibre pr c : SSet.{u + 1}) ⟶
      familyPairs pr G :=
  Subcomplex.lift _ (range_pairsOver_le pr G c)

variable [Algebra ℚ k]

/-- `Φ` and `Λ` form a *functor over `Cᵒᵖ × Fin_*`*, sending coCartesian maps to coCartesian ones,
from `T` to the family of the symmetric monoidal categories `QCoh (G c)` with their pullbacks.  So
each `Λ c` is a symmetric monoidal functor from the part of `T` over `c` to `QCoh (G c)`, and
these functors carry the pullbacks of `T` to those of quasi-coherent sheaves.

A quasi-coherent sheaf being a family of modules at dg points, such a functor is written through
its values: `Φ` gives a module for each pair of a chain in `T` and dg points over the same chain in
`Cᵒᵖ`, lies over the algebras and pointed finite sets, and restricts to the `Λ c`; and it sends a
coCartesian map of `T`, with points that do not change the algebra, to a coCartesian edge.

See more: gaitsgory-rozenblyum-vol1 p.59 ; lurie-ha p.185 ; gaitsgory-rozenblyum-vol1 p.196
Convention: pullbacks and tensor products of T are its coCartesian maps; one map of simplicial sets gives their identifications with those of quasi-coherent sheaves coherently; a functor into the family c ↦ QCoh (G c) is given by its values Φ at dg points and its fibres Λ c. -/
structure IsFamilyOver (Φ : (familyPairs pr G : SSet.{u + 1}) ⟶ moduleFamily k)
    (Λ : ∀ c, (operatorFibre pr c : SSet.{u + 1}) ⟶ Prestack.QCohTensor (G.obj c)) : Prop where
  /-- The family lies over the algebras and pointed finite sets. -/
  comp_proj : Φ ≫ moduleFamilyProj k =
    lift ((familyPairs pr G).ι ≫ snd _ _ ≫ Prestack.pointsFamily.algebra G)
      ((familyPairs pr G).ι ≫ fst _ _ ≫ operatorToNFin pr)
  /-- The functors are the restrictions of the family. -/
  restrict : ∀ c,
    MonoidalClosed.uncurry (Λ c ≫ (Prestack.QCohTensor (G.obj c)).ι ≫ fst _ _) =
      pairsOver pr G c ≫ Φ
  /-- The functors lie over pointed finite sets. -/
  proj : ∀ c, Λ c ≫ Prestack.qcohProj (G.obj c) = (operatorFibre pr c).ι ≫ operatorToNFin pr
  /-- CoCartesian maps go to coCartesian edges. -/
  isCoCartesianEdge : ∀ e : (familyPairs pr G : SSet.{u + 1}) _⦋1⦌,
    pr.IsStronglyCocartesian (pr.map (show ComposableArrows T 1 from e.1.1).hom)
        (show ComposableArrows T 1 from e.1.1).hom →
      (∃ R, (Prestack.pointsFamily.algebra G).app _ e.1.2 = (DGAlgebra k).σ 0 R) →
        IsCoCartesianEdge (moduleFamilyProj k) (Φ.app _ e)

/-- `Φ` and `Λ` exhibit the family of the symmetric monoidal categories `QCoh (G c)` as the
*Dwyer–Kan localisation in families* of a category `T` over `Cᵒᵖ × Fin_*` at the maps `W`: they
form a functor over `Cᵒᵖ × Fin_*` that sends coCartesian maps to coCartesian ones, and over each
object `c` it is a localisation `Λ c` at `W`.  Complexes of sheaves or of D-modules on schemes are
compared in this way with the quasi-coherent sheaves of prestacks.

See more: nikolaus-scholze-tc p.138 ; nikolaus-scholze-tc p.135
Convention: pullbacks and tensor products of T are its coCartesian maps; one map of simplicial sets gives their identifications with those of quasi-coherent sheaves coherently; localised over each c, for all pointed finite sets at once, at the maps of W over c. -/
structure IsFamilyComparison (W : MorphismProperty T)
    (Φ : (familyPairs pr G : SSet.{u + 1}) ⟶ moduleFamily k)
    (Λ : ∀ c, (operatorFibre pr c : SSet.{u + 1}) ⟶ Prestack.QCohTensor (G.obj c)) : Prop
    extends IsFamilyOver pr G Φ Λ where
  /-- The functors are localisations. -/
  isLocalization : ∀ c, InfinityCat.IsLocalization (Λ c)
    {e | W (show ComposableArrows T 1 from e.1).hom}

end DerivedGeometry

end
