import Canon.CobordismLow.Structured.Proofs.Local.DiagonalWeakEquivalence

/-!
# Locality degree by degree

A diagram of spaces is the diagonal of the simplicial diagram of its discrete degrees. So a map
that is local in each degree is local.

## Main definitions

* `CobordismLow.Local.degree X a`, `degreeMap`: the degree `a` of a diagram, as a diagram
  of discrete spaces, and of a map.

## Main results

* `CobordismLow.Local.isLocal_of_degrees`: a map local in each degree is local.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat

namespace CobordismLow.Local

variable {N : ℕ}

/-- One degree of a diagram, as a diagram of discrete spaces. -/
abbrev degree (X : (Diagram N)) (a : SimplexCategoryᵒᵖ) : (Diagram N) :=
  X ⋙ (evaluation _ _).obj a ⋙ discrete

/-- One degree of a map of diagrams. -/
abbrev degreeMap {X Y : (Diagram N)} (α : X ⟶ Y) (a : SimplexCategoryᵒᵖ) : degree X a ⟶ degree Y
    a :=
  Functor.whiskerRight α ((evaluation _ _).obj a ⋙ discrete)

/-- The simplicial diagram of the degrees of a diagram. -/
def degrees (X : (Diagram N)) : SimplexCategoryᵒᵖ ⥤ (Diagram N) where
  obj := degree X
  map f := Functor.whiskerLeft X (Functor.whiskerRight ((evaluation _ _).map f) discrete)
  map_id a := by
    ext d l x
    exact (X.obj d).map_id_apply a x
  map_comp f g := by
    ext d l x
    exact (X.obj d).map_comp_apply f g x

/-- The degrees of a map of diagrams. -/
def degreesMap {X Y : (Diagram N)} (α : X ⟶ Y) : degrees X ⟶ degrees Y where
  app := degreeMap α
  naturality a b f := by
    ext d l x
    exact NatTrans.naturality_apply (α.app d) f x

/-- A diagram is the diagonal of its degrees. -/
def degreesIso (X : (Diagram N)) : diagonal.obj (degrees X) ≅ X :=
  NatIso.ofComponents
    (fun d ↦ NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ by ext x; rfl)
    fun _ ↦ by ext l x; rfl

/-- A map which is local in each degree is local. -/
theorem isLocal_of_degrees {X Y : (Diagram N)} (α : X ⟶ Y) (h : ∀ a, IsLocal (degreeMap α a)) :
    IsLocal α :=
  (isLocal_diagonal_map_of_isLocal (degreesMap α) h).of_arrowIso
    (Arrow.isoMk (degreesIso X) (degreesIso Y) (by ext d l x; rfl))

end CobordismLow.Local
