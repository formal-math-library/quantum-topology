import Canon.Lemmas.CobordismGeneral.Rotation.Disc

/-!
# The levels of the kink and the maps between them

The kink lives at the levels `(2, 0, …, 0)`, `(1, 0, …, 0)` and `(0, …, 0)` of the framed
bordisms.  This file names the arrows between these levels, the three faces of a composable pair
and the two ends of a 1-morphism, with their identities.

## Main definitions

* `CobordismGeneral.Rotation.levelObj k`, `levelHom g`: a level and a map of levels.
* `CobordismGeneral.Rotation.objectLevel n`, `arrowLevel n`, `pairLevel n`: the three levels.
* `CobordismGeneral.Rotation.sourceHom`, `targetHom`, `lowerHom`, `upperHom`, `outerHom`.
-/

open CategoryTheory Simplicial Opposite HigherBord

namespace CobordismGeneral.Rotation

variable {d : ℕ} {k k' : Fin d → ℕ}

/-- A multi-index as an object of the opposite category of multi-indices. -/
def levelObj (k : Fin d → ℕ) : (Fin d → SimplexCategory)ᵒᵖ :=
  op fun i => ⦋k i⦌

/-- Monotone maps in every direction as a map of levels. -/
def levelHom (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) : levelObj k ⟶ levelObj k' :=
  Quiver.Hom.op fun i => SimplexCategory.Hom.mk (g i)

/-- Maps of levels compose as the monotone maps do. -/
theorem levelHom_comp {k'' : Fin d → ℕ} (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1))
    (h : ∀ i, Fin (k'' i + 1) →o Fin (k' i + 1)) :
    levelHom g ≫ levelHom h = levelHom fun i => (g i).comp (h i) :=
  rfl

variable (n : ℕ)

/-- The level `(0, …, 0)` of objects. -/
abbrev objectLevel : (Fin (n + 2) → SimplexCategory)ᵒᵖ :=
  levelObj (fun _ : Fin (n + 2) => 0)

/-- The level `(1, 0, …, 0)` of 1-morphisms. -/
abbrev arrowLevel : (Fin (n + 2) → SimplexCategory)ᵒᵖ := levelObj (circleLevel n)

/-- The level `(2, 0, …, 0)` of composable pairs. -/
abbrev pairLevel : (Fin (n + 2) → SimplexCategory)ᵒᵖ := levelObj (cutLevel n)

/-- The interval with index `e` of a 1-morphism, as a face. -/
def endFace (e : Fin 2) : ∀ i : Fin (n + 2), Fin 1 →o Fin (circleLevel n i + 1) :=
  Fin.cons (OrderHom.const (Fin 1) e) fun _ => OrderHom.id

/-- The two intervals of a composable pair other than `j`, as a face. -/
def pairFace (j : Fin 3) :
    ∀ i : Fin (n + 2), Fin (circleLevel n i + 1) →o Fin (cutLevel n i + 1) :=
  Fin.cons (Fin.succAboveOrderEmb j).toOrderHom fun _ => OrderHom.id

/-- The outer face leaves out the middle interval. -/
theorem pairFace_one : pairFace n 1 = outerFace n := rfl

/-- From a 1-morphism to its source. -/
def sourceHom : arrowLevel n ⟶ objectLevel n := levelHom (endFace n 0)

/-- From a 1-morphism to its target. -/
def targetHom : arrowLevel n ⟶ objectLevel n := levelHom (endFace n 1)

/-- From a composable pair to its first member. -/
def lowerHom : pairLevel n ⟶ arrowLevel n := levelHom (pairFace n 2)

/-- From a composable pair to its second member. -/
def upperHom : pairLevel n ⟶ arrowLevel n := levelHom (pairFace n 0)

/-- From a composable pair to its composite. -/
def outerHom : pairLevel n ⟶ arrowLevel n := levelHom (pairFace n 1)

/-- The first member and the composite have the same source. -/
theorem lowerHom_sourceHom : lowerHom n ≫ sourceHom n = outerHom n ≫ sourceHom n := by
  rw [lowerHom, outerHom, sourceHom, levelHom_comp, levelHom_comp]
  congr 1
  funext i
  refine Fin.cases ?_ (fun _ => rfl) i
  ext x
  rfl

/-- The second member starts where the first one stops. -/
theorem lowerHom_targetHom : lowerHom n ≫ targetHom n = upperHom n ≫ sourceHom n := by
  rw [lowerHom, upperHom, sourceHom, targetHom, levelHom_comp, levelHom_comp]
  congr 1
  funext i
  refine Fin.cases ?_ (fun _ => rfl) i
  ext x
  rfl

/-- The second member and the composite have the same target. -/
theorem upperHom_targetHom : upperHom n ≫ targetHom n = outerHom n ≫ targetHom n := by
  rw [upperHom, outerHom, targetHom, levelHom_comp, levelHom_comp]
  congr 1
  funext i
  refine Fin.cases ?_ (fun _ => rfl) i
  ext x
  rfl

end CobordismGeneral.Rotation
