import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.CollagePoints.Members
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.OnePoint

/-!
# The diagrams of level diagrams with one colour are written by collages

The diagram in `Rex_k` of a level diagram with one colour, at the chains of elements of `[a]`, is
written by the collage at this colour.

## Main definitions

* `ComparisonTheorems.TCPresentation.Points.levelReading`: the reading of the diagram.
-/

universe w u

noncomputable section

open CategoryTheory Simplicial SSet Canon

namespace ComparisonTheorems.TCPresentation.Points

variable {k : Type w} [Field k] {a : ℕ}

section Cells

variable {P : Type} [Preorder P] {B B' : Collage k P}

/-- The cells of equal collages at equal indices. -/
def castCell (h : B = B') {i j i' j' : P} (hi : i = i') (hj : j = j') (h₁ : i ≤ j) (h₂ : i' ≤ j') :
    B.Cell i j h₁ ⥤ B'.Cell i' j' h₂ := by
  subst h hi hj
  exact 𝟭 _

instance (h : B = B') {i j i' j' : P} (hi : i = i') (hj : j = j') (h₁ : i ≤ j) (h₂ : i' ≤ j') :
    (castCell h hi hj h₁ h₂).IsEquivalence := by
  subst h hi hj
  exact inferInstanceAs (𝟭 _).IsEquivalence

/-- The identification of the cells of equal collages is right exact and linear. -/
theorem isRightExactLinear_castCell (h : B = B') {i j i' j' : P} (hi : i = i') (hj : j = j')
    (h₁ : i ≤ j) (h₂ : i' ≤ j') : IsRightExactLinear k (castCell h hi hj h₁ h₂) := by
  subst h hi hj
  exact ⟨inferInstanceAs (𝟭 _).Additive, inferInstanceAs ((𝟭 _).Linear k),
    inferInstanceAs (Limits.PreservesFiniteColimits (𝟭 _))⟩

end Cells

namespace LevelPoint

variable {n : ℕ} {P : Type} [Preorder P]

/-- The cells of a point at equal subsets and equal indices. -/
theorem pointAt_comp_cast (L : LevelData k n P) {S S' : Fin n → Bool} (h : S = S') {i j i' j' : P}
    (hi : i = i') (hj : j = j') (h₁ : i ≤ j) (h₂ : i' ≤ j') :
    pointAt L S ⋙ cellFunctor _ i j h₁ ⋙ castCell (congrArg L.collage h) hi hj h₁ h₂ ⋙
      up ((L.collage S').hom i' j' h₂) = cell L S' h₂ := by
  subst h hi hj
  rfl

variable {r N : ℕ} (L : LevelData k 1 (Fin (r + 1))) (e : Fin N ≃ Fin 1 × Fin r)

include e in
/-- A level diagram on one point has as many cells in its spines as steps. -/
theorem size_eq_of_equiv : N = r := by
  simpa using Fintype.card_congr e

variable (he : ∀ q, ((e q).2 : ℕ) = q)

/-- The one point is the only subset of one element. -/
theorem fullColour_eq (t : Fin 1) : fullColour 1 = singleColour t :=
  funext fun t' => (decide_eq_true (Subsingleton.elim t' t)).symm

include he in
/-- The cells are numbered in the order of the steps. -/
theorem cast_eq (q : Fin N) : Fin.cast (size_eq_of_equiv e) q = (e q).2 :=
  Fin.ext (he q).symm

/-- The cells over a step, as a member of the family of a level diagram on one point. -/
def stepFunctor (q : Fin N) : (L.collage (fullColour 1)).Cell
    (Fin.cast (size_eq_of_equiv e) q).castSucc (Fin.cast (size_eq_of_equiv e) q).succ
      Fin.castSucc_lt_succ.le ⥤ (levelFamily L e).cat q :=
  castCell (congrArg L.collage (fullColour_eq (e q).1)) (congrArg Fin.castSucc (cast_eq e he q))
    (congrArg Fin.succ (cast_eq e he q)) _ _ ⋙ up _

/-- The cells over a step are equivalent to the member of the family. -/
theorem isEquivalence_stepFunctor (q : Fin N) : (stepFunctor L e he q).IsEquivalence :=
  inferInstanceAs (castCell _ _ _ _ _ ⋙ up _).IsEquivalence

/-- The change of universe is right exact and linear. -/
theorem isRightExactLinear_up (A : FiniteCode k) : IsRightExactLinear k (up A) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- The functor from the cells over a step to the member of the family is right exact and linear. -/
theorem isRightExactLinear_stepFunctor (q : Fin N) :
    IsRightExactLinear k (stepFunctor L e he q) :=
  isRightExactLinear_comp (isRightExactLinear_castCell _ _ _ _ _) (isRightExactLinear_up _)

/-- The spine of a point of a level diagram on one point is that of its point at this point. -/
theorem pointAt_comp_spine : pointAt L (fullColour 1) ⋙ Functor.pi' (fun q =>
    cellFunctor (L.collage (fullColour 1)) _ _ _ ⋙ stepFunctor L e he q) = bigSpine L e :=
  Functor.pi_ext _ _ fun q => pointAt_comp_cast L (fullColour_eq (e q).1)
    (congrArg Fin.castSucc (cast_eq e he q)) (congrArg Fin.succ (cast_eq e he q)) _ _

end LevelPoint

variable (L : LevelData k 1 (Fin (a + 1)))

/-- The members of the diagram of a level diagram with one colour are the categories of cells over
the steps of the chains. -/
def levelCellReading :
    CellReading (L.collage (fullColour 1)) (levelDiagram (chainPlaces a) L).as where
  size_eq s := LevelPoint.size_eq_of_equiv (placeAt (chainPlaces a) s).cells
  cell s q := LevelPoint.stepFunctor (levelAt (chainPlaces a) L s)
    (placeAt (chainPlaces a) s).cells (val_cells_chainPlaces s) q
  isRightExactLinear_cell _ q := LevelPoint.isRightExactLinear_stepFunctor _ _ _ q
  isEquivalence_cell _ q := LevelPoint.isEquivalence_stepFunctor _ _ _ q

/-- The points at the one colour have the spines of the points of the level diagram. -/
def onePointsIso (s : (chainShape.{w + 2} a) _⦋0⦌) :
    (onePoints L).app s ⋙ (levelCellReading L).spine s ≅ (levelSpine (chainPlaces a) L).app s :=
  eqToIso (LevelPoint.pointAt_comp_spine (levelAt (chainPlaces a) L s)
    (placeAt (chainPlaces a) s).cells (val_cells_chainPlaces s))

instance isEquivalence_onePoints (s : (chainShape.{w + 2} a) _⦋0⦌) :
    ((onePoints L).app s).IsEquivalence :=
  have : ((levelSpine (chainPlaces a) L).app s).IsEquivalence :=
    inferInstanceAs ((placeAt (chainPlaces a) s).spine L).IsEquivalence
  have := (levelCellReading L).isEquivalence_spine s
  have := Functor.isEquivalence_of_iso (onePointsIso L s).symm
  Functor.isEquivalence_of_comp_right _ ((levelCellReading L).spine s)

/-- The spines of the points of the collage, as a transformation of diagrams of categories. -/
def collageSpine : CatTrans (pointDiagram (L.collage (fullColour 1)))
    (totalDiagram (levelDiagram (chainPlaces.{w + 2} a) L).as) :=
  (onePoints L).descend (levelSpine (chainPlaces a) L) (levelCellReading L).spine (onePointsIso L)

/-- The diagram of a level diagram with one colour is written by its collage at this colour. -/
def levelReading :
    PointReading (L.collage (fullColour 1)) (levelDiagram (chainPlaces a) L).as where
  toCellReading := levelCellReading L
  restrictIso := (collageSpine L).naturality
  restrictIso_comp := (collageSpine L).naturality_comp

end ComparisonTheorems.TCPresentation.Points
