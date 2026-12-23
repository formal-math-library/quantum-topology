import Canon.CobordismGeneral.Values.Proofs.Exchange.Chain
import Canon.CobordismGeneral.Values.Proofs.Exchange.Composite

/-!
# Composable edges among chains of objects

The fibres over two and over three consecutive edges between given objects are the pairs and the
triples of those over the single edges, so they compose 1-morphisms and 2-morphisms in the first
direction of a trisimplicial Segal space, with the degeneracies as units.

## Main definitions and results

* `CobordismGeneral.Exchange.edgeShape`, `pointShape`: the sequences of two objects and of one.
* `CobordismGeneral.Exchange.pairShape`, `tripleShape`: composable edges.
* `CobordismGeneral.Exchange.leftUnitShape`, `rightUnitShape`: the degeneracies.
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge MonoidalCategory
  CartesianMonoidalCategory

noncomputable section

namespace CobordismGeneral.Exchange

variable {S : Type w}

/-- The sequence of one object. -/
abbrev pointShape (x : S) : ChainShape S := ⟨0, ![x]⟩

/-- The sequence of two objects. -/
abbrev edgeShape (x y : S) : ChainShape S := ⟨1, ![x, y]⟩

/-- The start of an edge. -/
abbrev startShape (x y : S) : edgeShape x y ⟶ pointShape x :=
  ⟨SimplexCategory.const ⦋0⦌ ⦋1⦌ 0, fun v => match v with
    | (0 : Fin 1) => rfl⟩

/-- The end of an edge. -/
abbrev endShape (x y : S) : edgeShape x y ⟶ pointShape y :=
  ⟨SimplexCategory.const ⦋0⦌ ⦋1⦌ 1, fun v => match v with
    | (0 : Fin 1) => rfl⟩

/-- The degenerate edge at an object. -/
abbrev degenerateShape (x : S) : pointShape x ⟶ edgeShape x x :=
  ⟨SimplexCategory.const ⦋1⦌ ⦋0⦌ 0, fun v => match v with
    | (0 : Fin 2) => rfl
    | (1 : Fin 2) => rfl⟩

/-- Two sequence maps with the same choices at every position are equal. -/
theorem ChainShape.hom_ext' {c d : ChainShape S} {f g : c ⟶ d}
    (h : ∀ v, (ChainShape.Hom.index f).toOrderHom v = (ChainShape.Hom.index g).toOrderHom v) :
    f = g :=
  ChainShape.hom_ext (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h)))

variable {W : SimplicialObject (SimplicialObject (SimplicialObject SSet.{w}))}

/-- The two parts of a sequence cut at an object, under any names, are together its fibre. -/
theorem isWeakEquivalence_lift_of_cut (hW : IsTripleSegal W) {m n : ℕ}
    {mark : Fin (m + n + 1) → Objects W} {md : Fin (m + 1) → Objects W}
    {me : Fin (n + 1) → Objects W}
    (f : (⟨m + n, mark⟩ : ChainShape (Objects W)) ⟶ ⟨m, md⟩)
    (g : (⟨m + n, mark⟩ : ChainShape (Objects W)) ⟶ ⟨n, me⟩)
    (hf : ChainShape.Hom.index f = SimplexCategory.subinterval (n := m + n) 0 m (by omega))
    (hg : ChainShape.Hom.index g = SimplexCategory.subinterval (n := m + n) m n le_rfl)
    (p q : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence (lift ((((chainFibre W).map f).app p).app q)
      ((((chainFibre W).map g).app p).app q)) := by
  have hmd : md = fun v => mark ((SimplexCategory.subinterval (n := m + n) 0 m
      (by omega)).toOrderHom v) := funext fun v => by
    rw [← hf]
    exact (ChainShape.Hom.mark_eq f v).symm
  have hme : me = fun v => mark ((SimplexCategory.subinterval (n := m + n) m n
      le_rfl).toOrderHom v) := funext fun v => by
    rw [← hg]
    exact (ChainShape.Hom.mark_eq g v).symm
  subst hmd hme
  have ef : f = ChainShape.toRestrict ⟨m + n, mark⟩ _ := ChainShape.hom_ext hf
  have eg : g = ChainShape.toRestrict ⟨m + n, mark⟩ _ := ChainShape.hom_ext hg
  rw [ef, eg]
  exact isWeakEquivalence_lift_cut hW mark p q

/-- Two composable edges, with their composite. -/
def pairShape (hW : IsTripleSegal W) (x y z : Objects W) :
    ShapePair (chainFibre W) (edgeShape x y) (edgeShape y z) (edgeShape x z) where
  shape := ⟨1 + 1, ![x, y, z]⟩
  fstMap := ⟨SimplexCategory.subinterval (n := 1 + 1) 0 1 (by omega), fun v => match v with
    | (0 : Fin 2) => rfl
    | (1 : Fin 2) => rfl⟩
  sndMap := ⟨SimplexCategory.subinterval (n := 1 + 1) 1 1 le_rfl, fun v => match v with
    | (0 : Fin 2) => rfl
    | (1 : Fin 2) => rfl⟩
  compMap := ⟨SimplexCategory.mkOfLe (n := 2) 0 2 (by decide), fun v => match v with
    | (0 : Fin 2) => rfl
    | (1 : Fin 2) => rfl⟩
  isPair := isWeakEquivalence_lift_of_cut hW (m := 1) (n := 1) _ _ rfl rfl

/-- The degeneracy of an edge at its start: a left unit. -/
abbrev leftUnitShape (hW : IsTripleSegal W) (x y : Objects W) :
    edgeShape x y ⟶ (pairShape hW x x y).shape :=
  ⟨SimplexCategory.σ (0 : Fin 2), fun v => match v with
    | (0 : Fin 3) => rfl
    | (1 : Fin 3) => rfl
    | (2 : Fin 3) => rfl⟩

/-- The degeneracy of an edge at its end: a right unit. -/
abbrev rightUnitShape (hW : IsTripleSegal W) (x y : Objects W) :
    edgeShape x y ⟶ (pairShape hW x y y).shape :=
  ⟨SimplexCategory.σ (1 : Fin 2), fun v => match v with
    | (0 : Fin 3) => rfl
    | (1 : Fin 3) => rfl
    | (2 : Fin 3) => rfl⟩

/-- The equations which make a degeneracy at the start a left unit. -/
theorem leftUnitShape_comp (hW : IsTripleSegal W) (x y : Objects W) :
    leftUnitShape hW x y ≫ (pairShape hW x x y).fstMap = startShape x y ≫ degenerateShape x ∧
      leftUnitShape hW x y ≫ (pairShape hW x x y).sndMap = 𝟙 _ ∧
      leftUnitShape hW x y ≫ (pairShape hW x x y).compMap = 𝟙 _ :=
  ⟨ChainShape.hom_ext' fun v => match v with
    | (0 : Fin 2) => rfl
    | (1 : Fin 2) => rfl, ChainShape.hom_ext' fun v => match v with
    | (0 : Fin 2) => rfl
    | (1 : Fin 2) => rfl, ChainShape.hom_ext' fun v => match v with
    | (0 : Fin 2) => rfl
    | (1 : Fin 2) => rfl⟩

/-- The equations which make a degeneracy at the end a right unit. -/
theorem rightUnitShape_comp (hW : IsTripleSegal W) (x y : Objects W) :
    rightUnitShape hW x y ≫ (pairShape hW x y y).fstMap = 𝟙 _ ∧
      rightUnitShape hW x y ≫ (pairShape hW x y y).sndMap = endShape x y ≫ degenerateShape y ∧
      rightUnitShape hW x y ≫ (pairShape hW x y y).compMap = 𝟙 _ :=
  ⟨ChainShape.hom_ext' fun v => match v with
    | (0 : Fin 2) => rfl
    | (1 : Fin 2) => rfl, ChainShape.hom_ext' fun v => match v with
    | (0 : Fin 2) => rfl
    | (1 : Fin 2) => rfl, ChainShape.hom_ext' fun v => match v with
    | (0 : Fin 2) => rfl
    | (1 : Fin 2) => rfl⟩

/-- The sequence of three consecutive edges, with its two bracketings. -/
def tripleShape (hW : IsTripleSegal W) (x y z t : Objects W) :
    ShapeTriple (chainFibre W) (pairShape hW x y z) (pairShape hW x z t) (pairShape hW y z t)
      (pairShape hW x y t) where
  shape := ⟨1 + 2, ![x, y, z, t]⟩
  left := ⟨SimplexCategory.δ (3 : Fin 4), fun v => match v with
    | (0 : Fin 3) => rfl
    | (1 : Fin 3) => rfl
    | (2 : Fin 3) => rfl⟩
  outerLeft := ⟨SimplexCategory.δ (1 : Fin 4), fun v => match v with
    | (0 : Fin 3) => rfl
    | (1 : Fin 3) => rfl
    | (2 : Fin 3) => rfl⟩
  right := ⟨SimplexCategory.subinterval (n := 1 + 2) 1 2 le_rfl, fun v => match v with
    | (0 : Fin 3) => rfl
    | (1 : Fin 3) => rfl
    | (2 : Fin 3) => rfl⟩
  outerRight := ⟨SimplexCategory.δ (2 : Fin 4), fun v => match v with
    | (0 : Fin 3) => rfl
    | (1 : Fin 3) => rfl
    | (2 : Fin 3) => rfl⟩
  head := ChainShape.hom_ext' fun v => match v with
    | (0 : Fin 2) => rfl
    | (1 : Fin 2) => rfl
  middle := ChainShape.hom_ext' fun v => match v with
    | (0 : Fin 2) => rfl
    | (1 : Fin 2) => rfl
  last := ChainShape.hom_ext' fun v => match v with
    | (0 : Fin 2) => rfl
    | (1 : Fin 2) => rfl
  leftComp := ChainShape.hom_ext' fun v => match v with
    | (0 : Fin 2) => rfl
    | (1 : Fin 2) => rfl
  rightComp := ChainShape.hom_ext' fun v => match v with
    | (0 : Fin 2) => rfl
    | (1 : Fin 2) => rfl
  total := ChainShape.hom_ext' fun v => match v with
    | (0 : Fin 2) => rfl
    | (1 : Fin 2) => rfl
  isPair := isWeakEquivalence_lift_of_cut hW (m := 1) (n := 2) _ _
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun v => match v with
      | (0 : Fin 2) => rfl
      | (1 : Fin 2) => rfl))) rfl

/-- The values over one object have trivial diagonal, as units require. -/
theorem isWeakEquivalence_lift_pointShape (hW : IsTripleSegal W) (x : Objects W)
    (p q : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence (lift ((((chainFibre W).map (𝟙 (pointShape x))).app p).app q)
      ((((chainFibre W).map (𝟙 (pointShape x))).app p).app q)) := by
  rw [CategoryTheory.Functor.map_id]
  let A := (((chainFibre W).obj (pointShape x)).obj p).obj q
  have hA : IsWeakEquivalence (toUnit A) := isWeakEquivalence_toUnit_chainFibre hW _ rfl p q
  have hfst : IsWeakEquivalence (fst A A) := by
    have : IsIso (fst A (𝟙_ SSet.{w})) := ⟨lift (𝟙 A) (toUnit A), by
      ext : 1
      · simp
      · exact toUnit_unique _ _, by simp⟩
    have h := (IsWeakEquivalence.tensor_left A hA).comp
      (isWeakEquivalence_of_isIso (fst A (𝟙_ SSet.{w})))
    rwa [whiskerLeft_fst] at h
  refine IsWeakEquivalence.of_comp_right hfst ?_
  change IsWeakEquivalence (lift (𝟙 A) (𝟙 A) ≫ fst A A)
  rw [lift_fst]
  exact isWeakEquivalence_id A

end CobordismGeneral.Exchange
