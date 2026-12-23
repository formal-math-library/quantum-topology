import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.StringDiagram
import Canon.HigherCat.AlgGamma
import Canon.InfinityCat.DeltaAlgebra
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.Places
import Canon.Lemmas.InfinityCat.DeltaCut

/-!
# The places of families of algebras

A pointed finite set under `⟨m⟩` and a simplex over `[a]` make up a place of the level diagrams
with `m` colours on `{0, …, a}`: the colours are the points, each standing for the subset that goes
to it, and the cells of the spines are the points of the smash product with the cells of the
simplex.

## Main definitions

* `ComparisonTheorems.TCPresentation.Points.placeFunctor`: the functor to places.
-/

universe u

noncomputable section

open CategoryTheory Opposite Canon InfinityCat

namespace ComparisonTheorems.TCPresentation.Points

/-- The preimages of subsets under a pointed map. -/
def pointedColour {A B : FinPtd.{u}} (f : A ⟶ B) : ColourMap B.card A.card where
  toFun S i := (f i).elim false S
  map_sum {T U W} h i := by
    cases e : f i with
    | none => simp [e]
    | some j => simpa [e] using h j
  map_empty {S} h i := by
    cases e : f i with
    | none => simp [e]
    | some j => simpa [e] using h j

/-- The preimages under the identity. -/
theorem pointedColour_id (A : FinPtd.{u}) : pointedColour (𝟙 A) = ColourMap.id A.card := rfl

/-- The preimages under a composite. -/
theorem pointedColour_comp {A B C : FinPtd.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    pointedColour (f ≫ g) = (pointedColour g).comp (pointedColour f) := by
  refine ColourMap.ext (funext fun S => funext fun i => ?_)
  change ((f i).bind g).elim false S = (f i).elim false fun j => (g j).elim false S
  cases f i <;> rfl

/-- The numbering of the points of the smash product of a pointed set with the cells of a
simplex. -/
def smashCells (A : FinPtd.{u}) (I : Fin 1 → SimplexCategory) :
    Fin (A.card * DeltaN.numCells I) ≃ Fin A.card × Fin (I 0).len :=
  finProdFinEquiv.symm.trans ((Equiv.refl _).prodCongr
    ((DeltaN.cellEquiv I).symm.trans (Equiv.piUnique _)))

/-- The place of a pointed set under `⟨m⟩` and a simplex over `[a]`. -/
def place {A : FinPtd.{u}} {I : Fin 1 → SimplexCategory}
    (x : Under A × (Over (DeltaN.of.{u} I))ᵒᵖ) : Place.{u} A.card (I 0).len where
  colours := x.1.right.card
  steps := (x.2.unop.left.shape 0).len
  size := x.1.right.card * DeltaN.numCells x.2.unop.left.shape
  colourMap := pointedColour x.1.hom
  index := (x.2.unop.hom 0).toOrderHom
  cells := smashCells x.1.right x.2.unop.left.shape

/-- The point of a smash product given by a point and a cell. -/
theorem smashCells_apply (A : FinPtd.{u}) (I : Fin 1 → SimplexCategory) (a : Fin A.card)
    (x : DeltaN.Cell I) :
    smashCells A I (finProdFinEquiv (a, DeltaN.cellEquiv I x)) = (a, x 0) := by
  change ((finProdFinEquiv.symm (finProdFinEquiv (a, DeltaN.cellEquiv I x))).1,
    (DeltaN.cellEquiv I).symm (finProdFinEquiv.symm
      (finProdFinEquiv (a, DeltaN.cellEquiv I x))).2 0) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- A point of a smash product goes to another one if the place of the second one uses the first
one. -/
theorem smash_map_eq_some_iff {A B : FinPtd.{u}} {X Y : DeltaN.{u} 1} (f : A ⟶ B) (g : Y ⟶ X)
    (c : Fin (A.card * DeltaN.numCells X.shape)) (c' : Fin (B.card * DeltaN.numCells Y.shape)) :
    FinPtd.smash.map (X := (A, (DeltaN.cut 1).obj (op X))) (Y := (B, (DeltaN.cut 1).obj (op Y)))
        (f, (DeltaN.cut 1).map g.op) c = some c' ↔
      Uses (smashCells A X.shape) ((pointedColour f).toFun
          (singleColour (smashCells B Y.shape c').1))
        ((g 0).toOrderHom (smashCells B Y.shape c').2.castSucc)
        ((g 0).toOrderHom (smashCells B Y.shape c').2.succ) c := by
  obtain ⟨⟨a, x⟩, rfl⟩ := finProdFinEquiv.surjective c
  obtain ⟨⟨b, y⟩, rfl⟩ := finProdFinEquiv.surjective c'
  obtain ⟨x, rfl⟩ := (DeltaN.cellEquiv X.shape).surjective x
  obtain ⟨y, rfl⟩ := (DeltaN.cellEquiv Y.shape).surjective y
  change ((f (finProdFinEquiv.symm (finProdFinEquiv (a, DeltaN.cellEquiv X.shape x))).1).bind
    fun s => ((DeltaN.cut 1).map g.op
      (finProdFinEquiv.symm (finProdFinEquiv (a, DeltaN.cellEquiv X.shape x))).2).map fun t =>
        finProdFinEquiv (s, t)) = _ ↔ _
  have h : (DeltaN.cut 1).map g.op (DeltaN.cellEquiv X.shape x) =
      some (DeltaN.cellEquiv Y.shape y) ↔ Fin.val ((g 0).toOrderHom (y 0).castSucc) ≤ x 0 ∧
        Fin.val (x 0) < (g 0).toOrderHom (y 0).succ :=
    (DeltaN.cut_map_eq_some_iff g x y).trans ⟨fun h => h 0, fun h i => Fin.fin_one_eq_zero i ▸ h⟩
  unfold Uses
  rw [Equiv.symm_apply_apply, smashCells_apply, smashCells_apply, ← h]
  refine Option.bind_eq_some_iff.trans ?_
  constructor
  · rintro ⟨s, hs, ht⟩
    obtain ⟨t, ht, e⟩ := Option.map_eq_some_iff.1 ht
    cases finProdFinEquiv.injective e
    refine ⟨?_, ht⟩
    change (f a).elim false _ = true
    rw [hs]
    exact decide_eq_true rfl
  · rintro ⟨hs, ht⟩
    change (f a).elim false _ = true at hs
    cases e : f a with
    | none => rw [e] at hs; exact Bool.noConfusion hs
    | some s =>
      rw [e] at hs
      obtain rfl := of_decide_eq_true hs
      exact ⟨_, rfl, Option.map_eq_some_iff.2 ⟨_, ht, rfl⟩⟩

/-- The smash products of the pointed sets under `⟨m⟩` with the cells of the simplices over
`[a]`. -/
def smashFunctor (A : FinPtd.{u}) (I : Fin 1 → SimplexCategory) :
    Under A × (Over (DeltaN.of.{u} I))ᵒᵖ ⥤ FinPtd.{u} :=
  (Under.forget A).prod ((Over.forget (DeltaN.of.{u} I)).op ⋙ DeltaN.cut 1) ⋙ FinPtd.smash

/-- The functor to places. -/
def placeFunctor (A : FinPtd.{u}) (I : Fin 1 → SimplexCategory) :
    Under A × (Over (DeltaN.of.{u} I))ᵒᵖ ⥤ Place.{u} A.card (I 0).len where
  obj := place
  map {x y} f :=
    { colourMap := pointedColour.{u} f.1.right
      index := (f.2.unop.left 0).toOrderHom
      cellMap := (smashFunctor A I).map f
      cellMap_eq_some_iff := smash_map_eq_some_iff f.1.right f.2.unop.left
      comp_colourMap := by
        rw [show (place y).colourMap = pointedColour y.1.hom from rfl, ← Under.w f.1,
          pointedColour_comp]
        rfl
      comp_index := by
        rw [show (place y).index = (y.2.unop.hom 0).toOrderHom from rfl, ← Over.w f.2.unop]
        rfl }
  map_id x := Place.Hom.ext (pointedColour_id _) rfl ((smashFunctor A I).map_id x)
  map_comp f g := Place.Hom.ext (pointedColour_comp _ _) rfl ((smashFunctor A I).map_comp f g)

end ComparisonTheorems.TCPresentation.Points
