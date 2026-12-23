import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.LevelSpine
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.Variables

/-!
# The family of categories of a level diagram

The cells of one colour at the pairs of consecutive indices of a level diagram form a finite family
of finitely cocomplete categories, an object of `Rex_k`.  The category of points of the level
diagram is equivalent to the product of this family.

## Main definitions

* `ComparisonTheorems.TCPresentation.Points.levelFamily`: the family of categories.
* `ComparisonTheorems.TCPresentation.Points.LevelPoint.bigSpine`: the spine of a point as an object of the
  product of the family.
-/

universe w

noncomputable section

open CategoryTheory CategoryTheory.Limits Canon

namespace ComparisonTheorems.TCPresentation.Points

variable {k : Type w} [Field k] {n r N : ℕ}

/-- The cells of one colour at the pairs of consecutive indices of a level diagram, numbered by `e`,
as a finite family of finitely cocomplete categories. -/
def levelFamily (L : LevelData k n (Fin (r + 1))) (e : Fin N ≃ Fin n × Fin r) : RexOp.{w} k :=
  ⟨N, fun q => big ((L.collage (singleColour (e q).1)).hom (e q).2.castSucc (e q).2.succ
    Fin.castSucc_lt_succ.le)⟩

namespace LevelPoint

/-- The cell of a point of a level diagram. -/
def cell {P : Type} [Preorder P] (L : LevelData k n P) (S : Fin n → Bool) {i j : P} (h : i ≤ j) :
    LevelPoint L ⥤ big ((L.collage S).hom i j h) where
  obj x := (up _).obj ((x.point S).cell i j h)
  map f := (up _).map ((f.app S).app i j h)

variable (L : LevelData k n (Fin (r + 1))) (e : Fin N ≃ Fin n × Fin r)

/-- The spine of a point of a level diagram, as an object of the product of the family of cells. -/
def bigSpine : LevelPoint L ⥤ (levelFamily L e).total :=
  Functor.pi' fun q => cell L (singleColour (e q).1) Fin.castSucc_lt_succ.le

instance : (bigSpine L e).Faithful where
  map_injective {x y f g} w := (spine L).map_injective (funext fun t => funext fun b => by
    have key : ∀ p : Fin n × Fin r, (spine L).map f p.1 p.2 = (spine L).map g p.1 p.2 :=
      e.surjective.forall.2 fun q => congrFun w q
    exact key (t, b))

instance : (bigSpine L e).Full where
  map_surjective {x y} φ := by
    let P : Fin n × Fin r → Type w := fun p => (spine L).obj x p.1 p.2 ⟶ (spine L).obj y p.1 p.2
    let ψ : ∀ p, P p := Equiv.piCongrLeft P e φ
    obtain ⟨f, hf⟩ := (spine L).map_surjective (X := x) (Y := y) fun t b => ψ (t, b)
    exact ⟨f, funext fun q => (congrFun (congrFun hf (e q).1) (e q).2).trans
      (Equiv.piCongrLeft_apply_apply P e φ q)⟩

instance : (bigSpine L e).EssSurj where
  mem_essImage v := by
    let P : Fin n × Fin r → Type w := fun p =>
      (L.collage (singleColour p.1)).Cell p.2.castSucc p.2.succ Fin.castSucc_lt_succ.le
    let v' : ∀ p, P p := Equiv.piCongrLeft P e fun q => (down _).obj (v q)
    refine ⟨(spine L).objPreimage fun t b => v' (t, b), ⟨Pi.isoMk fun q => ?_⟩⟩
    refine (up _).mapIso (Pi.isoApp (Pi.isoApp ((spine L).objObjPreimageIso
      fun t b => v' (t, b)) (e q).1) (e q).2 ≪≫ eqToIso ?_)
    exact Equiv.piCongrLeft_apply_apply P e (fun q => (down _).obj (v q)) q

instance : (bigSpine L e).IsEquivalence where

end LevelPoint

end ComparisonTheorems.TCPresentation.Points
