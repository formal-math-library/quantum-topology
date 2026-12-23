import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.PlaceFunctor
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.StringDiagram
import Canon.TensorCat.TC.Presentation.MoritaTC

/-!
# The families of algebras of strings of level diagrams

The diagram in `Rex_k` of a chain of icons of normal strings of level diagrams, at the places of the
pointed finite sets under `⟨m⟩` and the simplices over `[a]`, is a family of chains of maps in a row
of `Rex_k`, over the category of pointed finite sets.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.Points.stringHom`: the map to the row.
* `ComparisonTheorems.TCPresentation.Points.stringFamily`: the family.
* `ComparisonTheorems.TCPresentation.Points.stringFamily_comp`: it lies over the base.
-/

universe w u

noncomputable section

open CategoryTheory MonoidalCategory Opposite Simplicial SSet Canon InfinityCat
open CartesianMonoidalCategory (fst snd lift)

namespace ComparisonTheorems.TCPresentation.Points

open Published2.DuskinNerve

/-- The cells of the spines at a place. -/
@[simps]
def Place.cellsFunctor (m a : ℕ) : Place.{u} m a ⥤ FinPtd.{u} where
  obj p := FinPtd.of p.size
  map u := u.cellMap

/-- The chains of places of the simplices of families of algebras. -/
def placeMap (A : FinPtd.{u}) (I : Fin 1 → SimplexCategory) (b : SimplexCategory) :
    stdSimplex.{u}.obj b ⊗ (nerve (Under A) ⊗ NDelta.over.{u} I) ⟶
      nerve (Fin (b.len + 1) × Place.{u} A.card (I 0).len) where
  app _ := ↾fun x => Functor.prod' (stdSimplex.objEquiv x.1).toOrderHom.monotone.functor
    (Functor.prod' x.2.1 x.2.2 ⋙ placeFunctor A I)
  naturality _ _ _ := rfl

variable {k : Type w} [Field k] {m a : ℕ} {b : SimplexCategory}
  {V : Fin (b.len + 1) → LevelData k m (Fin (a + 1))} {l : Fin 1 → SimplexCategory}

/-- The map to a row of `Rex_k` of a chain of icons of normal strings. -/
def stringHom (X : Fin ((l 0).len + 1) ⥤ LevelString V) (hX : ∀ i, IsNormal (X.obj i)) :
    nerve (Fin (b.len + 1) × Place.{w + 2} m a) ⟶ (rows (RexOp.{w} k)).obj (op l) :=
  (stringDiagram X hX).toHom

/-- The morphism of an edge of a simplex. -/
theorem homEquiv_stdEdge {C : Type u} [Category.{0} C] {n : ℕ} (s : ComposableArrows C n)
    {i j : Fin (n + 1)} (h : i ≤ j) :
    nerve.homEquiv ((stdEdge h).map (SSet.yonedaEquiv.symm (show (nerve C) _⦋n⦌ from s))) =
      s.map (homOfLE h) :=
  (Category.id_comp _).trans (Category.comp_id _)

/-- The map lies over the cells of the spines. -/
theorem stringHom_comp (X : Fin ((l 0).len + 1) ⥤ LevelString V) (hX : ∀ i, IsNormal (X.obj i)) :
    stringHom X hX ≫ (rexProj k).app (op l) =
      nerveMap (CategoryTheory.Prod.snd _ _ ⋙ Place.cellsFunctor m a) := by
  ext ⟨n⟩ s
  exact CategoryTheory.Functor.hext (fun _ => rfl) fun i j h => heq_of_eq
    (congrArg (fun f => Place.Hom.cellMap (Prod.snd f)) (homEquiv_stdEdge s h.le))

variable {I : Fin 1 → SimplexCategory} {V : Fin (b.len + 1) → LevelData k m (Fin ((I 0).len + 1))}
  (X : Fin ((l 0).len + 1) ⥤ LevelString V) (hX : ∀ i, IsNormal (X.obj i))

/-- The family of chains of maps in a row of `Rex_k` of a chain of icons of normal strings. -/
def stringFamily : gammaUnder.{w + 2}.obj (op (m : HigherCat.SegalGamma)) ⊗ NDelta.over.{w + 2} I ⟶
    (ihom (stdSimplex.{w + 2}.obj b)).obj ((rows (RexOp.{w} k)).obj (op l)) :=
  MonoidalClosed.curry (placeMap (FinPtd.ofGamma.obj m) I b ≫ stringHom X hX)

/-- The family is constant over the pointed finite sets. -/
theorem stringFamily_comp : stringFamily X hX ≫ (ihom _).map ((rexProj k).app (op l)) =
    (_ ◁ NDelta.overProj.{w + 2} I ≫ gammaBase.{w + 2} 1 (m : ℕ)) ≫
      MonoidalClosed.curry (snd _ _) := by
  refine (MonoidalClosed.curry_natural_right _ _).symm.trans
    (Eq.trans (congrArg MonoidalClosed.curry ?_) (MonoidalClosed.curry_natural_left _ _))
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (stringHom_comp X hX)).trans ?_)
  refine Eq.trans ?_ (CartesianMonoidalCategory.whiskerLeft_snd _ _).symm
  rfl

end ComparisonTheorems.TCPresentation.Points
