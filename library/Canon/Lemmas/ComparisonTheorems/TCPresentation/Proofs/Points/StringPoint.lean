import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.FamilyBase
import Canon.Lemmas.ComparisonTheorems.TCPresentation.StrongArrows.AmbientPoints

/-!
# The points of chains of icons of normal strings

A chain of icons of normal strings of level diagrams gives a point of the `Γ`-object of all maps
into the powers of the rows of `Rex_k`, natural in the chain.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.Points.stringPoint`: the point.
* `ComparisonTheorems.TCPresentation.Points.family_stringPoint`: its family of algebras.
* `ComparisonTheorems.TCPresentation.Points.map_stringPoint`: naturality.
-/

universe w u

noncomputable section

open CategoryTheory MonoidalCategory Opposite Simplicial SSet Canon InfinityCat
open HigherCat (rowsAmbient takeFunctor dropFunctor initFunctor)
open CartesianMonoidalCategory (fst snd lift)

namespace ComparisonTheorems.TCPresentation.Points

open StrongArrows

variable {k : Type w} [Field k] {m m' : ℕ} {K K' : Fin (1 + 1 + 1) → SimplexCategory}
  {V : Fin ((K 1).len + 1) → LevelData k m (Fin ((K 0).len + 1))}
  (X : Fin ((K 2).len + 1) ⥤ LevelString V) (hX : ∀ i, IsNormal (X.obj i))

/-- The point of the ambient space of a chain of icons of normal strings. -/
def stringPoint : (((rowsAmbient (rows (RexOp.{w} k)) 1).obj m).obj (op K)) _⦋0⦌ :=
  ambientPoint (placeMap (FinPtd.ofGamma.obj m)
    ((initFunctor 1).obj ((takeFunctor (1 + 1) 1).obj K)) (K 1) ≫
      stringHom (l := (dropFunctor (1 + 1) 1).obj K) X hX)

/-- The family of algebras of the point. -/
theorem family_stringPoint : family (chainMap (stringPoint X hX)) =
    stringFamily (I := (initFunctor 1).obj ((takeFunctor (1 + 1) 1).obj K))
      (l := (dropFunctor (1 + 1) 1).obj K) X hX :=
  family_chainMap_ambientPoint _

/-- The restriction of a chain of icons of strings along maps of the pointed set and of the
multi-index. -/
abbrev restrictChain (f : @Quiver.Hom HigherCat.SegalGamma _ m m') (g : K' ⟶ K) :
    Fin ((K' 2).len + 1) ⥤ LevelString fun β => (V ((g 1).toOrderHom β)).pullback
      (pointedColour (FinPtd.ofGamma.{w + 2}.map f)) (g 0).toOrderHom :=
  (g 2).toOrderHom.monotone.functor ⋙ X ⋙ LevelString.pullbackFunctor
    (pointedColour (FinPtd.ofGamma.{w + 2}.map f)) (g 0).toOrderHom (g 1).toOrderHom

/-- Restriction in one variable after restriction in the other two. -/
theorem tensorHom_comp_comp {A A' B B' C C' D E E' : SSet.{u}} (a : A' ⟶ A) (b : B' ⟶ B)
    (c : C' ⟶ C) (d : A ⊗ (B ⊗ C) ⟶ D) (e : D ⟶ E) (e' : E ⟶ E') :
    (𝟙 _ ⊗ₘ (b ⊗ₘ 𝟙 _)) ≫ (a ⊗ₘ (𝟙 _ ⊗ₘ c)) ≫ (d ≫ e) ≫ e' =
      ((a ⊗ₘ (b ⊗ₘ c)) ≫ d) ≫ e ≫ e' := by
  simp only [MonoidalCategory.tensorHom_comp_tensorHom_assoc,
    MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id, Category.assoc]

/-- The point of a chain of icons of normal strings is natural. -/
theorem map_stringPoint (f : @Quiver.Hom HigherCat.SegalGamma _ m m') (g : K' ⟶ K)
    (hX' : ∀ i, IsNormal ((restrictChain X f g).obj i)) :
    (((rowsAmbient (rows (RexOp.{w} k)) 1).map f).app (op K')).app _
      ((((rowsAmbient (rows (RexOp.{w} k)) 1).obj m).map g.op).app _ (stringPoint X hX)) =
        stringPoint (restrictChain X f g) hX' := by
  rw [stringPoint, map_ambientPoint, gammaMap_ambientPoint, stringPoint]
  refine congrArg ambientPoint ?_
  have h := placeMap_natural (FinPtd.ofGamma.{w + 2}.map f)
    ((initFunctor 1).map ((takeFunctor (1 + 1) 1).map g)) (g 1)
  refine Eq.trans ?_ (congrArg (placeMap (FinPtd.ofGamma.obj m') _ (K' 1) ≫ ·)
    (stringHom_pullback (l := (dropFunctor (1 + 1) 1).obj K) (l' := (dropFunctor (1 + 1) 1).obj K')
      X hX (pointedColour (FinPtd.ofGamma.{w + 2}.map f)) (g 0).toOrderHom (g 1)
        ((dropFunctor (1 + 1) 1).map g) hX')).symm
  refine Eq.trans ?_ ((congrArg (· ≫ _) h.symm).trans (Category.assoc _ _ _))
  exact tensorHom_comp_comp _ _ _ _ _ _

end ComparisonTheorems.TCPresentation.Points
