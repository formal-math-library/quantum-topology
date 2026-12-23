import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Cells.LabelledModel
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.StringChains

/-!
# The map from the strings of the Morita 3-category to the algebras in `Rex_k`

The vertices of the space of normal strings of the Morita 3-category give points of the `Γ`-object
of all maps into the powers of the rows of `Rex_k`, naturally.  A part of this `Γ`-object that
contains these points receives a natural family of maps from the anchored strings.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.Points.vertexPoint`: the points.
* `ComparisonTheorems.TCPresentation.Points.map_vertexPoint`: they are natural.
* `ComparisonTheorems.TCPresentation.Points.stringTrans`: the natural family of maps.
* `ComparisonTheorems.TCPresentation.Points.app_stringTrans`: its values.
-/

universe w u

noncomputable section

open CategoryTheory Simplicial Opposite Canon Canon.LevelCondition
open HigherCat (rowsAmbient)
open HigherCat.Bridge
open BraidedDualizability.BrTensModel.Small (UTrans UHom)

namespace ComparisonTheorems.TCPresentation.Points

variable {k : Type w} [Field k] {γ γ' : SegalGamma} {K K' : Fin 3 → SimplexCategory}

/-- The point of the ambient space that a vertex of the space of normal strings gives. -/
def vertexPoint (z : ((normalMorita k).stringSpace.obj (γ, op K)) _⦋0⦌) :
    (((rowsAmbient (rows (RexOp.{w} k)) 1).obj γ.card).obj (op K)) _⦋0⦌ :=
  (exists_stringPoint z).choose

/-- The point of a vertex, for any chain of icons of strings with given vertices. -/
theorem vertexPoint_eq {z : ((normalMorita k).stringSpace.obj (γ, op K)) _⦋0⦌}
    {V : Fin ((K 1).len + 1) → (moritaCondition k).Obj γ.card (Fin ((K 0).len + 1))}
    {X : Fin ((K 2).len + 1) ⥤ (moritaCondition k).StringsWith V}
    (h : X ⋙ (moritaCondition k).stringIncl V = stringChain z) (hX : ∀ i, IsNormal (X.obj i)) :
    vertexPoint z = stringPoint X hX :=
  (exists_stringPoint z).choose_spec V X hX h

/-- The two forms of the preimages of subsets under a map of finite pointed sets. -/
theorem pointedColour_map_fromCanonGamma (f : γ ⟶ γ') :
    pointedColour (InfinityCat.FinPtd.ofGamma.{u}.map (fromCanonGamma.map f)) =
      SegalGamma.colour f := by
  have h (i : Fin γ.card) :
      InfinityCat.FinPtd.ofGamma.{u}.map (fromCanonGamma.map f) i = f.toFun i := by
    have h' : ∀ (x : Option (Fin γ'.card)) (y : Fin (γ'.card + 1)), y = (finSuccEquiv _).symm x →
        (if h : y = 0 then none else some (y.pred h)) = x := by
      rintro (_ | j) _ rfl
      · exact dif_pos finSuccEquiv_symm_none
      · simp
    exact h' _ _ rfl
  exact ColourMap.ext (funext fun S => funext fun i => congrArg (Option.elim · false S) (h i))

/-- A composite of four functors may be written with another value for that of the last two. -/
theorem comp_comp_comp_eq {A B C D E : Type*} [Category A] [Category B] [Category C] [Category D]
    [Category E] (F : A ⥤ B) (G : B ⥤ C) (H : C ⥤ D) {I : D ⥤ E} {J : C ⥤ E} (h : H ⋙ I = J) :
    (F ⋙ G ⋙ H) ⋙ I = (F ⋙ G) ⋙ J := by
  subst h
  rfl

/-- The point of a vertex is natural. -/
theorem map_vertexPoint (u : ((γ, op K) : SegalGamma × (MultiSimplex 3)ᵒᵖ) ⟶ (γ', op K'))
    (z : ((normalMorita k).stringSpace.obj (γ, op K)) _⦋0⦌) :
    (((rowsAmbient (rows (RexOp.{w} k)) 1).map
        (fromCanonGamma.map u.1)).app (op K')).app _
      ((((rowsAmbient (rows (RexOp.{w} k)) 1).obj γ.card).map u.2).app _
        (vertexPoint z)) =
      vertexPoint (((normalMorita k).stringSpace.map u).app _ z) := by
  obtain ⟨V, X, h⟩ := exists_comp_stringIncl_eq (stringChain z)
  have hX := isNormal_of_comp_eq h
  have hX' (i : Fin ((K' 2).len + 1)) := (hX ((u.2.unop 2).toOrderHom i)).pullback
    (pointedColour (InfinityCat.FinPtd.ofGamma.{w + 2}.map (fromCanonGamma.map u.1)))
    (u.2.unop 0).toOrderHom (u.2.unop 1).toOrderHom
  rw [vertexPoint_eq h hX]
  refine (map_stringPoint X hX (fromCanonGamma.map u.1) u.2.unop hX').trans
    (vertexPoint_eq (V := fun β => (V ((u.2.unop 1).toOrderHom β)).pullback
      (pointedColour (InfinityCat.FinPtd.ofGamma.{w + 2}.map (fromCanonGamma.map u.1)))
      (u.2.unop 0).toOrderHom) ?_ hX').symm
  refine Eq.trans ?_ (stringChain_map u z).symm
  refine (comp_comp_comp_eq _ X _ (stringIncl_comp_restrictStrings V (pointedColour
    (InfinityCat.FinPtd.ofGamma.{w + 2}.map (fromCanonGamma.map u.1))) _ _).symm).trans ?_
  exact congrArg₂ (fun Z φ => (u.2.unop 2).toOrderHom.monotone.functor ⋙ Z ⋙
    restrictStrings φ (u.2.unop 0).toOrderHom (u.2.unop 1).toOrderHom) h
      (pointedColour_map_fromCanonGamma.{w + 2} u.1)

section Trans

variable {S : HigherCat.SegalGamma ⥤ HigherCat.NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)}
  (j : S ⟶ rowsAmbient (rows (RexOp.{w} k)) 1)
  (hj : ∀ m K, Function.Injective (((j.app m).app (op K)).app (op ⦋0⦌)))
  (h : ∀ (γ : SegalGamma) (K : Fin 3 → SimplexCategory)
    (z : ((normalMorita k).stringSpace.obj (γ, op K)) _⦋0⦌),
      vertexPoint z ∈ Set.range (((j.app γ.card).app (op K)).app (op ⦋0⦌)))

/-- The point of a part of the ambient space that a vertex of the space of normal strings gives. -/
def partPoint (z : ((normalMorita k).stringSpace.obj (γ, op K)) _⦋0⦌) :
    ((S.obj γ.card).obj (op K)) _⦋0⦌ :=
  (h γ K z).choose

/-- The image of the point in the ambient space. -/
theorem app_partPoint (z : ((normalMorita k).stringSpace.obj (γ, op K)) _⦋0⦌) :
    ((j.app γ.card).app (op K)).app (op ⦋0⦌) (partPoint j h z) = vertexPoint z :=
  (h γ K z).choose_spec

include hj in
/-- The point is natural. -/
theorem map_partPoint (u : ((γ, op K) : SegalGamma × (MultiSimplex 3)ᵒᵖ) ⟶ (γ', op K'))
    (z : ((normalMorita k).stringSpace.obj (γ, op K)) _⦋0⦌) :
    partPoint j h (((normalMorita k).stringSpace.map u).app _ z) =
      ((toGammaSpace S).map u).app _ (partPoint j h z) := by
  refine hj _ _ ((app_partPoint j h _).trans ((map_vertexPoint u z).symm.trans ?_))
  have e : (j.app γ.card).app (op K) ≫ ((rowsAmbient (rows (RexOp.{w} k)) 1).obj γ.card).map u.2 ≫
      ((rowsAmbient (rows (RexOp.{w} k)) 1).map (fromCanonGamma.map u.1)).app (op K') =
        (toGammaSpace S).map u ≫ (j.app γ'.card).app (op K') := by
    refine ((j.app γ.card).naturality_assoc u.2 _).symm.trans ((congrArg (_ ≫ ·)
      (congrArg (fun φ => φ.app (op K')) (j.naturality (fromCanonGamma.map u.1))).symm).trans ?_)
    exact ((S.map (fromCanonGamma.map u.1)).naturality_assoc u.2 _).trans
      (Category.assoc _ _ _).symm
  exact (congrArg (fun y => (((rowsAmbient (rows (RexOp.{w} k)) 1).map
    (fromCanonGamma.map u.1)).app (op K')).app (op ⦋0⦌) ((((rowsAmbient (rows (RexOp.{w} k)) 1).obj
      γ.card).map u.2).app (op ⦋0⦌) y)) (app_partPoint j h z)).symm.trans
    (congrArg (fun φ => φ.app (op ⦋0⦌) (partPoint j h z)) e)

/-- The natural family of maps from the anchored strings to a part of the ambient space that
contains their points. -/
def stringTrans : UTrans (normalMorita k).stringSpace.anchored (toGammaSpace S) where
  app p :=
    { app := fun n z => ((toGammaSpace S).obj p).map (SimplexCategory.const n.unop ⦋0⦌ 0).op
        (partPoint (γ := p.1) (K := p.2.unop) j h z.1)
      naturality := fun g z => (Functor.map_comp_apply ((toGammaSpace S).obj p) _ g _).symm ▸ rfl }
  natural := fun {p p'} u n z => by
    refine (congrArg (((toGammaSpace S).obj p').map _) (map_partPoint (γ := p.1) (K := p.2.unop)
      (γ' := p'.1) (K' := p'.2.unop) j hj h u z.1)).trans ?_
    exact (NatTrans.naturality_apply ((toGammaSpace S).map u) _ _).symm

/-- The values of the family of maps. -/
theorem app_stringTrans (z : ((normalMorita k).stringSpace.anchored.obj (γ, op K)) _⦋0⦌) :
    ((j.app γ.card).app (op K)).app (op ⦋0⦌)
      (((stringTrans j hj h).app (γ, op K)).app (op ⦋0⦌) z) = vertexPoint z.1 := by
  refine Eq.trans (congrArg (((j.app γ.card).app (op K)).app (op ⦋0⦌)) ?_) (app_partPoint j h z.1)
  refine Eq.trans (congrArg (fun f : ⦋0⦌ ⟶ ⦋0⦌ => ((toGammaSpace S).obj (γ, op K)).map f.op
    (partPoint j h z.1)) (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 _))) ?_
  exact Functor.map_id_apply ((toGammaSpace S).obj (γ, op K)) _ _

end Trans

end ComparisonTheorems.TCPresentation.Points
