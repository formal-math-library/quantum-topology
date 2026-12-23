/-
The diagrams of the values of the cells of finite tensor categories.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.BimoduleHoms
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.StringCells
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.StringLabelling

/-!
# The diagrams of the cells of finite tensor categories

The points of finite tensor categories and of their bimodule categories have as diagrams of values
those of their level diagrams.  The point of a bimodule functor has the transformation of its
morphism of level diagrams, and that of a bimodule transformation the modification of its icon.

## Main results

* `ComparisonTheorems.TCPresentation.cellDiagram_obj`, `cellDiagram_bimodule`: the diagrams of the values
  of tensor categories and bimodule categories.
* `ComparisonTheorems.TCPresentation.curry_cellDiagram_functor`, `curry_cellDiagram_transformation`: those
  of bimodule functors and transformations.
-/

universe w

open CategoryTheory Simplicial MonoidalCategory Opposite Canon
open CartesianMonoidalCategory (fst snd lift)
open InfinityCat HigherCat HigherCat.Bridge Published2.DuskinNerve Canon.LevelCondition
open SSet.stdSimplex (obj₀Equiv)

namespace ComparisonTheorems.TCPresentation

open Points

variable {k : Type w} [Field k]

/-- The diagram of a chain of icons of strings of length zero. -/
theorem stringDiagramOver_eq {m a : ℕ} {K : SSet.{w + 2}}
    (P : K ⟶ nerve (Place.{w + 2} m a)) {V : Fin (0 + 1) → LevelData k m (Fin (a + 1))}
    {c : SimplexCategory} (X : Fin (c.len + 1) ⥤ LevelString V) (hX : ∀ i, IsNormal (X.obj i)) :
    stringDiagramOver P X hX =
      Chains.constDiagram c ((levelDiagram P (V 0)).as.comap (fst _ _)) := by
  have h : fst K Δ[0] ≫ lift (𝟙 K) (SSet.const (obj₀Equiv.symm 0)) = 𝟙 _ :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  exact (congrArg (stringDiagramOver P X hX).comap h).symm.trans
    (congrArg (fun Y => Y.as.comap (fst K Δ[0])) (curry_obj P X hX 0))

/-- The diagram of the values of a vertex of the space of normal strings, for any chain of icons of
strings with given vertices. -/
theorem cellDiagram_vertexPoint {K : Fin 3 → SimplexCategory}
    {z : ((normalMorita k).stringSpace.obj (Canon.SegalGamma.mk 1, op K)) _⦋0⦌}
    {V : Fin ((K 1).len + 1) → (moritaCondition k).Obj 1 (Fin ((K 0).len + 1))}
    {X : Fin ((K 2).len + 1) ⥤ (moritaCondition k).StringsWith V}
    (h : X ⋙ (moritaCondition k).stringIncl V = stringChain z) (hX : ∀ i, IsNormal (X.obj i)) :
    cellDiagram (vertexPoint z) = stringDiagramOver (chainPlaces (K 0).len) X hX :=
  (congrArg cellDiagram (vertexPoint_eq h hX)).trans
    (cellDiagram_eq_stringDiagramOver (family_stringPoint X hX))

/-- The string of length one of a morphism of level diagrams is normal. -/
theorem isNormal_ofHom {m a : ℕ} {V : Fin 2 → LevelData k m (Fin (a + 1))}
    (F : LevelHom (V 0) (V 1)) : IsNormal (LevelString.ofHom F) := fun β => by
  fin_cases β
  exacts [⟨rfl, rfl⟩, ⟨rfl, rfl⟩]

variable {C D : FiniteTensorCat.{w, w, w + 1} k}
  {M N : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier}

/-- The diagram of the values of a chain of bimodule transformations. -/
theorem curry_cellDiagram_of_chain {J : Fin 1 → SimplexCategory}
    {z : ((normalMorita k).stringSpace.obj (Canon.SegalGamma.mk 1,
      op ((Canon.MultiSimplex.cons 2).obj (⦋1⦌, (Canon.MultiSimplex.cons 1).obj (⦋1⦌, J))))) _⦋0⦌}
    (G : Fin ((J 0).len + 1) ⥤ BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier)
    (h : G ⋙ M.moritaFunctor N = stringChain z) :
    curry (cellDiagram (vertexPoint z)) =
      arrowDiagram (Chains.ofChain (l := J 0) (G ⋙ moritaHom M N ⋙
        Points.levelTrans (chainPlaces 1) M.moritaLevel.1 N.moritaLevel.1)) := by
  let V : Fin 2 → (moritaCondition k).Obj 1 (Fin (1 + 1)) := ![M.moritaLevel, N.moritaLevel]
  let X := G ⋙ moritaHom M N ⋙ LevelString.ofHomFunctor (W := fun β => (V β).1)
  have hX : ∀ i, IsNormal (X.obj i) := fun _ => isNormal_ofHom _
  exact (congrArg curry (cellDiagram_vertexPoint
    (K := (Canon.MultiSimplex.cons 2).obj (⦋1⦌, (Canon.MultiSimplex.cons 1).obj (⦋1⦌, J)))
      (V := V) (X := X) h hX)).trans (curry_stringDiagramOver (c := J 0) (chainPlaces 1) X hX)

variable [PerfectField k]

/-- The diagram of the values of a finite tensor category. -/
theorem cellDiagram_obj (C : FiniteTensorCat.{w, w, w + 1} k) :
    cellDiagram (vertexPoint ((normalMoritaCellData k).cells.anchor.obj C).1) =
      Chains.constDiagram ⦋0⦌ ((levelDiagram (chainPlaces 0)
        (LevelData.ofCollage C.collage)).as.comap (fst _ _)) := by
  let L : (moritaCondition k).Obj 1 (Fin (0 + 1)) :=
    moritaCondition.ofCollage C.collage C.isMoritaDiagram_collage
  let X : Fin (0 + 1) ⥤ (moritaCondition k).StringsWith fun _ : Fin (0 + 1) => L :=
    (Functor.const _).obj (LevelString.const L.1)
  exact (cellDiagram_vertexPoint (K := Canon.MultiSimplex.zero 3) (X := X) rfl
    fun _ _ => ⟨rfl, rfl⟩).trans (stringDiagramOver_eq _ X _)

/-- The diagram of the values of a finite bimodule category. -/
theorem cellDiagram_bimodule (M : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier) :
    cellDiagram (vertexPoint ((normalMoritaCellData k).cells.anchor.bimodule M).1.1) =
      Chains.constDiagram ⦋0⦌
        ((levelDiagram (chainPlaces 1) M.moritaLevel.1).as.comap (fst _ _)) := by
  let X : Fin (0 + 1) ⥤ (moritaCondition k).StringsWith fun _ : Fin (0 + 1) => M.moritaLevel :=
    (Functor.const _).obj (LevelString.const M.moritaLevel.1)
  exact (cellDiagram_vertexPoint
    (K := (Canon.MultiSimplex.cons 2).obj (⦋1⦌, Canon.MultiSimplex.zero 2)) (X := X) rfl
      fun _ _ => ⟨rfl, rfl⟩).trans (stringDiagramOver_eq _ X _)

/-- The diagram of the values of a bimodule functor. -/
theorem curry_cellDiagram_functor
    (F : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier) :
    curry (cellDiagram (vertexPoint ((normalMoritaCellData k).cells.anchor.functor F).1.1.1)) =
      arrowDiagram (Chains.ofChain (l := ⦋0⦌) ((Functor.const _).obj
        ((Points.levelTrans (chainPlaces 1) M.moritaLevel.1 N.moritaLevel.1).obj
          ((moritaHom M N).obj F)))) :=
  (curry_cellDiagram_of_chain (J := Canon.MultiSimplex.zero 1) ((Functor.const _).obj F)
    (const_comp_eq F (M.moritaFunctor N))).trans
      (congrArg (fun Z => arrowDiagram (Chains.ofChain (l := ⦋0⦌) Z)) (const_comp_eq F _))

/-- The diagram of the values of a bimodule transformation. -/
theorem curry_cellDiagram_transformation
    {F G : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier} (t : F ⟶ G) :
    curry (cellDiagram (vertexPoint
        ((normalMoritaCellData k).cells.anchor.transformation t).1.1.1.1)) =
      arrowDiagram (Chains.ofChain (l := ⦋1⦌) (ComposableArrows.mk₁
        ((Points.levelTrans (chainPlaces 1) M.moritaLevel.1 N.moritaLevel.1).map
          ((moritaHom M N).map t)))) :=
  (curry_cellDiagram_of_chain
    (J := (Canon.MultiSimplex.cons 0).obj (⦋1⦌, Canon.MultiSimplex.zero 0)) (ComposableArrows.mk₁ t)
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)).trans
        (congrArg (fun Z => arrowDiagram (Chains.ofChain (l := ⦋1⦌) Z))
          (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm))

end ComparisonTheorems.TCPresentation
