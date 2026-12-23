import Canon.InfinityCat.ClassifyingArrows
import Canon.Lemmas.InfinityCat.BarTautologicalMap
import Canon.Lemmas.FurtherTheory.ClassifyingArrows.Ends
import Canon.Lemmas.FurtherTheory.InfinityCat.EdgeValueClasses

/-!
# Tests for values read in an infinity-category

For the map of the bar construction of the natural numbers to the classifying diagram of its
cells an object goes to itself, and the value of doubling at the cell of `3` is the endomorphism
`6`, not `5` and not the value `4` at another cell.  The identity of a classifying diagram sends
the object of a vertex to that vertex, so two distinct vertices are told apart, also when they
are equivalent; `vertexOf` is natural and gives the ends of the edges of arrows, the identity
of an object being read as the identity of its vertex.

An edge value is based at the vertex of the unit.  For a target with Kan levels and contractible
unit part it is unique up to homotopy; where the levels are classifying diagrams of
quasicategories every loop is equivalent to one with constant paths, so an edge value exists at
every closed morphism, and for the identity comparison the edge values form one whole homotopy
class.
-/

namespace InfinityCat.ClassifyingArrowsSanity

open CategoryTheory SSet Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace BarTautological

/-- An object goes to itself. -/
theorem vertexOf_tautMap (x : (barNat.obj (1 : ℕ)).Obj) :
    classifyingSegalSpace.vertexOf tautMap x = toSimplex x := by
  refine (yonedaEquiv_homVertexEquiv_symm barCells 0 _).trans ?_
  refine (congrArg (diagramVertexEquiv barCells 0)
    (discreteVertexMap_app_zero _ x)).trans ?_
  exact Equiv.apply_symm_apply _ _

/-- The identity of the classifying diagram sends the object of a vertex to that vertex. -/
theorem vertexOf_id (C : SSet.{0}) (v : C _⦋0⦌) :
    classifyingSegalSpace.vertexOf (𝟙 (classifyingSegalSpace.obj C))
      ((diagramVertexEquiv C 0).symm v) = v :=
  (yonedaEquiv_homVertexEquiv_symm C 0 _).trans (Equiv.apply_symm_apply _ _)

/-- Every vertex is the object of exactly one object of the classifying diagram. -/
theorem vertexOf_id_bijective (C : SSet.{0}) :
    Function.Bijective (classifyingSegalSpace.vertexOf (𝟙 (classifyingSegalSpace.obj C))) :=
  ⟨fun a b h => (diagramVertexEquiv C 0).injective
    (((yonedaEquiv_homVertexEquiv_symm C 0 _).symm.trans h).trans
      (yonedaEquiv_homVertexEquiv_symm C 0 _)), fun v => ⟨_, vertexOf_id C v⟩⟩

/-- The discrete simplicial set on two points. -/
abbrev twoPoints : SSet.{0} :=
  (Functor.const SimplexCategoryᵒᵖ).obj Bool

/-- The objects of two points go to two vertices. -/
theorem vertexOf_twoPoints :
    classifyingSegalSpace.vertexOf (𝟙 (classifyingSegalSpace.obj twoPoints))
        ((diagramVertexEquiv twoPoints 0).symm false) ≠
      classifyingSegalSpace.vertexOf (𝟙 (classifyingSegalSpace.obj twoPoints))
        ((diagramVertexEquiv twoPoints 0).symm true) := by
  rw [vertexOf_id, vertexOf_id]
  exact Bool.false_ne_true

/-- The value of doubling at the cell of `3` is the endomorphism `6`. -/
theorem isEdgeValue_doubling :
    classifyingSegalSpace.IsEdgeValue tautMap doubling threeCell unitObj (cellEdge 6) := by
  refine ⟨BarTautological.arrowOf 6, eq_of_zero _ _, eq_of_zero _ _,
    (isLoopValue_point_iff _ _ _).2 (cellScalar_arrowOf 6), ?_⟩
  refine Eq.trans ?_ (yonedaEquiv_homVertexEquiv_symm barCells 1 _).symm
  exact ((congrArg (diagramVertexEquiv barCells 1)
    (discreteVertexMap_app_zero _ (BarTautological.arrowOf 6))).trans
      (Equiv.apply_symm_apply _ _)).symm

/-- It is not the endomorphism `5`. -/
theorem not_isEdgeValue_doubling :
    ¬ classifyingSegalSpace.IsEdgeValue tautMap doubling threeCell unitObj (cellEdge 5) := by
  rintro ⟨g, hs, ht, hg, he⟩
  have h6 := (isLoopValue_point_iff g hs ht).1 hg
  have he' := he.trans ((yonedaEquiv_homVertexEquiv_symm barCells 1 _).trans
    ((congrArg (diagramVertexEquiv barCells 1)
      (discreteVertexMap_app_zero _ g)).trans (Equiv.apply_symm_apply _ _)))
  have := congrArg (fun t : barCells _⦋1⦌ => boxSubmonoid.eval (fun _ => 0) (fun _ => Fin.last _)
    ((show Fin 1 → boxSubmonoid ℕ (fun _ => ⦋1⦌) from t) 0)) he'
  have h5 := ((eval_toSimplex (BarTautological.arrowOf 5)).symm.trans this).trans (eval_toSimplex g)
  rw [cellScalar_arrowOf, h6] at h5
  exact absurd h5 (by decide)

section Properties

open MonoidalCategory HomotopicalAlgebra
open SSet.Truncated.HomotopyCategory (homMk)
open FurtherTheory

universe u

variable {A : NUpleSimplicialSpace.{u} 1} {X Y : SSet.{u}}

/-- The structure map from an object to its point of level zero is the identity of `[0]`. -/
theorem toZero_zero :
    (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))) 0 = (𝟙 ⦋0⦌ : ⦋0⦌ ⟶ ⦋0⦌) :=
  Subsingleton.elim _ _

/-- An object of a classifying diagram, as a point of level zero, is itself. -/
theorem objZero_val (y : (classifyingSegalSpace.obj X).Obj) :
    ((classifyingSegalSpace.obj X).objZero y).1 = y.1 := by
  refine Eq.trans (congrArg (fun θ : ⦋0⦌ ⟶ ⦋0⦌ =>
    (((classifyingDiagram X).map θ.op).app (op ⦋0⦌) y).1) toZero_zero) ?_
  rw [op_id, CategoryTheory.Functor.map_id]
  rfl

/-- The vertex of an object of a classifying diagram, taken in the space of objects. -/
theorem evalAt_objZero (y : (classifyingSegalSpace.obj X).Obj) :
    (SSet.evalAt X (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app (op ⦋0⦌)
        ((classifyingSegalSpace.obj X).objZero y).1 =
      SSet.yonedaEquiv ((homVertexEquiv _ X).symm y.1) := by
  rw [objZero_val]
  exact classifyingSegalSpace.evalAt_app_vertex _

/-- The edge of an arrow starts at the vertex of the object at its source. -/
theorem vertexOf_source (φ : A ⟶ classifyingSegalSpace.obj X) (g : (A.zeroSlice _⦋1⦌) _⦋0⦌)
    (x : A.Obj) (hx : edgeSource A.zeroSlice g = A.objZero x) :
    X.δ 1 (SSet.yonedaEquiv ((homVertexEquiv _ X).symm
        ((φ.app (op (loopIndex 1 (zeroIndex 0)))).app (op ⦋0⦌) g).1)) =
      classifyingSegalSpace.vertexOf φ x := by
  have h1 := classifyingSegalSpace.evalAt_edgeSource (T := X)
    (((zeroSliceHom φ).app (op ⦋1⦌)).app (op ⦋0⦌) g)
  rw [edgeSource_map, hx, zeroSliceHom_objZero, evalAt_objZero] at h1
  exact h1.symm

/-- The edge of an arrow ends at the vertex of the object at its target. -/
theorem vertexOf_target (φ : A ⟶ classifyingSegalSpace.obj X) (g : (A.zeroSlice _⦋1⦌) _⦋0⦌)
    (y : A.Obj) (hy : edgeTarget A.zeroSlice g = A.objZero y) :
    X.δ 0 (SSet.yonedaEquiv ((homVertexEquiv _ X).symm
        ((φ.app (op (loopIndex 1 (zeroIndex 0)))).app (op ⦋0⦌) g).1)) =
      classifyingSegalSpace.vertexOf φ y := by
  have h1 := classifyingSegalSpace.evalAt_edgeTarget (T := X)
    (((zeroSliceHom φ).app (op ⦋1⦌)).app (op ⦋0⦌) g)
  rw [edgeTarget_map, hy, zeroSliceHom_objZero, evalAt_objZero] at h1
  exact h1.symm

/-- The degenerate arrow of an object is read as the identity of its vertex. -/
theorem vertexOf_identity (φ : A ⟶ classifyingSegalSpace.obj X) (x : A.Obj) :
    SSet.yonedaEquiv ((homVertexEquiv _ X).symm ((φ.app (op (loopIndex 1 (zeroIndex 0)))).app
        (op ⦋0⦌) ((A.zeroSlice.σ 0).app (op ⦋0⦌) (A.objZero x))).1) =
      X.σ 0 (classifyingSegalSpace.vertexOf φ x) := by
  have h : ((zeroSliceHom φ).app (op ⦋1⦌)).app (op ⦋0⦌)
      ((A.zeroSlice.σ 0).app (op ⦋0⦌) (A.objZero x)) = _ :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      ((zeroSliceHom φ).naturality (SimplexCategory.σ (0 : Fin 1)).op) (op ⦋0⦌))
        (A.objZero x)).trans
      (congrArg (((classifyingSegalSpace.obj X).zeroSlice.map
          (SimplexCategory.σ (0 : Fin 1)).op).app (op ⦋0⦌))
        (zeroSliceHom_objZero φ x))
  have h1 := congrArg (fun w => SSet.yonedaEquiv ((homVertexEquiv _ X).symm
    ((InfinityCat.core _).ι.app (op ⦋0⦌) w))) h
  have h2 := InfinityCat.yonedaEquiv_homVertexEquiv_symm_pre (T := X)
    (SimplexCategory.σ (0 : Fin 1))
    ((classifyingSegalSpace.obj X).objZero (objMap φ x)).1
  exact h1.trans (h2.trans (congrArg
    (fun v => X.map (SimplexCategory.σ (0 : Fin 1)).op
      (SSet.yonedaEquiv ((homVertexEquiv _ X).symm v)))
    (objZero_val _)))

/-- `vertexOf` is natural in the source and in the infinity-category. -/
theorem vertexOf_natural {B : NUpleSimplicialSpace.{u} 1} (a : B ⟶ A)
    (φ : A ⟶ classifyingSegalSpace.obj X) (ψ : X ⟶ Y) (x : B.Obj) :
    classifyingSegalSpace.vertexOf (a ≫ φ ≫ classifyingSegalSpace.map ψ) x =
      ψ.app _ (classifyingSegalSpace.vertexOf φ (objMap a x)) :=
  yonedaEquiv_homVertexEquiv_symm_map ψ _

section Value

variable {F A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1)}
  {φ : A'.obj (1 : ℕ) ⟶ classifyingSegalSpace.obj X} {Z : (symmMonoidalFun F A').Obj}
  {p : ((F.obj (1 : ℕ)).obj (op (loopIndex 1 (zeroIndex 0)))) _⦋0⦌}
  {o : (A'.obj (0 : ℕ)).Obj} {m : X _⦋0⦌}

/-- An edge value is an endomorphism of the vertex of the unit. -/
theorem isEdgeValue_base {e : SSet.Edge m m}
    (h : classifyingSegalSpace.IsEdgeValue φ Z p o e) :
    m = classifyingSegalSpace.vertexOf φ (HigherCat.gammaBase A' o (1 : ℕ)) :=
  h.eq_vertexOf

/-- There is no edge value at a morphism that is not closed. -/
theorem not_isEdgeValue_of_not_closed (hp : ¬ closedCells.HasUnitFaces 1 F (zeroIndex 0) p)
    (e : SSet.Edge m m) : ¬ classifyingSegalSpace.IsEdgeValue φ Z p o e :=
  fun ⟨_, _, _, hg, _⟩ => symmMonoidalFun.not_isLoopValue_of_not_hasUnitFaces Z p hp _ hg

/-- Edge values are unique up to homotopy: a target with Kan levels and contractible unit
part, read in a quasicategory. -/
theorem isEdgeValue_unique [Quasicategory X]
    (kA : ∀ (n : SegalGamma) M, SSet.KanComplex ((A'.obj n).obj M))
    (cA : ∀ M, HigherCat.IsWeakEquivalence
      (CartesianMonoidalCategory.toUnit ((A'.obj (0 : ℕ)).obj M)))
    {e e' : SSet.Edge m m} (h : classifyingSegalSpace.IsEdgeValue φ Z p o e)
    (h' : classifyingSegalSpace.IsEdgeValue φ Z p o e') :
    homMk e.toTruncated = homMk e'.toTruncated :=
  h.homMk_eq kA cA h'

end Value

section Fibrant

variable {F : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1)} {S : SegalGamma ⥤ SSet.{u}}
  [∀ n, Quasicategory (S.obj n)]
  {Z : (symmMonoidalFun F (S ⋙ classifyingSegalSpace)).Obj}
  {p : ((F.obj (1 : ℕ)).obj (op (loopIndex 1 (zeroIndex 0)))) _⦋0⦌}
  {o : ((S ⋙ classifyingSegalSpace).obj (0 : ℕ)).Obj}

/-- In classifying diagrams of quasicategories every loop is equivalent to one with constant
paths, so whenever some loop is the value of `Z`, some endomorphism is. -/
theorem exists_isEdgeValue_of_isLoopValue
    (φ : (S ⋙ classifyingSegalSpace).obj (1 : ℕ) ⟶ classifyingSegalSpace.obj X)
    {l : (iteratedLooping 1 ((S ⋙ classifyingSegalSpace).obj (1 : ℕ))
      (HigherCat.gammaBase (S ⋙ classifyingSegalSpace) o (1 : ℕ))).Obj}
    (hl : symmMonoidalFun.IsLoopValue 1 Z p o l) :
    ∃ (m : X _⦋0⦌) (e : SSet.Edge m m), classifyingSegalSpace.IsEdgeValue φ Z p o e := by
  have hsurj := exists_point_classifying (T := S.obj (1 : ℕ))
    (x := ((S ⋙ classifyingSegalSpace).obj (1 : ℕ)).objZero
      (HigherCat.gammaBase (S ⋙ classifyingSegalSpace) o (1 : ℕ)))
    (y := ((S ⋙ classifyingSegalSpace).obj (1 : ℕ)).objZero
      (HigherCat.gammaBase (S ⋙ classifyingSegalSpace) o (1 : ℕ)))
  obtain ⟨g, hs, ht, hπ⟩ := hsurj l
  have h1 := vertexOf_source φ g _ hs
  let e : X _⦋1⦌ := SSet.yonedaEquiv ((homVertexEquiv _ _).symm
        ((φ.app (op (loopIndex 1 (zeroIndex 0)))).app (op ⦋0⦌) g).1)
  have h2 : X.δ 0 e = classifyingSegalSpace.vertexOf φ
      (HigherCat.gammaBase (S ⋙ classifyingSegalSpace) o (1 : ℕ)) := vertexOf_target φ g _ ht
  exact ⟨_, SSet.Edge.mk e h1 h2, g, hs, ht,
    (symmMonoidalFun.isLoopValue_congr Z p hπ).1 hl, rfl⟩

/-- An edge value exists at every closed morphism when the unit part is contractible. -/
theorem exists_isEdgeValue_of_closed
    (cA : ∀ M, HigherCat.IsWeakEquivalence
      (CartesianMonoidalCategory.toUnit (((S ⋙ classifyingSegalSpace).obj (0 : ℕ)).obj M)))
    (φ : (S ⋙ classifyingSegalSpace).obj (1 : ℕ) ⟶ classifyingSegalSpace.obj X)
    (hp : closedCells.HasUnitFaces 1 F (zeroIndex 0) p) :
    ∃ (m : X _⦋0⦌) (e : SSet.Edge m m), classifyingSegalSpace.IsEdgeValue φ Z p o e := by
  obtain ⟨l, hl⟩ := symmMonoidalFun.exists_isLoopValue Z p
    (fun n M => kanComplex_classifying (T := S.obj n) M) cA o hp
  exact exists_isEdgeValue_of_isLoopValue φ hl

/-- Read by the identity of its classifying diagram, an endomorphism homotopic to an edge value
is an edge value: with uniqueness, the edge values are one whole homotopy class. -/
theorem isEdgeValue_of_homotopic {m : (S.obj (1 : ℕ)) _⦋0⦌} {e e' : SSet.Edge m m}
    (h : classifyingSegalSpace.IsEdgeValue
      (𝟙 ((S ⋙ classifyingSegalSpace).obj (1 : ℕ))) Z p o e)
    (he' : homMk e.toTruncated = homMk e'.toTruncated) :
    classifyingSegalSpace.IsEdgeValue
      (𝟙 ((S ⋙ classifyingSegalSpace).obj (1 : ℕ))) Z p o e' := by
  obtain ⟨g, hs, ht, hg, he⟩ := h
  have h2 := exists_point_of_homMk_eq (T := S.obj (1 : ℕ))
    (x := ((S ⋙ classifyingSegalSpace).obj (1 : ℕ)).objZero
      (HigherCat.gammaBase (S ⋙ classifyingSegalSpace) o (1 : ℕ)))
    (y := ((S ⋙ classifyingSegalSpace).obj (1 : ℕ)).objZero
      (HigherCat.gammaBase (S ⋙ classifyingSegalSpace) o (1 : ℕ))) g hs ht e e' he he'
  obtain ⟨g', hs', ht', he'', hπ⟩ := h2
  refine ⟨g', ?_⟩
  refine ⟨hs', ?_⟩
  refine ⟨ht', ?_⟩
  refine ⟨?_, ?_⟩
  · apply (symmMonoidalFun.isLoopValue_congr Z p ?_).1 hg
    exact hπ
  · exact he''

omit [∀ n, Quasicategory (S.obj n)] in
/-- The value of a natural transformation at a closed morphism with both ends at the unit is
the image of the morphism. -/
theorem isEdgeValue_natTrans
    (φ : (S ⋙ classifyingSegalSpace).obj (1 : ℕ) ⟶ classifyingSegalSpace.obj X)
    (η : F ⟶ S ⋙ classifyingSegalSpace)
    (hp : closedCells.HasUnitFaces 1 F (zeroIndex 0) p)
    (hs : edgeSource ((S ⋙ classifyingSegalSpace).obj (0 : ℕ)).zeroSlice (((η.app (0 : ℕ)).app
      (op (loopIndex 1 (zeroIndex 0)))).app (op ⦋0⦌)
        (closedCells.unitCell F (loopIndex 1 (zeroIndex 0)) p)) =
      ((S ⋙ classifyingSegalSpace).obj (0 : ℕ)).objZero o)
    (ht : edgeTarget ((S ⋙ classifyingSegalSpace).obj (0 : ℕ)).zeroSlice (((η.app (0 : ℕ)).app
      (op (loopIndex 1 (zeroIndex 0)))).app (op ⦋0⦌)
        (closedCells.unitCell F (loopIndex 1 (zeroIndex 0)) p)) =
      ((S ⋙ classifyingSegalSpace).obj (0 : ℕ)).objZero o)
    {m : X _⦋0⦌} (e : SSet.Edge m m)
    (he : e.edge = SSet.yonedaEquiv ((homVertexEquiv _ _).symm
      ((φ.app (op (loopIndex 1 (zeroIndex 0)))).app (op ⦋0⦌)
        (((η.app (1 : ℕ)).app (op (loopIndex 1 (zeroIndex 0)))).app (op ⦋0⦌) p)).1)) :
    classifyingSegalSpace.IsEdgeValue φ (symmMonoidalFun.ofNatTrans η) p o e :=
  classifyingSegalSpace.isEdgeValue_ofNatTrans φ η p hp o hs ht e he

end Fibrant

end Properties

/-- It is not the endomorphism `4`, the value of doubling at another cell. -/
theorem not_isEdgeValue_doubling_four :
    ¬ classifyingSegalSpace.IsEdgeValue tautMap doubling threeCell unitObj (cellEdge 4) := by
  rintro ⟨g, hs, ht, hg, he⟩
  have h6 := (isLoopValue_point_iff g hs ht).1 hg
  have he' := he.trans ((yonedaEquiv_homVertexEquiv_symm barCells 1 _).trans
    ((congrArg (diagramVertexEquiv barCells 1)
      (discreteVertexMap_app_zero _ g)).trans (Equiv.apply_symm_apply _ _)))
  have := congrArg (fun t : barCells _⦋1⦌ => boxSubmonoid.eval (fun _ => 0) (fun _ => Fin.last _)
    ((show Fin 1 → boxSubmonoid ℕ (fun _ => ⦋1⦌) from t) 0)) he'
  have h4 := ((eval_toSimplex (BarTautological.arrowOf 4)).symm.trans this).trans (eval_toSimplex g)
  rw [cellScalar_arrowOf, h6] at h4
  exact absurd h4 (by decide)

/-- Among the endomorphisms of the one object the value of doubling at the cell of `3` is `6`
alone. -/
theorem isEdgeValue_doubling_iff (r : ℕ) :
    classifyingSegalSpace.IsEdgeValue tautMap doubling threeCell unitObj (cellEdge r) ↔ r = 6 := by
  refine ⟨?_, fun h => h ▸ isEdgeValue_doubling⟩
  rintro ⟨g, hs, ht, hg, he⟩
  have h6 := (isLoopValue_point_iff g hs ht).1 hg
  have he' := he.trans ((yonedaEquiv_homVertexEquiv_symm barCells 1 _).trans
    ((congrArg (diagramVertexEquiv barCells 1)
      (discreteVertexMap_app_zero _ g)).trans (Equiv.apply_symm_apply _ _)))
  have := congrArg (fun t : barCells _⦋1⦌ => boxSubmonoid.eval (fun _ => 0) (fun _ => Fin.last _)
    ((show Fin 1 → boxSubmonoid ℕ (fun _ => ⦋1⦌) from t) 0)) he'
  have hr := ((eval_toSimplex (BarTautological.arrowOf r)).symm.trans this).trans (eval_toSimplex g)
  rwa [cellScalar_arrowOf, h6] at hr

end InfinityCat.ClassifyingArrowsSanity
