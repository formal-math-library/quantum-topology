import Canon.HigherFusion.Ribbon.Proofs.ColumnLevels
import Canon.Lemmas.HigherCat.UnderlyingSegalNUple
import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.HigherFusion.Ribbon.DirectionLevels

/-!
# The comparisons of the two products of the space of tangles

Let the space of tangles map by weak equivalences of all levels to a triple Segal space `Y`.  Then
the framed tangles receive a functor from the truncation of `Y` with the words and classes of the
vertices, arrows and edges, and isomorphisms of words at vertices give comparisons of the two
products along it as soon as their equations hold at vertices.

## Main definitions

* `HigherFusion.Ribbon.tensorMap`, `HigherFusion.Ribbon.stackMap`: the maps of the levels.
* `HigherFusion.Ribbon.InterchangeAtVertex`, `HigherFusion.Ribbon.ColumnProducts`: the data at
  vertices.

## Main results

* `HigherFusion.Ribbon.exists_presented`: the functor to framed tangles.
* `HigherFusion.Ribbon.ColumnProducts.nonempty_alongComparisons`: the comparisons along it.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat

noncomputable section

namespace HigherFusion.Ribbon

/-- A one-fold simplicial space is that of its slice, naturally. -/
def sliceUnit : (Functor.whiskeringLeft _ _ SSet.{0}).obj (sliceFunctor 0 (zeroIndex 1)).op ⋙
    NUpleSimplicialSpace.ofSimplicial ≅ 𝟭 (NUpleSimplicialSpace.{0} 1) :=
  NatIso.ofComponents (fun X => NUpleSimplicialSpace.ofSimplicialSliceIso X (zeroIndex 1))
    fun f => by
      ext K : 2
      exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans
        ((f.naturality _).symm.trans (congrArg (· ≫ _) (Category.comp_id _).symm))

variable {Y : NUpleSimplicialSpace.{0} (2 + 1)} (i : OrientedTang ⟶ Y)

/-- The maps of the levels in the first direction. -/
def tensorMap (b : SimplexCategory) :
    tensorLevels b ⋙ NUpleSimplicialSpace.ofSimplicial ⟶ firstDirection Y b :=
  (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft _ sliceUnit.hom ≫
    (Functor.rightUnitor _).hom ≫ Functor.whiskerRight (NUpleSimplicialSpace.curryMap i)
      ((Functor.whiskeringLeft _ _ _).obj
        ((Functor.curry.obj ((prodOpEquiv SimplexCategory).inverse ⋙ (consFunctor 1).op)).obj
          (op b)))

/-- The maps of the levels in the second direction. -/
def stackMap (a : SimplexCategory) :
    stackLevels a ⋙ NUpleSimplicialSpace.ofSimplicial ⟶ secondDirection Y a :=
  (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft _ sliceUnit.hom ≫
    (Functor.rightUnitor _).hom ≫
      NUpleSimplicialSpace.curryMap ((NUpleSimplicialSpace.curryMap i).app (op a))

/-- The maps of the levels in the first direction are weak equivalences. -/
theorem isWeakEquivalence_tensorMap (hi : ∀ K, IsWeakEquivalence (i.app K)) (b : SimplexCategory)
    (n : SimplexCategoryᵒᵖ) (K : (Fin 1 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (((tensorMap i b).app n).app K) :=
  (isWeakEquivalence_of_isIso (𝟙 _)).comp
    ((isWeakEquivalence_of_isIso ((sliceUnit.app ((firstDirection OrientedTang b).obj n)).hom.app
      K)).comp ((isWeakEquivalence_of_isIso (𝟙 _)).comp (hi _)))

/-- The maps of the levels in the second direction are weak equivalences. -/
theorem isWeakEquivalence_stackMap (hi : ∀ K, IsWeakEquivalence (i.app K)) (a : SimplexCategory)
    (n : SimplexCategoryᵒᵖ) (K : (Fin 1 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (((stackMap i a).app n).app K) :=
  isWeakEquivalence_tensorMap i hi n.unop (op a) K

/-- The levels in the first direction of a triple Segal space are Segal spaces. -/
theorem isSegalSpace_firstDirection (hY : IsNFoldSegal Y) (b : SimplexCategory)
    (n : SimplexCategoryᵒᵖ) : IsSegalSpace ((firstDirection Y b).obj n).zeroSlice :=
  ((hY.curry_obj n.unop).curry_obj b).1.isSegalSpace_curry_comp_evaluation _

/-- The levels in the second direction of a triple Segal space are Segal spaces. -/
theorem isSegalSpace_secondDirection (hY : IsNFoldSegal Y) (a : SimplexCategory)
    (n : SimplexCategoryᵒᵖ) : IsSegalSpace ((secondDirection Y a).obj n).zeroSlice :=
  ((hY.curry_obj a).curry_obj n.unop).1.isSegalSpace_curry_comp_evaluation _

/-- **The functor to framed tangles**: the truncation is read as the classes of tangles. -/
theorem exists_presented (hi : ∀ K, IsWeakEquivalence (i.app K)) (hY : IsNFoldSegal Y) :
    ∃ G : BraidedTruncation Y ⥤ TangleB.FT,
      Nonempty (Presented (tensorMap i ⦋1⦌) tensorData G) := by
  obtain ⟨G, e, he, hp⟩ := tensorData.exists_functor
    ((tensorMap i ⦋1⦌).app (op ⦋1⦌)) (isWeakEquivalence_tensorMap i hi _ _)
    (fun _ => hY.1.kanComplex_obj 0 _) (isSegalSpace_firstDirection hY _ _)
  exact ⟨G, ⟨⟨e, he, hp⟩⟩⟩

/-- The selections of the two directions commute. -/
theorem reindex_select_comm {a a' b b' n : SimplexCategory} {l : ℕ} (g : a' ⟶ a) (h : b' ⟶ b)
    (σ : OrientedTangSimplex (columnLevel a b n) l) :
    (σ.reindex (secondSelect h a n)).reindex (firstSelect g b' n) =
      (σ.reindex (firstSelect g b n)).reindex (secondSelect h a' n) := by
  refine (OrientedTangSimplex.reindex_comp _ _ σ).trans
    (Eq.trans ?_ (OrientedTangSimplex.reindex_comp _ _ σ).symm)
  congr 1
  funext j
  fin_cases j <;> rfl

/-- The interchange at a vertex of two by two intervals: the isomorphisms at its rows and
columns. -/
def InterchangeAtVertex (ψ : VertexProduct tensorData) (χ : VertexProduct stackData)
    (x : OrientedTangSimplex (columnLevel ⦋2⦌ ⦋2⦌ ⦋0⦌) 0) : Prop :=
  let row : Fin 3 → OrientedTangSimplex (columnLevel ⦋2⦌ ⦋1⦌ ⦋0⦌) 0 := fun k =>
    x.reindex (secondSelect (SimplexCategory.δ k) ⦋2⦌ ⦋0⦌)
  let column : Fin 3 → OrientedTangSimplex (columnLevel ⦋1⦌ ⦋2⦌ ⦋0⦌) 0 := fun k =>
    x.reindex (firstSelect (SimplexCategory.δ k) ⦋2⦌ ⦋0⦌)
  let edge : Fin 3 → Fin 3 → OrientedTangSimplex (columnLevel ⦋1⦌ ⦋1⦌ ⦋0⦌) 0 := fun k l =>
    tensorFace k (row l)
  ((ψ.at (row 2) (xa := edge 2 2) (xb := edge 0 2) (xc := edge 1 2) rfl rfl rfl).hom ⊗ₘ
        (ψ.at (row 0) (xa := edge 2 0) (xb := edge 0 0) (xc := edge 1 0) rfl rfl rfl).hom) ≫
      (χ.at (column 1) (xa := edge 1 2) (xb := edge 1 0) (xc := stackFace 1 (column 1))
        (reindex_select_comm _ _ x).symm (reindex_select_comm _ _ x).symm rfl).hom =
    tensorμ (endWord (edge 2 2)) (endWord (edge 0 2)) (endWord (edge 2 0)) (endWord (edge 0 0)) ≫
      ((χ.at (column 2) (xa := edge 2 2) (xb := edge 2 0) (xc := edge 2 1)
          (reindex_select_comm _ _ x).symm (reindex_select_comm _ _ x).symm
          (reindex_select_comm _ _ x).symm).hom ⊗ₘ
        (χ.at (column 0) (xa := edge 0 2) (xb := edge 0 0) (xc := edge 0 1)
          (reindex_select_comm _ _ x).symm (reindex_select_comm _ _ x).symm
          (reindex_select_comm _ _ x).symm).hom) ≫
      (ψ.at (row 1) (xa := edge 2 1) (xb := edge 0 1) (xc := stackFace 1 (column 1)) rfl rfl
        (reindex_select_comm _ _ x)).hom

/-- **The products at vertices**, with their equations there. -/
structure ColumnProducts where
  /-- The tensor product. -/
  tensor : VertexProduct tensorData
  /-- Its unit. -/
  tensorUnit : VertexUnit tensorData
  /-- The product of stacking. -/
  stack : VertexProduct stackData
  /-- Its unit. -/
  stackUnit : VertexUnit stackData
  /-- The associator. -/
  associator_eq : ∀ x, tensor.AssociatorAt x
  /-- The left unit law. -/
  leftUnitor_eq : ∀ x, tensor.LeftUnitorAt tensorUnit x
  /-- The left unit law of stacking. -/
  stackLeftUnitor_eq : ∀ x, stack.LeftUnitorAt stackUnit x
  /-- The right unit law of stacking. -/
  stackRightUnitor_eq : ∀ x, stack.RightUnitorAt stackUnit x
  /-- The interchange. -/
  interchange_eq : ∀ x, InterchangeAtVertex tensor stack x

variable {i}

/-- **The comparisons of the two products**, from their data at vertices. -/
theorem ColumnProducts.nonempty_alongComparisons (hi : ∀ K, IsWeakEquivalence (i.app K))
    (hY : IsNFoldSegal Y) {G : BraidedTruncation Y ⥤ TangleB.FT}
    (R : Presented (tensorMap i ⦋1⦌) tensorData G) (V : ColumnProducts) :
    Nonempty (AlongComparisons G) := by
  have : ∀ n K, SSet.KanComplex (((firstDirection Y ⦋1⦌).obj n).obj K) :=
    fun _ _ => hY.1.kanComplex_obj 0 _
  have : ∀ n K, SSet.KanComplex (((secondDirection Y ⦋1⦌).obj n).obj K) :=
    fun _ _ => hY.1.kanComplex_obj 0 _
  let S : Presented (stackMap i ⦋1⦌) stackData G :=
    ⟨R.reading, R.map_arrowMor, R.map_pathMor⟩
  have h₁ := isWeakEquivalence_tensorMap i hi ⦋1⦌
  have h₂ := isWeakEquivalence_stackMap i hi ⦋1⦌
  have s₁ := isSegalSpace_firstDirection hY ⦋1⦌
  have s₂ := isSegalSpace_secondDirection hY ⦋1⦌
  obtain ⟨τ, hτ⟩ := R.exists_productAlong h₁ s₁ V.tensor
  obtain ⟨ε, hε⟩ := R.exists_unitAlong h₁ s₁ V.tensorUnit
  obtain ⟨υ, hυ⟩ := S.exists_productAlong h₂ s₂ V.stack
  obtain ⟨ζ, hζ⟩ := S.exists_unitAlong h₂ s₂ V.stackUnit
  refine ⟨{
    tensorIso := τ
    unitIso := ε
    stackIso := υ
    stackUnitIso := ζ
    associator_eq := R.isAssociator hτ h₁ V.associator_eq
    leftUnitor_eq := R.isLeftUnitor hτ hε h₁ V.leftUnitor_eq
    stackLeftUnitor_eq := S.isLeftUnitor hυ hζ h₂ V.stackLeftUnitor_eq
    stackRightUnitor_eq := S.isRightUnitor hυ hζ h₂ V.stackRightUnitor_eq
    interchange_eq := isInterchangeAlong_of_iso τ υ fun t => ?_ }⟩
  have : ∀ K, SSet.KanComplex (((firstDirection Y ⦋2⦌).obj (op ⦋2⦌)).obj K) :=
    fun _ => hY.1.kanComplex_obj 0 _
  obtain ⟨x, hx⟩ := exists_obj_iso ((tensorMap i ⦋2⦌).app (op ⦋2⦌))
    (isWeakEquivalence_tensorMap i hi _ _) t
  let row := fun k => map_imageObj (stackMap i ⦋2⦌) (faceOp k) x
  let column := fun k => map_imageObj (tensorMap i ⦋2⦌) (faceOp k) x
  have edge := fun k l => (congrArg (hoCat.map ((firstDirection Y ⦋1⦌).δ k)).obj (row l)).trans
    (map_imageObj (tensorMap i ⦋1⦌) (faceOp k) _)
  have corner := (congrArg (hoCat.map ((secondDirection Y ⦋1⦌).δ 1)).obj (column 1)).trans
    (map_imageObj (stackMap i ⦋1⦌) (faceOp 1) _)
  exact ⟨_, hx, interchange_of_squares (gx := (R.value corner).hom)
    (R.at_image hτ (row 2) _ _ _ (edge 2 2) (edge 0 2) (edge 1 2))
    (R.at_image hτ (row 0) _ _ _ (edge 2 0) (edge 0 0) (edge 1 0))
    (S.at_image hυ (column 1) _ _ _ (edge 1 2) (edge 1 0) corner)
    (S.at_image hυ (column 2) _ _ _ (edge 2 2) (edge 2 0) (edge 2 1))
    (S.at_image hυ (column 0) _ _ _ (edge 0 2) (edge 0 0) (edge 0 1))
    (R.at_image hτ (row 1) _ _ _ (edge 2 1) (edge 0 1) corner)
    (V.interchange_eq x)⟩

end HigherFusion.Ribbon

end
