import Canon.HigherFusion.Ribbon.Proofs.ReadingValues
import Canon.Lemmas.HigherFusion.Ribbon.TwistedSections

/-!
# The cell of one point in the map to the grid delooping

At the cell of one point the map to the grid delooping is read in the braided category as the
functor along which it is built: a vertex gives the value of its object of the truncation and a
path the value of the morphism of the path.

## Main results

* `HigherFusion.RotatedPictureExtension.squareValue_readingMap_obj`
* `HigherFusion.RotatedPictureExtension.squareValue_readingMap_hom`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat SSet

noncomputable section

namespace HigherFusion.RotatedPictureExtension

variable (C : RotatedPictureExtension)

/-- The operator that selects the object of the cell of one point, as the two of the
truncation. -/
theorem map_levelOperator_squareBox :
    C.squareObjects ≫ C.truncationSpace.map
        (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op =
      C.Y.map (levelOperator (BoxCell.toIndex.obj (squareBox 0))
        (SimplexCategory.const ⦋0⦌ ((BoxCell.toIndex.obj (squareBox 0)) 2) 0)).op := by
  refine (C.Y.map_comp (eqToHom toIndex_squareBox.symm).op _).symm.trans ?_
  refine congrArg (fun u => C.Y.map (Quiver.Hom.op u)) ?_
  have key : ∀ {k k' : Fin 3 → SimplexCategory} (h : k = k') (i : Fin 3),
      HEq ((eqToHom h : k ⟶ k') i) (𝟙 (k i)) := by
    intro k k' h i
    subst h
    rfl
  refine funext (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)))
  · change 𝟙 ⦋1⦌ ≫ _ = 𝟙 ⦋1⦌
    exact (Category.id_comp _).trans (eq_of_heq (key toIndex_squareBox.symm 0))
  · change 𝟙 ⦋1⦌ ≫ _ = 𝟙 ⦋1⦌
    exact (Category.id_comp _).trans (eq_of_heq (key toIndex_squareBox.symm 1))
  · exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _

/-- The object selected by a vertex at the cell of one point. -/
theorem levelVertex_squareBox (y : (C.Y.obj (op (BoxCell.toIndex.obj (squareBox 0)))) _⦋0⦌) :
    levelVertex C.Y (BoxCell.toIndex.obj (squareBox 0)) 0 y =
      hoCat.mk (X := C.truncationSpace) ((C.squareObjects).app (op ⦋0⦌) y) := by
  refine congrArg hoCat.mk ((Ribbon.objZero_bijective C.truncationSpace).1
    ((Ribbon.objZero_objAt _).trans ?_))
  exact (congrArg (fun u => u.app (op ⦋0⦌) y) C.map_levelOperator_squareBox).symm

variable {E : Type} [SmallCategory E] [MonoidalCategory E] [BraidedCategory E]
  {G : BraidedTruncation C.Y ⥤ E} (A : AlongComparisons G) (hY : IsNFoldSegal C.Y)
  (hc : IsJConnected 1 C.Y)

/-- **A vertex is read as the value of its object.** -/
theorem squareValue_readingMap_obj
    (y : (C.Y.obj (op (BoxCell.toIndex.obj (squareBox 0)))) _⦋0⦌) :
    (squareValue E).obj (ComposableArrows.left (C := (cellGroupoids E).obj (op (squareBox 0)))
        (((readingMap A hY hc).app (op (BoxCell.toIndex.obj (squareBox 0)))).app (op ⦋0⦌) y)) =
      G.obj (hoCat.mk ((C.squareObjects).app (op ⦋0⦌) y)) := by
  refine (congrArg (Grid.value (E := E) (Fin.zero_le (1 : Fin 2)) (Fin.zero_le (1 : Fin 2))).obj
    (readingMap_obj A hY hc (BoxCell.toIndex.obj (squareBox 0)) y 0)).trans ?_
  exact (Functor.congr_obj (levelReading_value A (A.isAssociator_stackIso hY hc)) _).trans
    (congrArg G.obj (C.levelVertex_squareBox y))

/-- **A path is read as the value of its morphism.** -/
theorem squareValue_readingMap_hom
    (q : Δ[1] ⟶ C.Y.obj (op (BoxCell.toIndex.obj (squareBox 0))))
    {x y : (C.Y.obj (op (BoxCell.toIndex.obj (squareBox 0)))) _⦋0⦌}
    (h₀ : intervalVertex 0 ≫ q = SSet.const x) (h₁ : intervalVertex 1 ≫ q = SSet.const y)
    (p : Δ[1] ⟶ C.truncationSpace.zeroSlice _⦋0⦌)
    (hp : p = q ≫ C.squareObjects ≫ C.truncationSpace.map
      (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op)
    (p₀ : intervalVertex 0 ≫ p =
      SSet.const (C.truncationSpace.objZero ((C.squareObjects).app (op ⦋0⦌) x)))
    (p₁ : intervalVertex 1 ≫ p =
      SSet.const (C.truncationSpace.objZero ((C.squareObjects).app (op ⦋0⦌) y))) :
    HEq ((squareValue E).map (ComposableArrows.hom (C := (cellGroupoids E).obj (op (squareBox 0)))
        (SSet.yonedaEquiv (q ≫
          (readingMap A hY hc).app (op (BoxCell.toIndex.obj (squareBox 0)))))))
      (G.map (hoCat.homOfPath p p₀ p₁)) := by
  let k := BoxCell.toIndex.obj (squareBox 0)
  let g : Edge x y := Edge.mk (SSet.yonedaEquiv q)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, ← intervalVertex, h₀,
      SSet.yonedaEquiv_const])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, ← intervalVertex, h₁,
      SSet.yonedaEquiv_const])
  have key : ∀ (F : ComposableArrows (Core (Fin 1 ⥤ Grid E ⦋1⦌ ⦋1⦌)) 1)
      {u v : Grid E ⦋1⦌ ⦋1⦌} (f : u ⟶ v), F.left.of.obj 0 = u → F.right.of.obj 0 = v →
      HEq (F.hom.iso.hom.app 0) f →
      HEq ((squareValue E).map F.hom)
        ((Grid.value (Fin.zero_le (1 : Fin 2)) (Fin.zero_le (1 : Fin 2))).map f) := by
    intro F u v f hu hv h
    subst hu hv
    exact heq_of_eq (congrArg
      (Grid.value (E := E) (Fin.zero_le (1 : Fin 2)) (Fin.zero_le (1 : Fin 2))).map (eq_of_heq h))
  have he : SSet.yonedaEquiv (q ≫ (readingMap A hY hc).app (op k)) =
      ((readingMap A hY hc).app (op k)).app (op ⦋1⦌) g.edge := SSet.yonedaEquiv_comp _ _
  rw [he]
  have hx : ∀ (z w : (C.Y.obj (op k)) _⦋0⦌) (f : Edge z w),
      (ComposableArrows.left (C := Core (Fin 1 ⥤ Grid E ⦋1⦌ ⦋1⦌))
        (((readingMap A hY hc).app (op k)).app (op ⦋1⦌) f.edge)).of.obj 0 =
          (levelReading ⦋1⦌ ⦋1⦌ A (A.isAssociator_stackIso hY hc)).obj (levelVertex C.Y k 0 z) ∧
      (ComposableArrows.right (C := Core (Fin 1 ⥤ Grid E ⦋1⦌ ⦋1⦌))
        (((readingMap A hY hc).app (op k)).app (op ⦋1⦌) f.edge)).of.obj 0 =
          (levelReading ⦋1⦌ ⦋1⦌ A (A.isAssociator_stackIso hY hc)).obj (levelVertex C.Y k 0 w) := by
    intro z w f
    let Φ := (readingMap A hY hc).app (op k)
    exact ⟨(congrArg (fun F : ComposableArrows (Core (Fin 1 ⥤ Grid E ⦋1⦌ ⦋1⦌)) 0 => F.left.of.obj 0)
        (f.map Φ).src_eq).trans (readingMap_obj A hY hc k z 0),
      (congrArg (fun F : ComposableArrows (Core (Fin 1 ⥤ Grid E ⦋1⦌ ⦋1⦌)) 0 => F.left.of.obj 0)
        (f.map Φ).tgt_eq).trans (readingMap_obj A hY hc k w 0)⟩
  refine (key _ _ (hx x y g).1 (hx x y g).2 (readingMap_hom A hY hc k g 0)).trans ?_
  refine (Functor.hcongr_hom (levelReading_value A (A.isAssociator_stackIso hY hc)) _).trans ?_
  have hc' : ∀ {a b a' b' : C.truncationSpace.Obj} (ha : a = a') (hb : b = b')
      {r r' : Δ[1] ⟶ C.truncationSpace.zeroSlice _⦋0⦌} (_ : r = r') (r₀ r₁) (r₀' r₁'),
      HEq (G.map (hoCat.homOfPath (x := a) (y := b) r r₀ r₁))
        (G.map (hoCat.homOfPath (x := a') (y := b') r' r₀' r₁')) := by
    intro a b a' b' ha hb r r' hr r₀ r₁ r₀' r₁'
    subst ha hb hr
    rfl
  refine hc' (congrArg (fun z : hoCat C.truncationSpace => z.as) (C.levelVertex_squareBox x))
    (congrArg (fun z : hoCat C.truncationSpace => z.as) (C.levelVertex_squareBox y)) ?_ _ _ p₀ p₁
  rw [hp, C.map_levelOperator_squareBox]
  refine SSet.yonedaEquiv.injective (Eq.trans ?_ (SSet.yonedaEquiv_comp _ _).symm)
  exact Equiv.apply_symm_apply _ _

end HigherFusion.RotatedPictureExtension

end
