import Canon.HigherFusion.Ribbon.Proofs.LevelVertices
import Canon.HigherFusion.Ribbon.Truncation
import Canon.Lemmas.HigherFusion.Ribbon.DirectionLevels

/-!
# Values with given colours of the squares

In a connected triple Segal space every family of objects of the truncation fills a rectangle:
chains with given steps exist in both directions.  The comparison of a ribbon category is
surjective on components at every cell, so some value on the cell shows any family in its
squares, up to isomorphism.

## Main results

* `HigherFusion.IsSegalObject.exists_obj_steps`: chains with given steps.
* `HigherFusion.exists_level_squares`: rectangles with given squares.
* `HigherFusion.RotatedPictureExtension.exists_value_squares`: values with given squares.
-/

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace HigherFusion

section Chains

variable {X : SimplicialObject (NUpleSimplicialSpace.{0} (0 + 1))} (hX : IsSegalObject X)

include hX

/-- There are chains of every length with given steps, up to isomorphism. -/
theorem IsSegalObject.exists_obj_steps : ∀ n (w : Fin n → hoCat (X.obj (op ⦋1⦌))),
    ∃ W : hoCat (X.obj (op ⦋n⦌)), ∀ r : Fin n, Nonempty
      ((chainOperator X (intervalOp (n := ⦋n⦌) (Fin.castSucc_le_succ r))).obj W ≅ w r)
  | 0, _ => by
    obtain ⟨p⟩ := hX.nonempty_zero
    exact ⟨p, fun r => r.elim0⟩
  | n + 1, w => by
    obtain ⟨W, hW⟩ := IsSegalObject.exists_obj_steps n (w ∘ Fin.castSucc)
    obtain ⟨V, ⟨e⟩⟩ := (hX.isEquivalence_split n 1).essSurj.mem_essImage (W, w (Fin.last n))
    refine ⟨V, Fin.lastCases ?_ fun r => ?_⟩
    · refine ⟨eqToIso ?_ ≪≫ (CategoryTheory.Prod.snd _ _).mapIso e⟩
      exact congrArg (fun f => (chainOperator X f).obj V) (hom_ext_vertices fun x => by
        fin_cases x
        · exact Fin.ext (zero_add n).symm
        · exact Fin.ext (add_comm 1 n).symm)
    · obtain ⟨i⟩ := hW r
      refine ⟨eqToIso ?_ ≪≫ (chainOperator X (intervalOp (n := ⦋n⦌)
        (Fin.castSucc_le_succ r))).mapIso ((CategoryTheory.Prod.fst _ _).mapIso e) ≪≫ i⟩
      exact Functor.congr_obj ((congrArg (chainOperator X) (hom_ext_vertices fun x => by
        fin_cases x <;> rfl)).trans (chainOperator_comp _ _)) V

end Chains

variable {Y : NUpleSimplicialSpace.{0} (2 + 1)} (hY : IsNFoldSegal Y) (hc : IsJConnected 1 Y)

include hY hc

/-- **Every family of objects fills a rectangle.** -/
theorem exists_level_squares (a b : SimplexCategory)
    (w : Fin a.len → Fin b.len → BraidedTruncation Y) :
    ∃ L : hoCat ((firstDirection Y b).obj (op a)), ∀ (r : Fin a.len) (s : Fin b.len), Nonempty
      ((levelCellFunctor Y (Fin.castSucc_le_succ r) (Fin.castSucc_le_succ s)).obj L ≅ w r s) := by
  choose V hV using fun r => (isSegalObject_secondDirection hY hc).exists_obj_steps b.len (w r)
  obtain ⟨L, hL⟩ := (isSegalObject_firstDirection hY hc b).exists_obj_steps a.len V
  refine ⟨L, fun r s => ?_⟩
  obtain ⟨i⟩ := hL r
  obtain ⟨j⟩ := hV r s
  exact ⟨eqToIso (Functor.congr_obj (hoCat.map_comp _ _) L) ≪≫
    (chainOperator (secondDirection Y ⦋1⦌) (intervalOp (n := b)
      (Fin.castSucc_le_succ s))).mapIso i ≪≫ j⟩

omit hc in
/-- Every object of the level at a position is, up to a path, that of a vertex of the level of
the multi-index, seen through a map onto the components of the latter. -/
theorem exists_levelVertex_iso (k : Fin 3 → SimplexCategory) (t : Fin ((k 2).len + 1))
    {K : SSet.{0}} {f : K ⟶ Y.obj (op k)} (hf : Function.Surjective (SSet.mapπ₀ f))
    (L : hoCat ((firstDirection Y (k 1)).obj (op (k 0)))) :
    ∃ x : K _⦋0⦌, Nonempty (levelVertex Y k t (f.app (op ⦋0⦌) x) ≅ L) := by
  let ρ : k ⟶ levelIndex (k 0) (k 1) ⦋0⦌ := fun i =>
    Fin.cases (motive := fun i => k i ⟶ levelIndex (k 0) (k 1) ⦋0⦌ i) (𝟙 _)
      (Fin.cases (motive := fun i => k i.succ ⟶ levelIndex (k 0) (k 1) ⦋0⦌ i.succ) (𝟙 _)
        (Fin.cases (motive := fun i => k i.succ.succ ⟶ levelIndex (k 0) (k 1) ⦋0⦌ i.succ.succ)
          (SimplexCategory.const (k 2) ⦋0⦌ 0) fun i => i.elim0)) i
  let θ := levelOperator k (SimplexCategory.const ⦋0⦌ (k 2) t)
  have hρ : Y.map ρ.op ≫ Y.map θ.op = 𝟙 _ := by
    rw [← Y.map_comp, ← op_comp]
    exact (congrArg (fun u => Y.map (Quiver.Hom.op u)) (funext (Fin.cases
      (Category.id_comp (𝟙 (k 0)))
      (Fin.cases (Category.id_comp (𝟙 (k 1))) (Fin.cases (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)
        fun i => i.elim0))) : θ ≫ ρ = 𝟙 _)).trans (Y.map_id _)
  let Z := (firstDirection Y (k 1)).obj (op (k 0))
  have : SSet.KanComplex (Z.zeroSlice _⦋0⦌) :=
    ((hY.curry_obj (k 0)).curry_obj (k 1)).1.kanComplex_obj 0 _
  obtain ⟨d, hd⟩ := hf (SSet.π₀.mk ((Y.map ρ.op).app (op ⦋0⦌) (Z.objZero L.as)))
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective d
  have h : SSet.π₀.mk ((Y.map θ.op).app (op ⦋0⦌) (f.app (op ⦋0⦌) x)) =
      SSet.π₀.mk (X := Z.zeroSlice _⦋0⦌) (Z.objZero L.as) := by
    have h' := congrArg (SSet.mapπ₀ (Y.map θ.op)) hd
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h'
    exact h'.trans (congrArg SSet.π₀.mk (congrArg (fun g => g.app (op ⦋0⦌) (Z.objZero L.as)) hρ))
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq (Z.zeroSlice _⦋0⦌) h
  exact ⟨x, ⟨Ribbon.pathAtIso e ≪≫ eqToIso (congrArg hoCat.mk (Ribbon.objAt_objZero L.as))⟩⟩

omit hY hc in
/-- **Some value on a cell shows given objects in the squares at a position.** -/
theorem RotatedPictureExtension.exists_value_squares (C : RotatedPictureExtension) (J : BoxCell)
    (t : Fin ((BoxCell.toIndex.obj J 2).len + 1))
    (w : Fin (BoxCell.toIndex.obj J 0).len → Fin (BoxCell.toIndex.obj J 1).len →
      BraidedTruncation C.Y) :
    ∃ a : (C.G.obj (op (BoxCell.toPicture.obj J))) _⦋0⦌, ∀ r s, Nonempty
      (squareAt C.Y (BoxCell.toIndex.obj J) t (C.comparisonFamily.pointAt (op J) a) r s ≅
        w r s) := by
  have hY := C.isPresentation.1
  obtain ⟨L, hL⟩ := exists_level_squares hY C.isPresentation.2.1
    (BoxCell.toIndex.obj J 0) (BoxCell.toIndex.obj J 1) w
  obtain ⟨a, ⟨i⟩⟩ := exists_levelVertex_iso hY (BoxCell.toIndex.obj J) t
    (C.isWeakEquivalence_comparison (op J)).bijective_mapπ₀.2 L
  refine ⟨a, fun r s => ?_⟩
  have h : (coherentNat.component C.comparison (op J)).app (op ⦋0⦌) a =
      C.comparisonFamily.pointAt (op J) a := by
    refine congrArg (fun z => (C.comparison.1 0 (ComposableArrows.mk₀ (op J))).app (op ⦋0⦌) z) ?_
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change a = (SSet.const (X := Δ[0]) a).app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 _))
      simp
    · exact SSet.stdSimplex.obj₀Equiv.injective (Fin.ext (by omega))
    · exact SSet.stdSimplex.obj₀Equiv.injective (Fin.ext (by omega))
  rw [h] at i
  obtain ⟨j⟩ := hL r s
  exact ⟨(levelCellFunctor C.Y (Fin.castSucc_le_succ r) (Fin.castSucc_le_succ s)).mapIso i ≪≫ j⟩

end HigherFusion

end
