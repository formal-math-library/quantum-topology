import Canon.HigherFusion.GappedBoundary.DiscLoop
import Canon.HigherFusion.GappedBoundary.FramedCircle.Sanity
import Canon.Lemmas.HigherCat.HoCatSegalSpace
import Canon.Lemmas.HigherCat.PathArrow

/-!
# Tests for the disc as a 1-morphism of the bordisms of dimensions one to three

* The cell under it is the disc: it contains the lowest point, framed by the plane.
* Its target is the bounding circle, as an object, paths included.
* Its source has no points and, as an object, is equivalent to the unit, the image of the
  identity of the empty 0-manifold.
-/

namespace HigherFusion.DiscLoopSanity

open CategoryTheory Simplicial Opposite Bundle MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace HigherBord

noncomputable section

universe u

/-- The cell under the 1-morphism is the disc. -/
theorem toCell_boundingDiscLoop :
    (iteratedLooping.toCell 1 ((framedBordThree.{u}).obj (1 : ℕ))
        (gammaBase framedBordThree.{u} emptyBordBase (1 : ℕ)) loopArrowLevel).app (op ⦋0⦌)
        boundingDiscLoop = ULift.up discVertex :=
  toCell_loopCellOfEmptyEnds _ _

/-- The disc fills the circle: it contains the point over the centre at the lowest height, with
the vector along `x` there sent to the first coordinate vector. -/
theorem discVertex_fills :
    ∃ z ∈ discVertex.1.2 0, z.1.1.2.1 = ![1 / 2, -1 / 2, 1 / 2] ∧
      z.2 = ⟨PUnit.unit, WithLp.toLp 2 ![1, 0, 0]⟩ := by
  obtain ⟨z, hz, h1, -, h2⟩ := FramedCircleSanity.boundingDisc_fills
  refine ⟨z, ⟨hz, fun i => ?_⟩, h1, h2⟩
  rw [h1]
  fin_cases i
  · exact ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
  · exact ⟨show (-2 : ℝ) < -1 / 2 by norm_num, show (-1 / 2 : ℝ) < 1 by norm_num⟩
  · exact ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩

/-- The operator that selects the end `j` of a 1-morphism. -/
def endOf (j : Fin 2) : zeroIndex 2 ⟶ loopArrowLevel :=
  Fin.cases (motive := fun i => zeroIndex 2 i ⟶ loopArrowLevel i)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) (Fin.cases (𝟙 ⦋0⦌) fun i => i.elim0)

/-- An operator of multi-indices moves an arrow with paths from its ends to a base object to the
moved arrow with the moved paths. -/
theorem homSpace_map_mk {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1)) (x : X.Obj)
    {k k' : Fin n → SimplexCategory} (ψ : k' ⟶ k) (a : ((X.curry _⦋1⦌).obj (op k)) _⦋0⦌)
    (a' : ((X.curry _⦋1⦌).obj (op k')) _⦋0⦌) (p₀ p₁ : Δ[1] ⟶ (X.curry _⦋0⦌).obj (op k))
    (q₀ q₁ : Δ[1] ⟶ (X.curry _⦋0⦌).obj (op k')) (h₀ h₁ h₀' h₁')
    (ha : ((X.curry _⦋1⦌).map ψ.op).app (op ⦋0⦌) a = a')
    (hp₀ : p₀ ≫ (X.curry _⦋0⦌).map ψ.op = q₀) (hp₁ : p₁ ≫ (X.curry _⦋0⦌).map ψ.op = q₁) :
    ((X.homSpace x x).map ψ.op).app (op ⦋0⦌)
        (SSet.yonedaEquiv (hoPullback.mk (SSet.const a) (𝟙 Δ[0])
          (pathSpace.ofHom (lift p₀ p₁)) h₀ h₁)) =
      SSet.yonedaEquiv (hoPullback.mk (SSet.const a') (𝟙 Δ[0])
        (pathSpace.ofHom (lift q₀ q₁)) h₀' h₁') := by
  subst ha hp₀ hp₁
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hoPullback.map_fst _ _ _
      (NatTrans.naturality _ ψ.op).symm (NatTrans.naturality _ ψ.op).symm)).trans
        ((hoPullback.mk_fst_assoc _ _ _ _ _ _).trans
          ((SSet.const_comp _ _).trans (hoPullback.mk_fst _ _ _ _ _).symm)))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hoPullback.map_path _ _ _
      (NatTrans.naturality _ ψ.op).symm (NatTrans.naturality _ ψ.op).symm)).trans
        ((hoPullback.mk_path_assoc _ _ _ _ _ _).trans ?_))
    refine Eq.trans ?_ (hoPullback.mk_path _ _ _ _ _).symm
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_right]
    simp only [pathSpace.ofHom, MonoidalClosed.uncurry_curry]
    refine (Category.assoc _ _ _).trans ?_
    congr 1

/-- The face `1` of the disc, read on its level `(1, 1, 0)`, is the bounding circle. -/
theorem face_discVertex :
    (((PBordFrGamma 3 3).obj (1 : ℕ)).map
      ((consFunctor 2).map ((𝟙 ⦋1⦌, endOf 1) : (⦋1⦌, zeroIndex 2) ⟶ (⦋1⦌, loopArrowLevel))).op).app
        (op ⦋0⦌) discVertex = boundingCircle := by
  refine Eq.trans ?_ FramedCircleSanity.boundingDisc_target
  refine Eq.trans (congrArg (fun t => t.app (op ⦋0⦌) boundingDisc)
    (((PBordFrGamma 3 3).obj (1 : ℕ)).map_comp discLevelHom.op
      ((consFunctor 2).map ((𝟙 ⦋1⦌, endOf 1) :
        (⦋1⦌, zeroIndex 2) ⟶ (⦋1⦌, loopArrowLevel))).op).symm) ?_
  refine congrArg (fun g => (((PBordFrGamma 3 3).obj (1 : ℕ)).map g).app (op ⦋0⦌) boundingDisc) ?_
  refine Quiver.Hom.unop_inj (funext fun i => ?_)
  fin_cases i <;> rfl

/-- The path from an end of the disc moves to the path from the same end of the circle. -/
theorem emptyFacePath_comp_map (j : Fin 2) :
    emptyFacePath.{u} (faceAt j discVertex).1.1 ≫
        (((framedBordThree.{u}).obj (1 : ℕ)).curry _⦋0⦌).map (endOf 1).op =
      emptyEndPath
        ((((PBordFrGamma 3 3).obj (1 : ℕ)).map (endHom j).op).app (op ⦋0⦌) boundingCircle).1.1 := by
  refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans ?_)
  rw [emptyFacePath, emptyEndPath, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    ← face_discVertex]
  refine congrArg ULift.up (Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun β => ?_)))
  · fin_cases i <;> rfl
  · exact Set.empty_inter _

/-- The target of the 1-morphism is the bounding circle as an object: the same cell with the same
paths to the empty manifold. -/
theorem target_boundingDiscLoop :
    (((framedBordLoop.{u}).obj (1 : ℕ)).map (endOf 1).op).app (op ⦋0⦌) boundingDiscLoop.{u} =
      boundingCircleLoop := by
  refine homSpace_map_mk ((framedBordThree.{u}).obj (1 : ℕ)) _ (endOf 1) _ _ _ _ _ _ _ _ _ _
    (congrArg ULift.up face_discVertex) (emptyFacePath_comp_map 0) (emptyFacePath_comp_map 1)

/-- The source of the disc has no points: it is the empty 1-manifold. -/
theorem source_discVertex_eq_empty :
    ((((PBordFrGamma 3 3).obj (1 : ℕ)).map
      ((consFunctor 2).map ((𝟙 ⦋1⦌, endOf 0) : (⦋1⦌, zeroIndex 2) ⟶ (⦋1⦌, loopArrowLevel))).op).app
        (op ⦋0⦌) discVertex).1.2 0 = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 ?_
  rintro z ⟨⟨hz, -⟩, hbox⟩
  refine (Set.eq_empty_iff_forall_notMem.1 FramedCircleSanity.boundingDisc_source) z ⟨hz, ?_⟩
  intro i
  have h := hbox i
  fin_cases i <;> exact h

/-- The 1-morphism fills the circle. -/
theorem boundingDiscLoop_fills :
    ∃ z ∈ ((iteratedLooping.toCell 1 ((framedBordThree.{0}).obj (1 : ℕ))
        (gammaBase framedBordThree.{0} emptyBordBase (1 : ℕ)) loopArrowLevel).app (op ⦋0⦌)
        boundingDiscLoop).down.1.2 0, z.1.1.2.1 = ![1 / 2, -1 / 2, 1 / 2] ∧
      z.2 = ⟨PUnit.unit, WithLp.toLp 2 ![1, 0, 0]⟩ := by
  rw [toCell_boundingDiscLoop]
  exact discVertex_fills

/-- The source face of the 1-morphism has no points. -/
theorem boundingDiscLoop_source_eq_empty :
    ((((PBordFrGamma 3 3).obj (1 : ℕ)).map
      ((consFunctor 2).map ((𝟙 ⦋1⦌, endOf 0) : (⦋1⦌, zeroIndex 2) ⟶ (⦋1⦌, loopArrowLevel))).op).app
        (op ⦋0⦌) ((iteratedLooping.toCell 1 ((framedBordThree.{0}).obj (1 : ℕ))
        (gammaBase framedBordThree.{0} emptyBordBase (1 : ℕ)) loopArrowLevel).app (op ⦋0⦌)
        boundingDiscLoop).down).1.2 0 = ∅ := by
  rw [toCell_boundingDiscLoop]
  exact source_discVertex_eq_empty

/-- The degeneracy followed by either end is the identity of the space of objects. -/
theorem σ_curry_map_const {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1)) (j : Fin 2) :
    X.curry.σ 0 ≫ X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op = 𝟙 _ := by
  rw [SimplicialObject.σ, ← Functor.map_comp, ← op_comp,
    show SimplexCategory.const ⦋0⦌ ⦋1⦌ j ≫ SimplexCategory.σ 0 = 𝟙 _ from Subsingleton.elim _ _,
    op_id, CategoryTheory.Functor.map_id]

/-- An empty 1-manifold, over any intervals, is equivalent to the identity of the empty
0-manifold: contract its intervals, and the rest of its two paths with them. -/
theorem isEquivalentObj_idHom_of_empty
    (p : (((PBordFrGamma 3 3).obj (1 : ℕ)).obj (op arrowLevel)) _⦋0⦌) (h : HasEmptyEnds p)
    (hp : p.1.2 = fun _ => ∅) :
    IsEquivalentObj ((framedBordLoop.{u}).obj (1 : ℕ)) (loopOfEmptyEnds p h)
      (((framedBordThree.{u}).obj (1 : ℕ)).idHom
        (gammaBase framedBordThree.{u} emptyBordBase (1 : ℕ))) := by
  let X := (framedBordThree.{u}).obj (1 : ℕ)
  let e : ((X.curry _⦋1⦌).obj (op (zeroIndex 2))) _⦋1⦌ :=
    ULift.up (PBordStrGamma.emptySimplex (EuclideanSpace ℝ (Fin 3))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3))) 3 1 (K := op arrowLevel) (L := op ⦋1⦌)
      fun i => ((p.1.1 i).spatial fun _ => (0 : Fin 1)).contract ![0, 1])
  let γ : Fin 2 → (Δ[1] ⟶ (X.curry _⦋0⦌).obj (op (zeroIndex 2))) := fun j =>
    emptyEndPath.{u} ((((PBordFrGamma 3 3).obj (1 : ℕ)).map (endHom j).op).app (op ⦋0⦌) p).1.1
  have hγ : ∀ j : Fin 2, SSet.yonedaEquiv.symm e ≫
      (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op (zeroIndex 2)) = γ j := by
    intro j
    refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans ?_)
    simp only [γ, emptyEndPath, Equiv.apply_symm_apply]
    refine congrArg ULift.up (Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun β => ?_)))
    · rfl
    · exact Set.empty_inter _
  let E : Δ[1] ⟶ (X.homSpace (gammaBase framedBordThree.{u} emptyBordBase (1 : ℕ))
      (gammaBase framedBordThree.{u} emptyBordBase (1 : ℕ))).obj (op (zeroIndex 2)) :=
    hoPullback.mk (SSet.yonedaEquiv.symm e) (SSet.stdSimplex.isTerminalObj₀.from Δ[1])
      (MonoidalClosed.curry (intervalMax ≫ lift (γ 0) (γ 1)))
      (by
        rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, pathSpace.incl]
        refine ((comp_lift _ _ _).trans (congrArg₂ lift (hγ 0) (hγ 1))).trans ?_
        exact (((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ lift (γ 0) (γ 1)) lift_const_zero_id_intervalMax)).trans
            (Category.id_comp _)).symm)
      (by
        rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, pathSpace.incl]
        refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ lift (γ 0) (γ 1)) lift_const_one_id_intervalMax).trans
            ((congrArg (· ≫ lift (γ 0) (γ 1))
              (SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from Δ[1])
                (SSet.stdSimplex.obj₀Equiv.symm 1)).symm).trans (Category.assoc _ _ _)))).symm
        exact congrArg (_ ≫ ·) ((comp_lift _ _ _).trans
          (congrArg₂ lift (intervalVertex_one_emptyEndPath _)
            (intervalVertex_one_emptyEndPath _))).symm)
  have ha : intervalVertex 0 ≫ E = SSet.yonedaEquiv.symm (loopOfEmptyEnds p h) := by
    refine Eq.trans ?_ (SSet.yonedaEquiv.symm_apply_apply _).symm
    refine (hoPullback.comp_mk _ _ _ _ _ _).trans (hoPullback.mk_congr _ _ ?_ ?_ ?_)
    · rw [intervalVertex_zero_comp_yonedaEquiv_symm]
      refine congrArg SSet.const (congrArg ULift.up (Subtype.ext (Prod.ext (funext fun i => ?_)
        (hp ▸ funext fun _ => Set.preimage_empty))))
      show (((p.1.1 i).spatial fun _ => (0 : Fin 1)).contract ![0, 1]).spatial
        (SimplexCategory.δ (1 : Fin 2)).toOrderHom = p.1.1 i
      rw [IntSimplex.contract_spatial, ← IntSimplex.spatial_comp]
      refine (IntSimplex.contract_eq_self ?_ _).trans ?_
      · intro l
        obtain rfl : l = 0 := @Subsingleton.elim (Fin 1) inferInstance _ _
        rfl
      · exact (congrArg (fun f => (p.1.1 i).spatial f) (funext fun _ =>
          @Subsingleton.elim (Fin 1) inferInstance _ _ :
          _ = (id : Fin 1 → Fin 1))).trans (IntSimplex.spatial_id _)
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · exact pathSpace.vertex_zero_comp_curry_intervalMax _
  have hb : intervalVertex 1 ≫ E = SSet.yonedaEquiv.symm
      (X.idHom (gammaBase framedBordThree.{u} emptyBordBase (1 : ℕ))) := by
    refine Eq.trans ?_ (SSet.yonedaEquiv.symm_apply_apply _).symm
    rw [hoPullback.lift_eq_mk]
    refine (hoPullback.comp_mk _ _ _ _ _ _).trans (hoPullback.mk_congr _ _ ?_ ?_ ?_)
    · rw [intervalVertex_one_comp_yonedaEquiv_symm]
      refine Eq.trans (congrArg SSet.const ?_) (SSet.const_comp _ _).symm
      refine congrArg ULift.up (Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun β => ?_)))
      · show (((p.1.1 i).spatial fun _ => (0 : Fin 1)).contract ![0, 1]).spatial
          (SimplexCategory.δ (0 : Fin 2)).toOrderHom = _
        rw [IntSimplex.contract_spatial]
        refine (IntSimplex.contract_eq_unit ?_ _).trans ?_
        · intro l
          obtain rfl : l = 0 := @Subsingleton.elim (Fin 1) inferInstance _ _
          rfl
        · exact IntSimplex.ext (funext fun _ => funext fun _ => rfl)
            (funext fun _ => funext fun _ => rfl)
      · refine Set.preimage_empty.trans (Eq.symm (Set.eq_empty_iff_forall_notMem.2 ?_))
        rintro z ⟨⟨hz, -⟩, -⟩
        obtain ⟨β', hβ'⟩ := Set.mem_iUnion.1 hz
        exact β'.elim0
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · refine (pathSpace.vertex_one_comp_curry_intervalMax _).trans ?_
      refine Eq.trans ?_ (Category.assoc _ _ _)
      refine congrArg (· ≫ pathSpace.const _) ?_
      refine (comp_lift _ _ _).trans ((congrArg₂ lift (intervalVertex_one_emptyEndPath _)
        (intervalVertex_one_emptyEndPath _)).trans ?_)
      refine Eq.symm ((comp_lift _ _ _).trans (congrArg₂ lift ?_ ?_)) <;>
      · refine (Category.assoc _ _ _).trans ?_
        refine (congrArg (_ ≫ ·) ((NatTrans.comp_app _ _ _).symm.trans
          (congrArg (fun t => t.app (op (zeroIndex 2))) (σ_curry_map_const X _)))).trans ?_
        exact Category.comp_id _
  have ed := edgeOfEndpoints E ha hb
  refine isEquivalentObj_of_nonempty_edge _ ⟨SSet.Edge.ofEq ed ?_ ?_⟩
  · exact SSet.yonedaEquiv.apply_symm_apply _
  · exact SSet.yonedaEquiv.apply_symm_apply _

/-- The cell that is the source of the disc. -/
def discSource : (((PBordFrGamma 3 3).obj (1 : ℕ)).obj (op arrowLevel)) _⦋0⦌ :=
  (((PBordFrGamma 3 3).obj (1 : ℕ)).map
    ((consFunctor 2).map ((𝟙 ⦋1⦌, endOf 0) : (⦋1⦌, zeroIndex 2) ⟶ (⦋1⦌, loopArrowLevel))).op).app
      (op ⦋0⦌) discVertex

/-- It has no points. -/
theorem discSource_eq_empty : discSource.1.2 = fun _ => ∅ := by
  funext β
  obtain rfl : β = 0 := @Subsingleton.elim (Fin 1) inferInstance _ _
  exact source_discVertex_eq_empty

/-- So it has empty ends. -/
theorem hasEmptyEnds_discSource : HasEmptyEnds discSource := fun j => funext fun β =>
  Set.eq_empty_iff_forall_notMem.2 fun z hz => by
    have h : discSource.1.2 β = ∅ := congrFun discSource_eq_empty β
    exact (Set.eq_empty_iff_forall_notMem.1 h) z hz.1

/-- The source of the 1-morphism is the empty cell with the paths from its ends. -/
theorem source_boundingDiscLoop_eq :
    (((framedBordLoop.{u}).obj (1 : ℕ)).map (endOf 0).op).app (op ⦋0⦌) boundingDiscLoop.{u} =
      loopOfEmptyEnds discSource hasEmptyEnds_discSource := by
  have hpath : ∀ j : Fin 2, emptyFacePath.{u} (faceAt j discVertex).1.1 ≫
      (((framedBordThree.{u}).obj (1 : ℕ)).curry _⦋0⦌).map (endOf 0).op =
    emptyEndPath
      ((((PBordFrGamma 3 3).obj (1 : ℕ)).map (endHom j).op).app (op ⦋0⦌) discSource).1.1 := by
    intro j
    refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans ?_)
    rw [emptyFacePath, emptyEndPath, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    refine congrArg ULift.up (Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun β => ?_)))
    · fin_cases i <;> rfl
    · exact Set.empty_inter _
  exact homSpace_map_mk ((framedBordThree.{u}).obj (1 : ℕ)) _ (endOf 0) _ _ _ _ _ _ _ _ _ _
    rfl (hpath 0) (hpath 1)

/-- The source of the 1-morphism is equivalent to the unit: the image of the identity of the empty
0-manifold under the unit of `Γ`. -/
theorem source_boundingDiscLoop :
    IsEquivalentObj ((framedBordLoop.{u}).obj (1 : ℕ))
      ((((framedBordLoop.{u}).obj (1 : ℕ)).map (endOf 0).op).app (op ⦋0⦌) boundingDiscLoop.{u})
      (objMap ((framedBordLoop.{u}).map (SegalGamma.unitHom (1 : ℕ)))
        (((framedBordThree.{u}).obj (0 : ℕ)).idHom
          (gammaBase framedBordThree.{u} emptyBordBase (0 : ℕ)))) := by
  rw [source_boundingDiscLoop_eq]
  refine Eq.subst (motive := fun t => IsEquivalentObj ((framedBordLoop.{u}).obj (1 : ℕ)) _ t)
    ?_ (isEquivalentObj_idHom_of_empty discSource hasEmptyEnds_discSource discSource_eq_empty)
  exact (objMap_homSpaceMapOfEq_idHom ((framedBordThree.{u}).map (SegalGamma.unitHom (1 : ℕ)))
    (objMap_map_gammaBase framedBordThree.{u} emptyBordBase (SegalGamma.unitHom (1 : ℕ)))).symm

end

end HigherFusion.DiscLoopSanity
