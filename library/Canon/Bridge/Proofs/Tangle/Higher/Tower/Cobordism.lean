import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.Bridge.Proofs.HigherCat.Tower.Projection
import Canon.Bridge.Proofs.HigherCat.UnderlyingEmAdjoints
import Canon.Lemmas.HigherCat.LevelwiseAdjoints
import Canon.Lemmas.HigherCat.LevelwiseHolimLift
import Canon.Lemmas.HigherCat.StrictModel
import Canon.Lemmas.Tangle.Higher.PointRestriction
import Canon.Lemmas.Tangle.Higher.PointTransition
import Canon.Lemmas.Tangle.Higher.PointedComparison

/-!
# The cobordism hypothesis from the tangle hypothesis

If the monoidal functors out of the tangles of every positive codimension form essentially constant
diagrams that evaluation at the point identifies with the objects, then the stages of the tower
over a symmetric monoidal target with duals are weakly equivalent to one another, and so is the
homotopy limit to each of them.  Granted that field theories are that limit, restriction to
codimension `1` is a levelwise weak equivalence and carries evaluation at the point to evaluation
at the point.

The deloopings of a symmetric monoidal category need not have sets of cells in their first
directions, so the tangle hypothesis is used for their strict models.

## Main results

* `HigherTangle.Bridge.monoidalFun_pointedDiagram_of_tangle_hypothesis`: the tangle hypothesis for
  targets with strict models.
* `HigherTangle.Bridge.monoidalFun_pointed_of_tangle_hypothesis`: a stage of the tower.
* `HigherTangle.Bridge.isWeakEquivalence_restriction_one`.
* `HigherTangle.Bridge.cobordism_hypothesis_of_tangle_hypothesis`: the third clause.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory

namespace HigherTangle.Bridge

open HigherBord HigherCat

/-- The transport along an equality of simplicial sets is a weak equivalence. -/
theorem isWeakEquivalence_eqToHom {X Y : SSet.{0}} (h : X = Y) :
    IsWeakEquivalence (eqToHom h) := by
  subst h
  exact isWeakEquivalence_id X

section Essentially

variable {n : ℕ} {W W' : NUpleSimplicialSpace.{0} n}

/-- A diagram to which an essentially constant one maps by weak equivalences is essentially
constant. -/
theorem isEssentiallyConstant_of_levelwise_source (τ : W ⟶ W')
    (hτ : ∀ K, IsWeakEquivalence (τ.app K)) (h : IsEssentiallyConstant W) :
    IsEssentiallyConstant W' := by
  intro l
  refine IsWeakEquivalence.of_comp_left (hτ (op (zeroIndex n))) ?_
  rw [← τ.naturality]
  exact (h l).comp (hτ _)

/-- A diagram that maps to an essentially constant one by weak equivalences is essentially
constant. -/
theorem isEssentiallyConstant_of_levelwise_target (τ : W ⟶ W')
    (hτ : ∀ K, IsWeakEquivalence (τ.app K)) (h : IsEssentiallyConstant W') :
    IsEssentiallyConstant W :=
  isEssentiallyConstant_of_forall_isWeakEquivalence (fun K => τ.app K) hτ
    (fun _ => τ.naturality _) h

/-- A map of essentially constant diagrams that is a weak equivalence on the objects is one at
every level. -/
theorem isWeakEquivalence_app_of_core (τ : W ⟶ W') (h : IsEssentiallyConstant W)
    (h' : IsEssentiallyConstant W') (h0 : IsWeakEquivalence (τ.app (op (zeroIndex n))))
    (K : (Fin n → SimplexCategory)ᵒᵖ) : IsWeakEquivalence (τ.app K) := by
  refine IsWeakEquivalence.of_comp_left (h K.unop) ?_
  exact (congrArg IsWeakEquivalence (τ.naturality (toZero K.unop).op)).mpr (h0.comp (h' K.unop))

end Essentially

variable {k : ℕ}

/-- The tangle hypothesis in dimension `k`, in the codimensions `m > 0`. -/
abbrev TangleHypothesis (k : ℕ) : Prop :=
  ∀ (m : ℕ) (X : NUpleSimplicialSpace.{0} (m + k)), 0 < m → IsKMonoidal m 0 X →
    AdmitsAdjoints m X → HasAdjoints X → ∀ x : X.Obj,
      IsEssentiallyConstant (Tang.monoidalFun m k (pointedDiagram X x)) ∧
        IsWeakEquivalence (Tang.monoidalFun.evalPoint m k (pointedDiagram X x))

/-- Change of target of monoidal functors out of the tangles. -/
noncomputable def monoidalFunMap {m : ℕ}
    {G G' : Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (β : G ⟶ G') :
    Tang.monoidalFun m k G ⟶ Tang.monoidalFun m k G' where
  app _ := coherentNat.postcomp _ β
  naturality _ _ _ := coherentNat.precomp_postcomp _ β

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} k}

/-- The levels of the underlying structure with its unit are Kan complexes. -/
theorem kanComplex_pointed (hC : IsSymmetricMonoidalComplete C) (m : ℕ)
    (X : Fin 2 × (Fin (m + k) → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((underlyingEm.pointed m C).obj X) :=
  (hC.2 _).2.1 _

/-- The map of diagrams with a chosen object that a map of deloopings gives. -/
noncomputable def pointedDiagramMap {m : ℕ} {X Y : NUpleSimplicialSpace.{0} (m + k)} (φ : X ⟶ Y)
    (x : X.Obj) : pointedDiagram X x ⟶ pointedDiagram Y (NUpleSimplicialSpace.objMap φ x) :=
  arrowFunctor.homMk (𝟙 _) φ (NatTrans.ext (funext fun K =>
    ((SSet.const_comp _ _).trans (congrArg SSet.const (congrArg (fun t => t.app (op ⦋0⦌) x)
      (φ.naturality (toZero K.unop).op)))).trans (Category.id_comp _).symm))

/-- The tangle hypothesis for a target with duals that is an `m`-fold delooping up to levelwise
weak equivalence. -/
theorem monoidalFun_pointedDiagram_of_tangle_hypothesis (H : TangleHypothesis k) {m : ℕ}
    (hm : 0 < m) {X : NUpleSimplicialSpace.{0} (m + k)} (hX : IsHybrid m X)
    (hc : ∀ j, j < m → IsJConnected j X) (hd : AdmitsAdjoints m X) (hA : HasAdjoints X)
    (x : X.Obj) :
    IsEssentiallyConstant (Tang.monoidalFun m k (pointedDiagram X x)) ∧
      IsWeakEquivalence (Tang.monoidalFun.evalPoint m k (pointedDiagram X x)) := by
  obtain ⟨Y, φ, hφ, hY⟩ := exists_isKMonoidal_of_isHybrid (k := m) (m := 0)
    ((Nat.zero_add m).symm ▸ hX) fun j hj => hc j (by omega)
  have kX : ∀ K, SSet.KanComplex (X.obj K) := fun K => hX.2.1 K.unop
  have kY : ∀ K, SSet.KanComplex (Y.obj K) := fun K => hY.1.2.1 K.unop
  obtain ⟨h1, h2⟩ := H m Y hm hY ((admitsAdjoints_iff_of_levelwise m φ kX kY hφ).1 hd)
    ((hasAdjoints_iff_of_levelwise φ kX kY hφ).1 hA) (NUpleSimplicialSpace.objMap φ x)
  have kan : ∀ {Z : NUpleSimplicialSpace.{0} (m + k)} (z : Z.Obj),
      (∀ K, SSet.KanComplex (Z.obj K)) → ∀ X, SSet.KanComplex ((pointedDiagram Z z).obj X) := by
    rintro Z z kZ ⟨i, K⟩
    fin_cases i
    · exact kanComplex_of_isTerminal SemiCartesianMonoidalCategory.isTerminalTensorUnit
    · exact kZ K
  have hφ' : ∀ K, IsWeakEquivalence ((pointedDiagramMap φ x).app K) := by
    rintro ⟨i, K⟩
    fin_cases i
    exacts [isWeakEquivalence_id _, hφ K]
  have hτ : ∀ K, IsWeakEquivalence ((monoidalFunMap (pointedDiagramMap φ x)).app K) := fun K =>
    HigherCat.Bridge.isWeakEquivalence_postcomp _ hφ' (kan _ kX) (kan _ kY)
  refine ⟨isEssentiallyConstant_of_levelwise_target _ hτ h1, ?_⟩
  refine IsWeakEquivalence.of_comp_right (hφ (op (cellIndex (m + k) m))) ?_
  exact (congrArg IsWeakEquivalence (coherentNat.postcomp_evalAt _ _ _)).mp
    ((hτ (op (zeroIndex k))).comp h2)

/-- The tangle hypothesis at the underlying structures of a symmetric monoidal category with
duals, with their unit maps. -/
theorem monoidalFun_pointed_of_tangle_hypothesis (H : TangleHypothesis k)
    (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C) {m : ℕ} (hm : 0 < m) :
    IsEssentiallyConstant (Tang.monoidalFun m k (underlyingEm.pointed m C)) ∧
      IsWeakEquivalence (Tang.monoidalFun.evalPoint m k (underlyingEm.pointed m C)) := by
  obtain ⟨v⟩ := nonempty_obj_zero hC.1
  have hm' : AdmitsAdjoints m (underlyingEm m C) := by
    have hd1 := hd.1
    unfold AdmitsAdjoints at hd1 ⊢
    rw [underlyingEm.cells_self hm]
    exact hd1
  obtain ⟨h1, h2⟩ := monoidalFun_pointedDiagram_of_tangle_hypothesis H hm
    (underlyingEm.isHybrid m hC) (fun _ => underlyingEm.isJConnected hC.1) hm'
    (underlyingEm.hasAdjoints m hC hd) (underlyingBase m C v)
  have hK : ∀ X, SSet.KanComplex
      ((pointedDiagram (underlyingEm m C) (underlyingBase m C v)).obj X) := by
    rintro ⟨i, K⟩
    fin_cases i
    · exact kanComplex_of_isTerminal SemiCartesianMonoidalCategory.isTerminalTensorUnit
    · exact (hC.2 _).2.1 _
  have hτ : ∀ K, IsWeakEquivalence ((monoidalFunMap (pointedComparison m C v)).app K) := fun K =>
    HigherCat.Bridge.isWeakEquivalence_postcomp _ (isWeakEquivalence_pointedComparison m hC.1 v) hK
      (kanComplex_pointed hC m)
  refine ⟨isEssentiallyConstant_of_levelwise_source _ hτ h1, ?_⟩
  refine IsWeakEquivalence.of_comp_left (hτ (op (zeroIndex k))) ?_
  refine (congrArg IsWeakEquivalence ?_).mpr h2
  exact (coherentNat.postcomp_evalAt _ _ _).trans ((congrArg (_ ≫ ·)
    (pointedComparison_app m C v _).2).trans (Category.comp_id _))

/-- Restriction along stabilisation is then a weak equivalence at every level. -/
theorem isWeakEquivalence_functorTransition (H : TangleHypothesis k)
    (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C) {m : ℕ} (hm : 0 < m)
    (K : (Fin k → SimplexCategory)ᵒᵖ) : IsWeakEquivalence ((functorTransition m C).app K) := by
  refine isWeakEquivalence_app_of_core _
    (monoidalFun_pointed_of_tangle_hypothesis H hC hd m.succ_pos).1
    (monoidalFun_pointed_of_tangle_hypothesis H hC hd hm).1 ?_ K
  have hobj : (underlyingEm.pointed (m + 1) C).obj
        ((1 : Fin 2), op (cellIndex (m + 1 + k) (m + 1))) =
      (underlyingEm.pointed m C).obj ((1 : Fin 2), op (cellIndex (m + k) m)) :=
    (congrArg (fun K' => (underlyingEm.pointed (m + 1) C).obj ((1 : Fin 2), op K'))
      (insertIndex_obj_cellIndex m).symm).trans
      (Functor.congr_obj (prod_insertIndex_comp_pointed m C)
        ((1 : Fin 2), op (cellIndex (m + k) m)))
  refine IsWeakEquivalence.of_comp_right
    (monoidalFun_pointed_of_tangle_hypothesis H hC hd hm).2 ?_
  rw [functorTransition_evalPoint m C hobj]
  exact (monoidalFun_pointed_of_tangle_hypothesis H hC hd m.succ_pos).2.comp
    (isWeakEquivalence_eqToHom hobj)

/-- If field theories are the limit of the tower, restriction to codimension `1` is a levelwise
weak equivalence. -/
theorem isWeakEquivalence_restriction_one (H : TangleHypothesis k)
    (hlim : ∀ K, IsWeakEquivalence ((Tang.toTowerLimit k C).app K))
    (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C)
    (K : (Fin k → SimplexCategory)ᵒᵖ) : IsWeakEquivalence ((Tang.restriction 1 C).app K) := by
  have hK : ∀ j, SSet.KanComplex (((Tang.functorTower k C).obj j).obj K) := fun j =>
    HigherCat.Bridge.kanComplex_coherentNat _ (kanComplex_pointed hC j.unop)
  have hπ := HigherCat.Bridge.isWeakEquivalence_levelwiseHolim_π (Tang.functorTower k C) K hK
    (fun m => by
      rw [show (Tang.functorTower k C).map (homOfLE (Nat.le_succ (m + 1))).op =
        functorTransition (m + 1) C from Functor.ofOpSequence_map_homOfLE_succ _ (m + 1)]
      exact isWeakEquivalence_functorTransition H hC hd m.succ_pos K)
  have e : Tang.toTowerLimit k C ≫ levelwiseHolim.π (Tang.functorTower k C) (op 1) =
      Tang.restriction 1 C :=
    levelwiseHolim.lift_comp_π _ _ _
  rw [← e]
  exact (hlim K).comp hπ

/-- The third clause: the tangle hypothesis in dimension `k`, together with the identification of
field theories with the limit of the tower, gives the framed cobordism hypothesis. -/
theorem cobordism_hypothesis_of_tangle_hypothesis (H : TangleHypothesis k)
    (hlim : ∀ K, IsWeakEquivalence ((Tang.toTowerLimit k C).app K))
    (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C) :
    IsEssentiallyConstant (symmMonoidalFun (PBordFrGamma k k) C) ∧
      IsWeakEquivalence (PBordFrGamma.evalPoint k C) := by
  have hr := isWeakEquivalence_restriction_one H hlim hC hd
  obtain ⟨h1, h2⟩ := monoidalFun_pointed_of_tangle_hypothesis H hC hd Nat.one_pos
  refine ⟨isEssentiallyConstant_of_levelwise_target _ hr h1, ?_⟩
  have hobj : (underlyingEm.pointed 1 C).obj ((1 : Fin 2), op (cellIndex (0 + 1 + k) (0 + 1))) =
      (underlyingEm.pointed 0 C).obj ((1 : Fin 2), op (cellIndex (0 + k) 0)) :=
    (congrArg (fun K' => (underlyingEm.pointed 1 C).obj ((1 : Fin 2), op K'))
      (insertIndex_obj_cellIndex 0).symm).trans
      (Functor.congr_obj (prod_insertIndex_comp_pointed 0 C)
        ((1 : Fin 2), op (cellIndex (0 + k) 0)))
  have h : (C.obj (1 : ℕ)).core =
      (underlyingEm.pointed 0 C).obj ((1 : Fin 2), op (cellIndex (0 + k) 0)) :=
    congrArg (fun K => (C.obj (1 : ℕ)).obj (op K)) (tailIndex_obj_cellIndex (k := k) 0).symm
  have e : ((Tang.restriction 1 C).app (op (zeroIndex k)) ≫
        Tang.monoidalFun.evalPoint 1 k (underlyingEm.pointed 1 C)) ≫ eqToHom hobj =
      (Tang.restriction 0 C).app (op (zeroIndex k)) ≫
        Tang.monoidalFun.evalPoint 0 k (underlyingEm.pointed 0 C) := by
    rw [← restriction_comp_functorTransition 0 C]
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg (_ ≫ ·) (functorTransition_evalPoint 0 C hobj).symm
  have := ((hr (op (zeroIndex k))).comp h2).comp (isWeakEquivalence_eqToHom hobj)
  refine IsWeakEquivalence.of_comp_right (isWeakEquivalence_eqToHom h) ?_
  exact this.of_homotopyClass_eq
    ((congrArg HomotopyClass.mk e).trans (restriction_evalPoint C h))

end HigherTangle.Bridge
