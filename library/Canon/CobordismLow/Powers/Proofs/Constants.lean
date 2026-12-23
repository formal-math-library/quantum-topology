import Canon.CobordismLow.DimensionOne.Proofs.Power.Constants
import Canon.CobordismLow.Powers.Proofs.Invertible

/-!
# The fully dualizable objects of a cell power are constant

Evaluation at a vertex of the cell inverts the constant objects, so a constant object is fully
dualizable exactly when the object is.  A fully dualizable object of a globular cell power is a
cell with invertible edges in the first direction, so it is homotopic to a degenerate one, by
completeness and essential constancy.  So the constant objects identify the spaces of fully
dualizable objects.

## Main results

* `CobordismLow.Powers.isFullyDualizable_map_of_natural`
* `CobordismLow.Powers.exists_fullyDualizableCore_constCore_isWeakEquivalence`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace CobordismLow.Powers

open Canon Canon.GammaSpace HigherCat.Bridge
open Canon.MultiSimplicialSpace (directionFunctor)

attribute [local instance] Functor.functorCategoryMonoidalClosed

variable {n : ℕ}

/-- Natural maps into complete targets carry fully dualizable objects to fully dualizable
objects. -/
theorem isFullyDualizable_map_of_natural
    {A B : HigherCat.SegalGamma ⥤ HigherCat.NUpleSimplicialSpace.{0} n}
    (hA : HigherCat.IsSymmetricMonoidalComplete A) (hB : HigherCat.IsSymmetricMonoidalComplete B)
    (G : A ⟶ B) {x : (A.obj (1 : ℕ)).Obj} (h : HigherCat.IsFullyDualizable A x) :
    HigherCat.IsFullyDualizable B
      (((G.app (1 : ℕ)).app (op (HigherCat.zeroIndex n))).app (op ⦋0⦌) x) := by
  obtain ⟨D, F, d, hD, hd, he⟩ := h
  have e := (HigherCat.isEquivalentObj_iff_of_isCompleteNFoldSegal (hA.2 (1 : ℕ)) _ _).1 he
  refine ⟨D, F ≫ G, d, hD, hd,
    (HigherCat.isEquivalentObj_iff_of_isCompleteNFoldSegal (hB.2 (1 : ℕ)) _ _).2 ?_⟩
  exact (SSet.mapπ₀_mk _ _).symm.trans
    ((congrArg (SSet.mapπ₀ ((G.app (1 : ℕ)).app (op (HigherCat.zeroIndex n)))) e).trans
      (SSet.mapπ₀_mk _ _))

/-- The components of the fully dualizable objects. -/
def fullyDualizableClasses (A : HigherCat.SegalGamma ⥤ HigherCat.NUpleSimplicialSpace.{0} n) :
    Set (SSet.π₀ (A.obj (1 : ℕ)).core) :=
  {c | ∃ x : (A.obj (1 : ℕ)).Obj, SSet.π₀.mk x = c ∧ HigherCat.IsFullyDualizable A x}

/-- A component is one of fully dualizable objects exactly when an object in it is fully
dualizable. -/
theorem mem_fullyDualizableClasses
    {A : HigherCat.SegalGamma ⥤ HigherCat.NUpleSimplicialSpace.{0} n}
    (hA : HigherCat.IsSymmetricMonoidalComplete A) (x : (A.obj (1 : ℕ)).Obj) :
    SSet.π₀.mk x ∈ fullyDualizableClasses A ↔ HigherCat.IsFullyDualizable A x := by
  refine ⟨fun ⟨x', e, h⟩ => ?_, fun h => ⟨x, rfl, h⟩⟩
  obtain ⟨D, F, d, hD, hd, he⟩ := h
  exact ⟨D, F, d, hD, hd, (HigherCat.isEquivalentObj_iff_of_isCompleteNFoldSegal (hA.2 (1 : ℕ))
    _ _).2 (((HigherCat.isEquivalentObj_iff_of_isCompleteNFoldSegal (hA.2 (1 : ℕ)) _ _).1 he).trans
      e)⟩

/-- The space of fully dualizable objects is a union of components. -/
theorem fullyDualizableCore_eq_componentsSubcomplex
    {A : HigherCat.SegalGamma ⥤ HigherCat.NUpleSimplicialSpace.{0} n}
    (hA : HigherCat.IsSymmetricMonoidalComplete A) :
    HigherCat.fullyDualizableCore A hA =
      componentsSubcomplex (A.obj (1 : ℕ)).core (fullyDualizableClasses A) := by
  ext Δ s
  constructor
  · intro h v
    exact ⟨_, rfl, h (SimplexCategory.const ⦋0⦌ Δ.unop v)⟩
  · intro h v
    rw [SimplexCategory.eq_const_of_zero v]
    exact (mem_fullyDualizableClasses hA _).1 (h _)

variable (Z : GammaSpace.{0} n) (k : MultiSimplex n)

/-- The vertices of the walking cell on the first vertex. -/
def firstVertex (l : MultiSimplex n) : l ⟶ k := fun i => SimplexCategory.const (l i) (k i) 0

/-- The evaluation of a globular cell power at the first vertex. -/
noncomputable def vertexEval : corePower Z (cellShape k) ⟶ Z where
  app p := (corePowerι Z (cellShape k)).app p ≫
    evalPow Z (cellShape k) p (cellPoint (firstVertex k p.2.unop))
  naturality p p' u := by
    rw [← Category.assoc, (corePowerι Z (cellShape k)).naturality, Category.assoc, Category.assoc]
    exact congrArg (_ ≫ ·) (map_comp_evalPow Z u (congrArg cellPoint (funext fun i =>
      SimplexCategory.Hom.ext _ _ rfl)))

/-- A map of diagrams as a natural map of functors on Segal's category. -/
noncomputable abbrev gammaMap {Z Z' : GammaSpace.{0} n} (F : Z ⟶ Z') :
    ofGammaSpace Z ⟶ ofGammaSpace Z' :=
  Functor.whiskerLeft toCanonGamma (Functor.curry.map F)

variable {Z k}

/-- A constant object is fully dualizable exactly when the object is. -/
theorem isFullyDualizable_constCore_iff (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
    (hZ' : IsInjectivelyFibrant Z) {c : Z ⟶ corePower Z (cellShape k)}
    (hc : c ≫ corePowerι Z (cellShape k) = constPow Z (cellShape k))
    (x : ((ofGammaSpace Z).obj (1 : ℕ)).Obj) :
    HigherCat.IsFullyDualizable (ofGammaSpace (corePower Z (cellShape k)))
        ((((gammaMap c).app (1 : ℕ)).app (op (HigherCat.zeroIndex n))).app (op ⦋0⦌) x) ↔
      HigherCat.IsFullyDualizable (ofGammaSpace Z) x := by
  have hA := isSymmetricMonoidalComplete_ofGammaSpace hZ
  have hB := isSymmetricMonoidalComplete_ofGammaSpace
    (isSymmetricMonoidalCompleteNFoldSegalSpace_corePower (cellShape k) hZ hZ')
  refine ⟨fun h => ?_, isFullyDualizable_map_of_natural hA hB _⟩
  let p : SegalGamma × (MultiSimplex n)ᵒᵖ := (SegalGamma.mk 1, op (HigherCat.zeroIndex n))
  have e : c.app p ≫ (vertexEval Z k).app p = 𝟙 _ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (NatTrans.congr_app hc p)).trans
      (constPow_app_comp_evalPow _ _ _ _))
  exact Eq.mp (congrArg (HigherCat.IsFullyDualizable _)
    (ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) x))
    (isFullyDualizable_map_of_natural hB hA (gammaMap (vertexEval Z k)) h)

/-- The inclusion of a globular power is an isomorphism on objects. -/
theorem isIso_corePowerι_app_zero (Z : GammaSpace.{0} n) (W : MultiSimplicialSpace.{0} n) :
    IsIso ((corePowerι Z W).app (SegalGamma.mk 1, op (HigherCat.zeroIndex n))) := by
  let j : SegalGamma × (MultiSimplex n)ᵒᵖ := (SegalGamma.mk 1, op (HigherCat.zeroIndex n))
  let g : (cotensor Z W).obj j ⟶ (corePower Z W).obj j :=
    componentsLift (coreSet Z W j) (𝟙 _) fun y => by
      have h := MultiSimplicialSpace.mapπ₀_mem_coreComponents_of_zero
        ((cotensor Z W).levels.obj j.1) (𝟙 (MultiSimplex.zero n)) (SSet.π₀.mk y)
      rwa [op_id, CategoryTheory.Functor.map_id, SSet.mapπ₀_id_apply] at h
  exact ⟨g, (cancel_mono ((corePowerι Z W).app j)).1 ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (componentsLift_ι _ _ _)).trans ((Category.comp_id _).trans
      (Category.id_comp _).symm))), componentsLift_ι _ _ _⟩

/-- The objects of a globular power by a walking cell are cells. -/
theorem isWeakEquivalence_coreEval (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
    (hZ' : IsInjectivelyFibrant Z) (k : MultiSimplex n) :
    IsWeakEquivalence (coreEval Z k) :=
  haveI := isIso_corePowerι_app_zero Z (cellShape k)
  (IsWeakEquivalence.of_isIso _).comp (isWeakEquivalence_cellEval hZ hZ' k)

/-- The constant objects identify the fully dualizable objects with those of a cell power. -/
theorem exists_fullyDualizableCore_constCore_isWeakEquivalence {N : ℕ}
    {Z : GammaSpace.{0} (N + 1)} (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
    (hZ' : IsInjectivelyFibrant Z) (k : MultiSimplex (N + 1)) (a : SimplexCategory)
    {c : Z ⟶ corePower Z (cellShape ((directionFunctor 0 k).obj a))}
    (hc : c ≫ corePowerι Z _ = constPow Z _) :
    ∃ ψ : (HigherCat.fullyDualizableCore _ (isSymmetricMonoidalComplete_ofGammaSpace hZ) : SSet) ⟶
        (HigherCat.fullyDualizableCore _ (isSymmetricMonoidalComplete_ofGammaSpace
          (isSymmetricMonoidalCompleteNFoldSegalSpace_corePower
            (cellShape ((directionFunctor 0 k).obj a)) hZ hZ')) : SSet),
      ψ ≫ (HigherCat.fullyDualizableCore _ (isSymmetricMonoidalComplete_ofGammaSpace
          (isSymmetricMonoidalCompleteNFoldSegalSpace_corePower
            (cellShape ((directionFunctor 0 k).obj a)) hZ hZ'))).ι =
        (HigherCat.fullyDualizableCore _ (isSymmetricMonoidalComplete_ofGammaSpace hZ)).ι ≫
          ((gammaMap c).app (1 : ℕ)).app (op (HigherCat.zeroIndex (N + 1))) ∧
      Canon.IsWeakEquivalence ψ := by
  let K := (directionFunctor 0 k).obj a
  let hA := isSymmetricMonoidalComplete_ofGammaSpace hZ
  let hB := isSymmetricMonoidalComplete_ofGammaSpace
    (isSymmetricMonoidalCompleteNFoldSegalSpace_corePower (cellShape K) hZ hZ')
  rw [fullyDualizableCore_eq_componentsSubcomplex hA,
    fullyDualizableCore_eq_componentsSubcomplex hB]
  let j : SegalGamma × (MultiSimplex (N + 1))ᵒᵖ :=
    (SegalGamma.mk 1, op (HigherCat.zeroIndex (N + 1)))
  let Y := (Z.level 1).direction 0 k
  have hY : Y.IsCompleteSegalSpace :=
    (hZ.isComplete 1).isCompleteSegalSpace_direction (hZ'.gammaLevel (SegalGamma.mk 1)) 0 k
  have : SSet.KanComplex (Z.obj j) := (hZ.isComplete 1).isKan _
  have : SSet.KanComplex ((corePower Z (cellShape K)).obj j) :=
    (isInjectivelyFibrant_corePower (cellShape K) hZ').kanComplex_obj _
  have : SSet.KanComplex (Y.obj (op a)) := hY.isKan _
  have : SSet.KanComplex (Z.obj (SegalGamma.mk 1, op K)) := (hZ.isComplete 1).isKan _
  let g : Z.obj j ⟶ Y _⦋0⦌ :=
    (Z.level 1).map (HigherCat.toZero ((directionFunctor 0 k).obj ⦋0⦌)).op
  have hg : Canon.IsWeakEquivalence g :=
    MultiSimplicialSpace.isWeakEquivalence_map_of_zero (hZ.isNFold 1) (i := 0) _ rfl rfl
      fun l hl => by
        obtain rfl : l = 0 := le_antisymm hl (Fin.zero_le l)
        exact ⟨rfl, Subsingleton.elim _ _⟩
  let d := g ≫ componentsLift (Y.invertibleSimplices a) (Y.degeneracy a)
    (Y.π₀_mk_degeneracy_mem a)
  refine DimensionOne.exists_componentsSubcomplex_isWeakEquivalence (X := Z.obj j)
    (Y := (corePower Z (cellShape K)).obj j) (c.app j) (isWeakEquivalence_coreEval hZ hZ' K) d ?_
    (hg.comp (hY.isWeakEquivalence_componentsLift_degeneracy a))
    (fun y hy => coreEval_mem_invertibleSimplices k a hZ hZ'
      ((mem_fullyDualizableClasses hB y).1 hy))
    fun x => (mem_fullyDualizableClasses hA x).trans
      ((isFullyDualizable_constCore_iff hZ hZ' hc x).symm.trans
        (mem_fullyDualizableClasses hB _).symm)
  refine (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) (componentsLift_ι _ _ _)).trans ?_)
  refine Eq.trans ?_ ((constPow_comp_cellEval Z K).symm.trans
    ((congrArg (· ≫ _) (NatTrans.congr_app hc j).symm).trans (Category.assoc _ _ _)))
  exact ((Z.level 1).map_comp _ _).symm.trans (congrArg (Z.level 1).map
    (Quiver.Hom.unop_inj (funext fun _ => Subsingleton.elim _ _)))

end CobordismLow.Powers
