import Canon.CategoryTheory.Omega.Basic.InftyCat

/-!
# The morphisms of a categorical suspension

The categorical suspension of an ∞-category `A` has two objects `0` and `1`. The morphisms from `0`
to `1` form `A`, those from an object to itself are the identities, and there are none from `1` to
`0`.

## Main definitions

* `ComplementaryLemmas.InftyCat.suspPt`: the two objects of the suspension.
* `ComplementaryLemmas.InftyCat.suspObjects`: the map from the discrete space on two points to the space of
  objects of the suspension.
* `ComplementaryLemmas.InftyCat.toMorSusp`: the functor from `A` to the morphisms from `0` to `1`.
* `ComplementaryLemmas.InftyCat.idMor`: the identities of an object of any ∞-category.

## Main results

* `ComplementaryLemmas.InftyCat.isIso_suspObjects`
* `ComplementaryLemmas.InftyCat.isIso_toMorSusp`
* `ComplementaryLemmas.InftyCat.isIso_idMor_susp`
* `ComplementaryLemmas.InftyCat.isEmpty_mor_susp`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace

namespace ComplementaryLemmas.InftyCat

/-- A functor that is an isomorphism on every stage is an isomorphism. -/
theorem isIso_of_isIso_app {C D : InftyCat.{u}} (F : C ⟶ D) (h : ∀ n, IsIso (F.app n)) :
    IsIso F := by
  refine ⟨⟨fun n => inv (F.app n), fun n => ?_⟩, Hom.ext (funext fun n => ?_),
    Hom.ext (funext fun n => ?_)⟩
  · rw [IsIso.eq_inv_comp, Functor.map_inv, ← Category.assoc, IsIso.comp_inv_eq]
    exact (F.comm n).symm
  · exact IsIso.hom_inv_id (F.app n)
  · exact IsIso.inv_hom_id (F.app n)

/-- Maps to homotopy fibre products by constant paths agree when their components do. -/
theorem comp_hoPullback_lift_eq {V W X Y Z X' Y' Z' : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z}
    {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'} {a : V ⟶ X} {b : V ⟶ Y} {a' : W ⟶ X'} {b' : W ⟶ Y'}
    {α : X ⟶ X'} {β : Y ⟶ Y'} {γ : Z ⟶ Z'} (e : V ⟶ W) (w : a ≫ f = b ≫ g)
    (w' : a' ≫ f' = b' ≫ g') (hf : f ≫ γ = α ≫ f') (hg : g ≫ γ = β ≫ g')
    (ha : e ≫ a' = a ≫ α) (hb : e ≫ b' = b ≫ β) :
    e ≫ hoPullback.lift w' = hoPullback.lift w ≫ hoPullback.map α β γ hf hg := by
  rw [hoPullback.comp_lift, hoPullback.lift_map]
  exact hoPullback.lift_congr _ ha hb

/-! ### Identities -/

section Identities

variable (C : InftyCat.{u}) (x : C.objects _⦋0⦌)

/-- The identity arrows of the stages are compatible. -/
theorem objPoint_σ_comp_rowToTruncation (n : ℕ) :
    ((C.stage (n + 1)).objPoint (C.pt x (n + 1)) ≫ (C.stage (n + 1)).curry.σ 0) ≫
        rowToTruncation (C.step (n + 1)) ⦋1⦌ =
      Functor.whiskerLeft (appendZeroFunctor n 1).op
        ((C.stage (n + 2)).objPoint (C.pt x (n + 2)) ≫ (C.stage (n + 2)).curry.σ 0) := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (rowToTruncation_naturality (C.step (n + 1)) (SimplexCategory.σ 0))).trans ?_)
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (truncation n 1).map ((C.stage (n + 2)).curry.σ 0))
      (objPoint_comp_rowToTruncation (C.step (n + 1)) (C.objMap_step_pt x (n + 1))))

/-- The identities of an object, as a functor from the point. -/
noncomputable def idMor [SSet.KanComplex (Δ[0] : SSet.{u})] : ofSpace Δ[0] ⟶ C.mor x x :=
  ⟨fun n => idHomMap (C.stage (n + 1)) (C.pt x (n + 1)), fun n => by
    ext k : 2
    exact comp_hoPullback_lift_eq _
      (NatTrans.congr_app (objPoint_σ_ends (C.stage (n + 1)) (C.pt x (n + 1))) k)
      (NatTrans.congr_app (objPoint_σ_ends (C.stage (n + 2)) (C.pt x (n + 2))) _)
      (NatTrans.congr_app (ends_comp_pairToTruncation (C.step (n + 1))) k)
      (NatTrans.congr_app ((lift_objPoint_comp_pairToTruncation (C.step (n + 1))
        (C.objMap_step_pt _ (n + 1)) (C.objMap_step_pt _ (n + 1))).trans
        (Category.id_comp _).symm) k)
      ((Category.id_comp _).trans
        (NatTrans.congr_app (C.objPoint_σ_comp_rowToTruncation x n) k).symm)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)⟩

end Identities

/-! ### The suspension -/

variable (A : InftyCat.{u})

/-- The object `i` of the suspension, for `i = 0` and `i = 1`. -/
def suspPt (i : Fin 2) : A.susp.objects _⦋0⦌ := truncationPt (suspensionPt (A.stage 0) i)

/-- The map from the discrete space on two points to the space of objects of the suspension. -/
def suspObjects : discrete.obj (ULift.{u} (Fin 2)) ⟶ A.susp.objects where
  app j := ↾fun i => (⟨(⟨SimplexCategory.const _ ⦋1⦌ i.down⟩, none), iff_of_true rfl rfl⟩ :
    SuspensionSimplex (A.stage 0) ((appendZeroFunctor 0 1).obj (zeroIndex 0)) j)
  naturality _ _ _ := rfl

/-- The objects of the suspension form a **discrete space with two points**. -/
theorem isIso_suspObjects : IsIso A.suspObjects := by
  have (j : SimplexCategoryᵒᵖ) : IsIso (A.suspObjects.app j) := by
    rw [isIso_iff_bijective]
    refine ⟨fun i i' h => ?_, fun p => ?_⟩
    · have h' := congrArg (fun p : SuspensionSimplex (A.stage 0)
        ((appendZeroFunctor 0 1).obj (zeroIndex 0)) j => p.1.1.down.toOrderHom 0) h
      exact ULift.ext _ _ h'
    · let q : SuspensionSimplex (A.stage 0) ((appendZeroFunctor 0 1).obj (zeroIndex 0)) j := p
      refine ⟨⟨q.1.1.down.toOrderHom 0⟩, ?_⟩
      exact SuspensionSimplex.ext_of_isConstantMap (SimplexCategory.eq_const_of_zero _).symm rfl
  exact NatIso.isIso_of_isIso_app _

/-- The objects of the suspension, in the stages. -/
theorem pt_susp (i : Fin 2) : ∀ n, A.susp.pt (A.suspPt i) (n + 1) = suspensionPt (A.stage n) i
  | 0 => SuspensionSimplex.ext_of_isConstantMap
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))) rfl
  | n + 1 => (congrArg (fun x => ofTruncationPt (objMap (A.susp.step (n + 1)) x))
      (pt_susp i n)).trans (SuspensionSimplex.ext_of_isConstantMap
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))) rfl)

/-- The arrows of the suspension that come from `A` go from `0` to `1`. -/
theorem suspensionEdge_comp_ends (n : ℕ) :
    suspensionEdge (A.stage n) ≫ ends (A.susp.stage (n + 1)) = toTerminal (A.stage n) ≫
      lift ((A.susp.stage (n + 1)).objPoint (A.susp.pt (A.suspPt 0) (n + 1)))
        ((A.susp.stage (n + 1)).objPoint (A.susp.pt (A.suspPt 1) (n + 1))) := by
  rw [pt_susp, pt_susp]
  exact suspensionEdge_ends (A.stage n)

/-- The two ways to read the entries of a multi-index agree. -/
theorem consAppend_comp_eqToHom (n : ℕ) (a : SimplexCategory) (k : Fin n → SimplexCategory) :
    (consAppend n).app (a, k) ≫
      (eqToHom (appendZeroFunctor_succ n)).app ((consFunctor n).obj (a, k)) =
    𝟙 ((consFunctor (n + 1)).obj (a, (appendZeroFunctor n 1).obj k)) := by
  rw [consAppend, eqToHom_app, eqToHom_app, eqToHom_trans]
  rfl

/-- The inclusions of `A` into the arrows of the suspension respect the comparison maps. -/
theorem step_comp_suspensionEdge (n : ℕ) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    (A.step n).app k ≫ (suspensionEdge (A.stage (n + 1))).app ((appendZeroFunctor n 1).op.obj k) =
      (suspensionEdge (A.stage n)).app k ≫
        (rowToTruncation (A.susp.step (n + 1)) ⦋1⦌).app k := by
  ext j z
  let q : SuspensionSimplex (A.stage (n + 1))
      ((consFunctor (n + 1)).obj (⦋1⦌, (appendZeroFunctor n 1).obj k.unop)) j :=
    ((suspensionEdge (A.stage (n + 1))).app ((appendZeroFunctor n 1).op.obj k)).app j
      (((A.step n).app k).app j z)
  refine (SuspensionSimplex.mapIndex_id q).symm.trans ?_
  refine (congrArg (SuspensionSimplex.mapIndex · q)
    (consAppend_comp_eqToHom n ⦋1⦌ k.unop).symm).trans ?_
  exact SuspensionSimplex.mapIndex_comp _ _ q

/-- The functor from `A` to the morphisms from `0` to `1` in its suspension. -/
noncomputable def toMorSusp : A ⟶ A.susp.mor (A.suspPt 0) (A.suspPt 1) :=
  ⟨fun n => hoPullbackFunctor.lift (A.suspensionEdge_comp_ends n), fun n => by
    ext k : 2
    exact comp_hoPullback_lift_eq _ (NatTrans.congr_app (A.suspensionEdge_comp_ends n) k)
      (NatTrans.congr_app (A.suspensionEdge_comp_ends (n + 1)) _)
      (NatTrans.congr_app (ends_comp_pairToTruncation (A.susp.step (n + 1))) k)
      (NatTrans.congr_app ((lift_objPoint_comp_pairToTruncation (A.susp.step (n + 1))
        (A.susp.objMap_step_pt _ (n + 1)) (A.susp.objMap_step_pt _ (n + 1))).trans
        (Category.id_comp _).symm) k) (A.step_comp_suspensionEdge n k)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)⟩

/-- **The morphisms from `0` to `1`** in the suspension of `A` form `A`. -/
theorem isIso_toMorSusp : IsIso A.toMorSusp := by
  refine isIso_of_isIso_app _ fun n => ?_
  have : ∀ k, IsIso ((A.toMorSusp.app n).app k) := fun k =>
    isIso_hoPullback_lift_of_isPullback
      ((hasConstantPaths_suspension_zero (A.stage n) k).tensor
        (hasConstantPaths_suspension_zero (A.stage n) k))
      (by
        rw [pt_susp, pt_susp]
        exact isPullback_suspensionEdge (A.stage n) k)
  exact NatIso.isIso_of_isIso_app _

/-- **The morphisms from an object of the suspension to itself** are the identities. -/
theorem isIso_idMor_susp [SSet.KanComplex (Δ[0] : SSet.{u})] (i : Fin 2) :
    IsIso (A.susp.idMor (A.suspPt i)) := by
  refine isIso_of_isIso_app _ fun n => ?_
  have h : ∀ x, x = suspensionPt (A.stage n) i → IsIso (idHomMap (A.susp.stage (n + 1)) x) := by
    rintro _ rfl
    exact isIso_idHomMap_suspension (A.stage n) i
  exact h _ (A.pt_susp i n)

/-- In the suspension there are **no morphisms from `1` to `0`**. -/
theorem isEmpty_mor_susp (n : ℕ) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsEmpty (((A.susp.mor (A.suspPt 1) (A.suspPt 0)).stage n).obj k _⦋0⦌) := by
  show IsEmpty ((((A.susp.stage (n + 1)).homSpace (A.susp.pt (A.suspPt 1) (n + 1))
    (A.susp.pt (A.suspPt 0) (n + 1))).obj k) _⦋0⦌)
  rw [pt_susp, pt_susp]
  exact isEmpty_homSpace_suspension_one_zero (A.stage n) k

end ComplementaryLemmas.InftyCat
