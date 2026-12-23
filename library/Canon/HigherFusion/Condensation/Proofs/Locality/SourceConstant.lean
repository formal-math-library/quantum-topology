import Canon.Bridge.Proofs.HigherCat.Spaces
import Canon.HigherFusion.Condensation.Proofs.Fibration.UnderlyingComplete
import Canon.HigherFusion.Condensation.Proofs.FullSub.Completeness
import Canon.HigherFusion.Condensation.Proofs.Locality.Interface
import Canon.HigherFusion.Condensation.Proofs.Locality.SuspensionPushout
import Canon.Lemmas.HigherCat.DeloopingSegal
import Canon.Lemmas.HigherCat.HomSpaceSegal
import Canon.Lemmas.HigherCat.MonoidNerve
import Canon.Lemmas.HigherCat.SuspensionSegal
import Canon.TangleGeneral.Values.Proofs.Adjoin.Retract

/-!
# Suspensions are constant above every inner direction

The suspension of an n-fold Segal space is an (n+1)-fold one: at a first index it is a retract of
the product of the space with a discrete one. So over a split index it, and every product with a
diagram of the same kind, is constant above every inner direction.

## Main results

* `HigherFusion.Condensation.isNFoldSegal_suspension_obj`
* `HigherFusion.Condensation.isConstantAbove_splitFirstIndex`
* `HigherFusion.Condensation.isConstantAbove_splitSuspension`
* `HigherFusion.Condensation.isConstantAbove_tensor`
* `HigherFusion.Condensation.IsSuspendedMonadInclusion.isNFoldSegal`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace

universe u

namespace HigherFusion.Condensation

variable {n : ℕ}

/-- An (n+1)-uple simplicial space is an (n+1)-fold Segal space when its lines in the first
direction are Segal spaces, its levels n-fold Segal spaces and its level `0` essentially
constant. -/
theorem isNFoldSegal_of_curry {X : NUpleSimplicialSpace.{u} (n + 1)}
    (h₁ : ∀ k : (Fin n → SimplexCategory)ᵒᵖ, IsSegalSpace (X.curry ⋙ (evaluation _ _).obj k))
    (h₂ : ∀ a : SimplexCategory, IsNFoldSegal (X.curry.obj (op a)))
    (h₃ : IsEssentiallyConstant (X.curry.obj (op ⦋0⦌))) : IsNFoldSegal X := by
  have hK : ∀ K : Fin (n + 1) → SimplexCategory,
      (consAt n (K 0)).obj (fun j => K j.succ) = K := fun K => by
    funext j
    induction j using Fin.cases <;> rfl
  refine ⟨fun i K => ?_, fun i K => ?_⟩
  · refine Fin.cases ?_ (fun j => ?_) i
    · rw [← hK K, ← X.curry_comp_evaluation]
      exact h₁ _
    · rw [← hK K, ← X.slice_curry_obj]
      exact (h₂ _).1 _ _
  · refine Fin.cases ?_ (fun j => ?_) i
    · rw [freezeFunctor_zero_eq]
      exact h₃.pi'_eval_succ_op_comp
    · rw [freezeFunctor_succ_eq]
      exact ((h₂ _).2 j _).pi'_eval_succ_op_comp

section Suspension

variable (Z : NUpleSimplicialSpace.{u} n) (a : SimplexCategory)

/-- The diagram with the same set at every index. -/
abbrev discreteDiagram (n : ℕ) (S : Type u) : NUpleSimplicialSpace.{u} n :=
  (Functor.const _).obj (discrete.obj S)

/-- Such a diagram is an n-fold Segal space. -/
theorem isNFoldSegal_discreteDiagram (S : Type u) : IsNFoldSegal (discreteDiagram n S) :=
  have := discrete_kanComplex S
  isNFoldSegal_const n _

/-- The map to `⦋1⦌` under a simplex of a level of the suspension. -/
def levelToHom : (suspension.obj Z).curry.obj (op a) ⟶
    discreteDiagram n (ULift.{u} (a ⟶ ⦋1⦌)) where
  app k := suspensionLevelToDiscrete Z ((consFunctor n).obj (a, k.unop))
  naturality k k' φ := by
    ext j p
    exact ULift.ext _ _ (Category.id_comp _)

/-- For an object of the space, a retraction of a level of the suspension onto it. -/
def levelToSpace (x : Z.Obj) : (suspension.obj Z).curry.obj (op a) ⟶ Z where
  app k := suspensionLevelRetract Z ((consFunctor n).obj (a, k.unop))
    ((Z.map (toZero k.unop).op).app (op ⦋0⦌) x)
  naturality k k' φ := by
    ext j p
    obtain ⟨⟨⟨c⟩, z⟩, hp⟩ := p
    change Option.getD (if _ then none else z.map _) _ = (Z.map φ).app j (Option.getD z _)
    by_cases h : IsConstantMap c
    · obtain rfl : z = none := hp.2 h
      refine (congrArg (fun o => Option.getD o _) (if_pos (h.comp _))).trans ?_
      change ((SSet.const (X := suspensionLevel Z _) _).app j _) =
        (Z.map φ).app j ((SSet.const (X := suspensionLevel Z _) _).app j _)
      refine Eq.trans ?_ (NatTrans.naturality_apply (Z.map φ)
        (SimplexCategory.const j.unop ⦋0⦌ 0).op
        ((Z.map (toZero k.unop).op).app (op ⦋0⦌) x)).symm
      refine congrArg ((Z.obj k').map _) ?_
      change _ = (Z.map (toZero k.unop).op ≫ Z.map φ).app (op ⦋0⦌) x
      rw [← Z.map_comp]
      exact congrArg (fun t => (Z.map t).app (op ⦋0⦌) x)
        (Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _))
    · obtain ⟨z, rfl⟩ := Option.ne_none_iff_exists'.1 fun e => h (hp.1 e)
      exact congrArg (fun o => Option.getD o _) (if_neg fun e => h ((Category.id_comp c) ▸ e))

/-- A simplex of the suspension from a map to `⦋1⦌` and a simplex of the space, forgotten when
the map is constant. -/
def pairSimplex {K : Fin (n + 1) → SimplexCategory} {j : SimplexCategoryᵒᵖ}
    (c : ULift.{u} (K 0 ⟶ ⦋1⦌)) (z : (Z.obj (op (restIndex K))).obj j) : SuspensionSimplex Z K j :=
  ⟨(c, if IsConstantMap c.down then none else some z), by
    by_cases h : IsConstantMap c.down
    · exact iff_of_true (if_pos h) h
    · exact iff_of_false (fun e => Option.some_ne_none z ((if_neg h).symm.trans e)) h⟩

/-- A level of the suspension from a map to `⦋1⦌` and a simplex of the space. -/
def ofHomAndSpace : discreteDiagram n (ULift.{u} (a ⟶ ⦋1⦌)) ⊗ Z ⟶
    (suspension.obj Z).curry.obj (op a) where
  app k :=
    { app := fun j => ↾fun p =>
        (pairSimplex Z (K := (consFunctor n).obj (a, k.unop)) p.1 p.2)
      naturality := fun j j' θ => by
        ext ⟨c, z⟩
        refine SuspensionSimplex.ext rfl ?_
        change (if _ then none else some _) = Option.map _ (if _ then none else some _)
        rcases em (IsConstantMap (c : ULift.{u} (a ⟶ ⦋1⦌)).down) with h | h
        · refine (if_pos h).trans (Eq.trans ?_ (congrArg (Option.map _) (if_pos h)).symm)
          rfl
        · refine (if_neg h).trans (Eq.trans ?_ (congrArg (Option.map _) (if_neg h)).symm)
          rfl }
  naturality k k' φ := by
    ext j ⟨c, z⟩
    obtain ⟨c⟩ := (c : ULift.{u} (a ⟶ ⦋1⦌))
    refine SuspensionSimplex.ext (Category.id_comp _).symm ?_
    change (if IsConstantMap c then none else some _) =
      if IsConstantMap (𝟙 a ≫ c) then none
      else Option.map _ (if IsConstantMap c then none else some _)
    rcases em (IsConstantMap c) with h | h
    · exact (if_pos h).trans (if_pos (h.comp _)).symm
    · refine (if_neg h).trans (Eq.trans ?_ ((if_neg fun e => h ((Category.id_comp c) ▸ e)).trans
        (congrArg (Option.map _) (if_neg h))).symm)
      rfl

/-- With an object, a level of the suspension is a retract of a product with a discrete
space. -/
def suspensionLevelRetractDiagram (x : Z.Obj) :
    Retract ((suspension.obj Z).curry.obj (op a))
      (discreteDiagram n (ULift.{u} (a ⟶ ⦋1⦌)) ⊗ Z) where
  i := lift (levelToHom Z a) (levelToSpace Z a x)
  r := ofHomAndSpace Z a
  retract := by
    ext k j ⟨⟨⟨c⟩, z⟩, hp⟩
    by_cases h : IsConstantMap c
    · obtain rfl : z = none := hp.2 h
      exact SuspensionSimplex.ext rfl (if_pos h)
    · obtain ⟨z, rfl⟩ := Option.ne_none_iff_exists'.1 fun e => h (hp.1 e)
      exact SuspensionSimplex.ext rfl (if_neg h)

/-- Without objects, a level of the suspension is discrete. -/
theorem isNFoldSegal_suspension_curry_obj_of_isEmpty (hZ : IsEmpty Z.Obj) :
    IsNFoldSegal ((suspension.obj Z).curry.obj (op a)) := by
  have hz : ∀ {k : (Fin n → SimplexCategory)ᵒᵖ} {j : SimplexCategoryᵒᵖ},
      (Z.obj k).obj j → False :=
    fun {k j} z => hZ.false ((Z.map (X := k) (Y := op (zeroIndex n))
      (Quiver.Hom.op fun i => SimplexCategory.const _ _ 0)).app (op ⦋0⦌)
        ((Z.obj k).map (SimplexCategory.const ⦋0⦌ j.unop 0).op z))
  let S := { c : ULift.{u} (a ⟶ ⦋1⦌) // IsConstantMap c.down }
  let e : discreteDiagram n S ≅ (suspension.obj Z).curry.obj (op a) :=
    { hom :=
        { app := fun k =>
            { app := fun j => ↾fun c => (⟨((c : S).1, none), iff_of_true rfl (c : S).2⟩ :
                SuspensionSimplex Z ((consFunctor n).obj (a, k.unop)) j)
              naturality := fun _ _ _ => rfl }
          naturality := fun k k' φ => by
            ext j c
            refine SuspensionSimplex.ext_of_isConstantMap (Category.id_comp _).symm ?_
            exact (c : S).2 }
      inv :=
        { app := fun k =>
            { app := fun j => ↾fun p => (⟨p.1.1, p.2.1 (by
                rcases h : p.1.2 with _ | z
                · rfl
                · exact (hz z).elim)⟩ : S)
              naturality := fun _ _ _ => rfl }
          naturality := fun k k' φ => by
            ext j p
            exact Subtype.ext (ULift.ext _ _ (Category.id_comp _)) }
      hom_inv_id := rfl
      inv_hom_id := by
        ext k j ⟨⟨⟨c⟩, z⟩, hp⟩
        refine SuspensionSimplex.ext rfl ?_
        cases z with
        | none => rfl
        | some z => exact (hz z).elim }
  exact (isNFoldSegal_discreteDiagram S).of_iso e

/-- **The suspension of an n-fold Segal space with Kan levels is an (n+1)-fold Segal space.** -/
theorem isNFoldSegal_suspension_obj {Z : NUpleSimplicialSpace.{u} n} (hZ : IsNFoldSegal Z)
    (kZ : ∀ k, SSet.KanComplex (Z.obj k)) : IsNFoldSegal (suspension.obj Z) := by
  refine isNFoldSegal_of_curry
    (fun k => have := kZ k; isSegalSpace_suspension_curry_comp_evaluation Z k) (fun a => ?_)
    fun k => ?_
  · rcases isEmpty_or_nonempty Z.Obj with h | ⟨⟨x⟩⟩
    · exact isNFoldSegal_suspension_curry_obj_of_isEmpty Z a h
    · exact TangleGeneral.Values.isNFoldSegal_of_retract (suspensionLevelRetractDiagram Z a x)
        (isNFoldSegal_tensor (isNFoldSegal_discreteDiagram _) hZ)
  · have hc : ∀ {K : Fin n → SimplexCategory} {j : SimplexCategoryᵒᵖ}
        (p : SuspensionSimplex Z ((consFunctor n).obj (⦋0⦌, K)) j), IsConstantMap p.1.1.down :=
      fun p => congrArg p.1.1.down.toOrderHom (Subsingleton.elim (α := Fin 1) _ _)
    refine @isWeakEquivalence_of_isIso _ _ _ ((NatTrans.isIso_iff_isIso_app _).2 fun j =>
      (isIso_iff_bijective _).2 ⟨fun p q h => ?_, fun q => ?_⟩)
    · exact SuspensionSimplex.ext_of_isConstantMap
        ((Category.id_comp _).symm.trans ((congrArg (fun t => t.1.1.down) h).trans
          (Category.id_comp _))) (hc p)
    · exact ⟨⟨(q.1.1, none), iff_of_true rfl (hc q)⟩,
        (SuspensionSimplex.ext_of_isConstantMap (Category.id_comp q.1.1.down).symm (hc q)).symm⟩

end Suspension

/-- The levels of a suspension are Kan complexes. -/
theorem kanComplex_suspension_obj {Z : NUpleSimplicialSpace.{u} n}
    (kZ : ∀ k, SSet.KanComplex (Z.obj k)) (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((suspension.obj Z).obj K) :=
  have := kZ (op (restIndex K.unop))
  kanComplex_suspensionLevel Z K.unop

/-- In an n-fold Segal space setting the entries above a `0` to `0` gives a weakly equivalent
level. -/
theorem isWeakEquivalence_map_toZeroAbove {X : NUpleSimplicialSpace.{u} n} (h : IsNFoldSegal X)
    (i : Fin n) (v : Fin n → SimplexCategory) (hv : v i = ⦋0⦌) :
    Canon.IsWeakEquivalence (X.map (Canon.MultiSimplicialSpace.toZeroAbove i v).op) := by
  have hM : (freezeFunctor i v).obj v = v := by
    funext j
    simp only [freezeFunctor, Functor.pi'_obj]
    split_ifs with h₁ h₂
    · rfl
    · exact h₂ ▸ hv.symm
    · rfl
  have hz : (freezeFunctor i v).obj (zeroIndex n) = Canon.MultiSimplicialSpace.zeroAbove i v := by
    funext j
    simp only [freezeFunctor, Functor.pi'_obj, Canon.MultiSimplicialSpace.zeroAbove]
    split_ifs
    all_goals first
      | rfl
      | exact (by assumption : j = i) ▸ hv.symm
      | omega
  have hmap : Canon.MultiSimplicialSpace.toZeroAbove i v =
      eqToHom hM.symm ≫ (freezeFunctor i v).map (toZero v) ≫ eqToHom hz := by
    funext j
    by_cases hj : i ≤ j
    · have : Canon.MultiSimplicialSpace.zeroAbove i v j = ⦋0⦌ := by
        rcases hj.eq_or_lt with rfl | hj
        · exact (if_neg (lt_irrefl _)).trans hv
        · exact if_pos hj
      have : Subsingleton (v j ⟶ Canon.MultiSimplicialSpace.zeroAbove i v j) := by
        rw [this]; infer_instance
      exact Subsingleton.elim _ _
    · have hj' : j < i := not_le.1 hj
      have e : ∀ {F : (Fin n → SimplexCategory) ⥤ SimplexCategory}
          (_ : F = (Functor.const _).obj (v j)) (hh : F.obj v = F.obj (zeroIndex n)),
          F.map (toZero v) = eqToHom hh := by
        rintro F rfl hh
        rfl
      have hL : (freezeFunctor i v).map (toZero v) j = eqToHom (by
          simp only [freezeFunctor, Functor.pi'_obj, if_pos hj']; rfl) := e (if_pos hj') _
      rw [Pi.comp_apply, Pi.comp_apply, hL, Functor.eqToHom_proj, Functor.eqToHom_proj,
        eqToHom_trans, eqToHom_trans, Canon.MultiSimplicialSpace.toZeroAbove,
        dif_neg (not_lt.2 hj'.le)]
  rw [hmap, op_comp, op_comp, X.map_comp, X.map_comp]
  exact (Bridge.isWeakEquivalence_iff _).2
    (((isWeakEquivalence_of_isIso _).comp (h.2 i v v)).comp (isWeakEquivalence_of_isIso _))

open Canon.vertexProducts in
/-- Over a split index an (n+1)-fold Segal space is constant above every inner direction. -/
theorem isConstantAbove_splitFirstIndex {P : NUpleSimplicialSpace.{u} (n + 1)}
    (hP : IsNFoldSegal P) (i : Fin n) :
    IsConstantAbove ((splitFirstIndex n).obj P) i := by
  rintro ⟨⟨a, ⟨v⟩⟩, hv⟩
  exact isWeakEquivalence_map_toZeroAbove (hP.curry_obj a.unop) i v hv

open Canon.vertexProducts in
/-- The suspension of an n-fold Segal space is constant above every inner direction. -/
theorem isConstantAbove_splitSuspension {C : NUpleSimplicialSpace.{u} n} (hC : IsNFoldSegal C)
    (i : Fin n) : IsConstantAbove ((splitSuspension n).obj C) i :=
  isConstantAbove_splitFirstIndex
    (isNFoldSegal_suspension_obj hC fun k => hC.1.kanComplex_obj i k.unop) i

open Canon.vertexProducts in
/-- Products of diagrams constant above a direction are. -/
theorem isConstantAbove_tensor {X Y : SplitIndex n ⥤ SSet.{u}} {i : Fin n}
    (hX : IsConstantAbove X i) (hY : IsConstantAbove Y i) : IsConstantAbove (X ⊗ Y) i :=
  fun k => Canon.IsWeakEquivalence.tensorHom (hX k) (hY k)

open Canon.vertexProducts in
/-- The product of an (n+1)-fold Segal space with the suspension of an n-fold one is constant
above every inner direction. -/
theorem isConstantAbove_tensor_splitSuspension {P : NUpleSimplicialSpace.{u} (n + 1)}
    (hP : IsNFoldSegal P) {C : NUpleSimplicialSpace.{u} n} (hC : IsNFoldSegal C) (i : Fin n) :
    IsConstantAbove ((splitFirstIndex n).obj P ⊗ (splitSuspension n).obj C) i :=
  isConstantAbove_tensor (isConstantAbove_splitFirstIndex hP i)
    (isConstantAbove_splitSuspension hC i)

open Canon.vertexProducts in
/-- So is the product with the suspension of the point. -/
theorem isConstantAbove_tensor_splitSuspension_unit {P : NUpleSimplicialSpace.{u} (n + 1)}
    (hP : IsNFoldSegal P) (i : Fin n) :
    IsConstantAbove ((splitFirstIndex n).obj P ⊗
      (splitSuspension n).obj (𝟙_ (NUpleSimplicialSpace.{u} n))) i :=
  isConstantAbove_tensor_splitSuspension hP
    (isNFoldSegal_of_forall_isTerminal _ fun _ => ⟨isTerminalTensorUnit⟩) i

open Canon.vertexProducts in
/-- So is the product with the suspension of the diagram with no simplices. -/
theorem isConstantAbove_tensor_splitSuspension_emptyDiagram {P : NUpleSimplicialSpace.{u} (n + 1)}
    (hP : IsNFoldSegal P) (i : Fin n) :
    IsConstantAbove ((splitFirstIndex n).obj P ⊗ (splitSuspension n).obj (emptyDiagram n)) i :=
  isConstantAbove_tensor_splitSuspension hP
    (isNFoldSegal_of_forall_isEmpty _ fun _ => ⟨fun z => PEmpty.elim z⟩) i

/-- The source and the target of a suspended monad inclusion are fold Segal spaces with Kan
levels. -/
theorem IsSuspendedMonadInclusion.isNFoldSegal {A B : NUpleSimplicialSpace.{u} n} {f : A ⟶ B}
    (hf : IsSuspendedMonadInclusion f) :
    (IsNFoldSegal A ∧ ∀ k, SSet.KanComplex (A.obj k)) ∧
      IsNFoldSegal B ∧ ∀ k, SSet.KanComplex (B.obj k) := by
  induction hf with
  | @monad m R i hi =>
    have h := isCompleteNFoldSegal_fullSub hi.1 (monadComponent i)
    exact ⟨⟨h.1, fun k => h.2.1 k.unop⟩, hi.1.1, fun k => hi.1.2.1 k.unop⟩
  | suspend _ ih =>
    exact ⟨⟨isNFoldSegal_suspension_obj ih.1.1 ih.1.2, kanComplex_suspension_obj ih.1.2⟩,
      isNFoldSegal_suspension_obj ih.2.1 ih.2.2, kanComplex_suspension_obj ih.2.2⟩

end HigherFusion.Condensation
