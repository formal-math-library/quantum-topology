import Canon.Bridge.Proofs.Export.Higher.SliceOverVertex
import Mathlib.AlgebraicTopology.SimplicialSet.Op

/-!
# The slice under a vertex and the opposite of the slice over it

A simplex of the slice under a vertex is a simplex of one dimension more whose first vertex is
the given one, so the opposite of that slice is the slice over the vertex in the opposite.

## Main definitions and results

* `InfinityCat.SliceUnderVertexBridge.iso`: the isomorphism.
* `InfinityCat.SliceUnderVertexBridge.iso_hom_forget`: it is compatible with the projections.
-/

open CategoryTheory MonoidalCategory Limits Simplicial Opposite
open AugmentedSimplexCategory (inclusion inl inr inl_comp_tensorHom inl' inr' tensorObjOf)
open Export.SliceOverVertexBridge (aug toPoint eq_toPoint pt)

universe u

namespace InfinityCat.SliceUnderVertexBridge

/-- The comparison of `[n + 1]` with the ordinal sum `[0] ⊕ [n]`. -/
def castTensor (n : SimplexCategory) : ⦋n.len + 1⦌ ⟶ tensorObjOf ⦋0⦌ n :=
  SimplexCategory.mkHom ⟨fun i ↦ i.cast (by simp), fun _ _ h ↦ h⟩

/-- The comparison of the ordinal sum `[0] ⊕ [n]` with `[n + 1]`. -/
def uncastTensor (n : SimplexCategory) : tensorObjOf ⦋0⦌ n ⟶ ⦋n.len + 1⦌ :=
  SimplexCategory.mkHom ⟨fun i ↦ i.cast (by simp), fun _ _ h ↦ h⟩

/-- The two comparisons with the ordinal sum are inverse. -/
theorem castTensor_uncastTensor (n : SimplexCategory) : castTensor n ≫ uncastTensor n = 𝟙 _ :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl))

/-- The two comparisons with the ordinal sum are inverse. -/
theorem uncastTensor_castTensor (n : SimplexCategory) : uncastTensor n ≫ castTensor n = 𝟙 _ :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl))

/-- Adding a first vertex to a map. -/
def extendFirst {m n : SimplexCategory} (θ : m ⟶ n) : ⦋m.len + 1⦌ ⟶ ⦋n.len + 1⦌ :=
  SimplexCategory.rev.map (SSet.overVertex.extendLast (SimplexCategory.rev.map θ))

theorem extendFirst_zero {m n : SimplexCategory} (θ : m ⟶ n) :
    (extendFirst θ).toOrderHom 0 = 0 := by
  change ((SSet.overVertex.extendLast (SimplexCategory.rev.map θ)).toOrderHom
    (0 : Fin (m.len + 2)).rev).rev = 0
  rw [Fin.rev_zero]
  exact (congrArg Fin.rev (SSet.overVertex.extendLast_last _)).trans (Fin.rev_last _)

theorem extendFirst_succ {m n : SimplexCategory} (θ : m ⟶ n) (i : Fin (m.len + 1)) :
    (extendFirst θ).toOrderHom i.succ = (θ.toOrderHom i).succ := by
  change ((SSet.overVertex.extendLast (SimplexCategory.rev.map θ)).toOrderHom i.succ.rev).rev = _
  rw [Fin.rev_succ, SSet.overVertex.extendLast_castSucc, Fin.rev_castSucc]
  change ((θ.toOrderHom i.rev.rev).rev).rev.succ = _
  rw [Fin.rev_rev, Fin.rev_rev]

/-- The inclusion of the added first vertex. -/
theorem inl_point (n : SimplexCategory) :
    inl' ⦋0⦌ n = SimplexCategory.const ⦋0⦌ ⦋n.len + 1⦌ 0 ≫ castTensor n := by
  refine SimplexCategory.Hom.ext_zero_left _ _ ?_
  rw [AugmentedSimplexCategory.inl'_eval]
  exact Fin.ext rfl

/-- The inclusion of the last face. -/
theorem inr_point (n : SimplexCategory) :
    inr' ⦋0⦌ n = SimplexCategory.mkHom ⟨Fin.succ, fun _ _ h ↦ Fin.succ_le_succ_iff.2 h⟩ ≫
      castTensor n := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_))
  rw [AugmentedSimplexCategory.inr'_eval]
  refine Fin.ext ?_
  change 1 + i.val = i.val + 1
  omega

/-- Adding a first vertex to a map is the ordinal sum with the point. -/
theorem whiskerLeft_point {m n : SimplexCategory} (θ : m ⟶ n) :
    castTensor m ≫ WithInitial.down (WithInitial.of ⦋0⦌ ◁ inclusion.map θ) =
      extendFirst θ ≫ castTensor n := by
  have hl : inl' ⦋0⦌ m ≫ WithInitial.down (WithInitial.of ⦋0⦌ ◁ inclusion.map θ) =
      𝟙 ⦋0⦌ ≫ inl' ⦋0⦌ n :=
    AugmentedSimplexCategory.inl_comp_tensorHom (𝟙 (WithInitial.of ⦋0⦌)) (inclusion.map θ)
  have hr : inr' ⦋0⦌ m ≫ WithInitial.down (WithInitial.of ⦋0⦌ ◁ inclusion.map θ) =
      θ ≫ inr' ⦋0⦌ n :=
    AugmentedSimplexCategory.inr_comp_tensorHom (𝟙 (WithInitial.of ⦋0⦌)) (inclusion.map θ)
  rw [inl_point, inl_point, Category.assoc, Category.id_comp] at hl
  rw [inr_point, inr_point, Category.assoc] at hr
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_))
  induction i using Fin.cases with
  | zero =>
    refine (congrArg (fun k : ⦋0⦌ ⟶ tensorObjOf ⦋0⦌ n ↦ k.toOrderHom 0) hl).trans ?_
    exact (congrArg (castTensor n).toOrderHom (extendFirst_zero θ)).symm
  | succ i =>
    refine (congrArg (fun k : m ⟶ tensorObjOf ⦋0⦌ n ↦ k.toOrderHom i) hr).trans ?_
    exact (congrArg (castTensor n).toOrderHom (extendFirst_succ θ i)).symm

variable {C : SSet.{u}} (x : C _⦋0⦌)

/-- The component at the point of a simplex of the slice under a vertex, on the ordinal sum. -/
noncomputable def atPoint {n : SimplexCategory} (η : (SSet.sliceUnderVertex x).obj (op n)) :
    C.obj (op (tensorObjOf ⦋0⦌ n)) :=
  η.1.app (op (WithInitial.of ⦋0⦌)) pt

/-- The component at the point of a simplex of the slice under a vertex. -/
noncomputable def leg {n : SimplexCategory} (η : (SSet.sliceUnderVertex x).obj (op n)) :
    C _⦋n.len + 1⦌ :=
  C.map (castTensor n).op (atPoint x η)

/-- The component at the point starts at the vertex. -/
theorem map_first_leg {n : SimplexCategory} (η : (SSet.sliceUnderVertex x).obj (op n)) :
    C.map (SimplexCategory.const ⦋0⦌ ⦋n.len + 1⦌ 0).op (leg x η) = x := by
  rw [leg, ← Functor.map_comp_apply, ← op_comp, ← inl_point]
  refine (η.2 (op (WithInitial.of ⦋0⦌)) pt).trans ?_
  change C.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x
  rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, C.map_id]
  rfl

/-- The component at the point is natural in the simplex. -/
theorem leg_map {m n : SimplexCategory} (θ : m ⟶ n)
    (η : (SSet.sliceUnderVertex x).obj (op n)) :
    leg x ((SSet.sliceUnderVertex x).map θ.op η) = C.map (extendFirst θ).op (leg x η) := by
  let w : tensorObjOf ⦋0⦌ m ⟶ tensorObjOf ⦋0⦌ n :=
    WithInitial.down (WithInitial.of ⦋0⦌ ◁ inclusion.map θ)
  change C.map (castTensor m).op (C.map w.op (atPoint x η)) =
    C.map (extendFirst θ).op (C.map (castTensor n).op (atPoint x η))
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, whiskerLeft_point]

/-- A simplex of the slice under a vertex is fixed by its component at the point. -/
theorem leg_injective {n : SimplexCategory} :
    Function.Injective (leg x : (SSet.sliceUnderVertex x).obj (op n) → C _⦋n.len + 1⦌) := by
  intro η η' h
  have h' := congrArg (C.map (uncastTensor n).op) h
  simp only [leg, ← Functor.map_comp_apply, ← op_comp, uncastTensor_castTensor, op_id,
    Functor.map_id_apply] at h'
  change (η.1.app (op (WithInitial.of ⦋0⦌)) pt : C.obj (op (tensorObjOf ⦋0⦌ n))) =
    η'.1.app (op (WithInitial.of ⦋0⦌)) pt at h'
  refine Subtype.ext (NatTrans.ext (funext fun b ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_))
  obtain rfl : σ = (aug (Δ[0] : SSet.{u})).map (toPoint b.unop).op pt := by
    obtain ⟨_ | _⟩ := b
    · exact (SSet.stdSimplex.objEquiv.subsingleton :
        Subsingleton ((Δ[0] : SSet.{u}).obj _)).elim _ _
    · exact Types.terminalIso.toEquiv.injective (Subsingleton.elim _ _)
  refine (NatTrans.naturality_apply η.1 (toPoint b.unop).op pt).trans ?_
  refine Eq.trans ?_ (NatTrans.naturality_apply η'.1 (toPoint b.unop).op pt).symm
  exact congrArg (fun z ↦ (aug C).map (toPoint b.unop ▷ WithInitial.of n).op z) h'

/-- A simplex of one dimension more starting at the vertex gives one of the slice under it. -/
noncomputable def ofFirst {n : SimplexCategory} (σ : C _⦋n.len + 1⦌)
    (hσ : C.map (SimplexCategory.const ⦋0⦌ ⦋n.len + 1⦌ 0).op σ = x) :
    (SSet.sliceUnderVertex x).obj (op n) :=
  ⟨{ app := fun b ↦ ↾fun _ ↦
       (aug C).map (toPoint b.unop ▷ WithInitial.of n).op (C.map (uncastTensor n).op σ)
     naturality := fun b b' g ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ by
       show (aug C).map (toPoint b'.unop ▷ WithInitial.of n).op (C.map (uncastTensor n).op σ) =
         (aug C).map (g.unop ▷ WithInitial.of n).op
           ((aug C).map (toPoint b.unop ▷ WithInitial.of n).op (C.map (uncastTensor n).op σ))
       have key : toPoint b'.unop ▷ WithInitial.of n =
           g.unop ▷ WithInitial.of n ≫ toPoint b.unop ▷ WithInitial.of n := by
         rw [← MonoidalCategory.comp_whiskerRight, eq_toPoint (g.unop ≫ _)]
       rw [key, op_comp]
       exact Functor.map_comp_apply (aug C) _ _ _ },
   by
    rintro ⟨b⟩ τ
    cases b with
    | star => exact Types.terminalIso.toEquiv.injective (Subsingleton.elim _ _)
    | of y =>
      change (aug C).map (inl (WithInitial.of y) (WithInitial.of n)).op
        ((aug C).map (toPoint (WithInitial.of y) ▷ WithInitial.of n).op
          (C.map (uncastTensor n).op σ)) = _
      have key : inl (WithInitial.of y) (WithInitial.of n) ≫
          toPoint (WithInitial.of y) ▷ WithInitial.of n =
            toPoint (WithInitial.of y) ≫ inl (WithInitial.of ⦋0⦌) (WithInitial.of n) := by
        rw [← MonoidalCategory.tensorHom_id, inl_comp_tensorHom]
      refine (Functor.map_comp_apply (aug C) _ _ _).symm.trans ?_
      rw [← op_comp, key, op_comp]
      refine (Functor.map_comp_apply (aug C) _ _ _).trans ?_
      change C.map _ (C.map (inl' ⦋0⦌ n).op (C.map (uncastTensor n).op σ)) = C.map _ x
      rw [inl_point, ← Functor.map_comp_apply C (uncastTensor n).op, ← op_comp, Category.assoc,
        castTensor_uncastTensor, Category.comp_id]
      exact congrArg _ hσ⟩

/-- The component at the point of the simplex made from a simplex is that simplex. -/
theorem leg_ofFirst {n : SimplexCategory} (σ : C _⦋n.len + 1⦌)
    (hσ : C.map (SimplexCategory.const ⦋0⦌ ⦋n.len + 1⦌ 0).op σ = x) :
    leg x (ofFirst x σ hσ) = σ := by
  show C.map (castTensor n).op ((aug C).map (toPoint (WithInitial.of ⦋0⦌) ▷ WithInitial.of n).op
    (C.map (uncastTensor n).op σ)) = σ
  rw [← eq_toPoint (𝟙 _), MonoidalCategory.id_whiskerRight, op_id]
  refine (congrArg (C.map (castTensor n).op) (Functor.map_id_apply (aug C)
    (op (WithInitial.of ⦋0⦌ ⊗ WithInitial.of n)) _)).trans ?_
  rw [← Functor.map_comp_apply, ← op_comp, castTensor_uncastTensor, op_id, Functor.map_id_apply]

/-- The component at the empty ordinal is the last face of the component at the point. -/
theorem app_star_eq {n : SimplexCategory} (η : (SSet.sliceUnderVertex x).obj (op n))
    (t : (aug (Δ[0] : SSet.{u})).obj (op WithInitial.star)) :
    (η.1.app (op WithInitial.star) t : C.obj (op n)) =
      C.map (SimplexCategory.mkHom ⟨Fin.succ, fun _ _ h ↦ Fin.succ_le_succ_iff.2 h⟩ :
        n ⟶ ⦋n.len + 1⦌).op (leg x η) := by
  obtain rfl : t = (aug (Δ[0] : SSet.{u})).map (toPoint WithInitial.star).op pt :=
    Types.terminalIso.toEquiv.injective (Subsingleton.elim _ _)
  refine (NatTrans.naturality_apply η.1 (toPoint WithInitial.star).op pt).trans ?_
  rw [leg, ← Functor.map_comp_apply, ← op_comp, ← inr_point]
  rfl

/-- The first vertex, read in the opposite, is the last one. -/
theorem rev_const_last (n : ℕ) :
    SimplexCategory.rev.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last _)) =
      SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0 :=
  SimplexCategory.Hom.ext_zero_left _ _ (Fin.rev_last _)

/-- A simplex of the opposite of the slice under `x` as one of the slice over `x` in `Cᵒᵖ`. -/
noncomputable def toOver {a : SimplexCategoryᵒᵖ} (η : (SSet.sliceUnderVertex x).op.obj a) :
    (SSet.overVertex (SSet.opObjEquiv.symm x : C.op _⦋0⦌)).obj a :=
  ⟨SSet.opObjEquiv.symm (leg x (n := a.unop) (SSet.opObjEquiv η)), by
    rw [SSet.op_map, Quiver.Hom.unop_op, rev_const_last, Equiv.apply_symm_apply]
    exact congrArg SSet.opObjEquiv.symm (map_first_leg x _)⟩

/-- Every simplex of the slice over `x` in `Cᵒᵖ` comes from exactly one of the slice under `x`. -/
theorem toOver_bijective (a : SimplexCategoryᵒᵖ) :
    Function.Bijective (toOver x : (SSet.sliceUnderVertex x).op.obj a → _) := by
  refine ⟨fun η η' h ↦ leg_injective x (congrArg (fun σ ↦ σ.1) h), fun σ ↦ ?_⟩
  have h := congrArg SSet.opObjEquiv σ.2
  rw [SSet.op_map, Quiver.Hom.unop_op, rev_const_last, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply] at h
  exact ⟨SSet.opObjEquiv.symm (ofFirst x (SSet.opObjEquiv σ.1) h),
    Subtype.ext (leg_ofFirst x (SSet.opObjEquiv σ.1) h)⟩

/-- The opposite of the slice under a vertex is the slice over it in the opposite. -/
noncomputable def iso :
    (SSet.sliceUnderVertex x).op ≅ SSet.overVertex (SSet.opObjEquiv.symm x : C.op _⦋0⦌) :=
  NatIso.ofComponents (fun a ↦ (Equiv.ofBijective _ (toOver_bijective x a)).toIso)
    fun {a b} θ ↦ by
      refine ConcreteCategory.hom_ext _ _ fun η ↦ Subtype.ext ?_
      exact ((leg_map x (SimplexCategory.rev.map θ.unop) (SSet.opObjEquiv η)).trans
        (congrArg (fun g : b.unop ⟶ a.unop ↦ (C.map (SimplexCategory.rev.map
          (SSet.overVertex.extendLast g)).op (leg x (SSet.opObjEquiv η)) : C _⦋b.unop.len + 1⦌))
            (SimplexCategory.rev_map_rev_map θ.unop)))

/-- The isomorphism with the slice over the vertex in the opposite is compatible with any
projection that reads a simplex at the empty ordinal. -/
theorem iso_hom_forget (q : SSet.sliceUnderVertex x ⟶ C)
    (hq : ∀ (n : SimplexCategory) (η : (SSet.sliceUnderVertex x).obj (op n)) t,
      q.app (op n) η = η.1.app (op WithInitial.star) t) :
    (iso x).hom ≫ SSet.overVertex.forget _ = SSet.opFunctor.map q := by
  refine SSet.hom_ext fun a ↦ ConcreteCategory.hom_ext _ _ fun η ↦ ?_
  refine Eq.trans ?_ (congrArg SSet.opObjEquiv.symm ((hq a.unop (SSet.opObjEquiv η)
    (Types.terminalIso.inv PUnit.unit)).trans (app_star_eq x _ _))).symm
  change SSet.opObjEquiv.symm (C.map (SimplexCategory.rev.map
    (SSet.overVertex.initialFace a.unop)).op (leg x _)) = _
  refine congrArg (fun f ↦ SSet.opObjEquiv.symm (C.map (Quiver.Hom.op f) _)) ?_
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_))
  change (i.rev.castSucc).rev = i.succ
  rw [Fin.rev_castSucc, Fin.rev_rev]

end InfinityCat.SliceUnderVertexBridge
