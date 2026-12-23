import Canon.AlgebraicTopology.Quasicategory.JoinSlice
import Canon.InfinityCat.Cofinal
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.OverVertexFibration

/-!
# The slice over a vertex, as simplices of one dimension more

A simplex of the slice over a vertex in join form is the same thing as a simplex of one
dimension more whose last vertex is the given one; so the projection of the slice of a
quasicategory is a right fibration.
-/

open CategoryTheory MonoidalCategory Limits Simplicial Opposite
open AugmentedSimplexCategory (equivAugmentedSimplicialObject inclusion inl inr
  inr_comp_tensorHom)

universe u

namespace Export

namespace SliceOverVertexBridge

/-- The trivial augmentation of a simplicial set, as a presheaf on `Δ₊`. -/
noncomputable abbrev aug (X : SSet.{u}) : AugmentedSimplexCategoryᵒᵖ ⥤ Type u :=
  equivAugmentedSimplicialObject.inverse.obj ((SimplicialObject.trivAugmentation _).obj X)

/-- The map from an object of `Δ₊` to the terminal one. -/
def toPoint (b : AugmentedSimplexCategory) : b ⟶ WithInitial.of ⦋0⦌ :=
  match b with
  | WithInitial.of y => (SimplexCategory.const y ⦋0⦌ 0 : y ⟶ ⦋0⦌)
  | WithInitial.star => WithInitial.starInitial.to _

/-- The terminal object of `Δ₊` receives one map from each object. -/
theorem eq_toPoint {b : AugmentedSimplexCategory} (f : b ⟶ WithInitial.of ⦋0⦌) :
    f = toPoint b := by
  cases b
  · exact @Subsingleton.elim (_ ⟶ ⦋0⦌) _ _ _
  · exact @Subsingleton.elim PUnit _ _ _

/-- The inclusion of the added last vertex. -/
theorem inr_point (n : SimplexCategory) :
    AugmentedSimplexCategory.inr' n ⦋0⦌ =
      SimplexCategory.const ⦋0⦌ ⦋n.len + 1⦌ (Fin.last _) := by
  refine SimplexCategory.Hom.ext_zero_left _ _ ?_
  rw [AugmentedSimplexCategory.inr'_eval]
  exact Fin.ext rfl

/-- The inclusion of the initial face. -/
theorem inl_point (n : SimplexCategory) :
    AugmentedSimplexCategory.inl' n ⦋0⦌ = SSet.overVertex.initialFace n := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_))
  rw [AugmentedSimplexCategory.inl'_eval]
  exact Fin.ext rfl

/-- Adding a last vertex to a map is the ordinal sum with the point. -/
theorem whiskerRight_point {m n : SimplexCategory} (θ : m ⟶ n) :
    WithInitial.down (inclusion.map θ ▷ WithInitial.of ⦋0⦌) = SSet.overVertex.extendLast θ := by
  have hl : AugmentedSimplexCategory.inl' m ⦋0⦌ ≫
      WithInitial.down (inclusion.map θ ▷ WithInitial.of ⦋0⦌) =
        θ ≫ AugmentedSimplexCategory.inl' n ⦋0⦌ :=
    AugmentedSimplexCategory.inl_comp_tensorHom (inclusion.map θ) (𝟙 (WithInitial.of ⦋0⦌))
  have hr : AugmentedSimplexCategory.inr' m ⦋0⦌ ≫
      WithInitial.down (inclusion.map θ ▷ WithInitial.of ⦋0⦌) =
        𝟙 ⦋0⦌ ≫ AugmentedSimplexCategory.inr' n ⦋0⦌ :=
    AugmentedSimplexCategory.inr_comp_tensorHom (inclusion.map θ) (𝟙 (WithInitial.of ⦋0⦌))
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_))
  induction i using Fin.lastCases with
  | last =>
    refine Eq.trans ?_ (SSet.overVertex.extendLast_last θ).symm
    rw [inr_point, inr_point, Category.id_comp] at hr
    exact congrArg (fun k : ⦋0⦌ ⟶ ⦋n.len + 1⦌ ↦ k.toOrderHom 0) hr
  | cast i =>
    refine Eq.trans ?_ (SSet.overVertex.extendLast_castSucc θ i).symm
    rw [inl_point, inl_point] at hl
    exact congrArg (fun k : m ⟶ ⦋n.len + 1⦌ ↦ k.toOrderHom i) hl

variable {C : SSet.{u}} (x : C _⦋0⦌)

/-- The one vertex of the point. -/
def pt : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0

/-- The component at the point of a simplex of the slice in join form. -/
noncomputable def leg {n : SimplexCategory} (η : (SSet.sliceOverVertex x).obj (op n)) :
    C _⦋n.len + 1⦌ :=
  η.1.app (op (WithInitial.of ⦋0⦌)) pt

/-- The component at the point ends at the vertex. -/
theorem map_last_leg {n : SimplexCategory} (η : (SSet.sliceOverVertex x).obj (op n)) :
    C.map (SimplexCategory.const ⦋0⦌ ⦋n.len + 1⦌ (Fin.last _)).op (leg x η) = x := by
  rw [← inr_point]
  refine (η.2 (op (WithInitial.of ⦋0⦌)) pt).trans ?_
  change C.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x
  rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, C.map_id]
  rfl

/-- The component at the point is natural in the simplex. -/
theorem leg_map {m n : SimplexCategory} (θ : m ⟶ n)
    (η : (SSet.sliceOverVertex x).obj (op n)) :
    leg x ((SSet.sliceOverVertex x).map θ.op η) =
      C.map (SSet.overVertex.extendLast θ).op (leg x η) := by
  rw [← whiskerRight_point]
  rfl

/-- A simplex of the slice is fixed by its component at the point. -/
theorem leg_injective {n : SimplexCategory} :
    Function.Injective (leg x : (SSet.sliceOverVertex x).obj (op n) → C _⦋n.len + 1⦌) := by
  intro η η' h
  refine Subtype.ext (NatTrans.ext (funext fun b ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_))
  obtain rfl : σ = (aug (Δ[0] : SSet.{u})).map (toPoint b.unop).op pt := by
    obtain ⟨_ | _⟩ := b
    · exact (SSet.stdSimplex.objEquiv.subsingleton :
        Subsingleton ((Δ[0] : SSet.{u}).obj _)).elim _ _
    · exact Types.terminalIso.toEquiv.injective (Subsingleton.elim _ _)
  refine (NatTrans.naturality_apply η.1 (toPoint b.unop).op pt).trans ?_
  refine Eq.trans ?_ (NatTrans.naturality_apply η'.1 (toPoint b.unop).op pt).symm
  exact congrArg (fun z ↦ (aug C).map ((WithInitial.of n) ◁ toPoint b.unop).op z) h

/-- A simplex of one dimension more ending at the vertex gives a simplex of the slice. -/
noncomputable def ofLast {n : SimplexCategory}
    (σ : (SSet.overVertex x).obj (op n)) : (SSet.sliceOverVertex x).obj (op n) :=
  ⟨{ app := fun b ↦ ↾fun _ ↦ (aug C).map ((WithInitial.of n) ◁ toPoint b.unop).op σ.1
     naturality := fun b b' g ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ by
       show (aug C).map ((WithInitial.of n) ◁ toPoint b'.unop).op σ.1 =
         (aug C).map ((WithInitial.of n) ◁ g.unop).op
           ((aug C).map ((WithInitial.of n) ◁ toPoint b.unop).op σ.1)
       have key : (WithInitial.of n) ◁ toPoint b'.unop =
           (WithInitial.of n) ◁ g.unop ≫ (WithInitial.of n) ◁ toPoint b.unop := by
         rw [← MonoidalCategory.whiskerLeft_comp, eq_toPoint (g.unop ≫ _)]
       rw [key, op_comp]
       exact Functor.map_comp_apply (aug C) _ _ _ },
   by
    rintro ⟨b⟩ τ
    cases b with
    | star => exact Types.terminalIso.toEquiv.injective (Subsingleton.elim _ _)
    | of y =>
      change (aug C).map (inr (WithInitial.of n) (WithInitial.of y)).op
        ((aug C).map ((WithInitial.of n) ◁ toPoint (WithInitial.of y)).op σ.1) = _
      have key : inr (WithInitial.of n) (WithInitial.of y) ≫
          (WithInitial.of n) ◁ toPoint (WithInitial.of y) =
            toPoint (WithInitial.of y) ≫ inr (WithInitial.of n) (WithInitial.of ⦋0⦌) := by
        rw [← MonoidalCategory.id_tensorHom, inr_comp_tensorHom]
      refine (Functor.map_comp_apply (aug C) _ _ _).symm.trans ?_
      rw [← op_comp, key, op_comp]
      refine (Functor.map_comp_apply (aug C) _ _ _).trans ?_
      change C.map _ (C.map (AugmentedSimplexCategory.inr' n ⦋0⦌).op σ.1) = C.map _ x
      rw [inr_point]
      exact congrArg _ σ.2⟩

/-- The component at the point of the simplex made from a simplex is that simplex. -/
theorem leg_ofLast {n : SimplexCategory} (σ : (SSet.overVertex x).obj (op n)) :
    leg x (ofLast x σ) = σ.1 := by
  show (aug C).map ((WithInitial.of n) ◁ toPoint (WithInitial.of ⦋0⦌)).op σ.1 = σ.1
  rw [← eq_toPoint (𝟙 _), MonoidalCategory.whiskerLeft_id, op_id]
  exact Functor.map_id_apply (aug C) (op (WithInitial.of n ⊗ WithInitial.of ⦋0⦌)) _

/-- The slice over a vertex in join form is the model by simplices of one dimension more. -/
noncomputable def iso : SSet.sliceOverVertex x ≅ SSet.overVertex x :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun η ↦ ⟨leg x η, map_last_leg x η⟩
      invFun := fun σ ↦ ofLast x σ
      left_inv := fun _ ↦ leg_injective x (leg_ofLast x _)
      right_inv := fun σ ↦ Subtype.ext (leg_ofLast x σ) })
    fun θ ↦ ConcreteCategory.hom_ext _ _ fun η ↦ Subtype.ext (leg_map x θ.unop η)

/-- The component at the empty ordinal of a simplex of the slice is the initial face of its
component at the point. -/
theorem app_star_eq {n : SimplexCategory} (η : (SSet.sliceOverVertex x).obj (op n))
    (t : (aug (Δ[0] : SSet.{u})).obj (op WithInitial.star)) :
    (η.1.app (op WithInitial.star) t : C.obj (op n)) =
      C.map (SSet.overVertex.initialFace n).op (leg x η) := by
  obtain rfl : t = (aug (Δ[0] : SSet.{u})).map (toPoint WithInitial.star).op pt :=
    Types.terminalIso.toEquiv.injective (Subsingleton.elim _ _)
  refine (NatTrans.naturality_apply η.1 (toPoint WithInitial.star).op pt).trans ?_
  rw [← inl_point]
  rfl

end SliceOverVertexBridge

/-- For a quasicategory, any map from the slice over a vertex to it that reads a simplex at the
empty ordinal, as the projection does, is a right fibration. -/
theorem isRightFibration_of_app_star {C : SSet.{u}} [SSet.Quasicategory C] (x : C _⦋0⦌)
    (p : SSet.sliceOverVertex x ⟶ C)
    (hp : ∀ (n : SimplexCategory) (η : (SSet.sliceOverVertex x).obj (op n)) t,
      p.app (op n) η = η.1.app (op WithInitial.star) t) :
    InfinityCat.IsRightFibration p := by
  have t : (SliceOverVertexBridge.aug (Δ[0] : SSet.{u})).obj (op WithInitial.star) :=
    Types.terminalIso.inv PUnit.unit
  have e : p = (SliceOverVertexBridge.iso x).hom ≫ SSet.overVertex.forget x :=
    NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun η ↦
      (hp m.unop η t).trans (SliceOverVertexBridge.app_star_eq x η t))
  intro n i hi σ₀ τ w
  have := SSet.isRightFibration_overVertex_forget x n i hi
  subst e
  have sq : CommSq (σ₀ ≫ (SliceOverVertexBridge.iso x).hom) (SSet.horn (n + 1) i).ι
      (SSet.overVertex.forget x) τ := ⟨by rw [Category.assoc, w]⟩
  refine ⟨sq.lift ≫ (SliceOverVertexBridge.iso x).inv, ?_, ?_⟩
  · rw [sq.fac_left_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · rw [Category.assoc, Iso.inv_hom_id_assoc, sq.fac_right]

end Export
