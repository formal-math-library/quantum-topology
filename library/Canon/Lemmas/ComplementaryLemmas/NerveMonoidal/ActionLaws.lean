/-
The laws of an action of a monoidal category, for families in the nerves.
-/
import Canon.Lemmas.ComplementaryLemmas.NerveMonoidal.Action
import Canon.Lemmas.ComplementaryLemmas.NerveMonoidal.Pentagon

/-!
# The laws of an action in the nerve

The associativity and the unitality of an action of a monoidal category are natural transformations
between families of vertices of the nerves.  The pentagon and the triangle hold for them.

## Main definitions and results

* `ComplementaryLemmas.NerveMonoidal.actAssociatorAt`, `actUnitorAt`: the associativity and the unitality
  at families.
* `ComplementaryLemmas.NerveMonoidal.act_pentagon`, `act_triangle`: the two laws.
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet InfinityCat
  MonoidalLeftAction

namespace ComplementaryLemmas.NerveMonoidal

variable {C M : Type u} [Category.{v} C] [MonoidalCategory C] [Category.{v} M]
  [MonoidalLeftAction C M] {K : SSet.{max u v}}

/-- The associativity of an action at three families. -/
noncomputable abbrev actAssociatorAt (a b : K ⟶ nerve C) (m : K ⟶ nerve M) :
    K ⊗ Δ[1] ⟶ nerve M :=
  lift a (lift b m) ▷ Δ[1] ≫ (nerveActAssociator C M).h

variable (C) in
/-- The unitality of an action at a family. -/
noncomputable abbrev actUnitorAt (m : K ⟶ nerve M) : K ⊗ Δ[1] ⟶ nerve M :=
  m ▷ Δ[1] ≫ (nerveActUnitor C M).h

section Ends

variable (a b : K ⟶ nerve C) (m : K ⟶ nerve M)

theorem ι₀_actAssociatorAt :
    ι₀ ≫ actAssociatorAt a b m = lift (lift a b ≫ nerveTensor C) m ≫ nerveAct C M := by
  rw [actAssociatorAt, ι₀_comp_assoc, Homotopy.h₀]
  rfl

theorem ι₁_actAssociatorAt :
    ι₁ ≫ actAssociatorAt a b m = lift a (lift b m ≫ nerveAct C M) ≫ nerveAct C M := by
  rw [actAssociatorAt, ι₁_comp_assoc, Homotopy.h₁]
  rfl

theorem ι₀_actUnitorAt :
    ι₀ ≫ actUnitorAt C m = lift (const (nerveUnit C)) m ≫ nerveAct C M := by
  rw [actUnitorAt, ι₀_comp_assoc, Homotopy.h₀]
  rfl

theorem ι₁_actUnitorAt : ι₁ ≫ actUnitorAt C m = m := by
  rw [actUnitorAt, ι₁_comp_assoc, Homotopy.h₁, Category.comp_id]

end Ends

section Components

variable {a b : K ⟶ nerve C} {m : K ⟶ nerve M} {k : K _⦋0⦌} {x y : C} {z z' : M}

theorem act_app_zero (ha : a.app _ k = ComposableArrows.mk₀ x)
    (hm : m.app _ k = ComposableArrows.mk₀ z) :
    (lift a m ≫ nerveAct C M).app _ k = ComposableArrows.mk₀ (x ⊙ₗ z) :=
  (congrArg ((nerveAct C M).app _) (Prod.ext ha hm)).trans (nerveAct_mk₀ x z)

theorem componentAt_actAssociatorAt (ha : a.app _ k = ComposableArrows.mk₀ x)
    (hb : b.app _ k = ComposableArrows.mk₀ y) (hm : m.app _ k = ComposableArrows.mk₀ z) :
    componentAt (actAssociatorAt a b m) k = ComposableArrows.mk₁ (αₗ x y z).hom :=
  (componentAt_whisker _ _ (Prod.ext ha (Prod.ext hb hm))).trans
    (nerveActAssociator_component x y z)

theorem componentAt_actUnitorAt (hm : m.app _ k = ComposableArrows.mk₀ z) :
    componentAt (actUnitorAt C m) k = ComposableArrows.mk₁ (λₗ z : 𝟙_ C ⊙ₗ z ≅ z).hom :=
  (componentAt_whisker _ _ hm).trans (nerveActUnitor_component z)

theorem componentAt_actOn {t : K ⊗ Δ[1] ⟶ nerve C} {f : x ⟶ y}
    (ht : componentAt t k = ComposableArrows.mk₁ f) (hm : m.app _ k = ComposableArrows.mk₀ z) :
    componentAt (lift t (fst _ _ ≫ m) ≫ nerveAct C M) k = ComposableArrows.mk₁ (f ⊵ₗ z) :=
  (congrArg ((nerveAct C M).app _) (Prod.ext ht (app_σ_zero hm))).trans
    ((nerveAct_mk₁ f (𝟙 z)).trans (congrArg ComposableArrows.mk₁ (actionHom_id f z)))

theorem componentAt_actBy {t : K ⊗ Δ[1] ⟶ nerve M} {f : z ⟶ z'}
    (ht : componentAt t k = ComposableArrows.mk₁ f) (ha : a.app _ k = ComposableArrows.mk₀ x) :
    componentAt (lift (fst _ _ ≫ a) t ≫ nerveAct C M) k = ComposableArrows.mk₁ (x ⊴ₗ f) :=
  (congrArg ((nerveAct C M).app _) (Prod.ext (app_σ_zero ha) ht)).trans
    ((nerveAct_mk₁ (𝟙 x) f).trans (congrArg ComposableArrows.mk₁ (id_actionHom x f)))

end Components

/-- **The pentagon of an action** for families in the nerves. -/
theorem act_pentagon (a b c : K ⟶ nerve C) (m : K ⟶ nerve M) : ∃ u v,
    IsCompositeTransformation (lift (associatorAt a b c) (fst _ _ ≫ m) ≫ nerveAct C M)
      (actAssociatorAt a (lift b c ≫ nerveTensor C) m) u ∧
    IsCompositeTransformation u (lift (fst _ _ ≫ a) (actAssociatorAt b c m) ≫ nerveAct C M) v ∧
    IsCompositeTransformation (actAssociatorAt (lift a b ≫ nerveTensor C) c m)
      (actAssociatorAt a b (lift c m ≫ nerveAct C M)) v := by
  obtain ⟨u, hu, u₀, u₁⟩ := exists_isComposite
    (r := lift (associatorAt a b c) (fst _ _ ≫ m) ≫ nerveAct C M)
    (s := actAssociatorAt a (lift b c ≫ nerveTensor C) m) (by
      rw [ι₀_actAssociatorAt, comp_lift_assoc, ι₁_associatorAt, ι₁_fst_assoc])
  obtain ⟨v, hv, v₀, v₁⟩ := exists_isComposite (r := u)
    (s := lift (fst _ _ ≫ a) (actAssociatorAt b c m) ≫ nerveAct C M) (by
      rw [u₁, ι₁_actAssociatorAt, comp_lift_assoc, ι₀_actAssociatorAt, ι₀_fst_assoc])
  refine ⟨u, v, hu, hv, isComposite_of_components ?_ ?_ ?_ fun k => ?_⟩
  · rw [ι₁_actAssociatorAt, ι₀_actAssociatorAt]
  · rw [v₀, u₀, ι₀_actAssociatorAt, comp_lift_assoc, ι₀_associatorAt, ι₀_fst_assoc]
  · rw [v₁, ι₁_actAssociatorAt, comp_lift_assoc, ι₁_actAssociatorAt, ι₁_fst_assoc]
  · obtain ⟨w, hw⟩ := ComposableArrows.mk₀_surjective (a.app _ k)
    obtain ⟨x, hx⟩ := ComposableArrows.mk₀_surjective (b.app _ k)
    obtain ⟨y, hy⟩ := ComposableArrows.mk₀_surjective (c.app _ k)
    obtain ⟨z, hz⟩ := ComposableArrows.mk₀_surjective (m.app _ k)
    have h₁ := componentAt_actOn (componentAt_associatorAt hw hx hy) hz
    have h₂ := componentAt_actAssociatorAt hw (tensor_app_zero hx hy) hz
    have h₃ := componentAt_actBy (componentAt_actAssociatorAt hx hy hz) hw
    refine ⟨_, _, _, _, _, componentAt_actAssociatorAt (tensor_app_zero hw hx) hy hz,
      componentAt_actAssociatorAt hw hx (act_app_zero hy hz),
      (componentAt_of_isComposite hv (componentAt_of_isComposite hu h₁ h₂) h₃).trans
        (congrArg ComposableArrows.mk₁ ?_)⟩
    rw [Category.assoc]
    exact associator_actionHom w x y z

/-- **The triangle of an action** for families in the nerves. -/
theorem act_triangle (a : K ⟶ nerve C) (m : K ⟶ nerve M) :
    IsCompositeTransformation (actAssociatorAt a (const (nerveUnit C)) m)
      (lift (fst _ _ ≫ a) (actUnitorAt C m) ≫ nerveAct C M)
      (lift (rightUnitorAt a) (fst _ _ ≫ m) ≫ nerveAct C M) := by
  refine isComposite_of_components ?_ ?_ ?_ fun k => ?_
  · rw [ι₁_actAssociatorAt, comp_lift_assoc, ι₀_actUnitorAt, ι₀_fst_assoc]
  · rw [ι₀_actAssociatorAt, comp_lift_assoc, ι₀_rightUnitorAt, ι₀_fst_assoc]
  · rw [comp_lift_assoc, comp_lift_assoc, ι₁_actUnitorAt, ι₁_rightUnitorAt, ι₁_fst_assoc,
      ι₁_fst_assoc]
  · obtain ⟨x, hx⟩ := ComposableArrows.mk₀_surjective (a.app _ k)
    obtain ⟨z, hz⟩ := ComposableArrows.mk₀_surjective (m.app _ k)
    exact ⟨_, _, _, _, _, componentAt_actAssociatorAt hx
        (ComposableArrows.ext₀ rfl : _ = ComposableArrows.mk₀ (𝟙_ C)) hz,
      componentAt_actBy (componentAt_actUnitorAt hz) hx,
      (componentAt_actOn (componentAt_rightUnitorAt hx) hz).trans
        (congrArg ComposableArrows.mk₁ (rightUnitor_actionHom x z))⟩

end ComplementaryLemmas.NerveMonoidal
