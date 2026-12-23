/-
The pentagon and the triangle of a monoidal category, for families in its nerve.
-/
import Canon.Lemmas.ComplementaryLemmas.NerveMonoidal.Tensor
import Canon.Lemmas.ComplementaryLemmas.NerveMonoidal.Transformation

/-!
# The pentagon and the triangle in the nerve of a monoidal category

The associator and the unitors of a monoidal category are natural transformations between families
of vertices of its nerve.  The pentagon and the triangle hold for them.

## Main definitions and results

* `ComplementaryLemmas.NerveMonoidal.associatorAt`, `leftUnitorAt`, `rightUnitorAt`: the associator and the
  unitors at families.
* `ComplementaryLemmas.NerveMonoidal.pentagon`, `triangle`: the two laws.
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet InfinityCat

namespace ComplementaryLemmas.NerveMonoidal

/-- The component of a homotopy pulled back along a family. -/
theorem componentAt_whisker {X L K : SSet.{u}} {f g : X ⟶ L} (H : Homotopy f g) (p : K ⟶ X)
    {k : K _⦋0⦌} {x : X _⦋0⦌} (h : p.app _ k = x) :
    componentAt (p ▷ Δ[1] ≫ H.h) k = (H.component x).edge := by
  refine Eq.trans ?_ (Homotopy.h_zero_apply H x).symm
  exact congrArg (H.h.app _) (Prod.ext ((σ_naturality_apply p 0 k).trans (congrArg _ h)) rfl)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {K : SSet.{max u v}}

/-- The associator at three families. -/
noncomputable abbrev associatorAt (a b c : K ⟶ nerve C) : K ⊗ Δ[1] ⟶ nerve C :=
  lift a (lift b c) ▷ Δ[1] ≫ (nerveAssociator C).h

/-- The left unitor at a family. -/
noncomputable abbrev leftUnitorAt (a : K ⟶ nerve C) : K ⊗ Δ[1] ⟶ nerve C :=
  a ▷ Δ[1] ≫ (nerveLeftUnitor C).h

/-- The right unitor at a family. -/
noncomputable abbrev rightUnitorAt (a : K ⟶ nerve C) : K ⊗ Δ[1] ⟶ nerve C :=
  a ▷ Δ[1] ≫ (nerveRightUnitor C).h

section Ends

variable (a b c : K ⟶ nerve C)

theorem ι₀_associatorAt :
    ι₀ ≫ associatorAt a b c = lift (lift a b ≫ nerveTensor C) c ≫ nerveTensor C := by
  rw [associatorAt, ι₀_comp_assoc, Homotopy.h₀]
  rfl

theorem ι₁_associatorAt :
    ι₁ ≫ associatorAt a b c = lift a (lift b c ≫ nerveTensor C) ≫ nerveTensor C := by
  rw [associatorAt, ι₁_comp_assoc, Homotopy.h₁]
  rfl

theorem ι₀_leftUnitorAt : ι₀ ≫ leftUnitorAt a = lift (const (nerveUnit C)) a ≫ nerveTensor C := by
  rw [leftUnitorAt, ι₀_comp_assoc, Homotopy.h₀]
  rfl

theorem ι₁_leftUnitorAt : ι₁ ≫ leftUnitorAt a = a := by
  rw [leftUnitorAt, ι₁_comp_assoc, Homotopy.h₁, Category.comp_id]

theorem ι₀_rightUnitorAt :
    ι₀ ≫ rightUnitorAt a = lift a (const (nerveUnit C)) ≫ nerveTensor C := by
  rw [rightUnitorAt, ι₀_comp_assoc, Homotopy.h₀]
  rfl

theorem ι₁_rightUnitorAt : ι₁ ≫ rightUnitorAt a = a := by
  rw [rightUnitorAt, ι₁_comp_assoc, Homotopy.h₁, Category.comp_id]

end Ends

section Components

variable {a b c : K ⟶ nerve C} {t : K ⊗ Δ[1] ⟶ nerve C} {k : K _⦋0⦌} {x y z : C}

theorem tensor_app_zero (ha : a.app _ k = ComposableArrows.mk₀ x)
    (hb : b.app _ k = ComposableArrows.mk₀ y) :
    (lift a b ≫ nerveTensor C).app _ k = ComposableArrows.mk₀ (x ⊗ y) :=
  (congrArg ((nerveTensor C).app _) (Prod.ext ha hb)).trans (nerveTensor_mk₀ x y)

theorem componentAt_associatorAt (ha : a.app _ k = ComposableArrows.mk₀ x)
    (hb : b.app _ k = ComposableArrows.mk₀ y) (hc : c.app _ k = ComposableArrows.mk₀ z) :
    componentAt (associatorAt a b c) k = ComposableArrows.mk₁ (α_ x y z).hom :=
  (componentAt_whisker _ _ (Prod.ext ha (Prod.ext hb hc))).trans (nerveAssociator_component x y z)

theorem componentAt_leftUnitorAt (ha : a.app _ k = ComposableArrows.mk₀ x) :
    componentAt (leftUnitorAt a) k = ComposableArrows.mk₁ (λ_ x).hom :=
  (componentAt_whisker _ _ ha).trans (nerveLeftUnitor_component x)

theorem componentAt_rightUnitorAt (ha : a.app _ k = ComposableArrows.mk₀ x) :
    componentAt (rightUnitorAt a) k = ComposableArrows.mk₁ (ρ_ x).hom :=
  (componentAt_whisker _ _ ha).trans (nerveRightUnitor_component x)

/-- The value of a family at a degenerate edge is an identity. -/
theorem app_σ_zero {D : Type u} [Category.{v} D] {d : K ⟶ nerve D} {z : D}
    (hd : d.app _ k = ComposableArrows.mk₀ z) :
    d.app _ (K.σ 0 k) = ComposableArrows.mk₁ (𝟙 z) :=
  (σ_naturality_apply d 0 k).trans ((congrArg _ hd).trans (nerve.σ₀_mk₀_eq z))

theorem componentAt_tensorRight {f : x ⟶ y} (ht : componentAt t k = ComposableArrows.mk₁ f)
    (ha : a.app _ k = ComposableArrows.mk₀ z) :
    componentAt (lift t (fst _ _ ≫ a) ≫ nerveTensor C) k = ComposableArrows.mk₁ (f ▷ z) :=
  (congrArg ((nerveTensor C).app _) (Prod.ext ht (app_σ_zero ha))).trans
    ((nerveTensor_mk₁ f (𝟙 z)).trans (congrArg ComposableArrows.mk₁ (tensorHom_id f z)))

theorem componentAt_tensorLeft {f : x ⟶ y} (ht : componentAt t k = ComposableArrows.mk₁ f)
    (ha : a.app _ k = ComposableArrows.mk₀ z) :
    componentAt (lift (fst _ _ ≫ a) t ≫ nerveTensor C) k = ComposableArrows.mk₁ (z ◁ f) :=
  (congrArg ((nerveTensor C).app _) (Prod.ext (app_σ_zero ha) ht)).trans
    ((nerveTensor_mk₁ (𝟙 z) f).trans (congrArg ComposableArrows.mk₁ (id_tensorHom z f)))

end Components

/-- **The pentagon** for families in the nerve of a monoidal category. -/
theorem pentagon (a b c d : K ⟶ nerve C) : ∃ u v,
    IsCompositeTransformation (lift (associatorAt a b c) (fst _ _ ≫ d) ≫ nerveTensor C)
      (associatorAt a (lift b c ≫ nerveTensor C) d) u ∧
    IsCompositeTransformation u (lift (fst _ _ ≫ a) (associatorAt b c d) ≫ nerveTensor C) v ∧
    IsCompositeTransformation (associatorAt (lift a b ≫ nerveTensor C) c d)
      (associatorAt a b (lift c d ≫ nerveTensor C)) v := by
  obtain ⟨u, hu, u₀, u₁⟩ := exists_isComposite
    (r := lift (associatorAt a b c) (fst _ _ ≫ d) ≫ nerveTensor C)
    (s := associatorAt a (lift b c ≫ nerveTensor C) d) (by
      rw [ι₀_associatorAt, comp_lift_assoc, ι₁_associatorAt, ι₁_fst_assoc])
  obtain ⟨v, hv, v₀, v₁⟩ := exists_isComposite (r := u)
    (s := lift (fst _ _ ≫ a) (associatorAt b c d) ≫ nerveTensor C) (by
      rw [u₁, ι₁_associatorAt, comp_lift_assoc, ι₀_associatorAt, ι₀_fst_assoc])
  refine ⟨u, v, hu, hv, isComposite_of_components ?_ ?_ ?_ fun k => ?_⟩
  · rw [ι₁_associatorAt, ι₀_associatorAt]
  · rw [v₀, u₀, ι₀_associatorAt, comp_lift_assoc, ι₀_associatorAt, ι₀_fst_assoc]
  · rw [v₁, ι₁_associatorAt, comp_lift_assoc, ι₁_associatorAt, ι₁_fst_assoc]
  · obtain ⟨w, hw⟩ := ComposableArrows.mk₀_surjective (a.app _ k)
    obtain ⟨x, hx⟩ := ComposableArrows.mk₀_surjective (b.app _ k)
    obtain ⟨y, hy⟩ := ComposableArrows.mk₀_surjective (c.app _ k)
    obtain ⟨z, hz⟩ := ComposableArrows.mk₀_surjective (d.app _ k)
    have h₁ := componentAt_tensorRight (componentAt_associatorAt hw hx hy) hz
    have h₂ := componentAt_associatorAt hw (tensor_app_zero hx hy) hz
    have h₃ := componentAt_tensorLeft (componentAt_associatorAt hx hy hz) hw
    refine ⟨_, _, _, _, _, componentAt_associatorAt (tensor_app_zero hw hx) hy hz,
      componentAt_associatorAt hw hx (tensor_app_zero hy hz),
      (componentAt_of_isComposite hv (componentAt_of_isComposite hu h₁ h₂) h₃).trans
        (congrArg ComposableArrows.mk₁ ?_)⟩
    rw [Category.assoc]
    exact MonoidalCategory.pentagon w x y z

/-- **The triangle** for families in the nerve of a monoidal category. -/
theorem triangle (a b : K ⟶ nerve C) :
    IsCompositeTransformation (associatorAt a (const (nerveUnit C)) b)
      (lift (fst _ _ ≫ a) (leftUnitorAt b) ≫ nerveTensor C)
      (lift (rightUnitorAt a) (fst _ _ ≫ b) ≫ nerveTensor C) := by
  refine isComposite_of_components ?_ ?_ ?_ fun k => ?_
  · rw [ι₁_associatorAt, comp_lift_assoc, ι₀_leftUnitorAt, ι₀_fst_assoc]
  · rw [ι₀_associatorAt, comp_lift_assoc, ι₀_rightUnitorAt, ι₀_fst_assoc]
  · rw [comp_lift_assoc, comp_lift_assoc, ι₁_leftUnitorAt, ι₁_rightUnitorAt, ι₁_fst_assoc,
      ι₁_fst_assoc]
  · obtain ⟨x, hx⟩ := ComposableArrows.mk₀_surjective (a.app _ k)
    obtain ⟨y, hy⟩ := ComposableArrows.mk₀_surjective (b.app _ k)
    exact ⟨_, _, _, _, _, componentAt_associatorAt hx
        (ComposableArrows.ext₀ rfl : _ = ComposableArrows.mk₀ (𝟙_ C)) hy,
      componentAt_tensorLeft (componentAt_leftUnitorAt hy) hx,
      (componentAt_tensorRight (componentAt_rightUnitorAt hx) hy).trans
        (congrArg ComposableArrows.mk₁ (MonoidalCategory.triangle x y).symm)⟩

end ComplementaryLemmas.NerveMonoidal
