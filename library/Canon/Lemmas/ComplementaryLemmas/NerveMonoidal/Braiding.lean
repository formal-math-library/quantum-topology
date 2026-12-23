/-
Natural transformations that exchange the factors of a tensor product, on the nerve.
-/
import Canon.Lemmas.ComplementaryLemmas.NerveMonoidal.Pentagon

/-!
# The exchange of factors in the nerve of a monoidal category

A natural transformation `b ⊗ a ⟶ a ⊗ b` of a monoidal category is a homotopy of maps of nerves.  If
it satisfies the hexagon, so do the transformations it gives for families, and likewise if it is its
own inverse.

## Main definitions and results

* `ComplementaryLemmas.NerveMonoidal.braidTrans`: the braiding of a braided category as such a
  transformation.
* `ComplementaryLemmas.NerveMonoidal.nerveBraiding`: the homotopy of such a transformation.
* `ComplementaryLemmas.NerveMonoidal.hexagon`, `symmetry`: the two laws.
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet InfinityCat

namespace ComplementaryLemmas.NerveMonoidal

/-- The braiding of a braided category, as a natural transformation `b ⊗ a ⟶ a ⊗ b`. -/
@[simps] def braidTrans (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] :
    CategoryTheory.Prod.swap C C ⋙ tensor C ⟶ tensor C where
  app p := (β_ p.2 p.1).hom
  naturality _ _ f := BraidedCategory.braiding_naturality f.2 f.1

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (β : CategoryTheory.Prod.swap C C ⋙ tensor C ⟶ tensor C)

/-- A natural transformation `b ⊗ a ⟶ a ⊗ b`, on the nerve. -/
noncomputable def nerveBraiding :
    Homotopy (lift (snd (nerve C) (nerve C)) (fst _ _) ≫ nerveTensor C) (nerveTensor C) :=
  natHomotopy (pairMap C C) β rfl rfl

/-- The component `b ⊗ a ⟶ a ⊗ b` of such a transformation. -/
abbrev braidAt (a b : C) : b ⊗ a ⟶ a ⊗ b := β.app (a, b)

variable {K : SSet.{max u v}} {β}

theorem nerveBraiding_component (x y : C) :
    ((nerveBraiding β).component
      ((ComposableArrows.mk₀ x, ComposableArrows.mk₀ y) : (nerve C ⊗ nerve C) _⦋0⦌)).edge =
      ComposableArrows.mk₁ (braidAt β x y) :=
  natHomotopy_component ..

/-- A natural isomorphism gives a homotopy with invertible components. -/
theorem nerveBraiding_componentwiseInvertible (h : ∀ a b : C, IsIso (braidAt β a b)) :
    (nerveBraiding β).ComponentwiseInvertible := fun x => by
  obtain ⟨a, b⟩ := x
  obtain ⟨a, rfl⟩ := ComposableArrows.mk₀_surjective a
  obtain ⟨b, rfl⟩ := ComposableArrows.mk₀_surjective b
  refine (nerve.nonempty_invStruct_iff _).2 ?_
  rw [nerveBraiding_component]
  exact h a b

theorem ι₀_nerveBraiding (a b : K ⟶ nerve C) :
    ι₀ ≫ lift a b ▷ Δ[1] ≫ (nerveBraiding β).h = lift b a ≫ nerveTensor C := by
  rw [ι₀_comp_assoc, Homotopy.h₀]
  rfl

theorem ι₁_nerveBraiding (a b : K ⟶ nerve C) :
    ι₁ ≫ lift a b ▷ Δ[1] ≫ (nerveBraiding β).h = lift a b ≫ nerveTensor C := by
  rw [ι₁_comp_assoc, Homotopy.h₁]

theorem componentAt_nerveBraiding {a b : K ⟶ nerve C} {k : K _⦋0⦌} {x y : C}
    (ha : a.app _ k = ComposableArrows.mk₀ x) (hb : b.app _ k = ComposableArrows.mk₀ y) :
    componentAt (lift a b ▷ Δ[1] ≫ (nerveBraiding β).h) k =
      ComposableArrows.mk₁ (braidAt β x y) :=
  (componentAt_whisker _ _ (Prod.ext ha hb)).trans (nerveBraiding_component x y)

/-- **The hexagon** for families, if it holds for objects. -/
theorem hexagon (h : ∀ a b c : C, (α_ a b c).hom ≫ braidAt β (b ⊗ c) a ≫ (α_ b c a).hom =
    braidAt β b a ▷ c ≫ (α_ b a c).hom ≫ b ◁ braidAt β c a) (a b c : K ⟶ nerve C) : ∃ u v w,
    IsCompositeTransformation (associatorAt a b c)
      (lift (lift b c ≫ nerveTensor C) a ▷ Δ[1] ≫ (nerveBraiding β).h) u ∧
    IsCompositeTransformation u (associatorAt b c a) w ∧
    IsCompositeTransformation
      (lift (lift b a ▷ Δ[1] ≫ (nerveBraiding β).h) (fst K Δ[1] ≫ c) ≫ nerveTensor C)
      (associatorAt b a c) v ∧
    IsCompositeTransformation v
      (lift (fst K Δ[1] ≫ b) (lift c a ▷ Δ[1] ≫ (nerveBraiding β).h) ≫ nerveTensor C) w := by
  obtain ⟨u, hu, u₀, u₁⟩ := exists_isComposite (r := associatorAt a b c)
    (s := lift (lift b c ≫ nerveTensor C) a ▷ Δ[1] ≫ (nerveBraiding β).h) (by
      rw [ι₁_associatorAt, ι₀_nerveBraiding])
  obtain ⟨w, hw, w₀, w₁⟩ := exists_isComposite (r := u)
    (s := associatorAt b c a) (by rw [u₁, ι₁_nerveBraiding, ι₀_associatorAt])
  obtain ⟨v, hv, v₀, v₁⟩ := exists_isComposite
    (r := lift (lift b a ▷ Δ[1] ≫ (nerveBraiding β).h) (fst K Δ[1] ≫ c) ≫ nerveTensor C)
    (s := associatorAt b a c) (by
      rw [ι₀_associatorAt, comp_lift_assoc, ι₁_nerveBraiding, ι₁_fst_assoc])
  refine ⟨u, v, w, hu, hw, hv, isComposite_of_components ?_ ?_ ?_ fun k => ?_⟩
  · rw [v₁, ι₁_associatorAt, comp_lift_assoc, ι₀_nerveBraiding, ι₀_fst_assoc]
  · rw [w₀, u₀, v₀, ι₀_associatorAt, comp_lift_assoc, ι₀_nerveBraiding, ι₀_fst_assoc]
  · rw [w₁, ι₁_associatorAt, comp_lift_assoc, ι₁_nerveBraiding, ι₁_fst_assoc]
  · obtain ⟨x, hx⟩ := ComposableArrows.mk₀_surjective (a.app _ k)
    obtain ⟨y, hy⟩ := ComposableArrows.mk₀_surjective (b.app _ k)
    obtain ⟨z, hz⟩ := ComposableArrows.mk₀_surjective (c.app _ k)
    refine ⟨_, _, _, _, _, componentAt_of_isComposite hv
        (componentAt_tensorRight (componentAt_nerveBraiding hy hx) hz)
        (componentAt_associatorAt hy hx hz),
      componentAt_tensorLeft (componentAt_nerveBraiding hz hx) hy,
      (componentAt_of_isComposite hw
        (componentAt_of_isComposite hu (componentAt_associatorAt hx hy hz)
          (componentAt_nerveBraiding (tensor_app_zero hy hz) hx))
        (componentAt_associatorAt hy hz hx)).trans (congrArg ComposableArrows.mk₁ ?_)⟩
    rw [Category.assoc, Category.assoc]
    exact h x y z

/-- **The symmetry** for families, if it holds for objects. -/
theorem symmetry (h : ∀ a b : C, braidAt β b a ≫ braidAt β a b = 𝟙 (a ⊗ b)) (a b : K ⟶ nerve C) :
    IsCompositeTransformation (lift b a ▷ Δ[1] ≫ (nerveBraiding β).h)
      (lift a b ▷ Δ[1] ≫ (nerveBraiding β).h) (fst K Δ[1] ≫ lift a b ≫ nerveTensor C) := by
  refine isComposite_of_components ?_ ?_ ?_ fun k => ?_
  · rw [ι₀_nerveBraiding, ι₁_nerveBraiding]
  · rw [ι₀_nerveBraiding, ι₀_fst_assoc]
  · rw [ι₁_nerveBraiding, ι₁_fst_assoc]
  · obtain ⟨x, hx⟩ := ComposableArrows.mk₀_surjective (a.app _ k)
    obtain ⟨y, hy⟩ := ComposableArrows.mk₀_surjective (b.app _ k)
    exact ⟨_, _, _, _, _, componentAt_nerveBraiding hy hx, componentAt_nerveBraiding hx hy,
      (app_σ_zero (tensor_app_zero hx hy)).trans (congrArg ComposableArrows.mk₁ (h x y).symm)⟩

end ComplementaryLemmas.NerveMonoidal
