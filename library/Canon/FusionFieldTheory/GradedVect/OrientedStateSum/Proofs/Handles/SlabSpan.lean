/-
The morphisms between the labels of slabs with two circles.
-/
import Canon.Lemmas.FusionFieldTheory.Boundary.LinearHoms
import Canon.Lemmas.FusionFieldTheory.Labels.VectObjects
import Canon.Lemmas.TensorCat.Dual.InducedAdjoint
import Canon.Lemmas.TensorCat.InducedFunctorBasic
import Canon.Lemmas.TensorCat.InducedFunctorExistence
import Canon.Lemmas.TensorCat.ModuleAdjoint.AdjointChain
import Canon.TensorCat.TC.Adjunction

/-!
# The labels of slabs with two circles

Let `Q₂` be the composite of two copies of the category `Q` of a circle and let `P` take a label of
a circle to the functor it induces on `Q₂` with the identity as second part. Then the label of a
slab with circles labelled `x` and `y` is `P x ≫ y`, the functor induced by the two, and its
transformations have as dimension the product of those of the two circles, by the adjoints.

* `FusionFieldTheory.Handles.nonempty_slabHom_linearEquiv`: **the morphisms of slabs.**
* `FusionFieldTheory.Handles.slabHom_eq_zero`: none if a circle has none.
-/

open CategoryTheory Module TensorCat TensorCat.FinBimodCat
open scoped CategoryTheory.Bicategory MonoidalCategory TensorProduct

universe w

noncomputable section

namespace FusionFieldTheory.Handles

open TensorCat.FinTensorCat (vect)

variable {k : Type w} [Field k] {Q Q₂ : FinBimodCat k (vect k) (vect k)}

/-- The value of a 1-morphism at the one-dimensional space. -/
abbrev unitValue (f : regular (vect k) ⟶ regular (vect k)) : FGModuleCat.{w} k :=
  f.toFunctor.obj (𝟙_ (FGModuleCat.{w} k))

/-- The transformations out of a right adjoint are the value at the unit of the composite. -/
theorem nonempty_linearEquiv_unitValue {t b : Q ⟶ regular (vect k)} {s : regular (vect k) ⟶ Q}
    (adj : Bicategory.Adjunction s t) :
    Nonempty ((t ⟶ b) ≃ₗ[k] unitValue (s ≫ b)) := by
  let o : FinBimodCat k (vect k) (vect k) := regular (vect k)
  have := isEquivalence_evalUnit_vect (k := k) o
  let e₁ : (t ≫ 𝟙 o ⟶ b) ≃ₗ[k] (𝟙 o ⟶ s ≫ b) :=
    { adj.homEquiv₁.symm with
      map_add' := fun x y => by
        change adj.homEquiv₁.symm _ = adj.homEquiv₁.symm _ + adj.homEquiv₁.symm _
        simp only [Bicategory.Adjunction.homEquiv₁_symm_apply,
          show s ◁ (x + y) = s ◁ x + s ◁ y from (Bicategory.precomp o s).map_add,
          Preadditive.comp_add]
      map_smul' := fun a x => by
        change adj.homEquiv₁.symm _ = a • adj.homEquiv₁.symm _
        simp only [Bicategory.Adjunction.homEquiv₁_symm_apply,
          show s ◁ (a • x) = a • s ◁ x from (Bicategory.precomp o s).map_smul a x,
          Linear.comp_smul] }
  let e₂ : (𝟙 o ⟶ s ≫ b) ≃ₗ[k] (𝟙_ (FGModuleCat.{w} k) ⟶ unitValue (s ≫ b)) :=
    { (Functor.FullyFaithful.ofFullyFaithful (evalUnit o)).homEquiv with
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let e₃ : (𝟙_ (FGModuleCat.{w} k) ⟶ unitValue (s ≫ b)) ≃ₗ[k] unitValue (s ≫ b) :=
    InducedCategory.homLinearEquiv ≪≫ₗ ModuleCat.homLinearEquiv ≪≫ₗ
      LinearMap.ringLmapEquivSelf k k _
  exact ⟨Linear.homCongr k (Bicategory.rightUnitor t).symm (Iso.refl b) ≪≫ₗ e₁ ≪≫ₗ e₂ ≪≫ₗ e₃⟩

variable (P : (Q ⟶ regular (vect k)) → (Q₂ ⟶ Q))
variable (c : Composite Q Q Q₂)
  (hP : ∀ x, c.IsInduced (Composite.leftUnit Q) x (𝟙 Q) (P x))
  [IsSemisimple Q.carrier]

include hP

/-- **The morphisms of slabs.** They form the tensor product of those of the two circles. -/
theorem nonempty_slabHom_linearEquiv (x x' y y' : Q ⟶ regular (vect k)) :
    Nonempty ((P x ≫ y ⟶ P x' ≫ y') ≃ₗ[k] (x ⟶ x') ⊗[k] (y ⟶ y')) := by
  let o : FinBimodCat k (vect k) (vect k) := regular (vect k)
  let c₀ := Composite.leftUnit o
  have hI : ∀ a d : Q ⟶ o, c.IsInduced c₀ (a ≫ 𝟙 o) (𝟙 Q ≫ d) (P a ≫ d) := fun a d =>
    IsInducedFunctor.comp (hP a)
      (isInducedFunctor_ofLeftAction Q.leftAction_bilinear o.leftAction_bilinear d)
  obtain ⟨L₁, ⟨a₁⟩⟩ := exists_leftAdjoint_of_isSemisimple (x ≫ 𝟙 o)
  obtain ⟨L₂, ⟨a₂⟩⟩ := exists_leftAdjoint_of_isSemisimple (𝟙 Q ≫ y)
  obtain ⟨L, e, he⟩ : ∃ L, c₀.IsInduced c L₁ L₂ L :=
    c₀.isRelativeDeligneProduct.exists_isInducedFunctor Q₂.isFiniteAbelian.abelian
      c₀.isBimoduleBalanced c.isBimoduleBalanced o.leftAction_bilinear.1
      o.rightAction_bilinear.1 Q₂.leftAction_bilinear.1 Q₂.rightAction_bilinear.1 L₁ L₂
  obtain ⟨e', he'⟩ := hI x y
  obtain ⟨adj⟩ := Composite.IsInducedIso.nonempty_adjunction he he' a₁ a₂
  obtain ⟨u, -⟩ := IsInducedFunctor.comp ⟨e, he⟩ (hI x' y')
  let one : FGModuleCat.{w} k := 𝟙_ (FGModuleCat.{w} k)
  let i : unitValue (L ≫ P x' ≫ y') ≅ MonoidalCategoryStruct.tensorObj
      (unitValue (L₁ ≫ x' ≫ 𝟙 o)) (unitValue (L₂ ≫ 𝟙 Q ≫ y')) :=
    (L ≫ P x' ≫ y').toFunctor.mapIso (MonoidalCategoryStruct.leftUnitor one).symm ≪≫
      u one one
  obtain ⟨f⟩ := nonempty_linearEquiv_unitValue adj (b := P x' ≫ y')
  obtain ⟨f₁⟩ := nonempty_linearEquiv_unitValue a₁ (b := x' ≫ 𝟙 o)
  obtain ⟨f₂⟩ := nonempty_linearEquiv_unitValue a₂ (b := 𝟙 Q ≫ y')
  exact ⟨f ≪≫ₗ FGModuleCat.isoToLinearEquiv i ≪≫ₗ TensorProduct.congr f₁.symm f₂.symm ≪≫ₗ
    TensorProduct.congr
      (Linear.homCongr k (Bicategory.rightUnitor x) (Bicategory.rightUnitor x'))
      (Linear.homCongr k (Bicategory.leftUnitor y) (Bicategory.leftUnitor y'))⟩

/-- None goes between slabs if none goes between the labels at one circle. -/
theorem slabHom_eq_zero {x x' y y' : Q ⟶ regular (vect k)}
    (h : (∀ φ : x ⟶ x', φ = 0) ∨ ∀ θ : y ⟶ y', θ = 0) (f : P x ≫ y ⟶ P x' ≫ y') :
    f = 0 := by
  obtain ⟨e⟩ := nonempty_slabHom_linearEquiv P c hP x x' y y'
  refine e.injective ((?_ : _ = (0 : (x ⟶ x') ⊗[k] (y ⟶ y'))).trans e.map_zero.symm)
  induction e f using TensorProduct.induction_on with
  | zero => rfl
  | tmul φ θ => rcases h with h | h <;> simp [h]
  | add a b ha hb => rw [ha, hb, add_zero]

end FusionFieldTheory.Handles
