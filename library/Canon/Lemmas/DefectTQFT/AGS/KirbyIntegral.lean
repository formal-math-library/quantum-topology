import Canon.Lemmas.AGS.CoendExistence
import Canon.Lemmas.AGS.LinkPairing
import Canon.Lemmas.AGS.TorusFaithful
import Canon.Lemmas.DefectTQFT.AGS.StrandClosing

/-!
# The Kirby element of the coend is an integral

In a modular category the sum of the closed simple colours, weighted by their dimensions, is an
element of the coend that absorbs the product: `x Λ = ε(x) Λ = Λ x`.  It acts on every object by
the projection on the invariant part, which factors through the unit object, and the coend is
known by the loops that it puts around all objects.

## Main results

* `DefectTQFT.eq_of_loop_eq`: an element of the coend is known by its loops.
* `DefectTQFT.kirbyElement_mul`, `DefectTQFT.mul_kirbyElement`: the Kirby element is an integral.
-/

open CategoryTheory Limits MonoidalCategory CategoryTheory.BraidedCategory TensorCat AGS

universe w v u

namespace DefectTQFT

section braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The double braiding with an object is a multiplicative family of operators. -/
theorem isActionFamily_monodromy (W : C) :
    IsActionFamily fun V : C => (β_ V W).hom ≫ (β_ W V).hom where
  natural f := by
    rw [braiding_naturality_left_assoc, braiding_naturality_right, Category.assoc]
  tensor U V := by
    rw [← monodromy_tensor_left]
    simp
  unit := by
    simp [braiding_tensorUnit_left, braiding_tensorUnit_right]

variable (F : CoendAlgebra C) [∀ X : C, (tensorLeft X).IsLeftAdjoint]

omit [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
/-- The coend has a map to the unit object whose legs are the evaluations. -/
theorem exists_counit :
    ∃ e : F.X ⟶ 𝟙_ C, ∀ (V : C) [HasRightDual V], F.ι V ≫ e = ε_ V (Vᘁ : C) :=
  F.exists_desc (fun V _ => ε_ V (Vᘁ : C)) fun _ _ _ _ f => rightAdjointMate_comp_evaluation f

variable {loop : ∀ X : C, F.X ⊗ X ⟶ X}
  (hloop : ∀ (V X : C) [HasRightDual V], F.ι V ▷ X ≫ loop X =
    (α_ (Vᘁ : C) V X).hom ≫ dualEval V ((β_ V X).hom ≫ (β_ X V).hom))

include hloop

/-- The loops are natural in the encircled object. -/
theorem loop_naturality {X Y : C} (f : X ⟶ Y) : F.X ◁ f ≫ loop Y = loop X ≫ f := by
  refine F.whiskerRight_hom_ext X fun V _ => ?_
  rw [← whisker_exchange_assoc, hloop, reassoc_of% hloop V X, dualEval_comp,
    associator_naturality_right_assoc, whiskerLeft_dualEval, braiding_naturality_right_assoc,
    braiding_naturality_left, Category.assoc]

/-- The loop around the unit object is the counit. -/
theorem loop_unit {e : F.X ⟶ 𝟙_ C} (he : ∀ (V : C) [HasRightDual V], F.ι V ≫ e = ε_ V (Vᘁ : C)) :
    loop (𝟙_ C) = (ρ_ F.X).hom ≫ e := by
  refine F.whiskerRight_hom_ext _ fun V _ => ?_
  rw [hloop, braiding_tensorUnit_left, braiding_tensorUnit_right, rightUnitor_naturality_assoc,
    he]
  simp [dualEval_eq]
  monoidal

/-- The loop of an element followed by a map that factors through the unit object. -/
theorem loop_comp_through_unit {e : F.X ⟶ 𝟙_ C}
    (he : ∀ (V : C) [HasRightDual V], F.ι V ≫ e = ε_ V (Vᘁ : C)) {X Y : C} (p : X ⟶ 𝟙_ C)
    (q : 𝟙_ C ⟶ Y) : loop X ≫ p ≫ q = e ▷ X ≫ (λ_ X).hom ≫ p ≫ q := by
  rw [← reassoc_of% loop_naturality F hloop p, loop_unit F hloop he, Category.assoc]
  calc F.X ◁ p ≫ (ρ_ F.X).hom ≫ e ≫ q
      = (F.X ◁ p ≫ e ▷ 𝟙_ C) ≫ (ρ_ (𝟙_ C)).hom ≫ q := by simp
    _ = _ := by rw [whisker_exchange, ← unitors_equal, Category.assoc, leftUnitor_naturality_assoc]

end braided

section modular

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [Fintype (TensorCat.SimpleClass C)]
  [HasFiniteBiproducts C]

/-- The Kirby element: the closed simple colours, weighted by their dimensions. -/
noncomputable def kirbyElement (k : Type w) [Field k] [Linear k C] (θ : 𝟭 C ≅ 𝟭 C)
    (F : CoendAlgebra C) : 𝟙_ C ⟶ F.X :=
  ∑ a : TensorCat.SimpleClass C,
    ribbonScalarDim k θ a.out • (twistedCup θ a.out ≫ F.ι a.out)

variable {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ) (F : CoendAlgebra C)
  [∀ X : C, (tensorLeft X).IsLeftAdjoint] {loop : ∀ X : C, F.X ⊗ X ⟶ X}
  (hloop : ∀ (V X : C) [HasRightDual V], F.ι V ▷ X ≫ loop X =
    (α_ (Vᘁ : C) V X).hom ≫ dualEval V ((β_ V X).hom ≫ (β_ X V).hom))

include hloop h

/-- **An element of the coend is known by its loops.** -/
theorem eq_of_loop_eq {Z : C} {x y : Z ⟶ F.X} (hxy : ∀ X : C, x ▷ X ≫ loop X = y ▷ X ≫ loop X) :
    x = y := by
  obtain ⟨e, he⟩ := exists_biproduct_iso_coend k F
  obtain ⟨ω, hω⟩ : ∃ ω : F.X ⊗ F.X ⟶ 𝟙_ C, ∀ (X : C) [HasRightDual X],
      F.X ◁ F.ι X ≫ ω = (α_ F.X (Xᘁ : C) X).inv ≫
      (β_ F.X (Xᘁ : C)).hom ▷ X ≫ (α_ (Xᘁ : C) F.X X).hom ≫ (Xᘁ : C) ◁ loop X ≫
        ε_ X (Xᘁ : C) := by
    obtain ⟨loop', ω, hloop', hω⟩ := exists_loopPairing F
    refine ⟨ω, fun X _ => ?_⟩
    rw [hω X,
      F.whiskerRight_hom_ext X (f := loop' X) (g := loop X) fun V _ => by rw [hloop', hloop]]
  refine (bijective_linkPairing h F e he loop ω hloop hω Z).1
    (F.whiskerLeft_hom_ext Z fun X _ => ?_)
  rw [whisker_exchange_assoc, hω, whisker_exchange_assoc, hω]
  simp only [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
    braiding_naturality_left]
  simp only [comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, hxy]

omit [HasFiniteBiproducts C] [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
/-- The Kirby element acts by the projection on the invariant part, times the dimension. -/
theorem kirbyElement_loop (X : C) :
    invariantOperator (loop X) (kirbyElement k θ F) =
      premodularDim k θ • loopProjection k θ X := by
  have hne : premodularDim k θ ≠ 0 :=
    ((isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter k θ h.1
      fun X _ => IsLocallyFinite.bijective_algebraMap_end k X).mp h).1
  have ha : ∀ a : C, invariantOperator (loop X) (twistedCup θ a ≫ F.ι a) = loopAround θ a X :=
    fun a => (congrArg (invariantOperator (loop X))
      (quantumTrace_eq_twistedCup_comp θ (fun V => F.ι V) a).symm).trans
      (invariantOperator_quantumTrace θ (loop X) (fun V => F.ι V) a
        (matrixOperator_eq _ _ (hloop a X)))
  rw [loopProjection, smul_inv_smul₀ hne]
  simp only [invariantOperator, kirbyElement, sum_whiskerRight, MonoidalLinear.smul_whiskerRight,
    Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul] at ha ⊢
  exact Finset.sum_congr rfl fun a _ => by rw [ha a.out]

variable {e : F.X ⟶ 𝟙_ C} (he : ∀ (V : C) [HasRightDual V], F.ι V ≫ e = ε_ V (Vᘁ : C))

include he

omit [HasFiniteBiproducts C] in
/-- The loop of an element before or after that of the Kirby element is the counit of the element
before the projection. -/
theorem loop_comp_kirbyElement_loop (X : C) :
    loop X ≫ invariantOperator (loop X) (kirbyElement k θ F) =
      e ▷ X ≫ (λ_ X).hom ≫ invariantOperator (loop X) (kirbyElement k θ F) := by
  obtain ⟨-, -, -, -, n, p, q, hpq⟩ := exists_loopProjection h X
  simp only [kirbyElement_loop h F hloop, hpq, Linear.comp_smul, Preadditive.comp_sum,
    loop_comp_through_unit F hloop he]

/-- **The Kirby element absorbs the product on the left.** -/
theorem mul_kirbyElement :
    (ρ_ F.X).inv ≫ F.X ◁ kirbyElement k θ F ≫ F.mul = e ≫ kirbyElement k θ F := by
  refine eq_of_loop_eq h F hloop fun X => ?_
  rw [comp_whiskerRight_assoc, comp_whiskerRight_assoc, comp_whiskerRight_assoc,
    (isActionFamily_monodromy X).mul_comp fun V _ => hloop V X]
  have hk := loop_comp_kirbyElement_loop h F hloop he X
  rw [← loop_naturality F hloop] at hk
  simp only [invariantOperator, MonoidalCategory.whiskerLeft_comp, Category.assoc] at hk
  rw [associator_naturality_middle_assoc]
  calc _ = F.X ◁ (λ_ X).inv ≫ F.X ◁ kirbyElement k θ F ▷ X ≫ F.X ◁ loop X ≫ loop X := by
        simp only [← Category.assoc]
        congr 2
        monoidal
    _ = _ := by rw [hk]; simp

/-- **The Kirby element absorbs the product on the right.** -/
theorem kirbyElement_mul :
    (λ_ F.X).inv ≫ kirbyElement k θ F ▷ F.X ≫ F.mul = e ≫ kirbyElement k θ F := by
  refine eq_of_loop_eq h F hloop fun X => ?_
  rw [comp_whiskerRight_assoc, comp_whiskerRight_assoc, comp_whiskerRight_assoc,
    (isActionFamily_monodromy X).mul_comp fun V _ => hloop V X]
  have hk := loop_comp_kirbyElement_loop h F hloop he X
  simp only [invariantOperator] at hk
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc]
  calc _ = loop X ≫ (λ_ X).inv ≫ kirbyElement k θ F ▷ X ≫ loop X := by
        have ht : (λ_ F.X).inv ▷ X ≫ (α_ (𝟙_ C) F.X X).hom = (λ_ (F.X ⊗ X)).inv := by monoidal
        rw [reassoc_of% ht, ← leftUnitor_inv_naturality_assoc]
    _ = _ := by rw [hk]; simp

end modular

end DefectTQFT
