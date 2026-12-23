/-
Tests for the canonical tensor functor to the double dual.
-/
import Canon.Agreement.Morita.DoubleDual.Monoidal
import Canon.Lemmas.Agreement.Morita.DoubleDualExamples
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Lemmas.TensorCat.ModuleEndRegular
import Canon.Lemmas.TensorCat.EndScalar

/-!
# Tests for the canonical tensor functor

* Values, module structures, additivity and linearity.
* The comparisons are the inverse constraints of the action, and their inverses the constraints;
  the image of the unit object is isomorphic to the unit.
* Examples: for a multitensor category over itself the functor is fully faithful and its
  comparisons are the inverse associator and unitor; for vector spaces it sends `V` to a functor
  with value `V` at the unit, and at the line its comparisons send ones to ones.
* For fusion categories and indecomposable semisimple module categories it is an equivalence; an
  example is the fibre functor of the representations of a finite group.
* Non-example: on a zero module category it is not faithful unless the unit of `C` is zero.
-/

namespace RefAgreement.DoubleDualSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction TensorCat
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open doubleDualCat (toModuleEnd)
open scoped TensorProduct

universe w v₁ u₁ v₂ u₂ v u

section Values

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [ActionLinear k C M]

variable [IsMultitensor k C]

/-- The canonical functor sends `X` to `X ⊙ₗ -` and `f` to the transformation `f ⊵ₗ -`. -/
theorem canonicalFunctor_values {X Y : C} (f : X ⟶ Y) (m : M) :
    letI := evaluationAction k C M
    ((toModuleEnd k C M).obj ((canonicalFunctor k C M).1.obj X)).toFunctor = actionLeft M X ∧
      (ModuleEnd.natTrans ((toModuleEnd k C M).map ((canonicalFunctor k C M).1.map f))).app m =
        f ⊵ₗ m :=
  ⟨rfl, rfl⟩

/-- The module structure of `X ⊙ₗ -` at `F` is the constraint of `F` at `X`, read backwards. -/
theorem canonicalFunctor_constraints (X : C) (F : ModuleEnd k C M) (m : M) :
    letI := evaluationAction k C M
    δₗ ((toModuleEnd k C M).obj ((canonicalFunctor k C M).1.obj X)).toFunctor F m =
        μₗ F.toFunctor X m ∧
      μₗ ((toModuleEnd k C M).obj ((canonicalFunctor k C M).1.obj X)).toFunctor F m =
        δₗ F.toFunctor X m :=
  ⟨rfl, rfl⟩

/-- The canonical functor is additive and linear. -/
theorem additive_and_linear :
    (canonicalFunctor k C M).1.Additive ∧ (canonicalFunctor k C M).1.Linear k := by
  let _ := evaluationAction k C M
  have ha : (canonicalFunctor k C M).1.Additive :=
    ⟨fun {X Y f g} => ModuleEnd.hom_ext fun m =>
      ActionLinear.add_actionHomLeft (k := k) f g m⟩
  exact ⟨ha, ⟨fun {X Y} f r => ModuleEnd.hom_ext fun m =>
    ActionLinear.smul_actionHomLeft (k := k) r f m⟩⟩

/-- Non-example. On a zero module category the canonical functor is not faithful, as soon as
the unit object of `C` is not zero. -/
theorem not_faithful_of_isZero (hM : ∀ m : M, IsZero m) (hC : 𝟙 (𝟙_ C) ≠ 0) :
    ¬ (canonicalFunctor k C M).1.Faithful := by
  intro h
  let _ := evaluationAction k C M
  exact hC (h.map_injective (ModuleEnd.hom_ext fun m => (hM _).eq_of_src _ _))

end Values

section Regular

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

variable [IsMultitensor k C]

/-- Example. For a multitensor category acting on itself by the tensor product the canonical
functor is faithful. -/
theorem faithful_regular : (canonicalFunctor k C C).1.Faithful := by
  let _ := evaluationAction k C C
  refine ⟨fun {X Y f g} h => ?_⟩
  have h1 : f ▷ 𝟙_ C = g ▷ 𝟙_ C :=
    congrArg (fun t => (ModuleEnd.natTrans ((toModuleEnd k C C).map t)).app (𝟙_ C)) h
  simpa using h1

/-- Example. For a multitensor category acting on itself every morphism between the images of
two objects comes from a morphism between the objects: it commutes with all right
multiplications, so its component at the unit determines it. -/
theorem full_regular : (canonicalFunctor k C C).1.Full := by
  let _ := evaluationAction k C C
  obtain ⟨hr⟩ := IsMultitensor.rigid (k := k) (C := C)
  have : ∀ Z : C, PreservesFiniteColimits (tensorRight Z) := preservesFiniteColimits_tensorRight
  refine ⟨fun {X Y} ν => ?_⟩
  have key : ∀ a : ∀ W : C, X ⊗ W ⟶ Y ⊗ W,
      (∀ W : C, (α_ X (𝟙_ C) W).inv ≫ a (𝟙_ C) ▷ W = a (𝟙_ C ⊗ W) ≫ (α_ Y (𝟙_ C) W).inv) →
      (∀ W : C, X ◁ (λ_ W).hom ≫ a W = a (𝟙_ C ⊗ W) ≫ Y ◁ (λ_ W).hom) →
      ∀ W : C, ((ρ_ X).inv ≫ a (𝟙_ C) ≫ (ρ_ Y).hom) ▷ W = a W := by
    intro a h hn W
    have h' := h W =≫ (α_ Y (𝟙_ C) W).hom
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h'
    rw [← cancel_epi (X ◁ (λ_ W).hom), hn W, ← h']
    monoidal
  exact ⟨(ρ_ X).inv ≫ (ModuleEnd.natTrans ((toModuleEnd k C C).map ν)).app (𝟙_ C) ≫ (ρ_ Y).hom,
    ModuleEnd.hom_ext fun Z =>
      key (ModuleEnd.natTrans ((toModuleEnd k C C).map ν)).app
        (fun W => ModuleEnd.δₗ_natTrans ((toModuleEnd k C C).map ν) (rightMul k C W) (𝟙_ C))
        (fun W => (ModuleEnd.natTrans ((toModuleEnd k C C).map ν)).naturality (λ_ W).hom) Z⟩

end Regular

section Monoidal

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [ActionLinear k C M] [IsMultitensor k C]

/-- The unit comparison of the monoidal structure is the inverse unit constraint. -/
theorem ε_canonicalFunctor (m : M) :
    letI := evaluationAction k C M
    (ModuleEnd.natTrans ((toModuleEnd k C M).map
        (Functor.LaxMonoidal.ε (canonicalFunctor k C M).1))).app m = (λₗ m).inv :=
  rfl

/-- The tensor comparison of the monoidal structure is the inverse associativity constraint, and
its inverse is the constraint. -/
theorem μ_canonicalFunctor (X Y : C) (m : M) :
    letI := evaluationAction k C M
    (ModuleEnd.natTrans ((toModuleEnd k C M).map
        (Functor.LaxMonoidal.μ (canonicalFunctor k C M).1 X Y))).app m = (αₗ X Y m).inv ∧
      (ModuleEnd.natTrans ((toModuleEnd k C M).map
        (Functor.OplaxMonoidal.δ (canonicalFunctor k C M).1 X Y))).app m = (αₗ X Y m).hom :=
  ⟨rfl, rfl⟩

/-- The image of the unit object is isomorphic to the unit of the double dual. -/
theorem nonempty_unit_iso :
    Nonempty (𝟙_ (doubleDualCat k C M) ≅ (canonicalFunctor k C M).1.obj (𝟙_ C)) :=
  ⟨Functor.Monoidal.εIso (canonicalFunctor k C M).1⟩

/-- Reading a morphism of the double dual at an object, the two comparisons followed by their
inverses give identities. -/
theorem μ_comp_δ (X Y : C) :
    Functor.LaxMonoidal.μ (canonicalFunctor k C M).1 X Y ≫
      Functor.OplaxMonoidal.δ (canonicalFunctor k C M).1 X Y = 𝟙 _ :=
  Functor.Monoidal.μ_δ (canonicalFunctor k C M).1 X Y

end Monoidal

section MonoidalRegular

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsMultitensor k C]

/-- Example. For a multitensor category acting on itself the comparisons are the inverse
associator and the inverse left unitor. -/
theorem comparisons_regular (X Y W : C) :
    letI := evaluationAction k C C
    (ModuleEnd.natTrans ((toModuleEnd k C C).map
        (Functor.LaxMonoidal.μ (canonicalFunctor k C C).1 X Y))).app W = (α_ X Y W).inv ∧
      (ModuleEnd.natTrans ((toModuleEnd k C C).map
        (Functor.LaxMonoidal.ε (canonicalFunctor k C C).1))).app W = (λ_ W).inv :=
  ⟨rfl, rfl⟩

end MonoidalRegular

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
  (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]
  (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M] [IsFiniteAbelian k M]
  [TensorCat.IsSemisimple M] [MonoidalLeftAction C M] [ActionLinear k C M]

/-- For a fusion category and an indecomposable semisimple module category the canonical functor
is a linear tensor functor and an equivalence. -/
theorem isEquivalence_fusion (hM : IsIndecomposableModuleCategory C M) :
    IsTensorFunctor k (canonicalFunctor k C M).1 ∧ (canonicalFunctor k C M).1.IsEquivalence :=
  isTensorFunctor_and_isEquivalence_canonicalFunctor k C M hM

attribute [local instance] fiberAction actionLinear_fiber in
/-- Example. For the representations of a finite group acting on vector spaces through the fibre
functor the canonical functor is an equivalence, although the module category is not the regular
one. -/
theorem isEquivalence_fdRep (G : Type) [Group G] [Finite G] :
    haveI := fdRep_isFusion (k := ℂ) (G := G)
    (canonicalFunctor ℂ (FDRep ℂ G) (FGModuleCat.{0} ℂ)).1.IsEquivalence :=
  (isEquivalence_canonicalFunctor_fdRep G).1

end Fusion

section Vec

/-- The rational vector spaces are of the kind that the canonical functor asks for. -/
theorem isMultitensor_vec_rat : IsMultitensor ℚ (FGModuleCat.{0} ℚ) :=
  fgModuleCat_isMultitensor

/-- Example. Over the rational vector spaces acting on themselves the canonical functor is
fully faithful, and the image of a space `V` has value `V` at the unit. -/
theorem canonicalFunctor_vec (V : FGModuleCat.{0} ℚ) :
    haveI := isMultitensor_vec_rat
    letI := evaluationAction ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)
    (canonicalFunctor ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)).1.Faithful ∧
      (canonicalFunctor ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)).1.Full ∧
      Nonempty (((toModuleEnd ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)).obj
        ((canonicalFunctor ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)).1.obj V)).toFunctor.obj
          (𝟙_ (FGModuleCat.{0} ℚ)) ≅ V) :=
  haveI := isMultitensor_vec_rat
  ⟨faithful_regular ℚ _, full_regular ℚ _, ⟨ρ_ V⟩⟩

/-- Example. Over the rational vector spaces acting on themselves the images of a tensor product
and of the composite of the images are isomorphic. -/
theorem nonempty_tensor_iso_vec (V W : FGModuleCat.{0} ℚ) :
    haveI := fgModuleCat_isMultitensor (k := ℚ)
    Nonempty ((canonicalFunctor ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)).1.obj V ⊗
        (canonicalFunctor ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)).1.obj W ≅
      (canonicalFunctor ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)).1.obj (V ⊗ W)) :=
  haveI := fgModuleCat_isMultitensor (k := ℚ)
  ⟨Functor.Monoidal.μIso (canonicalFunctor ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)).1 V W⟩

/-- The unit comparison at the rational line sends `1` to `1 ⊗ 1`, and the tensor comparison
sends `1 ⊗ (1 ⊗ 1)` to `(1 ⊗ 1) ⊗ 1`. -/
theorem comparisons_vec_apply :
    haveI := fgModuleCat_isMultitensor (k := ℚ)
    letI := evaluationAction ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)
    ((ModuleEnd.natTrans ((toModuleEnd ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)).map
      (Functor.LaxMonoidal.ε
        (canonicalFunctor ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)).1))).app
          (𝟙_ (FGModuleCat.{0} ℚ))).hom.hom (1 : ℚ) = (1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ) ∧
    ((ModuleEnd.natTrans ((toModuleEnd ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)).map
      (Functor.LaxMonoidal.μ
        (canonicalFunctor ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)).1
          (𝟙_ (FGModuleCat.{0} ℚ)) (𝟙_ (FGModuleCat.{0} ℚ))))).app
          (𝟙_ (FGModuleCat.{0} ℚ))).hom.hom ((1 : ℚ) ⊗ₜ[ℚ] ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))) =
        ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) ⊗ₜ[ℚ] (1 : ℚ) :=
  ⟨rfl, rfl⟩

end Vec

end RefAgreement.DoubleDualSanity
