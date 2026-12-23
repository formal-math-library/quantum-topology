/-
A monoidal category as a bimodule category along two monoidal functors into it.
-/
import Canon.Lemmas.PrTensor.ModuleOverBase
import Canon.Lemmas.TensorCat.RightExactLinear
import Canon.TensorCat.Bimodule
import Canon.TensorCat.LinearFunctor

/-!
# The bimodule category of two monoidal functors

Let `Φ : C ⥤ E` and `Ψ : D ⥤ E` be monoidal functors. Then `C` acts on `E` from the left by
`c ⊙ₗ e = Φ c ⊗ e` and `D` from the right by `e ⊙ᵣ d = e ⊗ Ψ d`, and the associator of `E` makes
`E` a bimodule category.

* `ComplementaryLemmas.BimoduleAlong.rightAction Ψ`: the right action. The left action is
  `PrTensorLemmas.actionAlong`.
* `ComplementaryLemmas.BimoduleAlong.bimodule Φ Ψ`: the bimodule category.
* `ComplementaryLemmas.BimoduleAlong.isRightExactBilinear_left`,
  `ComplementaryLemmas.BimoduleAlong.isRightExactBilinear_right`: the actions are right exact and linear
  in each variable if the tensor product of `E` and the two functors are.
-/

namespace ComplementaryLemmas.BimoduleAlong

open CategoryTheory CategoryTheory.Limits MonoidalCategory Functor.OplaxMonoidal PrTensorLemmas
  TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

variable {C D E : Type u} [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D] [Category.{v} E] [MonoidalCategory E]

section Action

attribute [local instance] endofunctorMonoidalCategory

/-- The right action `e ⊙ᵣ d = e ⊗ Ψ d` of `D` on `E` along a monoidal functor `Ψ : D ⥤ E`. -/
@[instance_reducible]
noncomputable def rightAction (Ψ : D ⥤ E) [Ψ.Monoidal] : MonoidalRightAction D E :=
  MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor
    (Ψ ⋙ MonoidalRightAction.curriedAction E E)

/-- The left action along `Φ` and the right action along `Ψ` commute by the associator. -/
@[instance_reducible]
noncomputable def bimodule (Φ : C ⥤ E) [Φ.Monoidal] (Ψ : D ⥤ E) [Ψ.Monoidal] :
    @BimoduleCategory C _ _ D _ _ E _ (actionAlong Φ E) (rightAction Ψ) :=
  letI := actionAlong Φ E
  letI := rightAction Ψ
  { middleAssocIso := fun c e d => α_ (Φ.obj c) e (Ψ.obj d)
    middleAssocIso_hom_naturality := fun {c c' m m' d d'} f g h =>
      show ((Φ.map f ▷ m ≫ Φ.obj c' ◁ g) ▷ Ψ.obj d ≫ (Φ.obj c' ⊗ m') ◁ Ψ.map h) ≫
          (α_ (Φ.obj c') m' (Ψ.obj d')).hom =
        (α_ (Φ.obj c) m (Ψ.obj d)).hom ≫ Φ.map f ▷ (m ⊗ Ψ.obj d) ≫
          Φ.obj c' ◁ (g ▷ Ψ.obj d ≫ m' ◁ Ψ.map h) by simp
    pentagon_left := fun c c' m d =>
      show (δ Φ c c' ▷ m ≫ (α_ (Φ.obj c) (Φ.obj c') m).hom) ▷ Ψ.obj d ≫
          (α_ (Φ.obj c) (Φ.obj c' ⊗ m) (Ψ.obj d)).hom ≫
            Φ.obj c ◁ (α_ (Φ.obj c') m (Ψ.obj d)).hom =
        (α_ (Φ.obj (c ⊗ c')) m (Ψ.obj d)).hom ≫ δ Φ c c' ▷ (m ⊗ Ψ.obj d) ≫
          (α_ (Φ.obj c) (Φ.obj c') (m ⊗ Ψ.obj d)).hom by simp
    pentagon_right := fun c m d d' =>
      show (α_ (Φ.obj c) m (Ψ.obj (d ⊗ d'))).hom ≫
          Φ.obj c ◁ (m ◁ δ Ψ d d' ≫ (α_ m (Ψ.obj d) (Ψ.obj d')).inv) =
        ((Φ.obj c ⊗ m) ◁ δ Ψ d d' ≫ (α_ (Φ.obj c ⊗ m) (Ψ.obj d) (Ψ.obj d')).inv) ≫
          (α_ (Φ.obj c) m (Ψ.obj d)).hom ▷ Ψ.obj d' ≫
            (α_ (Φ.obj c) (m ⊗ Ψ.obj d) (Ψ.obj d')).hom by simp
    triangle_left := fun m d =>
      show (α_ (Φ.obj (𝟙_ C)) m (Ψ.obj d)).hom ≫ η Φ ▷ (m ⊗ Ψ.obj d) ≫ (λ_ (m ⊗ Ψ.obj d)).hom =
        (η Φ ▷ m ≫ (λ_ m).hom) ▷ Ψ.obj d by simp
    triangle_right := fun c m =>
      show (α_ (Φ.obj c) m (Ψ.obj (𝟙_ D))).hom ≫ Φ.obj c ◁ (m ◁ η Ψ ≫ (ρ_ m).hom) =
        (Φ.obj c ⊗ m) ◁ η Ψ ≫ (ρ_ (Φ.obj c ⊗ m)).hom by simp }

end Action

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [Preadditive D] [Linear k D]
  [Preadditive E] [Linear k E]

/-- The left action along a right exact linear monoidal functor is right exact and linear in each
variable. -/
theorem isRightExactBilinear_left (Φ : C ⥤ E) [Φ.Monoidal] (hΦ : IsRightExactLinear k Φ)
    (h : IsRightExactBilinear k (curriedTensor E)) :
    letI := actionAlong Φ E
    IsRightExactBilinear k (MonoidalLeftAction.curriedAction C E) :=
  ⟨fun c => h.1 (Φ.obj c), fun e => hΦ.comp (h.2 e)⟩

/-- The right action along a right exact linear monoidal functor is right exact and linear in each
variable. -/
theorem isRightExactBilinear_right (Ψ : D ⥤ E) [Ψ.Monoidal] (hΨ : IsRightExactLinear k Ψ)
    (h : IsRightExactBilinear k (curriedTensor E)) :
    letI := rightAction Ψ
    IsRightExactBilinear k (MonoidalRightAction.curriedAction D E) :=
  ⟨fun d => h.2 (Ψ.obj d), fun e => hΨ.comp (h.1 e)⟩

end ComplementaryLemmas.BimoduleAlong
