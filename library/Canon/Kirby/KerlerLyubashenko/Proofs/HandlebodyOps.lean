/-
Values of juxtapositions and crossings of handlebodies.
-/
import Canon.Kirby.KerlerLyubashenko.Proofs.FunctorAssembly
import Canon.Kirby.KerlerLyubashenko.Proofs.HandlebodyValues

/-!
# Values of juxtapositions and crossings of handlebodies

The value of two morphisms of handlebodies side by side is that of two diagrams side by side, and
the value of a crossing of bundles is the braiding of the lines, so values of handlebodies are an
assembly.

## Main results

* `Kirby.KL.handleVal_tensorHom`, `Kirby.KL.handleVal_braiding`: the two values.
* `Kirby.KL.isAssembly_handleVal`: the values respect the operations.
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat
open Lyubashenko.Contraction

noncomputable section

namespace Kirby.KL

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F} {h : 𝟭 C ⟶ 𝟭 C}
  (R : ValueRule j α h)
include R

/-- Juxtaposed morphisms have their values side by side. -/
theorem handleVal_tensorHom (hrev : IsReversalFixed j α) {a a' b b' : ℕ}
    (W : (HandlebodyCat.mk a) ⟶ ⟨a'⟩) (W' : (HandlebodyCat.mk b) ⟶ ⟨b'⟩) :
    handleVal R (g := a + b) (g' := a' + b') (W ⊗ₘ W') =
      tensorBox (handleVal R W) (handleVal R W') := by
  obtain ⟨f, hf⟩ := KirbyTangleCat.homMk_surjective (HandlebodyCat.tangle W)
  obtain ⟨f', hf'⟩ := KirbyTangleCat.homMk_surjective (HandlebodyCat.tangle W')
  refine handleVal_eq R _ (f := (KirbyDiagram.strands (Nat.mul_add 2 a b)).comp
    ((f.tensor f').comp (KirbyDiagram.strands (Nat.mul_add 2 a' b').symm))) ?_ ?_
  · rw [KirbyTangleCat.homMk_comp, KirbyTangleCat.homMk_comp, KirbyTangleCat.homMk_strands,
      KirbyTangleCat.homMk_strands]
    exact congrArg₂ (fun x y => pairsTensor x y) hf hf'
  · have hv := (isValue_handleVal R W hf).tensor R.coend hrev (isValue_handleVal R W' hf')
    simpa [ops, ops_strands] using hv

/-- The crossing of bundles of handlebodies has the braiding of the lines as its value. -/
theorem handleVal_braiding (a b : ℕ) :
    handleVal R (g := a + b) (g' := b + a) (β_ (HandlebodyCat.mk a) ⟨b⟩).hom =
      (lineSplit F a b).hom ≫ (β_ (lineObj (coendLine F a)) (lineObj (coendLine F b))).hom ≫
        (lineSplit F b a).inv := by
  refine (handleVal_eq R _ (f := (idDiagram (a + b)).comp
    ((KirbyDiagram.strands (Nat.mul_add 2 a b)).comp ((KirbyDiagram.crossing (2 * a) (2 * b)).comp
      (KirbyDiagram.strands (Nat.mul_add 2 b a).symm)))) ?_ ?_).trans (Category.id_comp _)
  · rw [KirbyTangleCat.homMk_comp, KirbyTangleCat.homMk_comp, KirbyTangleCat.homMk_comp,
      KirbyTangleCat.homMk_strands, KirbyTangleCat.homMk_strands]
    rfl
  · have hv := (R.isValue_idDiagram (a + b)).append R.coend
      (isValue_crossOps (α := α) (h := h) R.coend true a b)
    simpa [ops, ops_strands, braidBox] using hv

/-- Values of handlebodies respect the operations. -/
theorem isAssembly_handleVal (hrev : IsReversalFixed j α) :
    IsAssembly (fun {g g' : ℕ} (W : (HandlebodyCat.mk g) ⟶ ⟨g'⟩) => handleVal R W) where
  map_id := handleVal_id R
  map_comp := handleVal_comp R
  map_tensor := handleVal_tensorHom R hrev
  map_braiding := handleVal_braiding R

end Kirby.KL
