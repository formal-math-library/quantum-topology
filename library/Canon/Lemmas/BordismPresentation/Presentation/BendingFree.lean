/-
Faithfulness where a model of the anomaly-free modular presentation exhausts the cells is decided
on closed 2-cells.
-/
import Canon.Lemmas.BordismPresentation.Generation.Cusp
import Canon.Lemmas.BordismPresentation.Presentation.Bending
import Canon.Lemmas.BordismPresentation.Presentation.BendingAdjoints

/-!
# Faithfulness is decided on closed 2-cells

* `BordismPresentation.map₂_injective_of_model`: let `κ` be a model of the anomaly-free modular
  presentation in `F` whose words reach every object and whose sentences reach every 1-morphism
  between them up to isomorphism.  A symmetric monoidal homomorphism out of `F` is injective on
  all 2-cells as soon as it is injective on the 2-cells out of the identity of the unit object.

Every such 1-morphism has a right adjoint by the Biadjoint relations, and each circle may be bent
away by the cup `u ≫ Δ` and the cap `m ≫ e`.
-/

universe w v u₁ w' v' u' u

open CategoryTheory Bicategory RibbonGen₁

namespace BordismPresentation

/-- A symmetric monoidal homomorphism out of a bicategory exhausted by a model of `O` is injective
on 2-cells if it is injective on closed 2-cells. -/
theorem map₂_injective_of_model {F : SymMonBicat.{w', v', u'}}
    (κ : anomalyFreeModularPresentation.{u}.Model F) (hw : Function.Surjective κ.word)
    (hs : ∀ (a b : FreeMonoidalCategory anomalyFreeModularPresentation.{u}.gen₀)
      (g : κ.word a ⟶ κ.word b),
      ∃ f : BinarySentence anomalyFreeModularPresentation.{u}.gen₁ a b,
        Nonempty (κ.sentence f ≅ g))
    {N : SymMonBicat.{w, v, u₁}} (H : SymmetricMonoidalHomomorphism F N)
    (hclosed : ∀ k : F.monoidal.tensorUnit.unit ⟶ F.monoidal.tensorUnit.unit,
      Function.Injective (H.map₂ : (𝟙 F.monoidal.tensorUnit.unit ⟶ k) → _))
    {X Y : F.carrier} (f g : X ⟶ Y) : Function.Injective (H.map₂ : (f ⟶ g) → _) := by
  have hadj : ∀ {X Y : F.carrier} (f : X ⟶ Y), IsLeftAdjoint f := by
    intro X Y f
    obtain ⟨a, rfl⟩ := hw X
    obtain ⟨b, rfl⟩ := hw Y
    obtain ⟨s, ⟨i⟩⟩ := hs a b f
    exact isLeftAdjoint_of_iso i (isLeftAdjoint_sentence κ s)
  let ψ : ModularModel.modularRelations.{u}.Model F :=
    { obj := κ.obj, hom := κ.hom, hom₂ := κ.hom₂,
      rel_eq := fun p q h => κ.rel_eq p q (anomalyFree_rel_of_modular h) }
  have hbend : ∀ (w z : FreeMonoidalCategory PUnit.{u + 1}),
      (∀ (b : F.carrier) (f g : F.evalWord κ.obj z ⟶ b),
        Function.Injective (H.map₂ : (f ⟶ g) → _)) →
      ∀ (b : F.carrier) (f g : F.evalWord κ.obj (z.tensor w) ⟶ b),
        Function.Injective (H.map₂ : (f ⟶ g) → _) := by
    intro w
    induction w with
    | of x =>
      intro z hz b f g
      obtain ⟨i, -⟩ := Generation.bend_paragraphIsomorphic_id (Δ.comp RibbonGen₁.u)
        (e.comp RibbonGen₁.m) (Generation.paragraphIsomorphic_cusp ψ) z
      exact map₂_injective_of_bend H _ _ i hz f g
    | unit =>
      intro z hz b f g
      exact map₂_injective_of_retraction H _ _ (F.monoidal.tensorUnit.rUnitIso _) hz f g
    | tensor v₁ v₂ ih₁ ih₂ =>
      intro z hz b f g
      exact map₂_injective_of_retraction H _ _
        (F.monoidal.assocCounitIso (F.evalWord κ.obj z) (F.evalWord κ.obj v₁)
          (F.evalWord κ.obj v₂)) (ih₂ _ (ih₁ z hz)) f g
  obtain ⟨a, rfl⟩ := hw X
  exact map₂_injective_of_retraction H _ _
    (F.monoidal.tensorUnit.leftUnitor.counitAppIso (F.evalWord κ.obj a))
    (hbend a .unit fun _ f g =>
      map₂_injective_of_identity H hadj hclosed f g) f g

end BordismPresentation
