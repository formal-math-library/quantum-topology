import Canon.Lemmas.HigherCat.EmbeddingFibre
import Canon.Lemmas.HigherCat.Discrete
import Canon.Lemmas.HigherCat.MonoWeakEquivalence

/-!
# Monomorphisms with the same homotopy type

A map out of a discrete diagram becomes a monomorphism when its target is multiplied by
contractible nerves that keep the elements of the source apart.

## Main results

* `StatementNotions.RibbonCompletion.exists_mono_replacement`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace StatementNotions.RibbonCompletion

variable {D : Type} [SmallCategory D] (S : D ⥤ Type)

/-- The contractible nerves on the elements with one point added. -/
def separatingNerves : D ⥤ SSet.{0} where
  obj d := nerve (Codiscrete (Option (S.obj d)))
  map g := nerveMap (Codiscrete.functorOfFun (Option.map (S.map g)))
  map_id _ := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x =>
    ComposableArrows.ext (fun i => by
      change Codiscrete.mk (Option.map (S.map (𝟙 _)) (x.obj i).as) = x.obj i
      rw [S.map_id]
      exact congrArg Codiscrete.mk (congrFun Option.map_id _)) fun _ _ => rfl
  map_comp g h := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x =>
    ComposableArrows.ext (fun i => by
      change Codiscrete.mk (Option.map (S.map (g ≫ h)) (x.obj i).as) =
        Codiscrete.mk (Option.map (S.map h) (Option.map (S.map g) (x.obj i).as))
      rw [Option.map_map, S.map_comp]
      rfl) fun _ _ => rfl

/-- Every element as a constant simplex. -/
def toSeparatingNerves : S ⋙ discrete ⟶ separatingNerves S where
  app _ :=
    { app := fun _ => ↾fun s => (Functor.const _).obj (Codiscrete.mk (some s))
      naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun _ => rfl }
  naturality _ _ _ := SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
    ComposableArrows.ext (fun _ => rfl) fun _ _ => rfl

/-- **A map out of a discrete diagram is, up to levelwise weak equivalence, a monomorphism.** -/
theorem exists_mono_replacement {B : D ⥤ SSet.{0}} (f : S ⋙ discrete ⟶ B) :
    ∃ (B' : D ⥤ SSet.{0}) (f' : S ⋙ discrete ⟶ B') (p : B' ⟶ B), Mono f' ∧ f' ≫ p = f ∧
      ∀ d, IsWeakEquivalence (p.app d) := by
  refine ⟨B ⊗ separatingNerves S, lift f (toSeparatingNerves S), fst _ _, ?_, lift_fst _ _,
    fun d => ?_⟩
  · have : Mono (toSeparatingNerves S) := (NatTrans.mono_iff_mono_app _).2 fun d =>
      (NatTrans.mono_iff_mono_app _).2 fun L => (mono_iff_injective _).2 fun s t h =>
        Option.some.inj (congrArg (fun x : ComposableArrows _ _ => (x.obj 0).as) h)
    exact mono_of_mono_fac (lift_snd f (toSeparatingNerves S))
  · refine (congrArg IsWeakEquivalence (show (fst B (separatingNerves S)).app d =
      (B.obj d ◁ toUnit ((separatingNerves S).obj d)) ≫ (ρ_ (B.obj d)).hom from ?_)).mpr
        (((isWeakEquivalence_toUnit_nerve_codiscrete _).tensor_left _).comp
          (isWeakEquivalence_of_isIso _))
    exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

end StatementNotions.RibbonCompletion

end
