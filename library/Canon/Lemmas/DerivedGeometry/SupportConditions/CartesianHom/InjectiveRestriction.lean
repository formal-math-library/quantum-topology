import Canon.Lemmas.DerivedGeometry.FlatDescent.PushoutBaseChange
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.OfInjective

/-!
# Injective systems over a change of rings

When maps of rings `τ` from one functor to another on the nonempty finite sets make pushout
squares along the injections, an injective system over the target is one over the source, by
restriction of scalars: the values are still extended from each point.

## Main results

* `DerivedGeometry.SupportConditions.InjectiveSystem.exists_restrict`
-/

open CategoryTheory Opposite FintypeCat

universe u

noncomputable section

namespace DerivedGeometry.SupportConditions.InjectiveSystem

variable {A U : FintypeCat.{0} ⥤ CommRingCat.{u}} (H : InjectiveSystem U)
  (τ : ∀ (S : FintypeCat.{0}) [Nonempty S], A.obj S →+* U.obj S)
  (hτ : ∀ {S T : FintypeCat.{0}} [Nonempty S] [Nonempty T] (g : S ⟶ T), Function.Injective g →
    IsPushout (A.map g) (CommRingCat.ofHom (τ S)) (CommRingCat.ofHom (τ T)) (U.map g))

include hτ in
/-- **Restriction of scalars along pushout squares keeps injective systems.** -/
theorem exists_restrict :
    ∃ (H' : InjectiveSystem A) (e : ∀ (S : FintypeCat.{0}) [Nonempty S], H'.obj S ≃+ H.obj S),
      (∀ {S T : FintypeCat.{0}} [Nonempty S] [Nonempty T] (g : S ⟶ T) (hg : Function.Injective g)
        x, e T (H'.map g hg x) = H.map g hg (e S x)) ∧
      ∀ (S : FintypeCat.{0}) [Nonempty S] (r : A.obj S) x, e S (r • x) = τ S r • e S x := by
  let mapA : ∀ {S T : FintypeCat.{0}} [Nonempty S] [Nonempty T] (g : S ⟶ T),
      Function.Injective g → (ModuleCat.restrictScalars (τ S)).obj (H.obj S) →ₛₗ[(A.map g).hom]
        (ModuleCat.restrictScalars (τ T)).obj (H.obj T) := fun {S T} _ _ g hg =>
    { toFun := fun x => H.map g hg x
      map_add' := fun x y => map_add (H.map g hg) x y
      map_smul' := fun r x => ((H.map g hg).map_smulₛₗ (τ S r) x).trans
        (congrArg (fun c => c • (H.map g hg x : H.obj T))
          (ConcreteCategory.congr_hom (hτ g hg).w r).symm) }
  refine ⟨{ obj := fun S _ => (ModuleCat.restrictScalars (τ S)).obj (H.obj S)
            map := mapA
            map_comp := fun φ ψ hφ hψ hφψ x => H.map_comp φ ψ hφ hψ hφψ x
            isBaseChange := fun {S} _ s => ?_ }, fun S _ => AddEquiv.refl _,
    fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  let : Module (A.obj point) (H.obj point) := Module.compHom _ (τ point)
  let : Module (A.obj S) (H.obj S) := Module.compHom _ (τ S)
  exact LinearMap.IsSemilinearBaseChange.of_isPushout (M := H.obj point) (N := H.obj S)
    (A := U.obj point) (B := U.obj S) (g := H.atVertex s) (fun _ _ => rfl) (fun _ _ => rfl)
    (hτ (vertex s) (Function.injective_of_subsingleton _)) (H.isBaseChange s)
    (mapA (vertex s) (Function.injective_of_subsingleton _)) fun _ => rfl

end DerivedGeometry.SupportConditions.InjectiveSystem

end
