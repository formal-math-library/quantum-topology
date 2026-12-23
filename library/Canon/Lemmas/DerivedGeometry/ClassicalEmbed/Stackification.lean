import Canon.DerivedGeometry.DerivedStack
import Canon.Lemmas.InfinityCat.LocalAlongExistence

/-!
# Existence of stackification

Being a derived stack is locality along the inclusions of diagrams in cones that belong to finite
product diagrams and to augmented Čech conerves of étale faithfully flat maps. These form a small
family of monomorphisms, so every simplicial set over animated algebras has a universal map to a
derived stack.

## Main result

* `DerivedGeometry.exists_isUniversalMapTo_isDerivedStack`.
-/

universe u

open CategoryTheory Limits Simplicial SSet InfinityCat Opposite

noncomputable section

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- The cones whose descent defines derived stacks: finite product diagrams, and augmented Čech
conerves of étale faithfully flat maps of animated algebras. -/
abbrev DescentCone : Type (u + 1) :=
  (Σ n : ℕ, {F : nerve (ProductShape.{u} n)ᵒᵖ ⟶ animatedAlgebras k // IsProductDiagram F}) ⊕
    (Σ A B : (animatedAlgebras k) _⦋0⦌,
      Σ f : {f : SSet.Edge A B //
          animatedAlgebras.IsEtale f.edge ∧ animatedAlgebras.IsFaithfullyFlat f.edge},
        {X : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ animatedAlgebras k //
          IsAugmentedCechConerve f.1 X})

variable {k}

/-- The diagram of a descent cone. -/
abbrev DescentCone.diagram : DescentCone k → Over (animatedAlgebras k) :=
  fun c => match c with
  | Sum.inl ⟨n, F⟩ =>
    Over.mk (nerveMap (WithTerminal.incl (C := Discrete (ULift.{u + 1} (Fin n)))).op ≫ F.1)
  | Sum.inr ⟨_, _, _, X⟩ => Over.mk (cosimplicialInclusion ≫ X.1)

/-- The cone of a descent cone. -/
abbrev DescentCone.cone : DescentCone k → Over (animatedAlgebras k) :=
  fun c => match c with
  | Sum.inl ⟨_, F⟩ => Over.mk F.1
  | Sum.inr ⟨_, _, _, X⟩ => Over.mk X.1

/-- The inclusion of the diagram in the cone. -/
abbrev DescentCone.inclusion : ∀ c : DescentCone k, c.diagram ⟶ c.cone :=
  fun c => match c with
  | Sum.inl _ => Over.homMk (nerveMap WithTerminal.incl.op) rfl
  | Sum.inr _ => Over.homMk cosimplicialInclusion rfl

/-- A left fibration is a derived stack exactly when it is local along all descent cones. -/
theorem isDerivedStack_iff {W : Over (animatedAlgebras k)} (hW : leftFibrations W.hom) :
    IsDerivedStack W ↔ ∀ c : DescentCone k, IsLocalAlong c.inclusion W := by
  refine ⟨fun ⟨_, h₁, h₂⟩ c => ?_, fun h => ⟨hW, fun n F hF => h (.inl ⟨n, F, hF⟩),
    fun A B f h₁ h₂ X hX => h (.inr ⟨A, B, ⟨f, h₁, h₂⟩, X, hX⟩)⟩⟩
  match c with
  | .inl ⟨n, F⟩ => exact h₁ n F.1 F.2
  | .inr ⟨A, B, f, X⟩ => exact h₂ A B f.1 f.2.1 f.2.2 X.1 X.2

/-- The inclusion of a discrete diagram in its cone is a monomorphism. -/
instance mono_nerveMap_incl (n : ℕ) :
    Mono (nerveMap (WithTerminal.incl (C := Discrete (ULift.{u + 1} (Fin n)))).op) :=
  SSet.mono_nerveMap_of_injective _ (fun a b h => by
    simpa [WithTerminal.incl] using congrArg unop h)

instance mono_cosimplicialInclusion : Mono cosimplicialInclusion.{u} :=
  have : (AsSmall.down ⋙ AugmentedSimplexCategory.inclusion ⋙ AsSmall.up :
      AsSmall.{u + 1} SimplexCategory ⥤ AsSmall.{u + 1} AugmentedSimplexCategory).Faithful :=
    ⟨fun {_ _ _ _} h => ULift.ext _ _ (AugmentedSimplexCategory.inclusion.map_injective
      (congrArg ULift.down h))⟩
  SSet.mono_nerveMap_of_injective _ fun a b h => by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩
    exact congrArg ULift.up (WithInitial.of.inj (congrArg ULift.down h))

instance (c : DescentCone k) : Mono c.inclusion.left := by
  rcases c with ⟨n, F⟩ | ⟨A, B, f, X⟩
  · exact mono_nerveMap_incl n
  · exact mono_cosimplicialInclusion

/-- **Every simplicial set over animated algebras has a stackification.** -/
theorem exists_isUniversalMapTo_isDerivedStack (T : Over (animatedAlgebras k)) :
    ∃ (W : Over (animatedAlgebras k)) (η : T ⟶ W), IsUniversalMapTo IsDerivedStack η :=
  exists_isUniversalMapTo_of_mono (fun c : DescentCone k => c.inclusion) IsDerivedStack
    (fun _ hW => isDerivedStack_iff hW) T

end DerivedGeometry
