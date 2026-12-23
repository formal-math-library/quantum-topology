/-
Isomorphisms of modular functors.
-/
import Canon.Bordism.ModularFunctor

/-!
# Isomorphisms of modular functors

Two modular functors on one label set are compared by a natural isomorphism of the underlying
functors which carries the isomorphisms of disjoint unions and of glueings of the one to those
of the other.

## Main definition

* `BordismB.ModularFunctor.Isomorphism V W`: the isomorphisms from `V` onto `W`.
-/

open CategoryTheory
open ModularFunctor (LabelSet)
open scoped Manifold ContDiff TensorProduct DirectSum

noncomputable section

namespace BordismB

open MarkedSurface

/-- An **isomorphism of modular functors** from `V` onto `W`, based on one label set `Λ`: for
every labelled marked surface an isomorphism `I(Σ, λ)` of `V(Σ, λ)` onto `W(Σ, λ)`, compatible
with the whole structure of a modular functor.

* They commute with the maps of morphisms: they are a natural isomorphism of functors.
* `I(X ⊔ Y)` is `I(X) ⊗ I(Y)` through the isomorphisms of disjoint unions.
* For glueing data the summand of `μ` of `I(Σ', λ) x` is `I(Σ, μ, μ̂, λ)` of the summand of `μ`
  of `x`.

The normalisations on the empty surface and on the spheres with one and with two marked points
are dimensions, which every such family preserves.

See more: andersen-ueno-rt-from-cft p.2
Convention: compatibility with all the structures is naturality in the morphisms, with the integers included, and commutation with the isomorphisms of MF1 and MF2; MF3 to MF5 only prescribe dimensions, which an isomorphism preserves. -/
structure ModularFunctor.Isomorphism {Λ : Type} [LabelSet Λ] [Finite Λ]
    (V W : ModularFunctor Λ) where
  /-- The natural isomorphism of the underlying functors. -/
  natIso : V.toFunctor ≅ W.toFunctor
  /-- The isomorphisms are multiplicative under disjoint union. -/
  unionIso_app (X Y : Labeled Λ) (x : V.obj (X.sum Y)) :
    W.unionIso X Y (natIso.hom.app (X.sum Y) x) =
      TensorProduct.map (natIso.hom.app X).hom.hom (natIso.hom.app Y).hom.hom (V.unionIso X Y x)
  /-- The isomorphisms commute with the glueing isomorphisms, summand by summand. -/
  glueIso_app {S S' : MarkedSurface} {p q : S.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    (G : S.Glueing p q c S') (l : S'.points → Λ) (x : V.obj (Labeled.mk S' l)) (μ : Λ) :
    W.glueIso G l (natIso.hom.app (Labeled.mk S' l) x) μ =
      natIso.hom.app (Labeled.mk S (G.label l μ)) (V.glueIso G l x μ)

end BordismB

end
