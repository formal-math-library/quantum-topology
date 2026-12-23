import Canon.Bridge.Proofs.KhovanovRozansky.Assembly
import Canon.Bridge.Proofs.KhovanovRozansky.SaddleClass
import Canon.Bridge.Proofs.KhovanovRozansky.ShownSteps
import Canon.Knot.CobordismCategory.Statements

/-!
# Proof that link homology is a functor on link cobordisms

The theorem of the other part of the library on the functoriality of Khovanov–Rozansky homology is carried
over to links, frames, movies and homology of this library.

## Main results

* `KhovanovRozansky.exists_functor_linkCob_projCat_proved`
-/

open scoped Manifold
open CategoryTheory

namespace KhovanovRozansky

open Canon.Bridge.KhovanovRozansky (homologyIso hasDegree_homologyIso)

/-- **Functoriality of the `sl(n)` link homology under link cobordisms** up to nonzero factors.

Proves: `KhovanovRozansky.exists_functor_linkCob_projCat`.
Route: Proposition 37 of Khovanov and Rozansky and the remarks after it, through
`Canon.LinkHomology.KhovanovRozansky.khovanovRozanskyHomology_functorial_proved`: the functor is
`KhovanovRozansky.functor`, the morphism of a cobordism between frames the class
`KhovanovRozansky.frameClass` of that theorem, and the homology of a code is compared with that of
its translation by `Canon.Bridge.KhovanovRozansky.homologyIso`. That this morphism is `C(z)` for
every movie `z` of the cobordism is `KhovanovRozansky.exists_functor_of_isStepMap`: a shown step
has the map of a dressed step of the translated codes (`KhovanovRozansky.isStepMap_of_isShownBy`,
with `Knot.IsReidemeisterStep.isStepMap` for the Reidemeister moves, from the isomorphisms of
their invariance, and `Knot.IsIsotopyStep.isDressedClass`, `Knot.IsBirthStep.isDressedClass`,
`Knot.IsDeathStep.isDressedClass`, `KhovanovRozansky.isDressedClass_frameClass_of_isSaddleStep`
for the others), and every map assigned to the step induces this one
(`KhovanovRozansky.class_eq_of_isAssignedMap`).
Departures: the invariance under the movie moves of Carter, Rieger and Saito, by which the source
proves Proposition 37, is not checked move by move; it enters only through the cited theorem,
which replaces it by values on small columns of fine surfaces and one line of maps at each local
step. The bidegree of a morphism comes from the degree clause of that theorem, not from adding
the degrees of the clips of a movie. -/
theorem exists_functor_linkCob_projCat_proved (n : ℕ) (hn : 0 < n) :
    ∃ (F : Knot.LinkCob ⥤ GradedModule.ProjCat.{0} ℚ (ℤ × ℤ))
      (e : ∀ (X : Σ P : Diagram.PD, P.Orientation) (G : Knot.Frame X),
        F.obj ⟨G.n, G.link⟩ ≅
          (show GradedModule.ProjCat.{0} ℚ (ℤ × ℤ) from
            fun p => ModuleCat.of ℚ (linkHomology n X.1 X.2 p.1 p.2))),
      (∀ (X : Knot.LinkCob) (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOf o X.2 →
        ∃ e' : F.obj X ≅ (fun p : ℤ × ℤ => ModuleCat.of ℚ (linkHomology n D o p.1 p.2)),
          GradedModule.ProjCat.HasDegree e'.hom 0) ∧
      (∀ (X : Σ P : Diagram.PD, P.Orientation) (G : Knot.Frame X),
        GradedModule.ProjCat.HasDegree (e X G).hom 0) ∧
      (∀ (X Y : Σ P : Diagram.PD, P.Orientation) (F₀ : Knot.Frame X) (F₁ : Knot.Frame Y)
          (S : Knot.LinkCobordism F₀.link F₁.link),
        ∃ φ : (show GradedModule.ProjCat.{0} ℚ (ℤ × ℤ) from
              fun p => ModuleCat.of ℚ (linkHomology n X.1 X.2 p.1 p.2)) ⟶
            (show GradedModule.ProjCat.{0} ℚ (ℤ × ℤ) from
              fun p => ModuleCat.of ℚ (linkHomology n Y.1 Y.2 p.1 p.2)),
          IsCobordismMap n F₀ F₁ S φ ∧
          F.map (X := ⟨F₀.n, F₀.link⟩) (Y := ⟨F₁.n, F₁.link⟩) (Quot.mk _ S) =
            (e X F₀).hom ≫ φ ≫ (e Y F₁).inv) ∧
      ∀ (X Y : Knot.LinkCob) (S : Knot.LinkCobordism X.2 Y.2),
        GradedModule.ProjCat.HasDegree (F.map (X := X) (Y := Y) (Quot.mk _ S))
          (0, (1 - (n : ℤ)) * AlgebraicTopology.eulerCharacteristic S.surface) :=
  exists_functor_of_isStepMap hn (homologyIso n)
    (isStepMap_of_isShownBy hn fun _ _ _ _ hk hs =>
      isDressedClass_frameClass_of_isSaddleStep hn hk hs)
    (hasDegree_homologyIso n)

end KhovanovRozansky
