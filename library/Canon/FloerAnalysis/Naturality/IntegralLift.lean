/-
Systems of isomorphisms of integral Floer groups that lift a system modulo two.
-/
import Canon.FloerAnalysis.Naturality.System
import Canon.HeegaardFloer.IntegralHomology

/-!
# Integral lifts of a system of Floer groups

With coherent orientations chosen at the vertices of a system of Floer groups over the field with
two elements, the groups over the integers map to those of the system by reducing cycles modulo
two.  Over the integers isomorphisms between the groups are determined up to a sign only.

## Main definitions

* `FloerAnalysis.IsModTwoReduction h g`: the class `g` is the reduction of the class `h`.
* `FloerAnalysis.IsIntegralLift Φ or Ψ`: the isomorphisms `Ψ` compose up to sign and lift `Φ`.
-/

open scoped Manifold ContDiff Polynomial

open HeegaardFloer

noncomputable section

namespace FloerAnalysis

/-- The class `g` of the homology over the field with two elements is the *reduction modulo two* of
the class `h` of the homology over the integers of two complexes on the same pairs of a generator
and a level: some cycle in `h` has a cycle in `g` as its reduction.

See more: standard textbooks
Convention: a relation, for any coefficient functions; when the one set of coefficients reduces to the other and each generator and level has finitely many nonzero ones, as for the signed counts and those modulo two of an admissible diagram, it is the graph of the natural map of homology. -/
def IsModTwoReduction {G : Type*} {c : G → G → ℤ → ℤ} {c₂ : G → G → ℤ → ZMod 2} {L : Set ℤ}
    (h : levelHomology c L) (g : levelHomology c₂ L) : Prop :=
  ∃ (v : ↥(stableCycles (lowerLevel ℤ G L) (levelDifferential c L)))
    (w : ↥(stableCycles (lowerLevel (ZMod 2) G L) (levelDifferential c₂ L))),
    Submodule.Quotient.mk v = h ∧
      (Module.AEval'.of _).symm (w : Module.AEval' (lowerLevel (ZMod 2) G L)) =
        Finsupp.mapRange (Int.cast : ℤ → ZMod 2) Int.cast_zero
          ((Module.AEval'.of _).symm (v : Module.AEval' (lowerLevel ℤ G L))) ∧
      Submodule.Quotient.mk w = g

/-- The isomorphisms `Ψ` of modules indexed by `ι` compose up to sign: two of them are the third
or its negative, one sign for a triple of indices. -/
def IsIntegralLift.IsTransitiveUpToSign {R : Type*} [CommRing R] {ι : Type*} {A : ι → Type*}
    [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)] (Ψ : ∀ n n', A n ≃ₗ[R] A n') : Prop :=
  ∀ n n' n'', (∀ h, Ψ n' n'' (Ψ n n' h) = Ψ n n'' h) ∨
    ∀ h, Ψ n' n'' (Ψ n n' h) = -(Ψ n n'' h)

/-- The maps `Ψ` lift the maps `Φ` along the relations `red`: elements that are related go to
elements that are related. -/
def IsIntegralLift.Lifts {ι : Type*} {A B : ι → Type*} (red : ∀ n, A n → B n → Prop)
    (Φ : ∀ n n', B n → B n') (Ψ : ∀ n n', A n → A n') : Prop :=
  ∀ n n' h g, red n h g → red n' (Ψ n n' h) (Φ n n' g)

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}

/-- The family `Ψ` of isomorphisms between the groups over the integers at the vertices, for the
coherent systems of orientations `or`, *lifts* the family `Φ` of isomorphisms over the field with
two elements *up to sign*: two of them compose to the third or to its negative, and `Ψ` carries a
class that reduces to `g` to one that reduces to `Φ g`.

See more: jtz-naturality-mapping-class p.5 ; standard
Convention: over ℤ the maps of moves are defined up to sign, so transitivity is asked up to sign; a lift is asked only to agree with `Φ` modulo two, not to be the signed count of each move, and the systems of orientations are arbitrary data. -/
def IsIntegralLift (Φ : ∀ n n' : FloerVertex X f s, n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup)
    (or : ∀ n : FloerVertex X f s, n.diagram.Orientations)
    (Ψ : ∀ n n' : FloerVertex X f s,
      n.diagram.integralHomology (or n) n.path f (n.diagram.spinGenerators s) ≃ₗ[ℤ[X]]
        n'.diagram.integralHomology (or n') n'.path f (n'.diagram.spinGenerators s)) : Prop :=
  IsIntegralLift.IsTransitiveUpToSign Ψ ∧
    IsIntegralLift.Lifts (fun _ h g => IsModTwoReduction h g) (fun n n' => ⇑(Φ n n'))
      fun n n' => ⇑(Ψ n n')

end FloerAnalysis
