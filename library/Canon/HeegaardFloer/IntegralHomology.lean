/-
Heegaard Floer homology over the integers of a diagram with analytic data and a coherent orientation.
-/
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram
import Canon.HeegaardFloer.Holomorphic.Orientation

/-!
# Heegaard Floer homology over the integers

With a coherent system of orientations the complexes of a diagram are defined over the integers,
each rigid disk counting with its sign.

## Main definitions

* `HeegaardFloer.AnalyticDiagram.Orientations D`: coherent systems of orientations of a diagram.
* `HeegaardFloer.AnalyticDiagram.integralHomology D o J f G`: the homology over `ℤ[U]`.
* `HeegaardFloer.AnalyticDiagram.AreEquivalent D o o' G`: equivalence of systems of orientations.
-/

open scoped Manifold ContDiff Polynomial

noncomputable section

namespace HeegaardFloer.AnalyticDiagram

section Model

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {X : Type*}
  [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  (q : (Fin d → S) → X) (a b : Fin d → Set S) (z : S)

/-- A class is counted at level drop `n`: one is its only Maslov index and `n` is its only
multiplicity at `z`. -/
def integralHomology.IsCounted {x y : X}
    (φ : WhitneyClass (torus.model q a) (torus.model q b) x y) (n : ℤ) : Prop :=
  (∀ μ, HasClassMaslovIndex q a b φ μ ↔ μ = 1) ∧
    ∀ k, HasClassMultiplicity q a b z φ k ↔ k = n

open Classical in
/-- The sum, over the classes from `x` to `y` counted at `n` and the orbits of `J`-holomorphic
disks in them, of the signs `w`; zero for negative `n`, as a holomorphic disk has no negative
multiplicity. -/
def integralHomology.count (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (x y : X)
    (w : WhitneyClass (torus.model q a) (torus.model q b) x y →
      Set C(Metric.closedBall (0 : ℂ) 1, X) → ℤ) (n : ℤ) : ℤ :=
  if n < 0 then 0 else
    ∑ᶠ φ : WhitneyClass (torus.model q a) (torus.model q b) x y,
      if integralHomology.IsCounted q a b z φ n then
        ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus.model q a) (torus.model q b) x y φ,
          w φ O
      else 0

/-- The differential of the complex on the pairs `[x, i]`, `x` in `G` and `i` in `L`: it sends
`[x, i]` to the sum of the `[y, i - n]`, each as often as the count from `x` to `y` at `n`. -/
def integralHomology.differential (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (w : ∀ x y : ↥(torus.model q a ∩ torus.model q b),
      WhitneyClass (torus.model q a) (torus.model q b) (x : X) y →
        Set C(Metric.closedBall (0 : ℂ) 1, X) → ℤ)
    (L : Set ℤ) (G : Set ↥(torus.model q a ∩ torus.model q b)) : Module.End ℤ (G × L →₀ ℤ) :=
  levelDifferential (fun x y : G => integralHomology.count q a b z J x.1 y.1 (w x.1 y.1)) L

/-- The homology over `ℤ[U]` in a model `X` of the symmetric product, with quotient map `q`, for
any signs `w` of the orbits of disks. -/
def integralHomology.model (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (w : ∀ x y : ↥(torus.model q a ∩ torus.model q b),
      WhitneyClass (torus.model q a) (torus.model q b) (x : X) y →
        Set C(Metric.closedBall (0 : ℂ) 1, X) → ℤ)
    (f : Flavour) (G : Set ↥(torus.model q a ∩ torus.model q b)) : ModuleCat ℤ[X] :=
  polynomialHomology (lowerLevel ℤ G f.levels)
    (integralHomology.differential q a b z J w f.levels G)

end Model

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o)

/-- A *coherent system of orientations of the diagram*: one for the two tori and the nearly
symmetric paths of almost complex structures of the data of the diagram.

See more: ozsvath-szabo-holomorphic-disks p.29
Convention: for all generators at once: classes of disks join only generators of one `Spin^c` structure, so this is a system for each structure; the statements that concern one structure `s` use it at the generators of `s` alone. -/
def Orientations : Type :=
  CoherentOrientation
    {J : EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct |
      IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J}
    (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper))

variable {D}

variable (D) in
/-- The *Heegaard Floer homology over `ℤ`* of flavour `f` of the diagram with a coherent system of
orientations `or`, for the path `J` and the generators in `G`, as a module over `ℤ[U]`: the
homology of the complex spanned by the pairs `[x, i]` with `i` a level of the flavour, with
differential the signed count of the rigid disks, and `U [x, i] = [x, i - 1]`.

See more: ozsvath-szabo-holomorphic-disks p.40 ; ozsvath-szabo-holomorphic-disks p.36
Convention: for any path and set of generators, with the defaults of `HeegaardFloer.floerHomology` and of the signed count; it is the source's group for a generic path, an admissible diagram (weakly for hat and `+`, strongly for `-` and `∞`) and the generators of a `Spin^c` structure. -/
def integralHomology (or : D.Orientations) (J : D.StructurePath) (f : Flavour)
    (G : Set D.Generator) : ModuleCat ℤ[X] :=
  integralHomology.model SymmetricProductSpace.mk (Set.range ∘ D.lower) (Set.range ∘ D.upper)
    D.basepoint J (fun _ _ φ O => CoherentOrientation.diskSign or J φ O) f G

variable (D) in
/-- The classes from the generator `x` to itself that stand for the classes of `H¹(Y; ℤ)` when two
systems of orientations are compared: those of multiplicity zero at the basepoint, which are the
periodic ones, and in genus one all of them. -/
def IsComparedClass (x : D.Generator)
    (φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper))
      (x : D.SymProduct) x) : Prop :=
  HasClassMultiplicity SymmetricProductSpace.mk (Set.range ∘ D.lower) (Set.range ∘ D.upper)
      D.basepoint φ 0 ∨
    D.genus = 1

variable (D) in
/-- The signs `ε` and `ε'` agree on the generators in `G`: at each of them, on every framed
operator, of a nearly symmetric path, over a compared class. -/
def AgreeOnComparedClasses
    (ε ε' : ∀ ⦃x y : D.Generator⦄, WhitneyClass (torus (Set.range ∘ D.lower))
      (torus (Set.range ∘ D.upper)) (x : D.SymProduct) y → D.StructurePath →
      StripRep (D.genus + 1 - 1) D.SymProduct → StripBorder (D.genus + 1 - 1) → ℤ)
    (G : Set D.Generator) : Prop :=
  ∀ x ∈ G, ∀ (φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper))
      (x : D.SymProduct) x) (J : D.StructurePath) (r : StripRep (D.genus + 1 - 1) D.SymProduct)
    (b : StripBorder (D.genus + 1 - 1)),
    D.IsComparedClass x φ →
    IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J → r.IsOver φ →
    b.IsFraming (r.operator J) (stripSections (D.genus + 1 - 1))
      (stripTargets (D.genus + 1 - 1)) (stripForms (D.genus + 1 - 1)) →
    ε φ J r b = ε' φ J r b

variable (D) in
/-- Two systems of orientations are *equivalent* on the generators in `G` when their difference
vanishes: at each of these generators they orient alike every periodic class, that is, every class
of disks from the generator to itself with multiplicity zero at the basepoint; in genus one they
orient alike every class from the generator to itself.

See more: ozsvath-szabo-holomorphic-disks p.40 ; ozsvath-szabo-holomorphic-disks p.13
Convention: G is the generators of one Spin^c structure; for genus g > 1 this is the source's definition; in genus one, outside Proposition 2.15, π₂(x,x) embeds in H¹(Y; ℤ) (Remark 2.16), so every class is compared, each standing for its H; for a rational homology sphere that is the constant class alone. -/
def AreEquivalent (or or' : D.Orientations) (G : Set D.Generator) : Prop :=
  D.AgreeOnComparedClasses (CoherentOrientation.sign or) (CoherentOrientation.sign or') G

end HeegaardFloer.AnalyticDiagram
