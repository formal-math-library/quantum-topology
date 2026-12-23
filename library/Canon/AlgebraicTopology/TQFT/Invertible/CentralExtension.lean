import Canon.Bordism.Category
import Canon.Manifold.P1Structure

/-!
# Surfaces and bordisms with `p₁`-structure

A `p₁`-structure is `Manifold.P1Structure`, the model of a lift of the tangent classifier to
`BSO(3)⟨p₁⟩` by trivialisations of the complexified tangent bundle stabilised to rank three. A
surface carries one on `ℝ ⊕ TY`; the collars of a bordism identify `ℝ ⊕ TY` with the tangent
bundle of the bordism along each end, the line pointing from the source to the target, and the
structure of a bordism restricts to those of its two ends.

## Main definitions

* `BordismB.P1Surface`, `BordismB.P1Cobordism`: objects and representatives of morphisms.
* `BordismB.P1CobordismClass`: the morphisms, with `BordismB.P1CobordismClass.forget` to the
  oriented bordism category.
* `BordismB.P1Cobordism.IsGluing`: composition.

The category is `BordismB.P1Surface.symmetricCategory`.
-/

open Manifold
open scoped ContDiff

noncomputable section

namespace BordismB

/-- A closed oriented surface with a `p₁`-structure on its tangent bundle stabilised to rank
three: an object of the `p₁`-structure bordism category.

See more: ohtsuki-problems-invariants p.121
See more: schommer-pries-invertible-tft p.61
See more: schommer-pries-invertible-tft p.61
Convention: lifts to `BSO(3)⟨p₁⟩` are those of `Manifold.P1Structure`, trivialisations of the complexification with positive real determinant; the stabilising line comes first; these are the objects, the category being `P1Surface.symmetricCategory`. -/
structure P1Surface where
  /-- The surface. -/
  manifold : ClosedOrientedManifold 2
  /-- The `p₁`-structure on `ℝ ⊕ TY`. -/
  p1Structure : P1Structure manifold.orientation 1

/-- The vector at the point `c (0, y)` of an end that a vector `(a, v)` of `ℝ ⊕ T_y Y` stands
for: the differential of the collar `c` at `(s a, v)`, with `s = 1` at an incoming end and
`s = -1` at an outgoing one, so that the line points from source to target. -/
def stableEndMap {Y X : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
    [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
    (c : EuclideanHalfSpace 1 × Y → X) (s : ℝ) (y : Y)
    (u : (Fin 1 → ℝ) × TangentSpace (𝓡 2) y) : TangentSpace (𝓡∂ 3) (c (halfLineMk 0, y)) :=
  mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) c (halfLineMk 0, y)
    (EuclideanSpace.single (0 : Fin 1) (s * u.1 0), u.2)

/-- A bordism with `p₁`-structure between two such surfaces: an oriented bordism with a
`p₁`-structure on its tangent bundle that restricts along the collars to the structures of its
two ends.

See more: ohtsuki-problems-invariants p.121
See more: schommer-pries-invertible-tft p.61
See more: schommer-pries-invertible-tft p.61
Convention: the ends are identified by collars; along both, the stabilising line of the surface points from source to target; these represent the morphisms, which are the classes `P1CobordismClass`. -/
structure P1Cobordism (M N : P1Surface) where
  /-- The oriented bordism. -/
  bordism : BordismB M.manifold N.manifold
  /-- The `p₁`-structure on its tangent bundle. -/
  p1Structure : P1Structure bordism.orientation 0
  restrict_inCollar : ∀ (y : M.manifold.carrier) (u : (Fin 1 → ℝ) × TangentSpace (𝓡 2) y),
    p1Structure.toFun (bordism.inCollar (halfLineMk 0, y))
      (0, stableEndMap bordism.inCollar 1 y u) = M.p1Structure.toFun y u
  restrict_outCollar : ∀ (y : N.manifold.carrier) (u : (Fin 1 → ℝ) × TangentSpace (𝓡 2) y),
    p1Structure.toFun (bordism.outCollar (halfLineMk 0, y))
      (0, stableEndMap bordism.outCollar (-1) y u) = N.p1Structure.toFun y u

namespace P1Cobordism

variable {M N P : P1Surface}

/-- Two bordisms with `p₁`-structure give the same morphism: a diffeomorphism of the oriented
bordisms, fixing the collars near the boundary, pulls the structure of the second back to one
homotopic to that of the first relative to the boundary. -/
def Equiv (W W' : P1Cobordism M N) : Prop :=
  ∃ ψ : W.bordism.carrier ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ W'.bordism.carrier,
    W.bordism.orientation.Preserves W'.bordism.orientation ψ ∧
    (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.manifold.carrier, p.1.1 0 < ε →
      ψ (W.bordism.inCollar p) = W'.bordism.inCollar p) ∧
    (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.manifold.carrier, p.1.1 0 < ε →
      ψ (W.bordism.outCollar p) = W'.bordism.outCollar p) ∧
    ∃ φ : P1Structure W.bordism.orientation 0,
      (∀ (x : W.bordism.carrier) (u : (Fin 0 → ℝ) × TangentSpace (𝓡∂ 3) x),
        φ.toFun x u = W'.p1Structure.toFun (ψ x) (u.1, mfderiv (𝓡∂ 3) (𝓡∂ 3) ψ x u.2)) ∧
      W.p1Structure.Homotopic φ

theorem Equiv.bordism_equiv {W W' : P1Cobordism M N} (h : W.Equiv W') :
    W.bordism.Equiv W'.bordism := by
  obtain ⟨ψ, hψ, hin, hout, -⟩ := h
  exact ⟨ψ, hψ, hin, hout⟩

/-- `X` with the maps `j₁`, `j₂` is a composite of `W₁` and `W₂`: it is a gluing of the oriented
bordisms, and some representative of the class of its `p₁`-structure relative to the boundary
restricts to the structures of `W₁` and of `W₂`.

See more: ohtsuki-problems-invariants p.121
See more: schommer-pries-invertible-tft p.61
See more: schommer-pries-invertible-tft p.61
Convention: composition is given as a relation on representatives; existence and uniqueness of the composite class are not part of it, but of the category `P1Surface.symmetricCategory`. -/
def IsGluing (W₁ : P1Cobordism M N) (W₂ : P1Cobordism N P) (X : P1Cobordism M P)
    (j₁ : W₁.bordism.carrier → X.bordism.carrier) (j₂ : W₂.bordism.carrier → X.bordism.carrier) :
    Prop :=
  BordismB.IsGluing W₁.bordism W₂.bordism X.bordism j₁ j₂ ∧
    ∃ φ : P1Structure X.bordism.orientation 0, X.p1Structure.Homotopic φ ∧
      (∀ (w : W₁.bordism.carrier) (u : (Fin 0 → ℝ) × TangentSpace (𝓡∂ 3) w),
        φ.toFun (j₁ w) (u.1, mfderiv (𝓡∂ 3) (𝓡∂ 3) j₁ w u.2) = W₁.p1Structure.toFun w u) ∧
      ∀ (w : W₂.bordism.carrier) (u : (Fin 0 → ℝ) × TangentSpace (𝓡∂ 3) w),
        φ.toFun (j₂ w) (u.1, mfderiv (𝓡∂ 3) (𝓡∂ 3) j₂ w u.2) = W₂.p1Structure.toFun w u

end P1Cobordism

/-- The morphisms of the `p₁`-structure bordism category: bordisms with `p₁`-structure up to
diffeomorphism fixing the ends and homotopy of the structures relative to the boundary.

See more: ohtsuki-problems-invariants p.121
See more: schommer-pries-invertible-tft p.61
See more: schommer-pries-invertible-tft p.61
Convention: this is the hom-set; composition is `P1Cobordism.IsGluing`, the monoidal product is not part of it; the category with both is `P1Surface.symmetricCategory`. -/
def P1CobordismClass (M N : P1Surface) : Type 1 :=
  Quot (P1Cobordism.Equiv (M := M) (N := N))

/-- The forgetful map to the oriented bordism category, which discards the `p₁`-structure.

See more: schommer-pries-invertible-tft p.61
See more: schommer-pries-invertible-tft p.61
Convention: the map on the morphisms between two surfaces; the functor is `P1Surface.forgetFunctor`. -/
def P1CobordismClass.forget {M N : P1Surface} (f : P1CobordismClass M N) :
    Hom M.manifold N.manifold :=
  Quot.lift (fun W => Hom.mk W.bordism) (fun _ _ h => Quotient.sound h.bordism_equiv) f

end BordismB
