/-
Morphisms of marked surfaces.
-/
import Canon.Bordism.MarkedSurface
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Morphisms of marked surfaces

A morphism between two marked surfaces, in the sense of Walker and of Andersen and Ueno, is an
isotopy class of diffeomorphisms which preserve the orientation and carry the marked points of
the first surface, with their tangent directions, onto those of the second, together with an
integer.  The integer is the weight which resolves the framing anomaly: when morphisms are
composed the integers add up to a correction computed from the Lagrangian subgroups, and this is
why no condition ties the Lagrangian subgroups of the two surfaces to each other.

## Main definitions

* `BordismB.MarkedSurface.Morphism S₁ S₂`: the morphisms of marked surfaces from `S₁` to `S₂`.
* `BordismB.MarkedSurface.Morphism.IsMarkedDiffeo S₁ S₂ f`: the diffeomorphism `f` preserves
  orientation and carries the marking of `S₁` onto the marking of `S₂`;
  `BordismB.MarkedSurface.Morphism.MarkedDiffeo S₁ S₂`: the type of these diffeomorphisms;
  `BordismB.MarkedSurface.Morphism.Isotopic f g`: two of them are joined by a smooth isotopy
  through such diffeomorphisms.

The facts on these definitions, among them that isotopy is an equivalence relation, are in
`Canon.Lemmas.Bordism.MarkedDiffeo`.
-/

open scoped Manifold ContDiff

namespace BordismB

namespace MarkedSurface

variable (S₁ S₂ : MarkedSurface)

/-- The diffeomorphism `f` from the surface of `S₁` onto the surface of `S₂` is a
*diffeomorphism of marked surfaces*: it preserves orientation, the image of the set of marked
points of `S₁` is the set of marked points of `S₂`, and at each marked point `p` of `S₁` the
differential of `f` carries the ray of `S₁` at `p` to the ray of `S₂` at `f p`.  Nothing is asked
of the Lagrangian subgroups. -/
def Morphism.IsMarkedDiffeo (f : S₁.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S₂.surface.carrier) : Prop :=
  S₁.surface.orientation.Preserves S₂.surface.orientation f ∧
    f '' (S₁.points : Set S₁.surface.carrier) = (S₂.points : Set S₂.surface.carrier) ∧
      ∀ (p : S₁.points) (hp : f p ∈ S₂.points), S₂.ray ⟨f p, hp⟩ =
        Module.Ray.map (f.mfderivToContinuousLinearEquiv (by simp) p).toLinearEquiv (S₁.ray p)

/-- The diffeomorphisms of marked surfaces from `S₁` to `S₂`: the diffeomorphisms from the
surface of `S₁` onto the surface of `S₂` which preserve orientation and carry the marked points
and their rays onto the marked points and their rays. -/
def Morphism.MarkedDiffeo : Type :=
  {f : S₁.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S₂.surface.carrier // Morphism.IsMarkedDiffeo S₁ S₂ f}

variable {S₁ S₂} in
/-- Two diffeomorphisms of marked surfaces `f` and `g` from `S₁` to `S₂` are *isotopic*: there is
a family `F t` of diffeomorphisms of marked surfaces from `S₁` to `S₂`, one for each real time
`t`, such that `(t, x) ↦ F t x` is a smooth map from `ℝ × S₁` to `S₂`, with `F 0 = f` and
`F 1 = g`. -/
def Morphism.Isotopic (f g : Morphism.MarkedDiffeo S₁ S₂) : Prop :=
  ∃ F : ℝ → Morphism.MarkedDiffeo S₁ S₂,
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun p : ℝ × S₁.surface.carrier => (F p.1).1 p.2) ∧
      F 0 = f ∧ F 1 = g

/-- A **morphism of marked surfaces** from `S₁ = (Σ₁, P₁, V₁, L₁)` to `S₂ = (Σ₂, P₂, V₂, L₂)`:
a pair `(f, s)` of an isotopy class `f` of diffeomorphisms from `Σ₁` onto `Σ₂` which preserve
orientation and carry the marking `(P₁, V₁)` onto `(P₂, V₂)`, that is, which map the set `P₁`
onto `P₂` and whose differentials map the rays `V₁` to the rays `V₂`, and of an integer `s`.
No condition relates the Lagrangian subgroups `L₁` and `L₂`.

See more: andersen-ueno-rt-from-cft p.5
See more: andersen-ueno-rt-from-cft p.5
Convention: an isotopy is a family of diffeomorphisms over all real times, smooth in time and point together, with the stages at times 0 and 1 prescribed; every stage preserves orientation and carries the marking onto the marking; classes are taken for the equivalence relation of isotopy. -/
structure Morphism where
  /-- The isotopy class `f` of diffeomorphisms of marked surfaces. -/
  isotopyClass : Quot (Morphism.Isotopic (S₁ := S₁) (S₂ := S₂))
  /-- The integer `s`. -/
  weight : ℤ

end MarkedSurface

end BordismB
