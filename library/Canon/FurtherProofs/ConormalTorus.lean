/-
Legendrian tori in the unit cotangent bundle of Euclidean three-space and their isotopies.
-/
import Canon.KnotContact.Conormal
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Legendrian isotopy of tori in `U*ℝ³`

The flat metric identifies covectors of `ℝ³` with vectors, so the unit cotangent bundle `U*ℝ³` is
the set of the pairs `(q, p)` with `‖p‖ = 1`, and its contact structure is the kernel of `p dq`.
The unit conormal torus of a knot is `KnotContact.unitConormal`.

## Main definitions

* `FurtherProofs.ConormalTorus.IsLegendrianEmbedding φ`: `φ` is a Legendrian embedding of the
  two-torus in `U*ℝ³`.
* `FurtherProofs.ConormalTorus.LegendrianIsotopic Λ Λ'`: a smooth family of Legendrian embeddings
  of the two-torus joins `Λ` to `Λ'`.
-/

open scoped Manifold ContDiff RealInnerProductSpace

open KnotContact

namespace FurtherProofs.ConormalTorus

/-- The map `φ` of the two-torus into the pairs `(q, p)` of vectors of `ℝ³` is a *Legendrian
embedding* in the unit cotangent bundle `U*ℝ³`: it is smooth, the covector `p` has length one, it is
injective with injective differential everywhere, and the form `p dq` vanishes on the image of
every differential.

See more: shende-conormal-torus-complete p.2
Convention: the flat metric identifies covectors with vectors; an injective immersion of the compact torus is an embedding. -/
def IsLegendrianEmbedding (φ : Circle × Circle → Phase) : Prop :=
  ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, Phase) ∞ φ ∧ (∀ x, ‖(φ x).2‖ = 1) ∧
    Function.Injective φ ∧
    (∀ x, Function.Injective (mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, Phase) φ x)) ∧
    ∀ x v, ⟪(φ x).2,
      (show Phase from mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, Phase) φ x v).1⟫ = 0

/-- Two subsets `Λ`, `Λ'` of the unit cotangent bundle of `ℝ³`, Legendrian tori, are *Legendrian
isotopic*: a smooth one-parameter family of Legendrian embeddings of the two-torus has the image
`Λ` at time `0` and the image `Λ'` at time `1`.

See more: shende-conormal-torus-complete p.2
Convention: an isotopy is of the submanifolds, with no condition on how the end embeddings parametrize them; the parameter runs over the real line, and only the times from `0` to `1` matter. -/
def LegendrianIsotopic (Λ Λ' : Set Phase) : Prop :=
  ∃ Φ : ℝ → Circle × Circle → Phase,
    ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) 𝓘(ℝ, Phase) ∞
      (fun p : ℝ × (Circle × Circle) => Φ p.1 p.2) ∧
    (∀ t, IsLegendrianEmbedding (Φ t)) ∧ Set.range (Φ 0) = Λ ∧ Set.range (Φ 1) = Λ'

end FurtherProofs.ConormalTorus
