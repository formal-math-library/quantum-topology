/-
Legendrian tori in the unit cotangent bundle of Euclidean three-space and their isotopies.
-/
import Canon.KnotContact.Conormal
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Legendrian tori in `U*ℝ³`

The flat metric identifies covectors of `ℝ³` with vectors.  So the unit cotangent bundle `U*ℝ³` is
the set of the pairs `(q, p)` with `‖p‖ = 1`, and its contact structure is the kernel of the
restriction of `p dq`.

## Main definitions

* `KnotContact.IsLegendrianEmbedding φ`: `φ` is a Legendrian embedding of the two-torus in `U*ℝ³`.
* `KnotContact.LegendrianIsotopic Λ Λ'`: a smooth family of Legendrian embeddings of the two-torus
  joins `Λ` to `Λ'`.
-/

open Manifold Set
open scoped ContDiff RealInnerProductSpace

namespace KnotContact

/-- The map `φ` of the two-torus into `T*ℝ³` is a *Legendrian embedding* in the unit cotangent
bundle `U*ℝ³`: it is a smooth embedding, its values are unit covectors, and it pulls the form
`p dq` back to zero.

See more: shende-conormal-torus-complete p.2
Convention: the flat metric identifies covectors of `ℝ³` with vectors; the contact structure is the kernel of `p dq`; the two-torus is the product of two circles. -/
structure IsLegendrianEmbedding (φ : Circle × Circle → Phase) : Prop where
  /-- The map is a smooth embedding. -/
  isSmoothEmbedding : IsSmoothEmbedding ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, Phase) ∞ φ
  /-- The values are unit covectors. -/
  norm_snd : ∀ x, ‖(φ x).2‖ = 1
  /-- The form `p dq` pulls back to zero. -/
  inner_mfderiv_fst : ∀ x v,
    ⟪(φ x).2, mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, Space) (fun y => (φ y).1) x v⟫ = 0

/-- Two subsets `Λ`, `Λ'` of the unit cotangent bundle `U*ℝ³`, Legendrian tori, are *Legendrian
isotopic*: a smooth one-parameter family of Legendrian embeddings of the two-torus has the image
`Λ` at time `0` and the image `Λ'` at time `1`.

See more: shende-conormal-torus-complete p.2
Convention: an isotopy is of the submanifolds, with no condition on how the end embeddings parametrise them; the time runs over the real line, and only the times from `0` to `1` matter. -/
def LegendrianIsotopic (Λ Λ' : Set Phase) : Prop :=
  ∃ Φ : ℝ → Circle × Circle → Phase,
    ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) 𝓘(ℝ, Phase) ∞ (Function.uncurry Φ) ∧
      (∀ t, IsLegendrianEmbedding (Φ t)) ∧ range (Φ 0) = Λ ∧ range (Φ 1) = Λ'

end KnotContact
