/-
Parameterized Cerf decompositions of oriented cobordisms.
-/
import Canon.Bordism.FramedAttachingSphere

/-!
# Parameterized Cerf decompositions

A Cerf decomposition cuts an oriented cobordism `W` into elementary cobordisms
`W₀, …, W_m` along closed submanifolds.  It is parameterized by giving, for each piece, a framed
attaching sphere `Sᵢ` in its incoming end `Mᵢ` and the isotopy class of an attaching
diffeomorphism `Mᵢ(Sᵢ) → Mᵢ₊₁` that extends to a diffeomorphism `W(Sᵢ) → Wᵢ`.

## Main definitions

* `BordismB.ParameterizedCerfDecomposition W m`: the parameterized Cerf decompositions of `W`
  into `m + 1` pieces.
-/

open scoped Manifold ContDiff
open Set Topology

namespace BordismB

variable {n : ℕ} {M N : ClosedOrientedManifold n}

/-- A **parameterized Cerf decomposition** of the oriented cobordism `W` from `M` to `N` into
`m + 1` pieces: closed oriented manifolds `M₀ = M`, …, `M_{m+1} = N`; cobordisms `Wᵢ` from `Mᵢ`
to `Mᵢ₊₁`, embedded in `W` with their orientations, which cover `W`, two of them meeting only
if they are consecutive and then exactly in their common end; for each `i` a framed attaching
sphere `Sᵢ` for `Wᵢ`, which is thereby an elementary cobordism; and for each `i` a diffeomorphism
`Mᵢ(Sᵢ) → Mᵢ₊₁`, up to isotopy, that extends to a diffeomorphism `W(Sᵢ) → Wᵢ` which is the
identity on `Mᵢ`.

See more: juhasz-tqft-via-surgery p.11
See more: juhasz-tqft-via-surgery p.11
Convention: an attaching diffeomorphism is given as the class of the extensions `W(Sᵢ) → Wᵢ`, two being identified when their restrictions to `Mᵢ(Sᵢ)` differ by a diffeomorphism of `Mᵢ₊₁` isotopic to the identity; as the surgered manifold is not a type of its own, this class is the isotopy class of `dᵢ`. The attaching sphere is relative to some Morse function with at most one critical point. -/
structure ParameterizedCerfDecomposition (W : BordismB M N) (m : ℕ) where
  /-- The manifolds `M₀, …, M_{m+1}`. -/
  level : Fin (m + 2) → ClosedOrientedManifold n
  level_zero : level (Fin.castSucc 0) = M
  level_last : level (Fin.last m).succ = N
  /-- The pieces `Wᵢ`, from `Mᵢ` to `Mᵢ₊₁`. -/
  piece : (i : Fin (m + 1)) → BordismB (level i.castSucc) (level i.succ)
  /-- The inclusions of the pieces. -/
  incl : (i : Fin (m + 1)) → (piece i).carrier → W.carrier
  isClosedEmbedding_incl : ∀ i, IsClosedEmbedding (incl i)
  contMDiff_incl : ∀ i, ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ (incl i)
  preserves_incl : ∀ i, (piece i).orientation.Preserves W.orientation (incl i)
  cover : ⋃ i, range (incl i) = univ
  seam : ∀ (i : Fin m) (y : (level i.succ.castSucc).carrier),
    incl i.castSucc ((piece i.castSucc).outEnd y) = incl i.succ ((piece i.succ).inEnd y)
  overlap : ∀ i j : Fin (m + 1), i < j → ∀ a b, incl i a = incl j b →
    (j : ℕ) = i + 1 ∧ a ∈ range (piece i).outEnd
  incl_inEnd : ∀ x, incl 0 ((piece 0).inEnd x) =
    W.inEnd (cast (congrArg ClosedOrientedManifold.carrier level_zero) x)
  incl_outEnd : ∀ y, incl (Fin.last m) ((piece (Fin.last m)).outEnd y) =
    W.outEnd (cast (congrArg ClosedOrientedManifold.carrier level_last) y)
  /-- The framed attaching spheres `Sᵢ`. -/
  attaching : (i : Fin (m + 1)) → Manifold.FramedSphere (level i.castSucc).orientation
  isFramedAttachingSphere : ∀ i, ∃ f, (piece i).IsFramedAttachingSphere f (attaching i)
  /-- The isotopy classes of the attaching diffeomorphisms `Mᵢ(Sᵢ) → Mᵢ₊₁`. -/
  diffeo : (i : Fin (m + 1)) → Quotient (TraceDiffeo.setoid (piece i) (attaching i))

end BordismB
