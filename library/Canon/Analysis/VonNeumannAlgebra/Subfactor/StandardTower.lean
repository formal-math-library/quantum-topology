import Canon.Analysis.VonNeumannAlgebra.Subfactor.PimsnerPopa
import Canon.Analysis.VonNeumannAlgebra.Subfactor.Standard

universe u v

open scoped InnerProductSpace

namespace VonNeumannAlgebra

namespace StandardSubfactor

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (S : StandardSubfactor H)

/-- `N' ⊆ M'` on a Hilbert space `K`, with the vector `Ξ ∈ K`, is the subfactor `S = (N ⊆ M, Ω)`
up to identification. This means `N' ≤ M'` and there is a `*`-isomorphism `φ : M ≅ M'` such that:
* `φ` preserves the trace, `⟪Ξ, φ(x) Ξ⟫ = ⟪Ω, x Ω⟫`;
* `φ` maps `N` onto `N'`: for `x ∈ M`, `x ∈ N` exactly when `φ x ∈ N'`.

See more: Jones, Planar algebras I, §4.1, standing notation, p. 81.
Catalogue: qt-def-jones-tower-of-a-subfactor-in-standard-form. -/
def IsStandardFormOf {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (N M : VonNeumannAlgebra K) (Ξ : K) : Prop :=
  N ≤ M ∧ ∃ φ : S.M.toStarSubalgebra ≃⋆ₐ[ℂ] M.toStarSubalgebra,
    (∀ x : S.M.toStarSubalgebra,
      ⟪Ξ, (φ x : K →L[ℂ] K) Ξ⟫_ℂ = ⟪S.Ω, (x : H →L[ℂ] H) S.Ω⟫_ℂ) ∧
    ∀ x : S.M.toStarSubalgebra, (x : H →L[ℂ] H) ∈ S.N ↔ (φ x : K →L[ℂ] K) ∈ N

/-- A Jones tower `T` for `N ⊆ M` on a single Hilbert space `K` is the tower of the subfactor `S`
in standard form on `L²(M)` when its first inclusion `N' ⊆ M'`, with the tower's trace vector, is
`S` up to identification. That is, a trace-preserving `*`-isomorphism `M ≅ M'` maps `N` onto
`N'`. The rest of the tower, `M₁ = ⟨M', e₁⟩` and so on, is then the tower of [J1].

See more: Jones, Planar algebras I, §4.1, standing notation, p. 81.
Catalogue: qt-def-jones-tower-of-a-subfactor-in-standard-form. -/
def IsTowerOf {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {N M : VonNeumannAlgebra K} (T : JonesTower N M) : Prop :=
  S.IsStandardFormOf N M T.traceVec

end StandardSubfactor

end VonNeumannAlgebra
