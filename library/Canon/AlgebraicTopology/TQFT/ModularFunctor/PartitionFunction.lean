import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic
import Canon.Topology.ThreeManifold.Lagrangian.Surface
import Mathlib.Algebra.Module.LinearMap.Star

open ExtendedSurface ModularFunctor.LabelSet TensorProduct

noncomputable section

variable {L : Type} [ModularFunctor.LabelSet L]

variable [Finite L]

/-- A *unitary modular functor*: a nonsingular, positive definite Hermitian form `⟨·, ·⟩ʰ` on each
`V(Y)` (conjugate linear in the first slot; Hermitian is Mathlib's `LinearMap.IsSymm` for
`starRingEnd ℂ`, nonsingular is `LinearMap.SeparatingLeft`, positive definite is
`0 < Re ⟨x, x⟩ʰ` for `x ≠ 0`), preserved by every `V(f)`, multiplicative under
(2.1), with `⟨⊕ αₓ, ⊕ βₓ⟩ʰ = Σₓ S(x) ⟨αₓ, βₓ⟩ʰ` under (2.2), and such that the square of
identifications `V(Y) → V(Y)* → V(-Y)` (Hermitian, then duality) and `V(Y) → V(-Y)* → V(-Y)`
(duality, then the Hermitian form of `-Y`) commutes. The source's word is nonsingular; positivity
makes true its remark that `S(a)` is real and positive for all `a`, which does not follow for forms
that are only nonsingular: `S ↦ -S`, with the sign of the forms and of the duality pairings
reversed on some surfaces, gives another such structure (not formalised).
The source's ⸤nonsingular hermetian pairing⸥ is read here as positive definite, on its remark on
`S(a)` and its word ⸤unitary⸥; `hermitian_nondegenerate` is then implied by `hermitian_pos`. The
literal print is wider: on a unitary modular functor the twisted forms `(-1)^χ(Y) ⟨·, ·⟩ʰ` keep
every other field (`χ` is additive under disjoint union and unchanged by gluing along circles) and are
negative definite on the disk labelled `1` (not formalised). That `S(a)` is real and positive
follows from `hermitian_gluing` and `hermitian_pos` for every label `a` on a glued circle at a
labeling with a nonzero summand (for instance an annulus glued to itself, by (2.6)).
See more: Walker, On Witten's 3-manifold invariants (1991), (2.14), first part.
Catalogue: qt-def-unitary-modular-functor. -/
structure UnitaryModularFunctor (L : Type) [ModularFunctor.LabelSet L] [Finite L]
    extends ModularFunctor.WithDuality L where
  /-- The Hermitian form `⟨·, ·⟩ʰ` on `V(Y)`. -/
  hermitian : ∀ Y, space Y →ₗ⋆[ℂ] space Y →ₗ[ℂ] ℂ
  hermitian_symm : ∀ Y, (hermitian Y).IsSymm
  hermitian_nondegenerate : ∀ Y, (hermitian Y).SeparatingLeft
  /-- The form is positive definite: `⟨x, x⟩ʰ > 0` for `x ≠ 0` (it is real by `hermitian_symm`). -/
  hermitian_pos : ∀ Y x, x ≠ 0 → 0 < (hermitian Y x x).re
  hermitian_map : ∀ {Y₁ Y₂ : LabeledExtendedSurface L} (f : Y₁.Hom Y₂) x y,
    hermitian Y₂ (map f x) (map f y) = hermitian Y₁ x y
  hermitian_disjointUnion : ∀ {Y₁ Y₂ Z : LabeledExtendedSurface L} (e : _ ≃ₜ _ ⊕ _)
    (he : Y₁.IsDisjointUnionVia Y₂ Z e) α₁ α₂ β₁ β₂,
    hermitian Z ((disjointUnion.iso e he).symm (α₁ ⊗ₜ α₂))
        ((disjointUnion.iso e he).symm (β₁ ⊗ₜ β₂)) = hermitian Y₁ α₁ β₁ * hermitian Y₂ α₂ β₂
  hermitian_gluing : ∀ {Y : ExtendedSurface} {τ : Equiv.Perm Y.boundaryIndex}
    {Z : LabeledExtendedSurface L} (e : _ ≃ₜ Y.GluedSpace τ)
    (he : Y.IsGluingVia τ Z.toExtendedSurface e) (C : Set Y.boundaryIndex),
    (∀ i, τ i ≠ i → (i ∈ C ↔ τ i ∉ C)) → (∀ i ∈ C, τ i ≠ i) → ∀ α β, hermitian Z α β =
      ∑ᶠ m : Y.GluingLabelings τ Z e, (∏ᶠ i ∈ C, (duality.S (m.1 i) : ℂ)) *
        hermitian ⟨Y, m.1⟩ (gluing.iso e he α m) (gluing.iso e he β m)
  /-- The square commutes: if `⟨x', z⟩ = ⟨x, x'⟩ʰ` for all `x'`, then `⟨z, y⟩ʰ = ⟨x, y⟩`. -/
  hermitian_pairing : ∀ (Y : LabeledExtendedSurface L) (x : space Y) (z : space Y.reverse),
    (∀ x', duality.pairing Y x' z = hermitian Y x x') →
      ∀ y, hermitian Y.reverse z y = duality.pairing Y x y
