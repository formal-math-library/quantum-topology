import Canon.Geometry.Manifold.Complex
import Mathlib.Geometry.Manifold.HasGroupoid
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Topology.Germ

open Filter Set TopologicalSpace
open scoped Manifold Topology

namespace ComplexManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

variable (E) in
/-- The *ring `O_{M,p}` of germs of holomorphic functions* at `p`: the germs at `p` of functions
`f : M → ℂ` that are holomorphic (`MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ)`) at every point of some
neighbourhood of `p`.
See more: Milne, Introduction to Shimura varieties, p. 7, prose.
See more: Clay Math. Proc. 4 (Harmonic Analysis, the Trace Formula and Shimura Varieties), §1,
unnumbered (Complex manifolds).
Catalogue: nt-def-holomorphic-tangent-space. -/
def holomorphicGerms (p : M) : Subring (Germ (𝓝 p) ℂ) where
  carrier := {φ | ∃ f : M → ℂ, (∀ᶠ x in 𝓝 p, MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f x) ∧
    (f : Germ (𝓝 p) ℂ) = φ}
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, (hf.and hg).mono fun x h ↦ h.1.mul h.2, rfl⟩
  one_mem' := ⟨fun _ ↦ 1, Eventually.of_forall fun _ ↦ mdifferentiableAt_const, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, (hf.and hg).mono fun x h ↦ h.1.add h.2, rfl⟩
  zero_mem' := ⟨fun _ ↦ 0, Eventually.of_forall fun _ ↦ mdifferentiableAt_const, rfl⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨-f, hf.mono fun x h ↦ h.neg, rfl⟩

/-- `O_{M,p}` is a `ℂ`-algebra through the constant germs.
See more: Milne, Introduction to Shimura varieties, p. 7, prose.
See more: Clay Math. Proc. 4 (Harmonic Analysis, the Trace Formula and Shimura Varieties), §1,
unnumbered (Complex manifolds).
Catalogue: nt-def-holomorphic-tangent-space. -/
noncomputable instance (p : M) : Algebra ℂ (holomorphicGerms E p) :=
  RingHom.toAlgebra
    { toFun c := ⟨((fun _ ↦ c : M → ℂ) : Germ (𝓝 p) ℂ),
        fun _ ↦ c, Eventually.of_forall fun _ ↦ mdifferentiableAt_const, rfl⟩
      map_one' := rfl
      map_mul' _ _ := rfl
      map_zero' := rfl
      map_add' _ _ := rfl }

/-- `ℂ` is an `O_{M,p}`-algebra through evaluation of germs at `p`, `f ↦ f(p)`.
See more: Milne, Introduction to Shimura varieties, p. 7, prose.
See more: Clay Math. Proc. 4 (Harmonic Analysis, the Trace Formula and Shimura Varieties), §1,
unnumbered (Complex manifolds).
Catalogue: nt-def-holomorphic-tangent-space. -/
noncomputable instance (p : M) : Algebra (holomorphicGerms E p) ℂ :=
  (Germ.valueRingHom.comp (holomorphicGerms E p).subtype).toAlgebra

/-- The two algebra structures are compatible: `c • (f • z) = c f(p) z = (c • f) • z` for
`c, z : ℂ` and `f ∈ O_{M,p}`.
See more: Milne, Introduction to Shimura varieties, p. 7, prose.
See more: Clay Math. Proc. 4 (Harmonic Analysis, the Trace Formula and Shimura Varieties), §1,
unnumbered (Complex manifolds).
Catalogue: nt-def-holomorphic-tangent-space. -/
instance (p : M) : IsScalarTower ℂ (holomorphicGerms E p) ℂ :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

variable (E) in
/-- The *holomorphic tangent space* `Tgt_p(M)` of a complex manifold `M` at `p`: the `ℂ`-vector
space of `ℂ`-derivations `O_{M,p} → ℂ`, `D(fg) = f(p) D g + g(p) D f`. In complex coordinates
`z^r = x^r + i y^r` it has basis `∂/∂z^r = (∂/∂x^r - i ∂/∂y^r)/2`; as a real vector space it is
identified with the tangent space of the underlying smooth manifold. For `M` of complex dimension
`n` it has dimension `n`; for `n = 0` it is `0`.
See more: Milne, Introduction to Shimura varieties, p. 7, prose.
See more: Clay Math. Proc. 4 (Harmonic Analysis, the Trace Formula and Shimura Varieties), §1,
unnumbered (Complex manifolds).
Catalogue: nt-def-holomorphic-tangent-space. -/
abbrev HolomorphicTangentSpace (p : M) :=
  Derivation ℂ (holomorphicGerms E p) ℂ

variable (E M) in
/-- The group `Hol(M)` of automorphisms of a complex manifold `M`: the bijections `φ : M → M` with
`φ` and `φ⁻¹` holomorphic, under composition.
See more: Milne, Introduction to Shimura varieties, p. 8, prose.
Catalogue: nt-not-automorphism-group-of-a-complex-manifold. -/
def holomorphicAutomorphismGroup : Subgroup (Equiv.Perm M) where
  carrier := {φ | MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) φ ∧ MDifferentiable 𝓘(ℂ, E) 𝓘(ℂ, E) φ.symm}
  one_mem' := ⟨mdifferentiable_id, mdifferentiable_id⟩
  mul_mem' hφ hψ := ⟨hφ.1.comp hψ.1, hψ.2.comp hφ.2⟩
  inv_mem' hφ := ⟨hφ.2, hφ.1⟩

variable (E) in
/-- `s` is a *holomorphic symmetry at `p`*: an involution `s ∈ Hol(M)` having `p` as an isolated
fixed point.
See more: Milne, Introduction to Shimura varieties, p. 10, Example: Bounded symmetric domains, prose.
See more: Clay Math. Proc. 4 (Harmonic Analysis, the Trace Formula and Shimura Varieties), p. 271,
prose.
Original citation: Milne, Modular Functions and Modular Forms.
See more: Viviani, A tour on Hermitian symmetric manifolds, arXiv:1310.3665, Definition 2.23.
Catalogue: nt-def-symmetric-domain. -/
def IsHolomorphicSymmetryAt (p : M) (s : Equiv.Perm M) : Prop :=
  s ∈ holomorphicAutomorphismGroup E M ∧ s * s = 1 ∧ s p = p ∧ ∀ᶠ x in 𝓝 p, s x = x → x = p

end ComplexManifold

open ComplexManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- A *symmetric domain* `D ⊆ E ≅ ℂⁿ`: a domain (nonempty, open and connected) such that `Hol(D)`
acts transitively on `D` and `D` has a holomorphic symmetry at some point.
See more: Milne, Introduction to Shimura varieties, p. 10, Example: Bounded symmetric domains, prose.
See more: Clay Math. Proc. 4 (Harmonic Analysis, the Trace Formula and Shimura Varieties), p. 271,
prose.
Original citation: Milne, Modular Functions and Modular Forms.
See more: Viviani, A tour on Hermitian symmetric manifolds, arXiv:1310.3665, Definition 2.23.
Catalogue: nt-def-symmetric-domain. -/
structure IsSymmetricDomain (D : Set E) : Prop where
  /-- `D` is open. -/
  isOpen : IsOpen D
  /-- `D` is nonempty and connected. -/
  isConnected : IsConnected D
  /-- `Hol(D)` acts transitively on `D`. -/
  exists_mem_apply_eq : ∀ x y : (⟨D, isOpen⟩ : Opens E),
    ∃ φ ∈ holomorphicAutomorphismGroup E (⟨D, isOpen⟩ : Opens E), φ x = y
  /-- `D` has a holomorphic symmetry at some point. -/
  exists_isHolomorphicSymmetryAt : ∃ (p : (⟨D, isOpen⟩ : Opens E)) (s : Equiv.Perm _),
    IsHolomorphicSymmetryAt E p s

/-- A *bounded symmetric domain*: a symmetric domain `D ⊆ E ≅ ℂⁿ` that is bounded.
See more: Milne, Introduction to Shimura varieties, p. 10, Example: Bounded symmetric domains, prose.
See more: Clay Math. Proc. 4 (Harmonic Analysis, the Trace Formula and Shimura Varieties), p. 271,
prose.
Original citation: Milne, Modular Functions and Modular Forms.
See more: Viviani, A tour on Hermitian symmetric manifolds, arXiv:1310.3665, Definition 2.23.
Catalogue: nt-def-symmetric-domain. -/
def IsBoundedSymmetricDomain (D : Set E) : Prop :=
  IsSymmetricDomain D ∧ Bornology.IsBounded D
