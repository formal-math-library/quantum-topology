import Canon.AlgebraicGeometry.Variety.Basic
import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.KrullTopology
import Mathlib.Topology.LocallyConstant.Basic
/-!
# Models over subfields and Galois cohomology

Models of a scheme over a subfield, crossed homomorphisms of a topological group and their
cohomology set, and the Galois cohomology set of a group functor.
-/

universe u v w

open CategoryTheory Limits

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- A model of a `k`-scheme `f : X ⟶ Spec k` over a subfield `k₀ → k`: a `k₀`-scheme
`f₀ : X₀ ⟶ Spec k₀` together with an isomorphism of `k`-schemes `X₀ ×_{k₀} k ≅ X`. For
`X₀ = Spec A` this is `X ≅ Spec (k ⊗_{k₀} A)`; for `X ⊆ 𝔸ⁿ` it amounts to an ideal of
`k₀[X₁, …, Xₙ]` generating `I(X)`.

Original citation: Milne, Modular Functions and Modular Forms, p. 92.
See more: Borovoi, Equivariant models of spherical varieties, arXiv:1710.02471, §5.1.
Catalogue: nt-def-model-of-a-variety. -/
structure Scheme.Model (k₀ : Type u) [Field k₀] [Algebra k₀ k] (f : X ⟶ Spec (.of k)) where
  /-- The underlying scheme `X₀` of the model. -/
  X₀ : Scheme.{u}
  /-- The structure morphism `X₀ ⟶ Spec k₀`. -/
  f₀ : X₀ ⟶ Spec (.of k₀)
  /-- The isomorphism of `k`-schemes `X₀ ×_{k₀} k ≅ X`. -/
  iso : Over.mk (pullback.snd f₀ (Spec.map (CommRingCat.ofHom (algebraMap k₀ k)))) ≅ Over.mk f

end AlgebraicGeometry

section NonAbelianCohomology

variable (Γ : Type u) (A : Type v) [Group Γ] [TopologicalSpace Γ] [Group A]
  [MulDistribMulAction Γ A]

/-- A continuous crossed homomorphism (non-abelian 1-cocycle) `a : Γ → A` for a topological
group `Γ` acting on a group `A` (discrete): `a(στ) = a(σ) · σ(a(τ))`, and `a` is locally
constant, i.e. continuous for the discrete topology on `A`.

See more: Milne, Introduction to Shimura varieties, p. 53, prose.
Catalogue: nt-def-non-abelian-galois-cohomology. -/
structure ContinuousCrossedHom where
  /-- The underlying map `Γ → A`. -/
  toFun : Γ → A
  map_mul' : ∀ σ τ : Γ, toFun (σ * τ) = toFun σ * σ • toFun τ
  isLocallyConstant' : IsLocallyConstant toFun

namespace ContinuousCrossedHom

variable {Γ A}

/-- Two crossed homomorphisms `a, a'` are cohomologous if `a'(σ) = α⁻¹ · a(σ) · σ(α)` for some
`α ∈ A` and all `σ`.

See more: Milne, Introduction to Shimura varieties, p. 53, prose.
Catalogue: nt-def-non-abelian-galois-cohomology. -/
def Cohomologous (a a' : ContinuousCrossedHom Γ A) : Prop :=
  ∃ α : A, ∀ σ : Γ, a'.toFun σ = α⁻¹ * a.toFun σ * σ • α

variable (Γ A)

/-- The cohomology relation on crossed homomorphisms, an equivalence relation.

See more: Milne, Introduction to Shimura varieties, p. 53, prose.
Catalogue: nt-def-non-abelian-galois-cohomology. -/
def cohomologousSetoid : Setoid (ContinuousCrossedHom Γ A) where
  r := Cohomologous
  iseqv := by
    refine ⟨fun a => ⟨1, fun σ => by simp⟩, fun {a b} ⟨α, h⟩ => ⟨α⁻¹, fun σ => ?_⟩,
      fun {a b c} ⟨α, h⟩ ⟨β, h'⟩ => ⟨α * β, fun σ => ?_⟩⟩
    · rw [h σ, smul_inv']; group
    · rw [h' σ, h σ, smul_mul', mul_inv_rev]; group

/-- The trivial crossed homomorphism `σ ↦ 1`.

See more: Milne, Introduction to Shimura varieties, p. 53, prose.
Catalogue: nt-def-non-abelian-galois-cohomology. -/
instance : One (ContinuousCrossedHom Γ A) :=
  ⟨⟨fun _ => 1, fun σ τ => by simp, IsLocallyConstant.const 1⟩⟩

end ContinuousCrossedHom

/-- The non-abelian continuous cohomology set `H¹(Γ, A)`: continuous crossed homomorphisms
`Γ → A` modulo the cohomology relation. A pointed set, whose distinguished element is the class
of the trivial (equivalently, of any principal) crossed homomorphism.

See more: Milne, Introduction to Shimura varieties, p. 53, prose.
Catalogue: nt-def-non-abelian-galois-cohomology. -/
def NonAbelianH1 : Type (max u v) :=
  Quotient (ContinuousCrossedHom.cohomologousSetoid Γ A)

/-- The distinguished element `e ∈ H¹(Γ, A)`, the class of the trivial crossed homomorphism.

See more: Milne, Introduction to Shimura varieties, p. 53, prose.
Catalogue: nt-def-non-abelian-galois-cohomology. -/
instance : One (NonAbelianH1 Γ A) :=
  ⟨Quotient.mk _ 1⟩

end NonAbelianCohomology

namespace CategoryTheory.Functor

variable (k : Type u) [Field k] (G : CommAlgCat.{u} k ⥤ GrpCat.{w})

/-- The action of `Gal(kˢ/k)` on the points `G(kˢ)` of a group functor on `k`-algebras, by
functoriality: `σ · x = G(σ)(x)`.
The group `Gal(kˢ/k)` is written `SeparableClosure k ≃ₐ[k] SeparableClosure k`, here and in
`galoisH1`. It is the library's carrier of the absolute Galois group,
`Field.absoluteGaloisGroupOf k Ks` of `Canon.FieldTheory.Galois.Infinite` (the group
`Ks ≃ₐ[k] Ks` of a chosen separable closure `Ks`), at the closure `Ks = SeparableClosure k`.

See more: Milne, Introduction to Shimura varieties, p. 53, prose.
Catalogue: nt-def-non-abelian-galois-cohomology. -/
noncomputable instance galoisMulDistribMulAction :
    MulDistribMulAction (SeparableClosure k ≃ₐ[k] SeparableClosure k)
      (G.obj (.of k (SeparableClosure k))) where
  smul σ x := (G.map (CommAlgCat.ofHom σ.toAlgHom)).hom x
  one_smul x := by
    change (G.map (CommAlgCat.ofHom (AlgHom.id k _))).hom x = x
    rw [CommAlgCat.ofHom_id, G.map_id]; rfl
  mul_smul σ τ x := by
    change (G.map (CommAlgCat.ofHom (σ.toAlgHom.comp τ.toAlgHom))).hom x = _
    rw [CommAlgCat.ofHom_comp, G.map_comp]; rfl
  smul_mul σ x y := map_mul _ x y
  smul_one σ := map_one _

/-- The Galois cohomology set `H¹(k, G) = H¹(Gal(kˢ/k), G(kˢ))` of a group functor `G` on
commutative `k`-algebras (for instance the functor of points of an algebraic group over `k`):
continuous crossed homomorphisms for the Krull topology, modulo cohomology, pointed by the
class of the principal crossed homomorphisms.

See more: Milne, Introduction to Shimura varieties, p. 53, prose.
Catalogue: nt-def-non-abelian-galois-cohomology. -/
abbrev galoisH1 : Type (max u w) :=
  NonAbelianH1 (SeparableClosure k ≃ₐ[k] SeparableClosure k) (G.obj (.of k (SeparableClosure k)))

end CategoryTheory.Functor
