/-
Unitary topological quantum field theories in two dimensions, after Durhuus and Jonsson.
-/
import Canon.Bordism.GlueAlong
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Unitary topological quantum field theories in two dimensions

Durhuus and Jonsson write Atiyah's axioms for a unitary theory in two dimensions in terms of
vectors: a closed oriented one-manifold `Σ` has a finite-dimensional Hilbert space `H_Σ`, and a
compact oriented surface `S` with boundary `Σ` has a partition function `Z(S)`, a vector of
`H_Σ`.  The spaces of `Σ` and of `Σ` with the opposite orientation are paired, the space of a
disjoint union is the tensor product, gluing two surfaces along a common boundary part contracts
their partition functions with the pairing, and the partition function of a cylinder is the
identity.

Here a surface with boundary `Σ` is a class of bordisms from the empty manifold to `Σ`
(`BordismB.Hom`): a compact oriented surface with a collar identifying its boundary with `Σ`, up
to orientation-preserving diffeomorphisms that respect the collars.

## Main definition

* `BordismB.UnitarySurfaceTheory`: a unitary topological quantum field theory in two
  dimensions.
-/

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace BordismB

open ClosedOrientedManifold

/-- A **unitary topological quantum field theory in two dimensions**, in the form of Durhuus
and Jonsson.

*Data.*  Every closed oriented one-manifold `Σ` has a finite-dimensional complex Hilbert space
`H Σ`, and the space of the empty manifold is `ℂ` (`unit`).  Every surface `S` with boundary `Σ`,
a class of bordisms from the empty manifold to `Σ`, has a partition function `Z S` in `H Σ`.

*Axiom 1.*  An orientation-preserving diffeomorphism `f` from `Σ₁` to `Σ₂` has a unitary map
`U f` from `H Σ₁` to `H Σ₂`, with `U (g ∘ f) = U g ∘ U f`.  If `f` is the restriction to the
boundaries of an orientation-preserving diffeomorphism from a surface `S₁` with boundary `Σ₁` to
a surface `S₂` with boundary `Σ₂`, then `U f` carries `Z S₁` to `Z S₂`.

*Axiom 2.*  There is a non-degenerate bilinear form `pairing Σ` on `H Σ × H Σ̄`, where `Σ̄` is
`Σ` with the opposite orientation.  It is symmetric, `(x, y)_Σ = (y, x)_Σ̄`, and preserved by the
maps `U f`.  The map `star Σ` from `H Σ` to `H Σ̄` is given by `(x, y*)_Σ = ⟨x, y⟩_Σ`, the inner
product being linear in `x`; it satisfies `x** = x`, and the partition function of `S` with the
opposite orientation is `(Z S)*`.

*Axiom 3.*  The space of a disjoint union is the tensor product of the spaces (`tensor`), as a
Hilbert space, and the forms and the maps `U f` are the tensor products of those of the parts.
The identification is that of the disjoint union: the maps `U` of the canonical diffeomorphisms
`Σ₁ ⊔ Σ₂ ≃ Σ₂ ⊔ Σ₁`, `(Σ₁ ⊔ Σ₂) ⊔ Σ₃ ≃ Σ₁ ⊔ (Σ₂ ⊔ Σ₃)` and `Σ ⊔ ∅ ≃ Σ` exchange the factors,
regroup them and multiply by the number in `H ∅ = ℂ`.  If `S₁` has boundary `Σ₁ ⊔ Σ₃` and `S₂`
has boundary `Σ₂ ⊔ Σ̄₃`, the partition function of the surface obtained by gluing them along
`Σ₃` is the contraction of `Z S₁ ⊗ Z S₂` with `pairing Σ₃`.

*Axiom 4.*  The partition function of the cylinder over `Σ`, a vector of `H Σ ⊗ H Σ̄`, is the
identity of `H Σ`: contracting its second factor with `x` through `pairing Σ` gives `x`.

See more: durhuus-jonsson-unitary-2d-tft p.3
See more: durhuus-jonsson-unitary-2d-tft p.4
See more: durhuus-jonsson-unitary-2d-tft p.3
See more: durhuus-jonsson-unitary-2d-tft p.4
Convention: a surface with boundary `Σ` is a class of collared bordisms from `∅` to `Σ`; `H_(Σ₁ ⊔ Σ₂) = H_Σ₁ ⊗ H_Σ₂` is read as the isomorphism `tensor`, compatible with the canonical diffeomorphisms (exchange, rebracketing, empty summand); inner products are conjugate-linear in the first argument. -/
structure UnitarySurfaceTheory where
  /-- The space `H_Σ` of a closed oriented one-manifold `Σ`. -/
  H : ClosedOrientedManifold 1 → Type
  [normedAddCommGroup : ∀ M, NormedAddCommGroup (H M)]
  [innerProductSpace : ∀ M, InnerProductSpace ℂ (H M)]
  [finiteDimensional : ∀ M, FiniteDimensional ℂ (H M)]
  /-- The identification of the space of the empty manifold with `ℂ`. -/
  unit : H (empty 1) ≃ₗᵢ[ℂ] ℂ
  /-- The partition function `Z(S)` of a surface `S` with boundary `Σ`. -/
  Z : ∀ {M : ClosedOrientedManifold 1}, Hom (empty 1) M → H M
  /-- The unitary map `U_f` of an orientation-preserving diffeomorphism `f`. -/
  U : ∀ {M N : ClosedOrientedManifold 1} (f : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier),
    M.orientation.Preserves N.orientation f → (H M ≃ₗᵢ[ℂ] H N)
  /-- The bilinear form `(·, ·)_Σ` on `H_Σ × H_Σ̄`. -/
  pairing : ∀ M : ClosedOrientedManifold 1, H M →ₗ[ℂ] H M.reverse →ₗ[ℂ] ℂ
  /-- The map `y ↦ y*` from `H_Σ` to `H_Σ̄`. -/
  star : ∀ M : ClosedOrientedManifold 1, H M → H M.reverse
  /-- The identification of `H_Σ₁ ⊗ H_Σ₂` with the space of the disjoint union `Σ₁ ⊔ Σ₂`. -/
  tensor : ∀ M N : ClosedOrientedManifold 1, H M ⊗[ℂ] H N ≃ₗ[ℂ] H (M.sum N)
  /-- Axiom 1: `U_(g ∘ f) = U_g U_f`. -/
  U_trans : ∀ {M N P : ClosedOrientedManifold 1} (f : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) (g : N.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ P.carrier)
    (hg : N.orientation.Preserves P.orientation g) (x : H M),
    U (f.trans g) (preserves_trans hf hg) x = U g hg (U f hf x)
  /-- Axiom 1: if `f` is the restriction to the boundaries of an orientation-preserving
  diffeomorphism `ψ` from the surface `S₁` to the surface `S₂`, then `U_f` carries the partition
  function of `S₁` to that of `S₂`. -/
  U_Z : ∀ {M N : ClosedOrientedManifold 1} (f : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) (S₁ : BordismB (empty 1) M)
    (S₂ : BordismB (empty 1) N) (ψ : S₁.carrier ≃ₘ^∞⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯ S₂.carrier),
    S₁.orientation.Preserves S₂.orientation ψ →
    (∀ x : M.carrier, ψ (S₁.outCollar (Manifold.halfLineMk 0, x)) =
      S₂.outCollar (Manifold.halfLineMk 0, f x)) →
    U f hf (Z (Hom.mk S₁)) = Z (Hom.mk S₂)
  /-- Axiom 2: the form is non-degenerate in its first argument. -/
  pairing_left_injective : ∀ (M : ClosedOrientedManifold 1) (x : H M),
    (∀ y, pairing M x y = 0) → x = 0
  /-- Axiom 2: the form is non-degenerate in its second argument. -/
  pairing_right_injective : ∀ (M : ClosedOrientedManifold 1) (y : H M.reverse),
    (∀ x, pairing M x y = 0) → y = 0
  /-- Axiom 2: `(x, y)_Σ = (y, x)_Σ̄`. -/
  pairing_symm : ∀ (M : ClosedOrientedManifold 1) (x : H M) (y : H M.reverse),
    pairing M x y = pairing M.reverse y
      (U (M := M) (N := M.reverse.reverse) (Diffeomorph.refl (𝓡 1) M.carrier ∞)
        (preserves_refl_reverse_reverse M) x)
  /-- Axiom 2: the forms are preserved by diffeomorphisms. -/
  pairing_U : ∀ {M N : ClosedOrientedManifold 1} (f : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) (x : H M) (y : H M.reverse),
    pairing N (U f hf x) (U (M := M.reverse) (N := N.reverse) f (preserves_reverse hf) y) =
      pairing M x y
  /-- Axiom 2: `(x, y*)_Σ = ⟨x, y⟩_Σ`. -/
  pairing_star : ∀ (M : ClosedOrientedManifold 1) (x y : H M),
    pairing M x (star M y) = inner ℂ y x
  /-- Axiom 2: `x** = x`. -/
  star_star : ∀ (M : ClosedOrientedManifold 1) (x : H M), star M.reverse (star M x) =
    U (M := M) (N := M.reverse.reverse) (Diffeomorph.refl (𝓡 1) M.carrier ∞)
      (preserves_refl_reverse_reverse M) x
  /-- Axiom 2: `Z(S*) = Z(S)*`. -/
  Z_opposite : ∀ {M : ClosedOrientedManifold 1} (s : Hom (empty 1) M),
    Z s.opposite = star M (Z s)
  /-- Axiom 3: the inner product of a disjoint union is the product of the inner products. -/
  inner_tensor : ∀ (M N : ClosedOrientedManifold 1) (x x' : H M) (y y' : H N),
    inner ℂ (tensor M N (x ⊗ₜ[ℂ] y)) (tensor M N (x' ⊗ₜ[ℂ] y')) = inner ℂ x x' * inner ℂ y y'
  /-- Axiom 3: the form of a disjoint union is the product of the forms. -/
  pairing_tensor : ∀ (M N : ClosedOrientedManifold 1) (x : H M) (y : H N) (x' : H M.reverse)
    (y' : H N.reverse),
    pairing (M.sum N) (tensor M N (x ⊗ₜ[ℂ] y))
      (U (M := M.reverse.sum N.reverse) (N := (M.sum N).reverse)
        (Diffeomorph.refl (𝓡 1) (M.carrier ⊕ N.carrier) ∞) (preserves_refl_reverse_sum M N)
        (tensor M.reverse N.reverse (x' ⊗ₜ[ℂ] y'))) = pairing M x x' * pairing N y y'
  /-- Axiom 3: `U_(f ⊔ g) = U_f ⊗ U_g`. -/
  U_sumCongr : ∀ {M N M' N' : ClosedOrientedManifold 1}
    (f : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier) (hf : M.orientation.Preserves N.orientation f)
    (g : M'.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N'.carrier) (hg : M'.orientation.Preserves N'.orientation g)
    (x : H M) (y : H M'),
    U (sumCongr f g) (preserves_sumCongr hf hg) (tensor M M' (x ⊗ₜ[ℂ] y)) =
      tensor N N' (U f hf x ⊗ₜ[ℂ] U g hg y)
  /-- Axiom 3: the identification does not depend on the order of the two parts. -/
  U_sumComm : ∀ (M N : ClosedOrientedManifold 1) (x : H M) (y : H N),
    U (sumComm M N) (preserves_sumComm M N) (tensor M N (x ⊗ₜ[ℂ] y)) = tensor N M (y ⊗ₜ[ℂ] x)
  /-- Axiom 3: the identification does not depend on the grouping of three parts. -/
  U_sumAssoc : ∀ (M N P : ClosedOrientedManifold 1) (x : H M) (y : H N) (z : H P),
    U (sumAssoc M N P) (preserves_sumAssoc M N P)
        (tensor (M.sum N) P (tensor M N (x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z)) =
      tensor M (N.sum P) (x ⊗ₜ[ℂ] tensor N P (y ⊗ₜ[ℂ] z))
  /-- Axiom 3: adjoining the empty manifold multiplies by the number in `H_∅ = ℂ`. -/
  U_sumEmpty : ∀ (M : ClosedOrientedManifold 1) (x : H M) (c : H (empty 1)),
    U (sumEmpty M) (preserves_sumEmpty M) (tensor M (empty 1) (x ⊗ₜ[ℂ] c)) = unit c • x
  /-- Axiom 3: gluing contracts the partition functions with the form. -/
  Z_glueAlong : ∀ {M₁ M₂ M₃ : ClosedOrientedManifold 1} (s₁ : Hom (empty 1) (M₁.sum M₃))
    (s₂ : Hom (empty 1) (M₂.sum M₃.reverse)),
    Z (s₁.glueAlong s₂) = tensor M₁ M₂ (tensorContract (pairing M₃)
      ((tensor M₁ M₃).symm (Z s₁) ⊗ₜ[ℂ] (tensor M₂ M₃.reverse).symm (Z s₂)))
  /-- Axiom 4: the partition function of the cylinder is the identity. -/
  Z_cylinder : ∀ (M : ClosedOrientedManifold 1) (x : H M),
    TensorProduct.lift ((LinearMap.lsmul ℂ (H M)).flip.compl₂ (pairing M x))
      ((tensor M M.reverse).symm (Z (Hom.mk (cylinder M).bendIn))) = x

namespace UnitarySurfaceTheory

variable (T : UnitarySurfaceTheory) (M : ClosedOrientedManifold 1)

instance : NormedAddCommGroup (T.H M) := T.normedAddCommGroup M

instance : InnerProductSpace ℂ (T.H M) := T.innerProductSpace M

instance : FiniteDimensional ℂ (T.H M) := T.finiteDimensional M

end UnitarySurfaceTheory

end BordismB
