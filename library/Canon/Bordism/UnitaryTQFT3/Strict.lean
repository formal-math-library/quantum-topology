/-
Unitary (2+1)-dimensional topological quantum field theories with exact values.
-/
import Canon.Bordism.UnitaryTQFT3

/-!
# Unitary theories without anomaly

A unitary theory of dimension `2 + 1` is given up to phases.  It is strict when, for the vectors
and maps that it fixes, every law holds exactly.

## Main definitions

* `BordismB.UnitaryTQFT3.IsStrict`: every law holds exactly.
-/

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace BordismB

open ClosedOrientedManifold

namespace UnitaryTQFT3

/-- A unitary theory is **strict**, a unitary TQFT in Atiyah's sense without anomaly, when all its
laws hold exactly: the maps of diffeomorphisms are a functor and respect disjoint unions and the
reversal of the orientation, the vectors are natural, multiplicative, conjugated by the reversal
of the orientation and glued by the inner product, and the cylinder is the identity.  The
Hermitian forms are multiplicative, and an identity diffeomorphism then acts as the identity.  The number
of a closed manifold is then an exact complex number, not only one up to a phase.

See more: atiyah-tqft-1988 p.5
See more: atiyah-tqft-1988 p.6
See more: atiyah-tqft-1988 p.8
Convention: Hermitian forms are positive definite, conjugate-linear in the first argument, on the finite-dimensional spaces of the underlying theory. -/
structure IsStrict (T : UnitaryTQFT3) : Prop where
  /-- The Hermitian forms are multiplicative: `H Σ₁ ⊗ H Σ₂ = H (Σ₁ ⊔ Σ₂)` is an isometry. -/
  inner_tensor_eq : ∀ (M N : ClosedOrientedManifold 2) (x x' : T.H M) (y y' : T.H N),
    inner ℂ (T.tensor M N (x ⊗ₜ[ℂ] y)) (T.tensor M N (x' ⊗ₜ[ℂ] y')) = inner ℂ x x' * inner ℂ y y'
  /-- The number of the empty 3-manifold is exactly `1`. -/
  vec_empty_eq : T.unit (T.vec (Hom.id (empty 2))) = 1
  /-- `U (g ∘ f) = U g ∘ U f`. -/
  U_trans_eq : ∀ {M N P : ClosedOrientedManifold 2} (f : SurfaceDiffeo M N)
    (hf : M.orientation.Preserves N.orientation f) (g : SurfaceDiffeo N P)
    (hg : N.orientation.Preserves P.orientation g) (x : T.H M),
    T.U (f.trans g) (preserves_trans hf hg) x = T.U g hg (T.U f hf x)
  /-- The identifications of disjoint unions are natural. -/
  U_sumCongr_eq : ∀ {M N M' N' : ClosedOrientedManifold 2}
    (f : SurfaceDiffeo M N) (hf : M.orientation.Preserves N.orientation f)
    (g : SurfaceDiffeo M' N') (hg : M'.orientation.Preserves N'.orientation g)
    (x : T.H M) (y : T.H M'),
    T.U (sumCongr f g) (preserves_sumCongr hf hg) (T.tensor M M' (x ⊗ₜ[ℂ] y)) =
      T.tensor N N' (T.U f hf x ⊗ₜ[ℂ] T.U g hg y)
  /-- Two parts may be exchanged. -/
  U_sumComm_eq : ∀ (M N : ClosedOrientedManifold 2) (x : T.H M) (y : T.H N),
    T.U (sumComm M N) (preserves_sumComm M N) (T.tensor M N (x ⊗ₜ[ℂ] y)) =
      T.tensor N M (y ⊗ₜ[ℂ] x)
  /-- Three parts may be regrouped. -/
  U_sumAssoc_eq : ∀ (M N P : ClosedOrientedManifold 2) (x : T.H M) (y : T.H N) (z : T.H P),
    T.U (sumAssoc M N P) (preserves_sumAssoc M N P)
        (T.tensor (M.sum N) P (T.tensor M N (x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z)) =
      T.tensor M (N.sum P) (x ⊗ₜ[ℂ] T.tensor N P (y ⊗ₜ[ℂ] z))
  /-- An empty part multiplies by its number. -/
  U_sumEmpty_eq : ∀ (M : ClosedOrientedManifold 2) (x : T.H M) (y : T.H (empty 2)),
    T.U (sumEmpty M) (preserves_sumEmpty M) (T.tensor M (empty 2) (x ⊗ₜ[ℂ] y)) = T.unit y • x
  /-- Conjugation is natural. -/
  conj_U_eq : ∀ {M N : ClosedOrientedManifold 2} (f : SurfaceDiffeo M N)
    (hf : M.orientation.Preserves N.orientation f) (x : T.H M),
    T.conj N (T.U f hf x) =
      T.U (M := M.reverse) (N := N.reverse) f (preserves_reverse hf) (T.conj M x)
  /-- Conjugating twice is the identity. -/
  conj_conj_eq : ∀ (M : ClosedOrientedManifold 2) (x : T.H M),
    T.conj M.reverse (T.conj M x) =
      T.U (M := M) (N := M.reverse.reverse) (Diffeomorph.refl (𝓡 2) M.carrier ∞)
        (preserves_refl_reverse_reverse M) x
  /-- The conjugate of a disjoint union is the tensor product of the conjugates. -/
  conj_tensor_eq : ∀ (M N : ClosedOrientedManifold 2) (x : T.H M) (y : T.H N),
    T.conj (M.sum N) (T.tensor M N (x ⊗ₜ[ℂ] y)) =
      T.U (M := M.reverse.sum N.reverse) (N := (M.sum N).reverse)
        (Diffeomorph.refl (𝓡 2) (M.carrier ⊕ N.carrier) ∞) (preserves_refl_reverse_sum M N)
        (T.tensor M.reverse N.reverse (T.conj M x ⊗ₜ[ℂ] T.conj N y))
  /-- The vectors are natural under diffeomorphisms of 3-manifolds. -/
  U_vec_eq : ∀ {M N : ClosedOrientedManifold 2} (f : SurfaceDiffeo M N)
    (hf : M.orientation.Preserves N.orientation f) (S₁ : BordismB (empty 2) M)
    (S₂ : BordismB (empty 2) N) (ψ : S₁.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ S₂.carrier),
    S₁.orientation.Preserves S₂.orientation ψ →
    (∀ x : M.carrier, ψ (S₁.outCollar (Manifold.halfLineMk 0, x)) =
      S₂.outCollar (Manifold.halfLineMk 0, f x)) →
    T.U f hf (T.vec (Hom.mk S₁)) = T.vec (Hom.mk S₂)
  /-- The vector of a disjoint union is exactly the tensor product of the vectors. -/
  vec_sum_eq : ∀ {M N : ClosedOrientedManifold 2} (s : Hom (empty 2) M) (t : Hom (empty 2) N),
    T.vec (CategoryStruct.comp (λ_ (𝟙_ (ClosedOrientedManifold 2))).inv
        ((s : 𝟙_ (ClosedOrientedManifold 2) ⟶ M) ⊗ₘ (t : 𝟙_ (ClosedOrientedManifold 2) ⟶ N))) =
      T.tensor M N (T.vec s ⊗ₜ[ℂ] T.vec t)
  /-- Reversing the orientation exactly conjugates the vector. -/
  vec_opposite_eq : ∀ {M : ClosedOrientedManifold 2} (s : Hom (empty 2) M),
    T.vec s.opposite = T.conj M (T.vec s)
  /-- The number of a closed manifold cut into two is exactly the inner product of the halves. -/
  vec_glue_eq : ∀ {M : ClosedOrientedManifold 2} (s₁ s₂ : Hom (empty 2) M),
    T.unit (T.vec (s₁.comp s₂.reverse)) = inner ℂ (T.vec s₂) (T.vec s₁)
  /-- The cylinder induces exactly the identity map. -/
  vec_cylinder_eq : ∀ (M : ClosedOrientedManifold 2) (x y : T.H M),
    inner ℂ (T.tensor M M.reverse (x ⊗ₜ[ℂ] T.conj M y)) (T.vec (Hom.mk (cylinder M).bendIn)) =
      inner ℂ x y
  /-- Gluing along a part of the boundaries exactly contracts the vectors. -/
  vec_glueAlong_eq : ∀ {M₁ M₂ M₃ : ClosedOrientedManifold 2} (s₁ : Hom (empty 2) (M₁.sum M₃))
    (s₂ : Hom (empty 2) (M₂.sum M₃.reverse)),
    T.vec (s₁.glueAlong s₂) = T.tensor M₁ M₂ (tensorContract
      ((innerₛₗ ℂ).comp (T.conj M₃).toLinearEquiv.toLinearMap)
      ((T.tensor M₁ M₃).symm (T.vec s₁) ⊗ₜ[ℂ] (T.tensor M₂ M₃.reverse).symm (T.vec s₂)))

end UnitaryTQFT3

end BordismB
