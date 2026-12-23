/-
Unitary theories of surfaces and 3-manifolds in which only closed manifolds are glued.
-/
import Canon.Bordism.UnitaryTQFT3

/-!
# Unitary theories with gluing of closed manifolds alone

A closed 3-manifold cut along a surface has as number the inner product of the vectors of the two
parts.  With naturality, disjoint unions and opposite orientations this law is enough for the
bounds by the Heegaard genus.  Nothing is asked of the cylinder, of gluing along a part of the
boundary or of composites of diffeomorphisms.

## Main definitions

* `BordismB.ClosedGluingTheory`: the spaces, the vectors and the four laws.
* `BordismB.ClosedGluingTheory.closedValue`: the number of a closed oriented 3-manifold.
* `BordismB.UnitaryTQFT3.closedGluing`: every unitary theory is one.
-/

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace BordismB

open ClosedOrientedManifold

/-- A **unitary (2+1)-dimensional theory with four laws**: a finite-dimensional Hilbert space for
each closed oriented surface, `ℂ` for the empty one, and a vector in the space of the boundary for
each compact oriented 3-manifold, such that, up to phases,

* orientation-preserving diffeomorphisms act by unitary maps which carry vectors to vectors;
* the space of a disjoint union is the tensor product, and so is the vector;
* the space of the opposite surface is the conjugate space, and the vector of the opposite
  manifold is the conjugate vector;
* a closed manifold cut into two parts along a surface has the inner product of their vectors.

So it is a `BordismB.UnitaryTQFT3` without the laws on the cylinder, on gluing along a part of the
boundary and on composites and sums of diffeomorphisms (`BordismB.UnitaryTQFT3.closedGluing`). -/
structure ClosedGluingTheory where
  /-- The Hilbert space of a closed oriented surface. -/
  H : ClosedOrientedManifold 2 → Type
  [normedAddCommGroup : ∀ M, NormedAddCommGroup (H M)]
  [innerProductSpace : ∀ M, InnerProductSpace ℂ (H M)]
  [finiteDimensional : ∀ M, FiniteDimensional ℂ (H M)]
  /-- The space of the empty surface is `ℂ`. -/
  unit : H (empty 2) ≃ₗᵢ[ℂ] ℂ
  /-- The vector of a 3-manifold with boundary `M`. -/
  vec : ∀ {M : ClosedOrientedManifold 2}, Hom (empty 2) M → H M
  /-- The unitary map of an orientation-preserving diffeomorphism. -/
  U : ∀ {M N : ClosedOrientedManifold 2} (f : SurfaceDiffeo M N),
    M.orientation.Preserves N.orientation f → (H M ≃ₗᵢ[ℂ] H N)
  /-- The space of a disjoint union is the tensor product of the spaces. -/
  tensor : ∀ M N : ClosedOrientedManifold 2, H M ⊗[ℂ] H N ≃ₗ[ℂ] H (M.sum N)
  /-- The space of the surface with the opposite orientation is the conjugate space. -/
  conj : ∀ M : ClosedOrientedManifold 2, H M ≃ₗᵢ⋆[ℂ] H M.reverse
  /-- The identification of a disjoint union is one of Hilbert spaces. -/
  inner_tensor : ∀ (M N : ClosedOrientedManifold 2) (x x' : H M) (y y' : H N),
    inner ℂ (tensor M N (x ⊗ₜ[ℂ] y)) (tensor M N (x' ⊗ₜ[ℂ] y')) = inner ℂ x x' * inner ℂ y y'
  /-- A diffeomorphism of 3-manifolds which restricts to `f` on the boundaries makes `U f` carry
  one vector to the other. -/
  U_vec : ∀ {M N : ClosedOrientedManifold 2} (f : SurfaceDiffeo M N)
    (hf : M.orientation.Preserves N.orientation f) (S₁ : BordismB (empty 2) M)
    (S₂ : BordismB (empty 2) N) (ψ : S₁.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ S₂.carrier),
    S₁.orientation.Preserves S₂.orientation ψ →
    (∀ x : M.carrier, ψ (S₁.outCollar (Manifold.halfLineMk 0, x)) =
      S₂.outCollar (Manifold.halfLineMk 0, f x)) →
    EqUpToPhase (U f hf (vec (Hom.mk S₁))) (vec (Hom.mk S₂))
  /-- The vector of a disjoint union is the tensor product of the vectors. -/
  vec_sum : ∀ {M N : ClosedOrientedManifold 2} (s : Hom (empty 2) M) (t : Hom (empty 2) N),
    EqUpToPhase
      (vec (CategoryStruct.comp (λ_ (𝟙_ (ClosedOrientedManifold 2))).inv
        ((s : 𝟙_ (ClosedOrientedManifold 2) ⟶ M) ⊗ₘ (t : 𝟙_ (ClosedOrientedManifold 2) ⟶ N))))
      (tensor M N (vec s ⊗ₜ[ℂ] vec t))
  /-- Reversing the orientation conjugates the vector. -/
  vec_opposite : ∀ {M : ClosedOrientedManifold 2} (s : Hom (empty 2) M),
    EqUpToPhase (vec s.opposite) (conj M (vec s))
  /-- The number of a closed manifold cut into two along a surface is the inner product of the
  vectors of the two parts. -/
  vec_glue : ∀ {M : ClosedOrientedManifold 2} (s₁ s₂ : Hom (empty 2) M),
    EqUpToPhase (unit (vec (s₁.comp s₂.reverse))) (inner ℂ (vec s₂) (vec s₁))

namespace ClosedGluingTheory

variable (Z : ClosedGluingTheory)

instance (M : ClosedOrientedManifold 2) : NormedAddCommGroup (Z.H M) := Z.normedAddCommGroup M

instance (M : ClosedOrientedManifold 2) : InnerProductSpace ℂ (Z.H M) := Z.innerProductSpace M

instance (M : ClosedOrientedManifold 2) : FiniteDimensional ℂ (Z.H M) := Z.finiteDimensional M

/-- The number of a closed oriented 3-manifold: its vector lies in the space `ℂ` of the empty
surface. -/
def closedValue (M : ClosedOrientedManifold 3) : ℂ :=
  Z.unit (Z.vec (Hom.mk (BordismB.ofClosed (M := empty 2) (N := empty 2)
    (Manifold.OverHalfSpace 3 M.carrier) (Manifold.OverHalfSpace.orientation 3 M.orientation))))

end ClosedGluingTheory

/-- Every unitary theory has the four laws. -/
def UnitaryTQFT3.closedGluing (Z : UnitaryTQFT3) : ClosedGluingTheory where
  H := Z.H
  normedAddCommGroup := Z.normedAddCommGroup
  innerProductSpace := Z.innerProductSpace
  finiteDimensional := Z.finiteDimensional
  unit := Z.unit
  vec := Z.vec
  U := Z.U
  tensor := Z.tensor
  conj := Z.conj
  inner_tensor := Z.inner_tensor
  U_vec := Z.U_vec
  vec_sum := Z.vec_sum
  vec_opposite := Z.vec_opposite
  vec_glue := Z.vec_glue

/-- A unitary theory and its four laws give a closed manifold the same number. -/
@[simp]
theorem UnitaryTQFT3.closedValue_closedGluing (Z : UnitaryTQFT3) (M : ClosedOrientedManifold 3) :
    Z.closedGluing.closedValue M = Z.closedValue M :=
  rfl

end BordismB

end
