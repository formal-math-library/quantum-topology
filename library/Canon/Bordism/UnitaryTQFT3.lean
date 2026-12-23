/-
Unitary (2+1)-dimensional topological quantum field theories, with values up to phases.
-/
import Canon.Bordism.Dual
import Canon.Bordism.GlueAlong
import Canon.Lemmas.Bordism.ClosedBordism
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Unitary (2+1)-dimensional topological quantum field theories

A unitary theory of dimension `2 + 1` gives every closed oriented surface `Σ` a finite-dimensional
Hilbert space and every compact oriented 3-manifold with boundary `Σ` a vector in it.  A theory
with a framing anomaly determines these vectors, and the maps of diffeomorphisms, only up to
multiplication by complex numbers of modulus one.  We fix one vector in each such class and ask
every law up to such a number.

A 3-manifold with boundary `Σ` is a class of collared bordisms from the empty surface to `Σ`.

## Main definitions

* `BordismB.EqUpToPhase x y`: the vector `x` is `y` times a complex number of modulus one.
* `BordismB.UnitaryTQFT3`: naturality, disjoint unions, orientation reversal, the cylinder, and
  gluing, with the inner product pairing two halves of a closed manifold.
* `BordismB.UnitaryTQFT3.closedValue`: the number of a closed oriented 3-manifold.
-/

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace BordismB

open ClosedOrientedManifold

/-- The vectors `x` and `y` differ by a phase: `x = c • y` for a complex number `c` of modulus
one.  For two functions the phase is the same at every argument. -/
def EqUpToPhase {V : Type*} [SMul ℂ V] (x y : V) : Prop :=
  ∃ c : ℂ, ‖c‖ = 1 ∧ x = c • y

/-- A diffeomorphism between the underlying manifolds of two surfaces. -/
abbrev SurfaceDiffeo (M N : ClosedOrientedManifold 2) : Type :=
  M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N.carrier

/-- A **projective unitary (2+1)-dimensional topological quantum field theory** in vector form
(Atiyah 1988, p.5).

*Data.*  A finite-dimensional Hilbert space `H Σ` for each closed oriented surface, with
`H ∅ = ℂ` (`unit`); a vector `vec s` in `H ∂s` for each 3-manifold `s`; a unitary `U f` for each
orientation-preserving diffeomorphism; `tensor`: `H Σ₁ ⊗ H Σ₂ = H (Σ₁ ⊔ Σ₂)`; an anti-unitary
`conj` of `H Σ` with `H Σ̄`, for the opposite orientation.

*Laws*, each up to a phase (exact: `UnitaryTQFT3.IsStrict`).  The `U` compose and commute with
`tensor`, `conj` and the canonical maps of disjoint unions; diffeomorphisms of 3-manifolds carry
vectors to vectors; the empty one has `1`, disjoint unions tensor products, reversal the
conjugate; `s₁ ∪ s̄₂` glued along `Σ` has `⟨vec s₂, vec s₁⟩`; gluing contracts vectors and the
cylinder is the identity.

*Cobordisms.*  A cobordism's map is its vector, read through `H Σ̄ = (H Σ)*`.  These maps are a
symmetric monoidal functor up to phases, reversal giving the adjoint; a unitary functor to Hilbert
spaces gives in this way a strict theory whose maps are its own.

See more: standard textbooks
See more: detcherry-kalfagianni-gromov-norm p.9
See more: rowell-wang-math-tqc p.14
See more: atiyah-tqft-1988 p.5
Convention: sources differ: Atiyah, p.9 take Z alone, p.14 pairs it with a modular functor; here Z in Atiyah's form (A), (B), no fusion category or modular functor; Hilbert for Hermitian, abstracted from p.9's SO(3) case; laws up to any phase (anomaly), exact are strict; inner products antilinear on the left. -/
structure UnitaryTQFT3 where
  /-- The Hilbert space of a closed oriented surface. -/
  H : ClosedOrientedManifold 2 → Type
  [normedAddCommGroup : ∀ M, NormedAddCommGroup (H M)]
  [innerProductSpace : ∀ M, InnerProductSpace ℂ (H M)]
  [finiteDimensional : ∀ M, FiniteDimensional ℂ (H M)]
  /-- The space of the empty surface is `ℂ`. -/
  unit : H (empty 2) ≃ₗᵢ[ℂ] ℂ
  /-- The vector of a 3-manifold with boundary `M`, one representative up to phases. -/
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
  /-- `U (g ∘ f) = U g ∘ U f`. -/
  U_trans : ∀ {M N P : ClosedOrientedManifold 2} (f : SurfaceDiffeo M N)
    (hf : M.orientation.Preserves N.orientation f) (g : SurfaceDiffeo N P)
    (hg : N.orientation.Preserves P.orientation g),
    EqUpToPhase (fun x => U (f.trans g) (preserves_trans hf hg) x) (fun x => U g hg (U f hf x))
  /-- The identifications of disjoint unions are natural. -/
  U_sumCongr : ∀ {M N M' N' : ClosedOrientedManifold 2}
    (f : SurfaceDiffeo M N) (hf : M.orientation.Preserves N.orientation f)
    (g : SurfaceDiffeo M' N') (hg : M'.orientation.Preserves N'.orientation g),
    EqUpToPhase
      (fun p : H M × H M' =>
        U (sumCongr f g) (preserves_sumCongr hf hg) (tensor M M' (p.1 ⊗ₜ[ℂ] p.2)))
      (fun p : H M × H M' => tensor N N' (U f hf p.1 ⊗ₜ[ℂ] U g hg p.2))
  /-- The identifications do not depend on the order of two parts. -/
  U_sumComm : ∀ M N : ClosedOrientedManifold 2,
    EqUpToPhase
      (fun p : H M × H N =>
        U (sumComm M N) (preserves_sumComm M N) (tensor M N (p.1 ⊗ₜ[ℂ] p.2)))
      (fun p : H M × H N => tensor N M (p.2 ⊗ₜ[ℂ] p.1))
  /-- The identifications do not depend on the grouping of three parts. -/
  U_sumAssoc : ∀ M N P : ClosedOrientedManifold 2,
    EqUpToPhase
      (fun p : H M × H N × H P => U (sumAssoc M N P) (preserves_sumAssoc M N P)
        (tensor (M.sum N) P (tensor M N (p.1 ⊗ₜ[ℂ] p.2.1) ⊗ₜ[ℂ] p.2.2)))
      (fun p : H M × H N × H P =>
        tensor M (N.sum P) (p.1 ⊗ₜ[ℂ] tensor N P (p.2.1 ⊗ₜ[ℂ] p.2.2)))
  /-- An empty part multiplies by its number. -/
  U_sumEmpty : ∀ M : ClosedOrientedManifold 2,
    EqUpToPhase
      (fun p : H M × H (empty 2) =>
        U (sumEmpty M) (preserves_sumEmpty M) (tensor M (empty 2) (p.1 ⊗ₜ[ℂ] p.2)))
      (fun p : H M × H (empty 2) => unit p.2 • p.1)
  /-- Conjugation is natural. -/
  conj_U : ∀ {M N : ClosedOrientedManifold 2} (f : SurfaceDiffeo M N)
    (hf : M.orientation.Preserves N.orientation f),
    EqUpToPhase (fun x => conj N (U f hf x))
      (fun x => U (M := M.reverse) (N := N.reverse) f (preserves_reverse hf) (conj M x))
  /-- Conjugating twice is the identity. -/
  conj_conj : ∀ M : ClosedOrientedManifold 2,
    EqUpToPhase (fun x => conj M.reverse (conj M x))
      (fun x => U (M := M) (N := M.reverse.reverse) (Diffeomorph.refl (𝓡 2) M.carrier ∞)
        (preserves_refl_reverse_reverse M) x)
  /-- The conjugate of a disjoint union is the tensor product of the conjugates. -/
  conj_tensor : ∀ M N : ClosedOrientedManifold 2,
    EqUpToPhase
      (fun p : H M × H N => conj (M.sum N) (tensor M N (p.1 ⊗ₜ[ℂ] p.2)))
      (fun p : H M × H N => U (M := M.reverse.sum N.reverse) (N := (M.sum N).reverse)
        (Diffeomorph.refl (𝓡 2) (M.carrier ⊕ N.carrier) ∞) (preserves_refl_reverse_sum M N)
        (tensor M.reverse N.reverse (conj M p.1 ⊗ₜ[ℂ] conj N p.2)))
  /-- A diffeomorphism of 3-manifolds which restricts to `f` on the boundaries makes `U f` carry
  one vector to the other. -/
  U_vec : ∀ {M N : ClosedOrientedManifold 2} (f : SurfaceDiffeo M N)
    (hf : M.orientation.Preserves N.orientation f) (S₁ : BordismB (empty 2) M)
    (S₂ : BordismB (empty 2) N) (ψ : S₁.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ S₂.carrier),
    S₁.orientation.Preserves S₂.orientation ψ →
    (∀ x : M.carrier, ψ (S₁.outCollar (Manifold.halfLineMk 0, x)) =
      S₂.outCollar (Manifold.halfLineMk 0, f x)) →
    EqUpToPhase (U f hf (vec (Hom.mk S₁))) (vec (Hom.mk S₂))
  /-- The number of the empty 3-manifold is `1`. -/
  vec_empty : EqUpToPhase (unit (vec (Hom.id (empty 2)))) 1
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
  /-- The cylinder induces the identity map. -/
  vec_cylinder : ∀ M : ClosedOrientedManifold 2,
    EqUpToPhase
      (fun p : H M × H M => inner ℂ (tensor M M.reverse (p.1 ⊗ₜ[ℂ] conj M p.2))
        (vec (Hom.mk (cylinder M).bendIn)))
      (fun p : H M × H M => inner ℂ p.1 p.2)
  /-- Gluing along a part of the boundaries contracts the vectors. -/
  vec_glueAlong : ∀ {M₁ M₂ M₃ : ClosedOrientedManifold 2} (s₁ : Hom (empty 2) (M₁.sum M₃))
    (s₂ : Hom (empty 2) (M₂.sum M₃.reverse)),
    EqUpToPhase (vec (s₁.glueAlong s₂)) (tensor M₁ M₂ (tensorContract
      ((innerₛₗ ℂ).comp (conj M₃).toLinearEquiv.toLinearMap)
      ((tensor M₁ M₃).symm (vec s₁) ⊗ₜ[ℂ] (tensor M₂ M₃.reverse).symm (vec s₂))))

namespace UnitaryTQFT3

variable (T : UnitaryTQFT3)

instance (M : ClosedOrientedManifold 2) : NormedAddCommGroup (T.H M) := T.normedAddCommGroup M

instance (M : ClosedOrientedManifold 2) : InnerProductSpace ℂ (T.H M) := T.innerProductSpace M

instance (M : ClosedOrientedManifold 2) : FiniteDimensional ℂ (T.H M) := T.finiteDimensional M

/-- The **number `Z(M)` of a closed oriented 3-manifold** in a unitary theory: the manifold is a
3-manifold with empty boundary, and its vector lies in the space of the empty surface, which is
`ℂ`.  In a strict theory it is an exact invariant; in general it depends on the choice of
representatives by a phase, so `‖Z(M)‖` does not.  It is, up to a phase, the number by which the
map of the manifold as a cobordism from the empty surface to itself multiplies; in the vector form
of a functorial theory it is the partition function.

See more: standard textbooks
See more: detcherry-kalfagianni-gromov-norm p.9
See more: atiyah-tqft-1988 p.7
Convention: the p.9 number of a closed manifold, defined there up to the anomaly: here the number of the fixed representatives, so only its norm is canonical; the manifold is read as a bordism between two empty surfaces by composing its charts with a fixed chart into the open half-space. -/
def closedValue (M : ClosedOrientedManifold 3) : ℂ :=
  T.unit (T.vec (Hom.mk (BordismB.ofClosed (M := empty 2) (N := empty 2)
    (Manifold.OverHalfSpace 3 M.carrier) (Manifold.OverHalfSpace.orientation 3 M.orientation))))

end UnitaryTQFT3

end BordismB
