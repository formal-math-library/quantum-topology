import Canon.CategoryTheory.Monoidal.Rigid.Conjugate
import Canon.TensorCat.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.RingTheory.TensorProduct.Maps

noncomputable section

open scoped TensorProduct

universe v u

open CategoryTheory in
/-- The conjugation `*` of a category has *positive squares* if for every morphism `S` the
endomorphism `S* ∘ S` of the source of `S` equals `T* ∘ T` for an endomorphism `T`. In a category
whose algebras of endomorphisms are C*-algebras this says that every `S* ∘ S` is positive. -/
class ComplementaryLemmas.HasPositiveSquares (C : Type u) [Category.{v} C] [DaggerCategory C] : Prop where
  /-- `S* ∘ S = T* ∘ T` for an endomorphism `T`. -/
  exists_comp_dagger_eq : ∀ {X Y : C} (f : X ⟶ Y), ∃ g : X ⟶ X, f ≫ f† = g ≫ g†

namespace CategoryTheory

open MonoidalCategory

variable (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]

/-- A *C*-category*: a `ℂ`-linear category with an antilinear, involutive, contravariant,
identity-on-objects conjugation `*` (the dagger), whose morphism spaces are Banach spaces with
`‖T ∘ S‖ ≤ ‖T‖ ‖S‖` and `‖S* S‖ = ‖S‖²`, and in which every `S* S` is positive. The C*-structure
underlying a C*-tensor category.

The page lists all of this but the antilinearity and the positivity. Both are part of the notion in
the textbook that the page refers to (Neshveyev and Tuset, Compact quantum groups and their
representation categories, Definition 2.1.1), and the positivity does not follow from the rest.
See more: egno-tensor-categories, §9.18.4, unnumbered (p. 323).
Catalogue: qt-def-c-tensor-category. -/
class CStarCategory extends IsStarCategory C, ComplementaryLemmas.HasPositiveSquares C where
  /-- The norm on `Hom(X, Y)`. -/
  norm : ∀ {X Y : C}, AddGroupNorm (X ⟶ Y)
  /-- The norm is homogeneous: `‖c S‖ = |c| ‖S‖`. -/
  norm_smul : ∀ {X Y : C} (c : ℂ) (f : X ⟶ Y), norm (c • f) = ‖c‖ * norm f
  /-- `Hom(X, Y)` is complete for the norm, so a Banach space. -/
  completeSpace : ∀ X Y : C,
    letI := (norm : AddGroupNorm (X ⟶ Y)).toNormedAddCommGroup; CompleteSpace (X ⟶ Y)
  /-- Submultiplicativity: `‖T ∘ S‖ ≤ ‖T‖ ‖S‖`. -/
  norm_comp_le : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), norm (f ≫ g) ≤ norm f * norm g
  /-- The C*-identity `‖S* ∘ S‖ = ‖S‖²`. -/
  norm_comp_dagger : ∀ {X Y : C} (f : X ⟶ Y), norm (f ≫ f†) = norm f ^ 2

/-- A *C*-tensor category*: a tensor category over `ℂ` (`TensorCat.IsTensor`: abelian, so with
direct sums, locally finite and rigid, with bilinear `⊗` and `End(𝟙) = ℂ`) that is a C*-category,
with the conjugation compatible with the tensor product (`(S ⊗ T)* = S* ⊗ T*`, coherence
isomorphisms unitary). Each `End(V)` is a C*-algebra.

The page does not print the compatibility with the tensor product, which is part of the notion in
the textbook that it refers to.
See more: egno-tensor-categories, §9.18.4, unnumbered (p. 323).
Catalogue: qt-def-c-tensor-category. -/
class CStarTensorCategory [MonoidalCategory C] extends CStarCategory C, IsDaggerMonoidal C,
  TensorCat.IsTensor ℂ C

end CategoryTheory

/-- The *minimal C*-completion* of a `*`-algebra `S`: a C*-algebra with an injective
`*`-homomorphism from `S` of dense range, whose norm on `S` is the smallest C*-norm (the norm
of every injective `*`-homomorphism into a C*-algebra dominates it). For `S = A ⊗[ℂ] B` this is
the minimal (spatial) C*-tensor product `A ⊗ B` used in the definition of a compact quantum group.
See more: egno-tensor-categories, Notes to Chapter 9, prose (p. 324).
Catalogue: qt-def-compact-quantum-group. -/
structure MinCStarCompletion (S : Type u) [Ring S] [Algebra ℂ S] [Star S] where
  /-- The completion. -/
  carrier : Type u
  /-- The completion is a C*-algebra. -/
  [cstarAlgebra : CStarAlgebra carrier]
  /-- The embedding of `S`. -/
  embed : S →⋆ₐ[ℂ] carrier
  /-- The embedding is injective. -/
  injective_embed : Function.Injective embed
  /-- `S` is dense. -/
  denseRange_embed : DenseRange embed
  /-- Minimality: every C*-norm on `S` dominates this one. -/
  norm_embed_le : ∀ (D : Type u) [CStarAlgebra D] (j : S →⋆ₐ[ℂ] D), Function.Injective j →
    ∀ x, ‖embed x‖ ≤ ‖j x‖

attribute [instance] MinCStarCompletion.cstarAlgebra

/-- A *compact quantum group* (Woronowicz): a unital C*-algebra `A ≠ 0` with a coassociative
unital `*`-homomorphism `Δ : A → A ⊗ A` into the minimal C*-tensor product satisfying the
cancellation property: the spans of `{(a ⊗ 1) Δ(b)}` and of `{(1 ⊗ a) Δ(b)}` are dense in
`A ⊗ A`. Coassociativity `(Δ ⊗ id) Δ = (id ⊗ Δ) Δ` is stated in `A ⊗ A ⊗ A`, through the
extensions of `Δ ⊗ id` and `id ⊗ Δ`, which are data determined by their values on `A ⊗[ℂ] A`.
See more: egno-tensor-categories, Notes to Chapter 9, prose (p. 324).
Catalogue: qt-def-compact-quantum-group. -/
structure CompactQuantumGroup (A : Type u) [CStarAlgebra A] where
  /-- `A ≠ 0`. -/
  nontrivial : Nontrivial A
  /-- `A ⊗ A`. -/
  tensor₂ : MinCStarCompletion (A ⊗[ℂ] A)
  /-- `A ⊗ A ⊗ A`. -/
  tensor₃ : MinCStarCompletion ((A ⊗[ℂ] A) ⊗[ℂ] A)
  /-- The comultiplication `Δ`. -/
  comul : A →⋆ₐ[ℂ] tensor₂.carrier
  /-- `x ↦ x ⊗ 1`. -/
  inl : tensor₂.carrier →⋆ₐ[ℂ] tensor₃.carrier
  /-- `x ↦ 1 ⊗ x`. -/
  inr : tensor₂.carrier →⋆ₐ[ℂ] tensor₃.carrier
  /-- `Δ ⊗ id`. -/
  comulTensorId : tensor₂.carrier →⋆ₐ[ℂ] tensor₃.carrier
  /-- `id ⊗ Δ`. -/
  idTensorComul : tensor₂.carrier →⋆ₐ[ℂ] tensor₃.carrier
  /-- `inl (a ⊗ b) = a ⊗ b ⊗ 1`. -/
  inl_embed : ∀ a b : A,
    inl (tensor₂.embed (a ⊗ₜ b)) = tensor₃.embed ((a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] (1 : A))
  /-- `inr (a ⊗ b) = 1 ⊗ a ⊗ b`. -/
  inr_embed : ∀ a b : A,
    inr (tensor₂.embed (a ⊗ₜ b)) = tensor₃.embed (((1 : A) ⊗ₜ[ℂ] a) ⊗ₜ[ℂ] b)
  /-- `(Δ ⊗ id)(a ⊗ b) = Δ(a) ⊗ b`. -/
  comulTensorId_embed : ∀ a b : A, comulTensorId (tensor₂.embed (a ⊗ₜ b)) =
    inl (comul a) * tensor₃.embed (((1 : A) ⊗ₜ[ℂ] (1 : A)) ⊗ₜ[ℂ] b)
  /-- `(id ⊗ Δ)(a ⊗ b) = a ⊗ Δ(b)`. -/
  idTensorComul_embed : ∀ a b : A, idTensorComul (tensor₂.embed (a ⊗ₜ b)) =
    tensor₃.embed ((a ⊗ₜ[ℂ] (1 : A)) ⊗ₜ[ℂ] (1 : A)) * inr (comul b)
  /-- Coassociativity `(Δ ⊗ id) Δ = (id ⊗ Δ) Δ`. -/
  coassoc : ∀ a : A, comulTensorId (comul a) = idTensorComul (comul a)
  /-- Cancellation: `span {(a ⊗ 1) Δ(b)}` is dense. -/
  dense_left : Dense (Submodule.span ℂ
    (Set.range fun p : A × A => tensor₂.embed (p.1 ⊗ₜ (1 : A)) * comul p.2) : Set tensor₂.carrier)
  /-- Cancellation: `span {(1 ⊗ a) Δ(b)}` is dense. -/
  dense_right : Dense (Submodule.span ℂ
    (Set.range fun p : A × A => tensor₂.embed ((1 : A) ⊗ₜ p.1) * comul p.2) : Set tensor₂.carrier)
