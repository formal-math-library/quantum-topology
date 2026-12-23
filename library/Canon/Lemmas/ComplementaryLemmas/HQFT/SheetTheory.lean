/-
The topological field theory of a finite set.
-/
import Canon.Lemmas.HQFT.Cover.Deck

/-!
# The topological field theory of a finite set

A finite set `S` is a covering of the point, and the theory that counts lifts through it is the
topological field theory whose algebra is the product of copies of the ground ring indexed by `S`:
the module of a manifold is free on the locally constant maps to `S`.

## Main definitions

* `ComplementaryLemmas.SheetTheory.theory S n K`: the theory, as a homotopy quantum field theory with
  target a point.
* `ComplementaryLemmas.SheetTheory.perm K σ`: the endomorphism of the theory given by a permutation of `S`.
* `ComplementaryLemmas.SheetTheory.sheet M s`: the constant map `s` on the manifold `M`.
-/

open HQFT HQFT.Model
open scoped TensorProduct

noncomputable section

namespace ComplementaryLemmas.SheetTheory

universe w

variable (S : Type) [TopologicalSpace S] [DiscreteTopology S] [Finite S] (n : ℕ) (K : Type w)
  [CommRing K]

/-- The topological field theory of a finite set `S`: the module of a manifold is the free module
on the locally constant maps to `S`, and a cobordism sends a map on the incoming base to the sum of
the outgoing restrictions of its extensions. -/
def theory : HQFT.{0} PUnit.{1} PUnit.unit n K :=
  coverHQFT (.const S PUnit.unit) (.of_discreteTopology _) (fun _ => inferInstance) K

variable {S n}

/-- The endomorphism of the theory of a finite set given by a permutation of the set. -/
def perm (σ : Equiv.Perm S) : HQFT.Hom (theory S n K) (theory S n K) :=
  deckHom _ _ _ K (Homeomorph.ofDiscrete σ) fun _ => rfl

/-- The constant map `s` on the manifold `M`, as a lift through the covering `S` of the point. -/
def sheet (M : XManifold.{0} PUnit.{1} PUnit.unit n) (s : S) :
    Lifts (.const S PUnit.unit) M.charMap := ⟨.const _ s, fun _ => rfl⟩

omit [DiscreteTopology S] [Finite S] in
/-- Different elements give different constant maps on a manifold with a point. -/
theorem sheet_injective {M : XManifold.{0} PUnit.{1} PUnit.unit n} (m : M.M) :
    Function.Injective (sheet (S := S) M) := fun _ _ h => congrArg (fun G => G.1 m) h

/-- A permutation sends the basis vector of a constant map to the basis vector of a constant
map. -/
theorem perm_single_sheet (σ : Equiv.Perm S) (M : XManifold.{0} PUnit.{1} PUnit.unit n) (s : S)
    (r : K) : (perm K σ).app M (Finsupp.single (sheet M s) r) =
      Finsupp.single (sheet M (σ s)) r :=
  deckHom_app_single _ _ _ K _ _ M _ r

/-- An X-homeomorphism sends the basis vector of a constant map to the basis vector of a constant
map. -/
theorem act_single_sheet {M N : XManifold.{0} PUnit.{1} PUnit.unit n} (f : M.XHomeomorph N) (s : S)
    (r : K) : (theory S n K).act f (Finsupp.single (sheet M s) r) =
      Finsupp.single (sheet N s) r :=
  coverAct_single f _ r

/-- The basis vector of a constant map on a disjoint union is the product of the basis vectors of
its restrictions to the two pieces. -/
theorem tensorIso_single_sheet {M N L : XManifold.{0} PUnit.{1} PUnit.unit n}
    (D : M.DisjointUnion N L) (s : S) :
    (theory S n K).tensorIso D (Finsupp.single (sheet L s) 1) =
      (Finsupp.single (sheet M s) 1 : (theory S n K).space M) ⊗ₜ[K]
        (Finsupp.single (sheet N s) 1 : (theory S n K).space N) :=
  coverTensorIso_single D _ 1

/-- The endomorphism of a product of permutations is the composition of their endomorphisms. -/
theorem perm_mul (σ ρ : Equiv.Perm S) (M : XManifold.{0} PUnit.{1} PUnit.unit n)
    (v : (theory S n K).space M) :
    (perm K (σ * ρ)).app M v = (perm K σ).app M ((perm K ρ).app M v) := by
  have h (τ : Equiv.Perm S) (G : Lifts (.const S PUnit.unit) M.charMap) (r : K) :=
    coverDeck_single (Homeomorph.ofDiscrete τ) (fun _ => rfl) M G r
  suffices e : coverDeck (Homeomorph.ofDiscrete (σ * ρ)) (fun _ => rfl) K M =
      coverDeck (Homeomorph.ofDiscrete σ) (fun _ => rfl) K M ∘ₗ
        coverDeck (Homeomorph.ofDiscrete ρ) (fun _ => rfl) K M from LinearMap.congr_fun e v
  refine Finsupp.lhom_ext fun G r => ?_
  rw [LinearMap.comp_apply, h, h, h]
  rfl

/-- The trivial permutation gives the identity. -/
theorem perm_one (M : XManifold.{0} PUnit.{1} PUnit.unit n) (v : (theory S n K).space M) :
    (perm K (1 : Equiv.Perm S)).app M v = v := by
  suffices e : coverDeck (Homeomorph.ofDiscrete (1 : Equiv.Perm S)) (fun _ => rfl) K M =
      LinearMap.id from LinearMap.congr_fun e v
  exact Finsupp.lhom_ext fun G r => coverDeck_single _ _ M G r

end ComplementaryLemmas.SheetTheory

end
