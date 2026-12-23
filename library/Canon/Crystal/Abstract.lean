import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Combinatorics.Quiver.Path
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Bounds.Defs

/-!
# Abstract crystals

Kashiwara's abstract crystals, over the following weight data: an index set `I`, an abelian group
`P` (the weight lattice), a family `α : I → P` (the simple roots) and a family `h : I → P →+ ℤ`
(the pairings `⟨h_i, ·⟩` with the simple coroots). No relation between `α` and `h` is imposed here;
the axioms force `⟨h_i, α_i⟩ = 2` as soon as some `ẽ_i b` is not zero.

## Main definitions

* `AbstractCrystal α h B`: a crystal structure on the type `B`.
* `AbstractCrystal.crystalGraph`: the crystal graph, a quiver whose arrows are coloured by `I`.
* `AbstractCrystal.generatedBy`: the elements reached from a given one by the operators `f̃_i`.
* `AbstractCrystal.IsUpperNormal`, `AbstractCrystal.IsLowerNormal`, `AbstractCrystal.IsNormal`.
* `AbstractCrystal.IsHighestWeight`: highest weight crystals, with their highest weight element.
* `AbstractCrystal.IsIso`: isomorphisms of crystals.

The induced structure on a subset and the tensor product are in `Canon.Crystal.Tensor`.
-/

/-- An abstract crystal on the set `B`, for an index set `I`, a weight lattice `P`, simple roots
`α i` and the pairings `h i` with the simple coroots: a weight map `wt`, maps `ε i` and `φ i` to
`ℤ ∪ {-∞}`, and operators `e i` and `f i` from `B` to `B ∪ {0}`, subject to Kashiwara's five
axioms. The element `0` is `none`, and `-∞` is `⊥`.

See more: kashiwara-saito-geometric-crystal p.6, lauda-vazirani-crystals p.22, lauda-vazirani-crystals p.23
Convention: `ε_i(ẽ_i b) = ε_i(b) - 1` is written `ε i b' + 1 = ε i b`, and likewise for `φ_i(f̃_i b) = φ_i(b) - 1`, since `ℤ ∪ {-∞}` has no subtraction; `P` may be any abelian group and no relation between `α` and `h` is assumed. -/
structure AbstractCrystal {I P : Type*} [AddCommGroup P] (α : I → P) (h : I → P →+ ℤ)
    (B : Type*) where
  /-- The weight of an element. -/
  wt : B → P
  /-- The maps `ε_i` to `ℤ ∪ {-∞}`. -/
  ε : I → B → WithBot ℤ
  /-- The maps `φ_i` to `ℤ ∪ {-∞}`. -/
  φ : I → B → WithBot ℤ
  /-- The operators `ẽ_i`, with `none` for `0`. -/
  e : I → B → Option B
  /-- The operators `f̃_i`, with `none` for `0`. -/
  f : I → B → Option B
  /-- `φ_i(b) = ε_i(b) + ⟨h_i, wt b⟩`. -/
  φ_eq_ε_add : ∀ i b, φ i b = ε i b + ((h i (wt b) : ℤ) : WithBot ℤ)
  /-- If `ẽ_i b = b'` then `wt b' = wt b + α_i`. -/
  wt_of_e : ∀ i b b', e i b = some b' → wt b' = wt b + α i
  /-- If `ẽ_i b = b'` then `ε_i(b') = ε_i(b) - 1`. -/
  ε_of_e : ∀ i b b', e i b = some b' → ε i b' + 1 = ε i b
  /-- If `ẽ_i b = b'` then `φ_i(b') = φ_i(b) + 1`. -/
  φ_of_e : ∀ i b b', e i b = some b' → φ i b' = φ i b + 1
  /-- If `f̃_i b = b'` then `wt b' = wt b - α_i`. -/
  wt_of_f : ∀ i b b', f i b = some b' → wt b' = wt b - α i
  /-- If `f̃_i b = b'` then `ε_i(b') = ε_i(b) + 1`. -/
  ε_of_f : ∀ i b b', f i b = some b' → ε i b' = ε i b + 1
  /-- If `f̃_i b = b'` then `φ_i(b') = φ_i(b) - 1`. -/
  φ_of_f : ∀ i b b', f i b = some b' → φ i b' + 1 = φ i b
  /-- `f̃_i b = b'` exactly when `ẽ_i b' = b`. -/
  f_eq_some_iff : ∀ i b b', f i b = some b' ↔ e i b' = some b
  /-- If `φ_i(b) = -∞` then `ẽ_i b = 0`. -/
  e_eq_none_of_φ : ∀ i b, φ i b = ⊥ → e i b = none
  /-- If `φ_i(b) = -∞` then `f̃_i b = 0`. -/
  f_eq_none_of_φ : ∀ i b, φ i b = ⊥ → f i b = none

namespace AbstractCrystal

variable {I P : Type*} [AddCommGroup P] {α : I → P} {h : I → P →+ ℤ} {B B₁ B₂ : Type*}

/-- The iterate `ẽ_i^k b`, as an element of `B ∪ {0}`. -/
def eIter (C : AbstractCrystal α h B) (i : I) (k : ℕ) (b : B) : Option B :=
  (fun x : Option B => x.bind (C.e i))^[k] (some b)

/-- The iterate `f̃_i^k b`, as an element of `B ∪ {0}`. -/
def fIter (C : AbstractCrystal α h B) (i : I) (k : ℕ) (b : B) : Option B :=
  (fun x : Option B => x.bind (C.f i))^[k] (some b)

/-- The crystal graph of a crystal: its vertices are the elements of `B`, and the arrows from `b`
to `b'` are the colours `i` with `f̃_i b = b'`.

See more: standard textbooks
Convention: arrows point from `b` to `f̃_i b`. -/
@[reducible]
def crystalGraph (C : AbstractCrystal α h B) : Quiver B :=
  ⟨fun b b' => {i : I // C.f i b = some b'}⟩

/-- The set of all elements `f̃_{i_1} ⋯ f̃_{i_k} b₀` that are not zero, for `k ≥ 0`: the vertices
that a path of the crystal graph reaches from `b₀`.

See more: standard textbooks -/
def generatedBy (C : AbstractCrystal α h B) (b₀ : B) : Set B :=
  {b | Nonempty (@Quiver.Path B C.crystalGraph b₀ b)}

/-- A crystal is upper normal when `ε_i(b)` is the largest `k ≥ 0` with `ẽ_i^k b ≠ 0`, for all `i`
and `b`.

See more: standard textbooks
Convention: Joseph's terminology; in Kashiwara's a crystal that is upper and lower normal is called semi-normal. -/
def IsUpperNormal (C : AbstractCrystal α h B) : Prop :=
  ∀ i b, IsGreatest {x : WithBot ℤ | ∃ k : ℕ, C.eIter i k b ≠ none ∧ x = ((k : ℤ) : WithBot ℤ)}
    (C.ε i b)

/-- A crystal is lower normal when `φ_i(b)` is the largest `k ≥ 0` with `f̃_i^k b ≠ 0`, for all `i`
and `b`.

See more: standard textbooks
Convention: Joseph's terminology; in Kashiwara's a crystal that is upper and lower normal is called semi-normal. -/
def IsLowerNormal (C : AbstractCrystal α h B) : Prop :=
  ∀ i b, IsGreatest {x : WithBot ℤ | ∃ k : ℕ, C.fIter i k b ≠ none ∧ x = ((k : ℤ) : WithBot ℤ)}
    (C.φ i b)

/-- A crystal is normal when it is upper normal and lower normal: `ε_i(b)` and `φ_i(b)` are the
numbers of times that `ẽ_i` and `f̃_i` can be applied to `b`.

See more: standard textbooks
Convention: normal in Joseph's sense, which Kashiwara calls semi-normal; it is not Kashiwara's stronger notion of a normal crystal. -/
def IsNormal (C : AbstractCrystal α h B) : Prop :=
  C.IsUpperNormal ∧ C.IsLowerNormal

/-- `C` is a highest weight crystal of highest weight `μ` with highest weight element `b₀`: the
weight of `b₀` is `μ`, every `ẽ_i` kills `b₀`, and every element of the crystal is
`f̃_{i_1} ⋯ f̃_{i_k} b₀` for some `k ≥ 0` and some `i_1, …, i_k`.

See more: standard textbooks -/
def IsHighestWeight (C : AbstractCrystal α h B) (μ : P) (b₀ : B) : Prop :=
  C.wt b₀ = μ ∧ (∀ i, C.e i b₀ = none) ∧ C.generatedBy b₀ = Set.univ

/-- The bijection `ψ` is an isomorphism of crystals from `C₁` to `C₂`: it commutes with the
weight maps, with every `ε_i` and `φ_i`, and with every `ẽ_i` and `f̃_i`, where `0` goes to `0`.
Equivalently, `ψ` and its inverse are morphisms of crystals.

See more: standard textbooks
Convention: an isomorphism is a morphism of crystals, in Kashiwara's sense, with an inverse morphism; for a bijection `ψ`, extended by `0 ↦ 0`, that is the condition that `ψ` commutes with `wt`, `ε_i`, `φ_i`, `ẽ_i` and `f̃_i`. -/
def IsIso (C₁ : AbstractCrystal α h B₁) (C₂ : AbstractCrystal α h B₂) (ψ : B₁ ≃ B₂) : Prop :=
  (∀ b, C₂.wt (ψ b) = C₁.wt b) ∧ (∀ i b, C₂.ε i (ψ b) = C₁.ε i b) ∧
    (∀ i b, C₂.φ i (ψ b) = C₁.φ i b) ∧ (∀ i b, C₂.e i (ψ b) = (C₁.e i b).map ψ) ∧
    ∀ i b, C₂.f i (ψ b) = (C₁.f i b).map ψ

end AbstractCrystal
