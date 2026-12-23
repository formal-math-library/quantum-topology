import Canon.Algebra.Module.GradedModule.Basic
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Data.ZMod.IntUnitsPower

open scoped DirectSum

namespace DirectSum

variable {ι : Type*} [CommSemiring ι] [Module ι (Additive ℤˣ)] [DecidableEq ι]

/-- A graded ring `A` is *graded commutative* (Hatcher: ⸢commutative⸣ in algebraic topology;
older terms: graded commutative, anticommutative, skew commutative) if
`ab = (-1)^{|a||b|} ba` for homogeneous `a` and `b`. With `a ∈ A_i` and `b ∈ A_j`, the product
`ab` lies in degree `i + j` and `ba` in degree `j + i`, so the equation is read in the ring
`⨁ k, A k`: `of (i + j) (ab) = (-1)^{ij} • of (j + i) (ba)`. The graded ring is the standing
`GNonUnitalRing A`, with no unit required. Hatcher grades by `ℕ`, Davis–Kirk by `ℤ`; both are
instances of the index `ι`.
See more: Friedl, Algebraic topology I-VI, §79.6, definition (2) (superalgebra); Rognes, Spectral
Sequences.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 3.1.
See more: Stacks Project, Tag 061W; Rognes, Spectral Sequences.
Catalogue: ht-def-graded-commutative-ring. -/
def IsGradedCommutative (A : ι → Type*) [∀ i, AddCommGroup (A i)] [GNonUnitalRing A] : Prop :=
  ∀ ⦃i j : ι⦄ (a : A i) (b : A j),
    of A (i + j) (GradedMonoid.GMul.mul a b) =
      ((-1 : ℤˣ) ^ (i * j)) • of A (j + i) (GradedMonoid.GMul.mul b a)

end DirectSum

namespace SetLike

variable {ι R σ : Type*} [AddSemigroup ι] [NonUnitalRing R] [SetLike σ R] [AddSubgroupClass σ R]

/-- The graded ring of an internal grading: a family `𝒜 : ι → σ` of additive subgroups of an
associative ring `R` (no unit required) with `𝒜 i * 𝒜 j ⊆ 𝒜 (i + j)`. The products
`𝒜 i → 𝒜 j → 𝒜 (i + j)` are those of `R`, and they are associative because the product of `R`
is. When the `𝒜 i` decompose `R`, this is Hatcher's form of a graded ring (a ring with additive
subgroups `A_k` whose multiplication takes `A_k × A_ℓ` to `A_{k+ℓ}`), given as the standing
external `GNonUnitalRing`. Hatcher's form adds `R = ⊕ 𝒜 k`, not assumed.
It is a definition, not an instance.
Original citation: Davis, Kirk, Lecture Notes in Algebraic Topology, Definition 3.1.
See more: Friedl, Algebraic Topology I–VI, §79.6, Definition (1).
Catalogue: ht-def-graded-commutative-ring. -/
abbrev gnonUnitalRing (𝒜 : ι → σ) [SetLike.GradedMul 𝒜] :
    DirectSum.GNonUnitalRing fun i => 𝒜 i :=
  { SetLike.gnonUnitalNonAssocSemiring 𝒜 with
    mul_assoc := fun a b c =>
      Sigma.subtype_ext (add_assoc _ _ _) (mul_assoc (a.2 : R) (b.2 : R) (c.2 : R)) }

end SetLike

namespace DirectSum

variable {ι R σ : Type*} [CommSemiring ι] [Module ι (Additive ℤˣ)] [DecidableEq ι]
  [NonUnitalRing R] [SetLike σ R] [AddSubgroupClass σ R]

/-- On an internal grading `𝒜` of a ring `R`, graded commutativity is Hatcher's equation in `R`
itself: `a * b = (-1)^{ij} • (b * a)` for all `a ∈ 𝒜 i` and `b ∈ 𝒜 j`.
See more: Friedl, Algebraic topology I-VI, §79.6, definition (2) (superalgebra); Rognes, Spectral
Sequences.
Catalogue: ht-def-graded-commutative-ring. -/
theorem isGradedCommutative_iff_internal (𝒜 : ι → σ) [SetLike.GradedMul 𝒜] :
    letI := SetLike.gnonUnitalRing 𝒜
    IsGradedCommutative (fun i => 𝒜 i) ↔
      ∀ ⦃i j : ι⦄ ⦃a b : R⦄, a ∈ 𝒜 i → b ∈ 𝒜 j → a * b = ((-1 : ℤˣ) ^ (i * j)) • (b * a) := by
  let _ := SetLike.gnonUnitalRing 𝒜
  constructor
  · intro h i j a b ha hb
    have h' := congrArg (DirectSum.coeAddMonoidHom 𝒜) (h ⟨a, ha⟩ ⟨b, hb⟩)
    rw [Units.smul_def, map_zsmul, coeAddMonoidHom_of, coeAddMonoidHom_of] at h'
    rw [Units.smul_def]
    exact h'
  · intro h i j a b
    rw [Units.smul_def, ← map_zsmul]
    refine of_eq_of_gradedMonoid_eq (Sigma.subtype_ext (add_comm i j) ?_)
    change (a : R) * b = ((((-1 : ℤˣ) ^ (i * j) : ℤˣ) : ℤ) • ((b : R) * a))
    rw [← Units.smul_def]
    exact h a.2 b.2

end DirectSum
