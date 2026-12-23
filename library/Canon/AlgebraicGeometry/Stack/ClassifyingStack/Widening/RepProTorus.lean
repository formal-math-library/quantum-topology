import Canon.AlgebraicGeometry.Stack.ClassifyingStack
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Cardinality

universe u

noncomputable section

open TensorProduct

namespace WideningProbe.ProTorusRep

/-- The free abelian group `ℤ^(ℕ)` of countably infinite rank, written multiplicatively: the
character group of the infinite-dimensional split torus. -/
abbrev Lat : Type := Multiplicative (ℕ →₀ ℤ)

/-- `ℤ^(ℕ)` is not a finitely generated group: `ℕ →₀ ℤ` has an infinite basis over `ℤ`. -/
theorem not_fg_lat : ¬ Group.FG Lat := by
  rw [← AddGroup.fg_iff_mul_fg, ← Module.Finite.iff_addGroup_fg]
  exact Module.not_finite_of_infinite_basis Finsupp.basisSingleOne

/-- The infinite-dimensional split torus `Spec k[ℤ^(ℕ)]` is not an algebraic group: its ring of
functions `k[ℤ^(ℕ)]` is not a finitely generated `k`-algebra. -/
theorem not_finiteType (k : Type u) [Field k] :
    ¬ Algebra.FiniteType k (MonoidAlgebra k Lat) := by
  rw [MonoidAlgebra.finiteType_iff_group_fg]
  exact not_fg_lat

/-- The field `ℤ/2` is not of characteristic zero (`2 = 0` in it), so it is not the field `ℂ` of
the source. -/
theorem not_charZero_zmod_two : ¬ CharZero (ZMod 2) := by
  intro h
  have h2 : ((2 : ℕ) : ZMod 2) = ((0 : ℕ) : ZMod 2) := by
    rw [CharP.cast_eq_zero, Nat.cast_zero]
  exact absurd (Nat.cast_injective h2) (by decide)

/-- The first basis vector `e₀ ∈ ℤ^(ℕ)` is not the unit. -/
theorem e₀_ne_one : Multiplicative.ofAdd (Finsupp.single 0 1 : ℕ →₀ ℤ) ≠ 1 := by
  intro h
  have h0 := congrArg (fun x : Lat => Multiplicative.toAdd x 0) h
  simp at h0

variable (k : Type u) [Field k]

/-- The character `χ_g` of `Spec k[ℤ^(ℕ)]` on `k`, `g ∈ ℤ^(ℕ)`: coaction `v ↦ v ⊗ g`. -/
def charComod (g : Lat) : RightComodule k (MonoidAlgebra k Lat) k where
  coact := (TensorProduct.mk k k (MonoidAlgebra k Lat)).flip (MonoidAlgebra.single g 1)
  coassoc := by ext; simp
  coact_counit := by ext; simp

/-- The character `χ_g` as an object of `Rep k k[ℤ^(ℕ)]`. -/
abbrev character (g : Lat) : AlgebraicGeometry.AffineGroupScheme.Rep k (MonoidAlgebra k Lat) where
  carrier := k
  comodule := charComod k g

/-- The character `χ_{e₀}` is not the unit representation: its coaction sends `1` to `1 ⊗ e₀`,
that of the unit sends `1` to `1 ⊗ 1`. -/
theorem character_coact_ne :
    (character k (Multiplicative.ofAdd (Finsupp.single 0 1))).comodule.coact ≠
      (AlgebraicGeometry.AffineGroupScheme.Rep.unitComodule k (MonoidAlgebra k Lat)).coact := by
  intro h
  have h1 := congrArg (TensorProduct.lid k (MonoidAlgebra k Lat)) (LinearMap.congr_fun h 1)
  simp [character, charComod, AlgebraicGeometry.AffineGroupScheme.Rep.unitComodule,
    MonoidAlgebra.one_def] at h1
  exact e₀_ne_one (MonoidAlgebra.single_left_injective one_ne_zero h1)

/-- Over every field `k`: `Rep k k[ℤ^(ℕ)]` has an object that is not the unit (a character
`χ_g`, `g = e₀`), while `Spec k[ℤ^(ℕ)]` is not an algebraic group. -/
theorem witness_field :
    (∃ g : Lat, (character k g).comodule.coact ≠
        (AlgebraicGeometry.AffineGroupScheme.Rep.unitComodule k (MonoidAlgebra k Lat)).coact) ∧
      ¬ Algebra.FiniteType k (MonoidAlgebra k Lat) :=
  ⟨⟨_, character_coact_ne k⟩, not_finiteType k⟩

/-- The witness at the named instance `k = ℤ/2`, `G = Spec (ℤ/2)[ℤ^(ℕ)]`: `Rep` has an object
that is not the unit, while the group is not algebraic and the field is not of characteristic
zero, so neither of the source's assumptions (⸤complex⸥, ⸤linear algebraic⸥) holds. -/
theorem witness :
    (∃ g : Lat, (character (ZMod 2) g).comodule.coact ≠
        (AlgebraicGeometry.AffineGroupScheme.Rep.unitComodule (ZMod 2)
          (MonoidAlgebra (ZMod 2) Lat)).coact) ∧
      ¬ Algebra.FiniteType (ZMod 2) (MonoidAlgebra (ZMod 2) Lat) ∧ ¬ CharZero (ZMod 2) :=
  ⟨(witness_field (ZMod 2)).1, not_finiteType (ZMod 2), not_charZero_zmod_two⟩

end WideningProbe.ProTorusRep
