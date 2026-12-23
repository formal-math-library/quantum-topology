import Canon.AlgebraicGeometry.Stack.ClassifyingStack
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Cardinality

universe u

noncomputable section

open TensorProduct

namespace WideningProbe.ProTorusCohFr

open AlgebraicGeometry.AffineGroupScheme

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

/-- The first basis vector `e₀ ∈ ℤ^(ℕ)` is not the unit. -/
theorem e₀_ne_one : Multiplicative.ofAdd (Finsupp.single 0 1 : ℕ →₀ ℤ) ≠ 1 := by
  intro h
  have h0 := congrArg (fun x : Lat => Multiplicative.toAdd x 0) h
  simp at h0

variable (k : Type u) [Field k]

/-- The torus `Spec k[ℤ^(ℕ)]` acting on itself by translation: `B = k[ℤ^(ℕ)]` with coaction
`Δ`, `g ↦ g ⊗ g`, a right comodule algebra since `Δ` is an algebra map. -/
def selfComodAlg : RightComoduleAlgebra k (MonoidAlgebra k Lat) (MonoidAlgebra k Lat) where
  toRightComodule := RightComodule.self k (MonoidAlgebra k Lat)
  coact_one := by simp [RightComodule.self]
  coact_mul a b := by simp [RightComodule.self]

/-- The coaction of `selfComodAlg` is the comultiplication: `g ↦ g ⊗ g`. -/
theorem selfComodAlg_coact_single (g : Lat) :
    (selfComodAlg k).coact (MonoidAlgebra.single g 1) =
      MonoidAlgebra.single g 1 ⊗ₜ MonoidAlgebra.single g 1 := by
  simp [selfComodAlg, RightComodule.self]

/-- The action is not the trivial one (`X` is not a point with the trivial action): `e₀` goes to
`e₀ ⊗ e₀`, not to `e₀ ⊗ 1`. -/
theorem selfComodAlg_coact_ne :
    (selfComodAlg k).coact (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single 0 1)) 1) ≠
      MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single 0 1)) 1 ⊗ₜ[k]
        (1 : MonoidAlgebra k Lat) := by
  intro h
  rw [selfComodAlg_coact_single] at h
  have h2 := congrArg (Algebra.TensorProduct.lift
    ((Algebra.ofId k (MonoidAlgebra k Lat)).comp (Bialgebra.counitAlgHom k (MonoidAlgebra k Lat)))
    (AlgHom.id k (MonoidAlgebra k Lat)) fun _ _ => Commute.all _ _) h
  simp [MonoidAlgebra.one_def] at h2
  exact e₀_ne_one (MonoidAlgebra.single_left_injective one_ne_zero h2)

/-- The object `k ⊗ O` of `Coh^H_fr(X)`, `H = X = Spec k[ℤ^(ℕ)]`, for the unit representation. -/
def unitSheaf : FreeEquivariantSheaf (MonoidAlgebra k Lat) (selfComodAlg k) where
  rep := ⟨k, Rep.unitComodule k (MonoidAlgebra k Lat)⟩

/-- The witness: `FreeEquivariantSheaf` is evaluated at `H = X = Spec k[ℤ^(ℕ)]` acting on itself,
where it has an object (`unitSheaf`) and the action is not trivial, while `H` is not an algebraic
group (`k[ℤ^(ℕ)]` is not of finite type over `k`); the source's `H = Ǧ × Ť` is algebraic. -/
theorem witness :
    Nonempty (FreeEquivariantSheaf (MonoidAlgebra k Lat) (selfComodAlg k)) ∧
      (selfComodAlg k).coact
          (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single 0 1)) 1) ≠
        MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single 0 1)) 1 ⊗ₜ[k]
          (1 : MonoidAlgebra k Lat) ∧
      ¬ Algebra.FiniteType k (MonoidAlgebra k Lat) :=
  ⟨⟨unitSheaf k⟩, selfComodAlg_coact_ne k, not_finiteType k⟩

end WideningProbe.ProTorusCohFr
