import Canon.Lemmas.ComplementaryLemmas.EquivariantNorm.EquivariantMaps
import Canon.Lemmas.ComplementaryLemmas.InducedTuple.Uniqueness

namespace EquivariantNorm.Sanity

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory
open ComplementaryLemmas ComplementaryLemmas.EquivariantNorm
open PiTensorProduct (tprod)
open scoped TensorProduct

section

variable {G : Type u} [Group G] {n : ℕ} {ρ : G →* Equiv.Perm (Fin n)} {O : SSet.{u}}
  {q : O ⟶ finPointedNerve.{u}} {P : EquivariantTensorProduct q ρ fun _ => 𝟙 (underlyingCategory q)}
  {i : Fin n} {ε : Fin n ≃ G}
  {A : nerve (SingleObj G) ⟶ (operadAlgebras (𝟙 finPointedNerve.{u}) q : SSet.{u})}

/-- Real example: every `E∞`-ring with an action of a group that permutes the places freely and
transitively has a norm map, from the tensor power to the ring with its action. -/
theorem exists_isEquivariantNorm (hq : IsInfinityOperad q) (hε : ∀ j, ρ (ε j) i = j) :
    ∃ norm : nerve (SingleObj G) ⊗ Δ[1] ⟶ underlyingCategory q, IsEquivariantNorm P i A norm ∧
      lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ norm =
        lift (𝟙 _) (const ((A ≫ commAlgebraForget q).app _ (baseVertex G))) ≫ P.tensor ∧
      lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ norm = A ≫ commAlgebraForget q :=
  InducedTuple.exists_isEquivariantNorm P A hq hε

/-- Characterisation: the norm map is unique up to homotopy. -/
theorem isEquivariantNorm_unique (hq : IsInfinityOperad q) (hε : ∀ j, ρ (ε j) i = j)
    {norm norm' : nerve (SingleObj G) ⊗ Δ[1] ⟶ underlyingCategory q}
    (h : IsEquivariantNorm P i A norm) (h' : IsEquivariantNorm P i A norm') :
    ∃ K : nerve (SingleObj G) ⊗ Δ[2] ⟶ underlyingCategory q,
      nerve (SingleObj G) ◁ stdSimplex.δ 2 ≫ K = norm ∧
      nerve (SingleObj G) ◁ stdSimplex.δ 1 ≫ K = norm' ∧
      nerve (SingleObj G) ◁ stdSimplex.δ 0 ≫ K =
        fst _ _ ≫ lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ norm :=
  InducedTuple.exists_homotopy_of_isEquivariantNorm hq hε h h'

end

section

variable {G : Type 1} [Group G] {n : ℕ} {ρ : G →* Equiv.Perm (Fin n)} {R : Type} [CommRing R]
  [Algebra ℚ R] [MulSemiringAction G R] {i : Fin n} {ε : Fin n ≃ G}

/-- For a commutative algebra `R` over `ℚ` with an action of `G`, the norm is the map
`R ⊗ ⋯ ⊗ R ⟶ R` with `r₁ ⊗ ⋯ ⊗ rₙ ↦ ∏ⱼ εⱼ(rⱼ)`, where `εⱼ` takes the place `i` to `j`. -/
theorem isEquivariantNorm_iff_prod (hε : ∀ j, ρ (ε j) i = j) {ν : (⨂[ℚ] _ : Fin n, R) →ₗ[ℚ] R}
    (hν : ∀ (g : G) (r : Fin n → R), ν (tprod ℚ (r ∘ (ρ g).symm)) = g • ν (tprod ℚ r)) :
    IsEquivariantNorm (tensorPowers ρ) i (actionAlgebra G R) (equivariantMap hν) ↔
      ∀ r : Fin n → R, ν (tprod ℚ r) = ∏ j, ε j • r j :=
  isEquivariantNorm_equivariantMap_iff hν hε

/-- Fails: the zero map of a ring with `1 ≠ 0` is not the norm. -/
theorem not_isEquivariantNorm_zero [Nontrivial R] (hε : ∀ j, ρ (ε j) i = j) :
    ¬IsEquivariantNorm (tensorPowers ρ) i (actionAlgebra G R)
      (equivariantMap (ρ := ρ) (ν := 0) fun g _ => (smul_zero (A := R) g).symm) := fun h =>
  zero_ne_one (((isEquivariantNorm_equivariantMap_iff _ hε).1 h 1).trans
    (Finset.prod_eq_one fun _ _ => smul_one _))

end

end EquivariantNorm.Sanity
