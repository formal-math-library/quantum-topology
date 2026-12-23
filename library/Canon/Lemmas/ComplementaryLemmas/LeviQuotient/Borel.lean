import Canon.Lemmas.Hopf.BorelTwoUnipotent
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# The quotient of the upper triangular Borel subgroup of `GL₂` by its unipotent radical

The projection to the diagonal torus sends the character `(m, n)` to the function `a ^ m * d ^ n` of
the diagonal entries.

## Main results

* `ComplementaryLemmas.LeviQuotient.diagonal`: the projection, on functions.
* `ComplementaryLemmas.LeviQuotient.diagonal_injective`: it is injective.
* `ComplementaryLemmas.LeviQuotient.map_ker_counit_diagonal`: its kernel is the group of the matrices with
  `a = d = 1`.
-/

universe u

noncomputable section

open BorelTwo TensorProduct

namespace ComplementaryLemmas.LeviQuotient

variable (k : Type u) [Field k]

/-- The invertible function `a ^ m * d ^ n` on the Borel subgroup. -/
def diagonalCharacter : Multiplicative (ℤ × ℤ) →* (CoordRing k)ˣ :=
  ((zpowersHom (CoordRing k)ˣ (isUnit_of_mul_isUnit_left isUnit_y_zero_mul_y_two).unit).coprod
    (zpowersHom (CoordRing k)ˣ (isUnit_of_mul_isUnit_right isUnit_y_zero_mul_y_two).unit)).comp
    { toFun := fun x => (.ofAdd x.toAdd.1, .ofAdd x.toAdd.2), map_one' := rfl
      map_mul' := fun _ _ => rfl }

variable {k} in
/-- Two homomorphisms from `ℤ × ℤ` agree if they agree on the generators. -/
theorem hom_ext {M : Type*} [Monoid M] {f g : Multiplicative (ℤ × ℤ) →* M}
    (h₁ : f (.ofAdd (1, 0)) = g (.ofAdd (1, 0))) (h₂ : f (.ofAdd (0, 1)) = g (.ofAdd (0, 1))) :
    f = g := by
  have key : f.toHomUnits = g.toHomUnits := MonoidHom.ext fun x => by
    have hx : x = Multiplicative.ofAdd ((1, 0) : ℤ × ℤ) ^ x.toAdd.1 *
        Multiplicative.ofAdd ((0, 1) : ℤ × ℤ) ^ x.toAdd.2 :=
      Multiplicative.toAdd.injective (Prod.ext (by simp) (by simp))
    rw [hx, map_mul, map_mul, map_zpow, map_zpow, map_zpow, map_zpow,
      show f.toHomUnits (.ofAdd (1, 0)) = g.toHomUnits (.ofAdd (1, 0)) from Units.ext h₁,
      show f.toHomUnits (.ofAdd (0, 1)) = g.toHomUnits (.ofAdd (0, 1)) from Units.ext h₂]
  exact MonoidHom.ext fun x => congrArg Units.val (DFunLike.congr_fun key x)

/-- Two maps of algebras from the functions on the torus agree if they agree on the entries. -/
theorem algHom_ext {A : Type*} [Semiring A] [Algebra k A] {f g : AddMonoidAlgebra k (ℤ × ℤ) →ₐ[k] A}
    (h₁ : f (.single (1, 0) 1) = g (.single (1, 0) 1))
    (h₂ : f (.single (0, 1) 1) = g (.single (0, 1) 1)) : f = g :=
  AddMonoidAlgebra.algHom_ext' (hom_ext h₁ h₂) (Subsingleton.elim _ _)

/-- The projection to the diagonal torus, as a map of algebras. -/
def diagonalAlgHom : AddMonoidAlgebra k (ℤ × ℤ) →ₐ[k] CoordRing k :=
  AddMonoidAlgebra.lift k (CoordRing k) (ℤ × ℤ) ((Units.coeHom _).comp (diagonalCharacter k))

@[simp]
theorem diagonalAlgHom_fst : diagonalAlgHom k (.single (1, 0) 1) = y 0 := by
  simp [diagonalAlgHom, diagonalCharacter]

@[simp]
theorem diagonalAlgHom_snd : diagonalAlgHom k (.single (0, 1) 1) = y 2 := by
  simp [diagonalAlgHom, diagonalCharacter]

/-- The projection to the diagonal torus, on functions. -/
def diagonal : AddMonoidAlgebra k (ℤ × ℤ) →ₐc[k] CoordRing k :=
  BialgHom.ofAlgHom (diagonalAlgHom k)
    (algHom_ext k (by simp [counit_y]) (by simp [counit_y]))
    (algHom_ext k (by simp [comul_y]) (by simp [comul_y]))

@[simp]
theorem diagonal_fst : diagonal k (.single (1, 0) 1) = y 0 := diagonalAlgHom_fst k

@[simp]
theorem diagonal_snd : diagonal k (.single (0, 1) 1) = y 2 := diagonalAlgHom_snd k

/-- The projection to the diagonal torus is dominant: it has the inclusion of the torus as a
section. -/
theorem diagonal_injective : Function.Injective (diagonal k) := by
  let r : CoordRing k →ₐ[k] AddMonoidAlgebra k (ℤ × ℤ) :=
    lift ![.single (1, 0) 1, 0, .single (0, 1) 1] (IsUnit.of_mul_eq_one (.single (-1, -1) 1)
      ((congrArg (· * _) (AddMonoidAlgebra.single_mul_single ..)).trans
        ((AddMonoidAlgebra.single_mul_single ..).trans (by simp [AddMonoidAlgebra.one_def]; rfl))))
  have h : r.comp (diagonalAlgHom k) = AlgHom.id k _ :=
    algHom_ext k (by simp [r]) (by simp [r])
  exact Function.LeftInverse.injective (g := r) (DFunLike.congr_fun h)

/-- The kernel of the projection to the diagonal torus is the group of the matrices with
`a = d = 1`. -/
theorem map_ker_counit_diagonal :
    (RingHom.ker (Bialgebra.counitAlgHom k (AddMonoidAlgebra k (ℤ × ℤ)))).map (diagonal k) =
      Ideal.span {(y 0 : CoordRing k) - 1, y 2 - 1} := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun f hf => ?_) (Ideal.span_le.2 ?_)
  · let I := Ideal.span {(y 0 : CoordRing k) - 1, y 2 - 1}
    have h : (Ideal.Quotient.mkₐ k I).comp (diagonalAlgHom k) =
        (Algebra.ofId k (CoordRing k ⧸ I)).comp (Bialgebra.counitAlgHom k _) := by
      refine algHom_ext k ?_ ?_
      · simpa using Ideal.Quotient.eq.2 (Ideal.subset_span (Set.mem_insert _ _) : y 0 - 1 ∈ I)
      · simpa using Ideal.Quotient.eq.2
          (Ideal.subset_span (Set.mem_insert_of_mem _ rfl) : y 2 - 1 ∈ I)
    have h₀ : Ideal.Quotient.mkₐ k I (diagonal k f) = 0 := by
      refine (DFunLike.congr_fun h f).trans ?_
      rw [AlgHom.comp_apply, show Bialgebra.counitAlgHom k _ f = 0 from hf, map_zero]
    exact Ideal.mem_comap.2 (Ideal.Quotient.eq_zero_iff_mem.1 h₀)
  · rintro _ (rfl | rfl)
    · rw [← diagonal_fst, ← map_one (diagonal k), ← map_sub]
      exact Ideal.mem_map_of_mem _ (by simp [RingHom.mem_ker])
    · rw [← diagonal_snd, ← map_one (diagonal k), ← map_sub]
      exact Ideal.mem_map_of_mem _ (by simp [RingHom.mem_ker])

end ComplementaryLemmas.LeviQuotient
