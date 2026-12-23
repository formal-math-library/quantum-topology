/-
The algebra presented by the relations R T₁ T₂ = T₂ T₁ R.
-/
import Canon.Lemmas.Hopf.FRT.Basic
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot

/-!
# The algebra of Faddeev, Reshetikhin and Takhtajan

For a square matrix `R` indexed by pairs of indices from `ι`, the algebra `FRTBialgebra R` has
generators `FRTBialgebra.gen R i j` and the relations
`∑ a b, R (i, j) (a, b) • (t a m * t b l) = ∑ a b, R (a, b) (m, l) • (t j b * t i a)`,
the entries of `R T₁ T₂ = T₂ T₁ R`.
-/

open Bialgebra.FRT

universe u v

variable {k : Type u} [CommRing k] {ι : Type} [Fintype ι]

/-- The defining relations on the free algebra: `a = b` is an entry of `R T₁ T₂ = T₂ T₁ R` for
the matrix `T` of free generators. -/
def FRTBialgebra.Rel (R : Matrix (ι × ι) (ι × ι) k) (x y : FreeAlgebra k (ι × ι)) : Prop :=
  ∃ i j m l : ι,
    x = ∑ a, ∑ b, R (i, j) (a, b) • (FreeAlgebra.ι k (a, m) * FreeAlgebra.ι k (b, l)) ∧
    y = ∑ a, ∑ b, R (a, b) (m, l) • (FreeAlgebra.ι k (j, b) * FreeAlgebra.ι k (i, a))

/-- The algebra underlying the FRT bialgebra `A(R)` of a matrix `R` indexed by pairs: the unital associative algebra on
generators `t i j` with the relations `R T₁ T₂ = T₂ T₁ R`. No equation is asked of `R`. In an
entry `R (i, j) (a, b)` the pair `(i, j)` is the row, so `R` sends `e_a ⊗ e_b` to
`∑ R (i, j) (a, b) e_i ⊗ e_j`.

See more: douglas-quantum-traces-sl p.48
See more: standard notion (Hu–Hu, Double-bosonization and Majid's conjecture, (I): rank-inductions of ABCD,
arXiv:1505.02612, Definition 2.1 (after Faddeev–Reshetikhin–Takhtajan, 1990); Isaev, Lectures on
quantum groups and Yang-Baxter equations, arXiv:2206.08902: the algebra A(R))
Convention: for any matrix R over a commutative ring, as in FRT §1, with relations Σ R^{ij}_{ab} t_am t_bl = Σ t_jb t_ia R^{ab}_{ml}, upper indices rows; M_n^q is the case R = q Σ_i E_ii⊗E_ii + Σ_{i≠j} E_ii⊗E_jj + (q - q⁻¹) Σ_{i<j} E_ij⊗E_ji. -/
def FRTBialgebra (R : Matrix (ι × ι) (ι × ι) k) : Type u :=
  RingQuot (FRTBialgebra.Rel R)
deriving Ring, Algebra k

namespace FRTBialgebra

variable (R : Matrix (ι × ι) (ι × ι) k)

/-- The quotient map from the free algebra. -/
noncomputable def mk : FreeAlgebra k (ι × ι) →ₐ[k] FRTBialgebra R :=
  RingQuot.mkAlgHom k (Rel R)

/-- The generator `t i j` of `A(R)`, in row `i` and column `j`: the class of the free generator.

See more: korinman-stated-skein-survey p.9
See more: standard notion (Hu–Hu, Double-bosonization and Majid's conjecture, (I): rank-inductions of ABCD,
arXiv:1505.02612, Definition 2.1 (after Faddeev–Reshetikhin–Takhtajan, 1990): the generators t_ij)
Convention: all generators at once, as a matrix whose first index is the row; they are those of A(R) for any matrix R, so those of M_n^q for the standard R of sl_n. -/
noncomputable def gen : Matrix ι ι (FRTBialgebra R) :=
  Matrix.of fun i j => mk R (FreeAlgebra.ι k (i, j))

theorem mk_surjective : Function.Surjective (mk R) :=
  RingQuot.mkAlgHom_surjective k _

theorem isRTT_gen : IsRTT R (gen R) := fun i j m l => by
  have h : mk R (∑ a, ∑ b, R (i, j) (a, b) • (FreeAlgebra.ι k (a, m) * FreeAlgebra.ι k (b, l))) =
      mk R (∑ a, ∑ b, R (a, b) (m, l) • (FreeAlgebra.ι k (j, b) * FreeAlgebra.ι k (i, a))) :=
    RingQuot.mkAlgHom_rel k ⟨i, j, m, l, rfl, rfl⟩
  simpa only [map_sum, map_smul, map_mul, gen, Matrix.of_apply] using h

variable {R} {B : Type v} [Semiring B] [Algebra k B]

/-- The homomorphism given by a matrix that satisfies the relations. -/
noncomputable def lift (X : Matrix ι ι B) (hX : IsRTT R X) : FRTBialgebra R →ₐ[k] B :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun p => X p.1 p.2, by
    rintro _ _ ⟨i, j, m, l, rfl, rfl⟩
    simpa only [map_sum, map_smul, map_mul, FreeAlgebra.lift_ι_apply] using hX i j m l⟩

theorem lift_gen (X : Matrix ι ι B) (hX : IsRTT R X) (i j : ι) : lift X hX (gen R i j) = X i j := by
  show RingQuot.liftAlgHom k _ (RingQuot.mkAlgHom k (Rel R) _) = _
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

theorem adjoin_range_gen :
    Algebra.adjoin k (Set.range fun p : ι × ι => gen R p.1 p.2) = ⊤ := by
  rw [show (Set.range fun p : ι × ι => gen R p.1 p.2) = mk R '' Set.range (FreeAlgebra.ι k) by
      rw [← Set.range_comp]; rfl,
    Algebra.adjoin_image, FreeAlgebra.adjoin_range_ι, Algebra.map_top, AlgHom.range_eq_top]
  exact mk_surjective R

theorem hom_ext {f g : FRTBialgebra R →ₐ[k] B} (h : ∀ i j, f (gen R i j) = g (gen R i j)) : f = g :=
  AlgHom.ext_of_adjoin_eq_top adjoin_range_gen (by rintro _ ⟨p, rfl⟩; exact h p.1 p.2)

theorem isUniversal [DecidableEq ι] : IsUniversal R (gen R) where
  rel := isRTT_gen R
  exists_hom X hX := ⟨lift X hX, lift_gen X hX⟩
  adjoin_eq_top := adjoin_range_gen

end FRTBialgebra
