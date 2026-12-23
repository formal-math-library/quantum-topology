import Canon.Lemmas.Alexander.SpacePolynomial
import Canon.Lemmas.Alexander.Split
import Canon.Lemmas.Alexander.TorusBundleSpace
import Canon.Lemmas.LaurentPolynomial.CharmatrixPresentation
import Canon.Lemmas.LaurentPolynomial.FoxMilnor
import Canon.Lemmas.RingTheory.ModuleOrder
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# The Alexander polynomial of a torus bundle over the circle

The torus bundle over the circle with monodromy `A = !![0, -1; 1, 1]`, the companion matrix of
`T ^ 2 - T + 1`, is the quotient `Alexander.TorusBundle.Space` of `ℝ² × ℝ` by the group
`ℤ² ⋊ ℤ` (see `Canon.Lemmas.Alexander.TorusBundleSpace`).  Its Alexander module is the lattice
`ℤ²` with `T` acting as `A`, presented by the characteristic matrix of `A`, and its Alexander
polynomials are the associates of `T ^ 2 - T + 1`.  This gives a space whose Alexander
polynomial is not trivial: `T ^ 2 - T + 1` is not a unit, its value at `-1` being `3`.

## Main results

* `Alexander.isAlexanderPolynomialOfGroup_of_isOrder`: for a module `M` over `ℤ[T;T⁻¹]` on which
  `T - 1` acts surjectively, the orders of `M` are Alexander polynomials of the group `M ⋊ ℤ`.
* `Alexander.TorusBundle.isOrder_lattice`: `T ^ 2 - T + 1` is an order of the lattice.
* `Alexander.TorusBundle.isAlexanderPolynomialOfGroup_deckGroup_iff`: the Alexander polynomials
  of the group `ℤ² ⋊ ℤ` are the associates of `T ^ 2 - T + 1`; in particular `1` is not one of
  them.
* `Alexander.TorusBundle.isAlexanderPolynomial_space_iff`: the Alexander polynomials of the torus
  bundle are the associates of `T ^ 2 - T + 1`.
* `Alexander.TorusBundle.not_isUnit`: `T ^ 2 - T + 1` is not a unit.
-/

namespace Alexander

open LaurentPolynomial SemidirectProduct

section SplitModule

variable (M : Type*) [AddCommGroup M] [_root_.Module ℤ[T;T⁻¹] M]

/-- If `T - 1` acts surjectively on the module `M`, every order of `M` is an Alexander polynomial
of the group `M ⋊ ℤ`. -/
theorem isAlexanderPolynomialOfGroup_of_isOrder
    (h : Function.Surjective fun x : M => (T 1 : ℤ[T;T⁻¹]) • x - x) {Δ : ℤ[T;T⁻¹]}
    (hΔ : _root_.Module.IsOrderB ℤ[T;T⁻¹] M Δ) :
    IsAlexanderPolynomialOfGroup (Multiplicative M ⋊[monomialAut M] Multiplicative ℤ) Δ :=
  ⟨rightHom, rightHom_surjective, ker_rightHom_monomialAut M h,
    hΔ.map_linearEquiv (Module.ofSplitModule M).symm⟩

end SplitModule

namespace TorusBundle

open Matrix

/-- The standard basis of the lattice. -/
noncomputable def basis : Module.Basis (Fin 2) ℤ Lattice :=
  Module.Basis.ofEquivFun Lattice.vec.toIntLinearEquiv

/-- The coordinates of a vector of the lattice in the standard basis are its components. -/
theorem basis_repr_apply (v : Lattice) (i : Fin 2) : basis.repr v i = Lattice.vec v i := rfl

/-- The vectors of the standard basis of the lattice. -/
theorem vec_basis (j : Fin 2) : Lattice.vec (basis j) = Pi.single j 1 := by
  funext i
  rw [← basis_repr_apply, Module.Basis.repr_self, Finsupp.single_apply, Pi.single_apply]
  simp only [eq_comm]

/-- In the standard basis of the lattice, multiplication by `T` has the monodromy as its
matrix. -/
theorem toMatrix_mulT :
    LinearMap.toMatrix basis basis (mulT ℤ Lattice) = (monodromy : Matrix (Fin 2) (Fin 2) ℤ) := by
  ext i j
  rw [LinearMap.toMatrix_apply, mulT_apply, T_smul, zpow_one, basis_repr_apply, vec_mulVecHom,
    vec_basis, Matrix.mulVec_single_one]
  rfl

/-- The characteristic polynomial of the monodromy is `X ^ 2 - X + 1`. -/
theorem charpoly_monodromy :
    (monodromy : Matrix (Fin 2) (Fin 2) ℤ).charpoly = Polynomial.X ^ 2 - Polynomial.X + 1 := by
  rw [Matrix.charpoly_fin_two]
  have h1 : (monodromy : Matrix (Fin 2) (Fin 2) ℤ).trace = 1 := by decide
  have h2 : (monodromy : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by decide
  rw [h1, h2, map_one, one_mul]

/-- **The order of the lattice.**  The Laurent polynomial `T ^ 2 - T + 1` is an order of the
lattice `ℤ²` on which `T` acts as the monodromy. -/
theorem isOrder_lattice : _root_.Module.IsOrderB ℤ[T;T⁻¹] Lattice (T 2 - T 1 + 1) := by
  have h := _root_.Module.isOrder_det_of_isPresentationMatrix _
    (isPresentationMatrix_laurentCharmatrix (k := ℤ) basis)
  rw [det_laurentCharmatrix, toMatrix_mulT, charpoly_monodromy] at h
  simpa using h

/-- The Laurent polynomial `T ^ 2 - T + 1` is an Alexander polynomial of the group `ℤ² ⋊ ℤ`. -/
theorem isAlexanderPolynomialOfGroup_deckGroup :
    IsAlexanderPolynomialOfGroup DeckGroup (T 2 - T 1 + 1) :=
  isAlexanderPolynomialOfGroup_of_isOrder Lattice surjective_T_smul_sub isOrder_lattice

/-- The Laurent polynomial `T ^ 2 - T + 1` is symmetric up to a unit: its image under `T ↦ T⁻¹`
is `T ^ (-2) * (T ^ 2 - T + 1)`. -/
theorem associated_invert :
    Associated (T 2 - T 1 + 1 : ℤ[T;T⁻¹]) (invert (T 2 - T 1 + 1 : ℤ[T;T⁻¹])) := by
  refine ⟨(isUnit_T (-2)).unit, ?_⟩
  rw [IsUnit.unit_spec, map_add, map_sub, invert_T, invert_T, map_one, add_mul, sub_mul, one_mul,
    ← T_add, ← T_add]
  norm_num
  ring

/-- **The Alexander polynomials of the group of the torus bundle.**  The Alexander polynomials of
the semidirect product `ℤ² ⋊ ℤ` with monodromy `!![0, -1; 1, 1]` are the associates of
`T ^ 2 - T + 1`. -/
theorem isAlexanderPolynomialOfGroup_deckGroup_iff (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomialOfGroup DeckGroup Δ ↔ Associated Δ (T 2 - T 1 + 1) := by
  constructor
  · intro h
    rcases h.associated_or isAlexanderPolynomialOfGroup_deckGroup with h1 | h1
    · exact h1
    · exact h1.trans associated_invert.symm
  · intro h
    exact isAlexanderPolynomialOfGroup_of_isOrder Lattice surjective_T_smul_sub
      (isOrder_lattice.of_associated h.symm)

/-- The value of `T ^ 2 - T + 1` at `T = -1` is `3`. -/
theorem eval₂_neg_one : eval₂ (RingHom.id ℤ) (-1) (T 2 - T 1 + 1 : ℤ[T;T⁻¹]) = 3 := by
  rw [map_add, map_sub, map_one, eval₂_T, eval₂_T]
  norm_num

/-- The Laurent polynomial `T ^ 2 - T + 1` is not a unit. -/
theorem not_isUnit : ¬ IsUnit (T 2 - T 1 + 1 : ℤ[T;T⁻¹]) := by
  intro h
  have h1 := abs_eval₂_neg_one_of_isUnit h
  rw [eval₂_neg_one] at h1
  norm_num at h1

/-- **The Alexander polynomial of the torus bundle.**  The Alexander polynomials of the torus
bundle over the circle with monodromy `!![0, -1; 1, 1]` are the associates `± T ^ n * (T ^ 2 - T
+ 1)` of the Laurent polynomial `T ^ 2 - T + 1`. -/
theorem isAlexanderPolynomial_space_iff (Δ : ℤ[T;T⁻¹]) :
    IsAlexanderPolynomial Space Δ ↔ Associated Δ (T 2 - T 1 + 1) := by
  rw [isAlexanderPolynomial_iff_of_pathConnectedSpace (proj 0),
    ← isAlexanderPolynomialOfGroup_deckGroup_iff]
  exact ⟨IsAlexanderPolynomialOfGroup.congr fundamentalGroupEquiv,
    IsAlexanderPolynomialOfGroup.congr fundamentalGroupEquiv.symm⟩

/-- The Laurent polynomial `T ^ 2 - T + 1` is an Alexander polynomial of the torus bundle. -/
theorem isAlexanderPolynomial_space : IsAlexanderPolynomial Space (T 2 - T 1 + 1) :=
  (isAlexanderPolynomial_space_iff _).2 (Associated.refl _)

end TorusBundle

end Alexander
