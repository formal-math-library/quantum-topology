/-
Laurent polynomials over the polynomials in `u (M + M⁻¹)`.
-/
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Flat.Stability
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Laurent polynomials as a free module of rank two over the symmetric ones

Let `R` be a nontrivial commutative ring and `u` a unit of `R`.  The ring homomorphism
`LaurentPolynomial.symmHom u : R[x] → R[M, M⁻¹]` sends `x` to `u (M + M⁻¹)`.

* `LaurentPolynomial.symmHom_injective`: it is injective.
* `LaurentPolynomial.range_symmHom`: its image is the ring of the Laurent polynomials that are
  fixed by the involution `M ↦ M⁻¹`.
* `LaurentPolynomial.existsUnique_symmHom_add_mul_T`: every Laurent polynomial is
  `a + b M` for unique `a` and `b` in the image, so that `R[M, M⁻¹]` is a free module of rank
  two over `R[x]`, with basis `1, M`.
* `LaurentPolynomial.free_symmHom`, `LaurentPolynomial.flat_symmHom`: freeness and flatness, for
  the module structure given by `symmHom u`.
* `Module.Flat.comp_toAlgebra`: flatness along a composite of ring homomorphisms.

The proofs go through the quotient `R[x][Y] / (Y² - u⁻¹ x Y + 1)`, to which `R[M, M⁻¹]` maps by
`M ↦ Y`.
-/

open Polynomial

noncomputable section

namespace LaurentPolynomial

variable {R : Type*} [CommRing R]

/-- The ring homomorphism `R[x] → R[M, M⁻¹]` that is the inclusion on `R` and sends the variable
`x` to `u (M + M⁻¹)`. -/
def symmHom (u : Rˣ) : R[X] →+* R[T;T⁻¹] :=
  Polynomial.eval₂RingHom C (C (u : R) * (T 1 + T (-1)))

/-- The homomorphism `symmHom u` sends a constant polynomial to the constant Laurent polynomial with
the same value. -/
theorem symmHom_C (u : Rˣ) (r : R) : symmHom u (Polynomial.C r) = C r := by
  simp [symmHom]

/-- The homomorphism `symmHom u` sends the variable to `u (M + M⁻¹)`, for the variable `M` of the
Laurent polynomials. -/
theorem symmHom_X (u : Rˣ) : symmHom u X = C (u : R) * (T 1 + T (-1)) := by
  simp [symmHom]

/-- The involution `M ↦ M⁻¹` fixes the image of `symmHom u`. -/
theorem invert_symmHom (u : Rˣ) (p : R[X]) : invert (symmHom u p) = symmHom u p := by
  have h : (invert (R := R) : R[T;T⁻¹] →+* R[T;T⁻¹]).comp (symmHom u) = symmHom u := by
    refine Polynomial.ringHom_ext (fun r => ?_) ?_
    · simp [symmHom_C]
    · simp [symmHom_X, add_comm]
  exact congrArg (fun f : R[X] →+* R[T;T⁻¹] => f p) h

/-- `M⁻¹ = u⁻¹ x - M`. -/
theorem T_neg_one_eq (u : Rˣ) :
    (T (-1) : R[T;T⁻¹]) = symmHom u (Polynomial.C ((u⁻¹ : Rˣ) : R) * X) - T 1 := by
  rw [map_mul, symmHom_C, symmHom_X, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  ring

/-- The monic polynomial `Y² - u⁻¹ x Y + 1` over `R[x]`, of which `M` is a root. -/
def symmPoly (u : Rˣ) : R[X][X] :=
  X ^ 2 - Polynomial.C (Polynomial.C ((u⁻¹ : Rˣ) : R) * X) * X + 1

/-- The polynomial `symmPoly u` is monic. -/
theorem symmPoly_monic [Nontrivial R] (u : Rˣ) : (symmPoly u).Monic := by
  unfold symmPoly
  monicity!

/-- The polynomial `symmPoly u` has degree `2`. -/
theorem degree_symmPoly [Nontrivial R] (u : Rˣ) : (symmPoly u).degree = 2 := by
  unfold symmPoly
  compute_degree!

/-- In `R[x][Y] / (Y² - u⁻¹ x Y + 1)` the class of `Y` is invertible, with inverse
`u⁻¹ x - Y`. -/
theorem root_mul_sub (u : Rˣ) :
    AdjoinRoot.root (symmPoly u) *
      (AdjoinRoot.of (symmPoly u) (Polynomial.C ((u⁻¹ : Rˣ) : R) * X) -
        AdjoinRoot.root (symmPoly u)) = 1 := by
  have h : Polynomial.eval₂ (AdjoinRoot.of (symmPoly u)) (AdjoinRoot.root (symmPoly u))
      (X ^ 2 - Polynomial.C (Polynomial.C ((u⁻¹ : Rˣ) : R) * X) * X + 1) = 0 :=
    AdjoinRoot.eval₂_root (symmPoly u)
  rw [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_one] at h
  linear_combination -h

/-- The class of `Y` in `R[x][Y] / (Y² - u⁻¹ x Y + 1)`, as a unit. -/
def rootUnit (u : Rˣ) : (AdjoinRoot (symmPoly u))ˣ :=
  Units.mkOfMulEqOne _ _ (root_mul_sub u)

/-- The ring homomorphism `R[M, M⁻¹] → R[x][Y] / (Y² - u⁻¹ x Y + 1)` with `M ↦ Y`. -/
def toAdjoinRoot (u : Rˣ) : R[T;T⁻¹] →+* AdjoinRoot (symmPoly u) :=
  eval₂ ((AdjoinRoot.of (symmPoly u)).comp Polynomial.C) (rootUnit u)

/-- The homomorphism `toAdjoinRoot u` sends the variable `M` of the Laurent polynomials to the
adjoined root of `symmPoly u`. -/
theorem toAdjoinRoot_T_one (u : Rˣ) : toAdjoinRoot u (T 1) = AdjoinRoot.root (symmPoly u) := by
  simp [toAdjoinRoot, eval₂_T, rootUnit]

/-- The homomorphism `symmHom u` followed by `toAdjoinRoot u` is the inclusion of the polynomial
ring into the ring with the root of `symmPoly u` adjoined. -/
theorem toAdjoinRoot_symmHom (u : Rˣ) (p : R[X]) :
    toAdjoinRoot u (symmHom u p) = AdjoinRoot.of (symmPoly u) p := by
  have h : (toAdjoinRoot u).comp (symmHom u) = AdjoinRoot.of (symmPoly u) := by
    refine Polynomial.ringHom_ext (fun r => ?_) ?_
    · simp [symmHom_C, toAdjoinRoot, eval₂_C]
    · have h1 : toAdjoinRoot u (T (-1)) =
          AdjoinRoot.of (symmPoly u) (Polynomial.C ((u⁻¹ : Rˣ) : R) * X) -
            AdjoinRoot.root (symmPoly u) := by
        rw [toAdjoinRoot, eval₂_T, zpow_neg_one]
        rfl
      have h2 : toAdjoinRoot u (C (u : R)) = AdjoinRoot.of (symmPoly u) (Polynomial.C (u : R)) := by
        simp [toAdjoinRoot, eval₂_C]
      rw [RingHom.comp_apply, symmHom_X, map_mul, map_add, toAdjoinRoot_T_one, h1, h2,
        add_sub_cancel, ← map_mul, ← mul_assoc, ← Polynomial.C_mul, Units.mul_inv, Polynomial.C_1,
        one_mul]
  exact congrArg (fun f : R[X] →+* AdjoinRoot (symmPoly u) => f p) h

/-- If `a + b M = 0` with `a` and `b` in the image of `symmHom u`, then `a = b = 0`. -/
theorem eq_zero_of_symmHom_add_mul_T [Nontrivial R] (u : Rˣ) {a b : R[X]}
    (h : symmHom u a + symmHom u b * T 1 = 0) : a = 0 ∧ b = 0 := by
  have h1 := congrArg (toAdjoinRoot u) h
  rw [map_add, map_mul, toAdjoinRoot_symmHom, toAdjoinRoot_symmHom, toAdjoinRoot_T_one,
    map_zero] at h1
  have h2 : AdjoinRoot.mk (symmPoly u) (Polynomial.C b * X + Polynomial.C a) = 0 := by
    rw [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    linear_combination h1
  have h3 : (Polynomial.C b * X + Polynomial.C a : R[X][X]) = 0 := by
    by_contra h0
    refine AdjoinRoot.mk_ne_zero_of_degree_lt (symmPoly_monic u) h0 ?_ h2
    rw [degree_symmPoly]
    exact lt_of_le_of_lt (Polynomial.degree_linear_le (a := b) (b := a)) (by norm_num)
  have ha : a = 0 := by
    have h4 := congrArg (fun q : R[X][X] => q.coeff 0) h3
    simpa using h4
  have hb : b = 0 := by
    have h4 := congrArg (fun q : R[X][X] => q.coeff 1) h3
    simpa using h4
  exact ⟨ha, hb⟩

/-- The homomorphism `x ↦ u (M + M⁻¹)` is injective. -/
theorem symmHom_injective [Nontrivial R] (u : Rˣ) : Function.Injective (symmHom u) := by
  refine (injective_iff_map_eq_zero _).mpr fun a ha => ?_
  refine (eq_zero_of_symmHom_add_mul_T u (a := a) (b := 0) ?_).1
  rw [ha, map_zero, zero_mul, add_zero]

/-- Every Laurent polynomial is `a + b M` with `a` and `b` in the image of `symmHom u`. -/
theorem exists_symmHom_add_mul_T (u : Rˣ) (f : R[T;T⁻¹]) :
    ∃ a b : R[X], f = symmHom u a + symmHom u b * T 1 := by
  -- the powers of `M` with natural exponents
  have hnat : ∀ n : ℕ, (∃ a b : R[X], (T n : R[T;T⁻¹]) = symmHom u a + symmHom u b * T 1) ∧
      ∃ a b : R[X], (T (n + 1 : ℕ) : R[T;T⁻¹]) = symmHom u a + symmHom u b * T 1 := by
    intro n
    induction n with
    | zero =>
      refine ⟨⟨1, 0, ?_⟩, ⟨0, 1, ?_⟩⟩
      · simp
      · simp
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      obtain ⟨⟨a, b, hab⟩, ⟨c, d, hcd⟩⟩ := ih
      refine ⟨Polynomial.C ((u⁻¹ : Rˣ) : R) * X * c - a,
        Polynomial.C ((u⁻¹ : Rˣ) : R) * X * d - b, ?_⟩
      have h1 : (T ((n + 1 + 1 : ℕ) : ℤ) : R[T;T⁻¹]) =
          (T 1 + T (-1)) * T ((n + 1 : ℕ) : ℤ) - T (n : ℤ) := by
        rw [add_mul, ← T_add, ← T_add]
        have e1 : (1 : ℤ) + ((n + 1 : ℕ) : ℤ) = ((n + 1 + 1 : ℕ) : ℤ) := by push_cast; ring
        have e2 : (-1 : ℤ) + ((n + 1 : ℕ) : ℤ) = (n : ℤ) := by push_cast; ring
        rw [e1, e2]
        ring
      have h2 : (T 1 + T (-1) : R[T;T⁻¹]) = symmHom u (Polynomial.C ((u⁻¹ : Rˣ) : R) * X) := by
        rw [T_neg_one_eq u]
        ring
      rw [h1, hab, hcd, h2, map_sub, map_sub, map_mul _ _ c, map_mul _ _ d]
      ring
  -- the powers of `M` with negative exponents, by the involution
  have hneg : ∀ n : ℕ, ∃ a b : R[X], (T (-(n : ℤ)) : R[T;T⁻¹]) =
      symmHom u a + symmHom u b * T 1 := by
    intro n
    obtain ⟨a, b, hab⟩ := (hnat n).1
    refine ⟨a + Polynomial.C ((u⁻¹ : Rˣ) : R) * X * b, -b, ?_⟩
    have h1 := congrArg invert hab
    rw [invert_T, map_add, map_mul, invert_symmHom, invert_symmHom, invert_T, T_neg_one_eq u] at h1
    rw [h1, map_add, map_mul _ _ b, map_neg]
    ring
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, b, rfl⟩ := hp
    obtain ⟨c, d, rfl⟩ := hq
    exact ⟨a + c, b + d, by simp only [map_add]; ring⟩
  | C_mul_T n r =>
    obtain ⟨a, b, hab⟩ : ∃ a b : R[X], (T n : R[T;T⁻¹]) = symmHom u a + symmHom u b * T 1 := by
      obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
      · exact (hnat m).1
      · exact hneg m
    refine ⟨Polynomial.C r * a, Polynomial.C r * b, ?_⟩
    rw [hab]
    simp only [map_mul, symmHom_C]
    ring

/-- Every Laurent polynomial is `a + b M` for unique `a` and `b` in the image of `symmHom u`:
the ring `R[M, M⁻¹]` is the direct sum of the image and of `M` times the image. -/
theorem existsUnique_symmHom_add_mul_T [Nontrivial R] (u : Rˣ) (f : R[T;T⁻¹]) :
    ∃! ab : R[X] × R[X], f = symmHom u ab.1 + symmHom u ab.2 * T 1 := by
  obtain ⟨a, b, hab⟩ := exists_symmHom_add_mul_T u f
  refine ⟨(a, b), hab, ?_⟩
  rintro ⟨c, d⟩ hcd
  have h : symmHom u (c - a) + symmHom u (d - b) * T 1 = 0 := by
    simp only [map_sub]
    linear_combination hab - hcd
  obtain ⟨h1, h2⟩ := eq_zero_of_symmHom_add_mul_T u h
  rw [sub_eq_zero.mp h1, sub_eq_zero.mp h2]

/-- The image of `symmHom u` is the ring of the Laurent polynomials fixed by the involution
`M ↦ M⁻¹`. -/
theorem range_symmHom [Nontrivial R] (u : Rˣ) :
    Set.range (symmHom u) = {f : R[T;T⁻¹] | invert f = f} := by
  ext f
  constructor
  · rintro ⟨p, rfl⟩
    exact invert_symmHom u p
  · intro hf
    obtain ⟨a, b, rfl⟩ := exists_symmHom_add_mul_T u f
    have hf' : invert (symmHom u a + symmHom u b * T 1) = symmHom u a + symmHom u b * T 1 := hf
    rw [map_add, map_mul, invert_symmHom, invert_symmHom, invert_T, T_neg_one_eq u] at hf'
    have h : symmHom u (Polynomial.C ((u⁻¹ : Rˣ) : R) * X * b) + symmHom u (-b - b) * T 1 = 0 := by
      rw [map_mul _ _ b, map_sub, map_neg]
      linear_combination hf'
    obtain ⟨h1, -⟩ := eq_zero_of_symmHom_add_mul_T u h
    have hb : b = 0 := by
      have h2 : X * b = 0 := by
        have h3 : Polynomial.C (u : R) * (Polynomial.C ((u⁻¹ : Rˣ) : R) * X * b) = 0 := by
          rw [h1, mul_zero]
        rwa [← mul_assoc, ← mul_assoc, ← Polynomial.C_mul, Units.mul_inv, Polynomial.C_1,
          one_mul] at h3
      exact (Polynomial.monic_X.mul_right_eq_zero_iff).mp h2
    exact ⟨a, by rw [hb]; simp⟩

/-- With the module structure given by `symmHom u`, the Laurent polynomials are a free module
over the polynomials: `1` and `M` form a basis. -/
theorem free_symmHom [Nontrivial R] (u : Rˣ) :
    @Module.Free R[X] R[T;T⁻¹] _ _ (symmHom u).toAlgebra.toModule := by
  let _ : Algebra R[X] R[T;T⁻¹] := (symmHom u).toAlgebra
  let _ : Module R[X] R[T;T⁻¹] := (symmHom u).toAlgebra.toModule
  have hsmul : ∀ (p : R[X]) (f : R[T;T⁻¹]), p • f = symmHom u p * f := fun p f => rfl
  have hli : LinearIndependent R[X] ![(1 : R[T;T⁻¹]), T 1] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hsmul, mul_one] at hg
    obtain ⟨h0, h1⟩ := eq_zero_of_symmHom_add_mul_T u hg
    intro i
    fin_cases i
    · exact h0
    · exact h1
  have hsp : ⊤ ≤ Submodule.span R[X] (Set.range ![(1 : R[T;T⁻¹]), T 1]) := by
    intro f _
    obtain ⟨a, b, rfl⟩ := exists_symmHom_add_mul_T u f
    refine add_mem ?_ ?_
    · have h1 : symmHom u a = a • (1 : R[T;T⁻¹]) := by rw [hsmul, mul_one]
      rw [h1]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    · have h1 : symmHom u b * T 1 = b • (T 1 : R[T;T⁻¹]) := (hsmul _ _).symm
      rw [h1]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
  exact Module.Free.of_basis (Module.Basis.mk hli hsp)

/-- With the module structure given by `symmHom u`, the Laurent polynomials are flat over the
polynomials. -/
theorem flat_symmHom [Nontrivial R] (u : Rˣ) :
    @Module.Flat R[X] R[T;T⁻¹] _ _ (symmHom u).toAlgebra.toModule := by
  let _ : Module R[X] R[T;T⁻¹] := (symmHom u).toAlgebra.toModule
  have : Module.Free R[X] R[T;T⁻¹] := free_symmHom u
  exact Module.Flat.of_free

end LaurentPolynomial

/-- If `B` is flat over `A` along the ring homomorphism `φ` and `C` is a flat `B`-algebra, then
`C` is flat over `A` along the composite homomorphism. -/
theorem Module.Flat.comp_toAlgebra {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    [Algebra B C] [Module.Flat B C] (φ : A →+* B)
    (hφ : @Module.Flat A B _ _ φ.toAlgebra.toModule) :
    @Module.Flat A C _ _ ((algebraMap B C).comp φ).toAlgebra.toModule := by
  let _ : Algebra A B := φ.toAlgebra
  let _ : Algebra A C := ((algebraMap B C).comp φ).toAlgebra
  have : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Module.Flat.trans A B C
