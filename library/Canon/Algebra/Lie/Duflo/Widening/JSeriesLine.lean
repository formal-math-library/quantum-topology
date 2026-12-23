/-
The series `j` of a Lie algebra along a line: support for the tests of `LieAlgebra.jSeries`.
-/
import Canon.Algebra.Lie.Duflo
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Basis

/-!
# The series `j` along a line

`LieAlgebra.jSeries b` is a power series in the coordinates of a basis `b`. Substituting
`x i * T` for the `i`-th coordinate restricts it to the line through the point with coordinates
`x`, and gives a power series in the one variable `T`. This file proves that

* along the line through a vector `y` the series is the determinant of the matrix of power series
  `∑ (ad y) ^ (2 n) T ^ (2 n) / (2 ^ (2 n) (2 n + 1)!)`, written in the matrix of `ad y`
  (`subst_line_jSeries`);
* two bases give the same series along each line (`subst_line_jSeries_eq`), and a power series
  over an infinite field is determined by its restrictions to lines (`eq_of_subst_line_eq`);
* on three-space with the cross product, a metrized Lie algebra, the series along the third axis
  is `(sin (T / 2) / (T / 2)) ^ 2` (`CrossAlgebra.subst_line_jSeries_basis`).
-/

namespace LieAlgebra.JSeriesLine

open Module

variable {K L ι : Type*} [Field K] [LieRing L] [LieAlgebra K L] [Fintype ι] [DecidableEq ι]

/-- The substitution that restricts a power series in the coordinates to the line through the
point with coordinates `x`: the `i`-th coordinate becomes `x i * T`. -/
noncomputable def line (x : ι → K) (i : ι) : PowerSeries K := PowerSeries.C (x i) * PowerSeries.X

omit [DecidableEq ι] in
/-- The restriction to a line is a substitution of power series without constant term. -/
theorem hasSubst_line (x : ι → K) : MvPowerSeries.HasSubst (line x) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by
    have h : PowerSeries.constantCoeff (PowerSeries.C (x i) * PowerSeries.X) = 0 := by
      rw [map_mul, PowerSeries.constantCoeff_X, mul_zero]
    exact h

omit [Fintype ι] [DecidableEq ι] in
/-- Along a line a monomial of the coordinates becomes its value at the point times the power of
`T` of its degree. -/
theorem prod_line (x : ι → K) (d : ι →₀ ℕ) :
    (d.prod fun s e => line x s ^ e) =
      PowerSeries.C (d.prod fun s e => x s ^ e) * PowerSeries.X ^ d.degree := by
  simp only [line, mul_pow, Finsupp.prod, Finset.prod_mul_distrib, ← map_pow, ← map_prod,
    Finset.prod_pow_eq_pow_sum]
  rfl

omit [DecidableEq ι] in
/-- Along the line through `x`, the part of a power series given in degree `n` by a homogeneous
polynomial `p` contributes the value of `p` at `x` to the coefficient of `Tⁿ`. -/
theorem coeff_subst_line (x : ι → K) (F : MvPowerSeries ι K) (n : ℕ) (p : MvPolynomial ι K)
    (hp : p.IsHomogeneous n) (c : K)
    (hF : ∀ d : ι →₀ ℕ, d.degree = n → MvPowerSeries.coeff d F = c * p.coeff d) :
    PowerSeries.coeff n (MvPowerSeries.subst (line x) F) = c * MvPolynomial.eval x p := by
  have hdeg : ∀ d : ι →₀ ℕ, p.coeff d ≠ 0 → d.degree = n := fun d hd => by
    have h1 := hp hd
    rw [Finsupp.degree_eq_weight_one]
    exact h1
  rw [PowerSeries.coeff, MvPowerSeries.coeff_subst (hasSubst_line x),
    finsum_eq_sum_of_support_subset (s := p.support), MvPolynomial.eval_eq, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun d hd => ?_
    have hd' : d.degree = n := hdeg d (MvPolynomial.mem_support_iff.1 hd)
    rw [prod_line, hF d hd', ← PowerSeries.coeff, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
      if_pos hd'.symm, mul_one, smul_eq_mul, mul_assoc]
    rfl
  · intro d hd
    rw [Function.mem_support] at hd
    rw [Finset.mem_coe, MvPolynomial.mem_support_iff]
    intro h0
    apply hd
    rw [prod_line, ← PowerSeries.coeff, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    by_cases hdn : n = d.degree
    · rw [hF d hdn.symm, h0, mul_zero, zero_smul]
    · rw [if_neg hdn, mul_zero, smul_zero]


/-- The entries of the `n`-th power of the matrix of `ad` at the generic point are homogeneous
polynomials of degree `n` in the coordinates. -/
theorem isHomogeneous_adMatrix_pow (b : Basis ι K L) (n : ℕ) (k l : ι) :
    (((Matrix.of fun k l => ∑ i, MvPolynomial.X i * MvPolynomial.C (structureConstants b i l k) :
      Matrix ι ι (MvPolynomial ι K)) ^ n) k l).IsHomogeneous n := by
  induction n generalizing k l with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs
    · exact MvPolynomial.isHomogeneous_one ι K
    · exact MvPolynomial.isHomogeneous_zero ι K 0
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => (ih k j).mul ?_
    rw [Matrix.of_apply]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
    simpa using (MvPolynomial.isHomogeneous_X K i).mul
      (MvPolynomial.isHomogeneous_C ι (structureConstants b i l j))

/-- At the coordinates of `y` the matrix of `ad` at the generic point is the matrix of `ad y`. -/
theorem map_eval_adMatrix (b : Basis ι K L) (y : L) :
    (Matrix.of fun k l => ∑ i, MvPolynomial.X i * MvPolynomial.C (structureConstants b i l k) :
      Matrix ι ι (MvPolynomial ι K)).map (MvPolynomial.eval (b.repr y)) =
      LinearMap.toMatrix b b (ad K L y : Module.End K L) := by
  ext k l
  rw [Matrix.map_apply, Matrix.of_apply, map_sum, LinearMap.toMatrix_apply, ad_apply]
  conv_rhs => rw [← b.sum_repr y, sum_lie, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, smul_lie, map_smul, Finsupp.smul_apply,
    smul_eq_mul]
  rfl


/-- **The series `j` along a line.** Substituting `x i * T` for the coordinate `X i`, with `x` the
coordinates of `y`, turns `j` into the determinant of the matrix of power series
`∑ (ad y) ^ (2 n) T ^ (2 n) / (2 ^ (2 n) (2 n + 1)!)`, that is
`j (T y) = det (sinh (T ad y / 2) / (T ad y / 2))`, computed in the matrix of `ad y`. -/
theorem subst_line_jSeries [CharZero K] (b : Basis ι K L) (y : L) :
    MvPowerSeries.subst (line (b.repr y)) (jSeries b) =
      Matrix.det (Matrix.of fun k l => PowerSeries.mk fun n =>
        (if Even n then ((2 : K) ^ n * (n + 1).factorial)⁻¹ else 0) *
          ((LinearMap.toMatrix b b (ad K L y : Module.End K L)) ^ n) k l) := by
  dsimp only [jSeries]
  set A : Matrix ι ι (MvPolynomial ι K) := Matrix.of fun k l =>
    ∑ i, MvPolynomial.X i * MvPolynomial.C (structureConstants b i l k) with hAdef
  set E : Matrix ι ι (MvPowerSeries ι K) := Matrix.of fun k l α =>
    (if Even α.degree then ((2 : K) ^ α.degree * (α.degree + 1).factorial)⁻¹ else 0) *
      MvPolynomial.coeff α ((A ^ α.degree) k l) with hEdef
  have hE : ∀ k l α, MvPowerSeries.coeff α (E k l) =
      (if Even α.degree then ((2 : K) ^ α.degree * (α.degree + 1).factorial)⁻¹ else 0) *
        MvPolynomial.coeff α ((A ^ α.degree) k l) := fun _ _ _ => rfl
  have ha := hasSubst_line (K := K) (b.repr y)
  have hpow : ∀ (n : ℕ) (k l : ι), MvPolynomial.eval (b.repr y) ((A ^ n) k l) =
      ((LinearMap.toMatrix b b (ad K L y : Module.End K L)) ^ n) k l := fun n k l => by
    have h := congrFun (congrFun (map_pow (MvPolynomial.eval ⇑(b.repr y)).mapMatrix A n) k) l
    rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      map_eval_adMatrix b y] at h
    exact h
  rw [← MvPowerSeries.substAlgHom_apply ha, ← AlgHom.coe_toRingHom, RingHom.map_det]
  congr 1
  ext k l n
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, AlgHom.coe_toRingHom,
    MvPowerSeries.substAlgHom_apply ha, Matrix.of_apply, PowerSeries.coeff_mk,
    coeff_subst_line (b.repr y) (E k l) n ((A ^ n) k l) (isHomogeneous_adMatrix_pow b n k l) _
      (fun d hd => by rw [hE, hd]), hpow]

omit [LieRing L] [LieAlgebra K L] [DecidableEq ι] in
/-- Conjugate matrices give series of matrices with the same determinant. -/
theorem det_series_conj [DecidableEq ι] (c : ℕ → K) (M Q R : Matrix ι ι K) (hQR : Q * R = 1) :
    Matrix.det (Matrix.of fun k l => PowerSeries.mk fun n => c n * ((Q * M * R) ^ n) k l) =
      Matrix.det (Matrix.of fun k l => PowerSeries.mk fun n => c n * (M ^ n) k l) := by
  have hRQ : R * Q = 1 := mul_eq_one_comm.1 hQR
  have hpow : ∀ n : ℕ, (Q * M * R) ^ n = Q * M ^ n * R := fun n => by
    induction n with
    | zero => rw [pow_zero, pow_zero, Matrix.mul_one, hQR]
    | succ n ih =>
      rw [pow_succ, ih, pow_succ]
      calc Q * M ^ n * R * (Q * M * R) = Q * M ^ n * (R * Q) * M * R := by
            simp only [Matrix.mul_assoc]
        _ = Q * (M ^ n * M) * R := by rw [hRQ, Matrix.mul_one, Matrix.mul_assoc Q]
  have hC : (PowerSeries.C (R := K)).mapMatrix Q * (PowerSeries.C (R := K)).mapMatrix R = 1 := by
    rw [← map_mul, hQR, map_one]
  have hC' : (PowerSeries.C (R := K)).mapMatrix R * (PowerSeries.C (R := K)).mapMatrix Q = 1 := by
    rw [← map_mul, hRQ, map_one]
  rw [← Matrix.det_conj_of_mul_eq_one (N := Matrix.of fun k l => PowerSeries.mk fun n =>
    c n * (M ^ n) k l) hC hC']
  congr 1
  ext k l n
  simp only [Matrix.of_apply, PowerSeries.coeff_mk, hpow, Matrix.mul_apply,
    RingHom.mapMatrix_apply, Matrix.map_apply, map_sum, PowerSeries.coeff_mul_C,
    PowerSeries.coeff_C_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **The series `j` does not depend on the basis.** Along the line through a vector `y`, the
series of two bases, each restricted through the coordinates of `y` in its own basis, agree. -/
theorem subst_line_jSeries_eq [CharZero K] (b b' : Basis ι K L) (y : L) :
    MvPowerSeries.subst (line (b.repr y)) (jSeries b) =
      MvPowerSeries.subst (line (b'.repr y)) (jSeries b') := by
  rw [subst_line_jSeries, subst_line_jSeries,
    ← basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix b' b b' b
      (ad K L y : Module.End K L)]
  exact (det_series_conj _ _ _ _ (b'.toMatrix_mul_toMatrix_flip b)).symm

omit [LieRing L] [LieAlgebra K L] [DecidableEq ι] in
/-- A power series in finitely many variables over an infinite field is determined by its
restrictions to the lines through the origin. -/
theorem eq_of_subst_line_eq [Infinite K] (F G : MvPowerSeries ι K)
    (h : ∀ x : ι → K, MvPowerSeries.subst (line x) F = MvPowerSeries.subst (line x) G) :
    F = G := by
  classical
  ext d
  set n := d.degree with hn
  set S : Finset (ι →₀ ℕ) := (Finsupp.finite_of_degree_eq (σ := ι) n).toFinset with hS
  have hmem : ∀ e : ι →₀ ℕ, e ∈ S ↔ e.degree = n := fun e => by
    rw [hS, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have key : ∀ H : MvPowerSeries ι K, ∀ x : ι → K,
      PowerSeries.coeff n (MvPowerSeries.subst (line x) H) =
        1 * MvPolynomial.eval x (∑ e ∈ S, MvPolynomial.monomial e (MvPowerSeries.coeff e H)) := by
    intro H x
    refine coeff_subst_line x H n _ ?_ 1 fun e he => ?_
    · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun e he => ?_
      have := MvPolynomial.isHomogeneous_monomial (R := K) (MvPowerSeries.coeff e H)
        ((hmem e).1 he)
      exact this
    · rw [one_mul, MvPolynomial.coeff_sum, Finset.sum_eq_single e]
      · rw [MvPolynomial.coeff_monomial, if_pos rfl]
      · intro e' _ hne
        rw [MvPolynomial.coeff_monomial, if_neg hne]
      · intro hnot
        exact absurd ((hmem e).2 he) hnot
  have hp : (∑ e ∈ S, MvPolynomial.monomial e (MvPowerSeries.coeff e F)) =
      ∑ e ∈ S, MvPolynomial.monomial e (MvPowerSeries.coeff e G) :=
    MvPolynomial.funext fun x => by
      have h1 := key F x
      rw [h x, key G x, one_mul, one_mul] at h1
      exact h1.symm
  have hc := congrArg (MvPolynomial.coeff d) hp
  rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_sum, Finset.sum_eq_single d,
    Finset.sum_eq_single d] at hc
  · rwa [MvPolynomial.coeff_monomial, if_pos rfl, MvPolynomial.coeff_monomial, if_pos rfl] at hc
  · intro e _ hne
    rw [MvPolynomial.coeff_monomial, if_neg hne]
  · intro hnot
    exact absurd ((hmem d).2 rfl) hnot
  · intro e _ hne
    rw [MvPolynomial.coeff_monomial, if_neg hne]
  · intro hnot
    exact absurd ((hmem d).2 rfl) hnot

omit [LieRing L] [LieAlgebra K L] [Fintype ι] in
/-- Along a coordinate axis the restriction reads off the coefficients of the pure powers. -/
theorem coeff_subst_line_single [Fintype ι] (i : ι) (F : MvPowerSeries ι K) (n : ℕ) :
    PowerSeries.coeff n (MvPowerSeries.subst (line (Pi.single i (1 : K))) F) =
      MvPowerSeries.coeff (Finsupp.single i n) F := by
  rw [PowerSeries.coeff, MvPowerSeries.coeff_subst (hasSubst_line _),
    finsum_eq_single _ (Finsupp.single i n)]
  · rw [prod_line, ← PowerSeries.coeff, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
      Finsupp.degree_single, if_pos rfl, mul_one, smul_eq_mul, Finsupp.prod_single_index (by simp),
      Pi.single_eq_same, one_pow, mul_one]
  · intro d hd
    rw [prod_line, ← PowerSeries.coeff, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    by_cases hdn : n = d.degree
    · obtain ⟨s, hsi, hs⟩ : ∃ s, s ≠ i ∧ d s ≠ 0 := by
        by_contra hcon
        push Not at hcon
        have hd' : d = Finsupp.single i (d i) := by
          ext s
          by_cases hsi : s = i
          · subst hsi
            simp
          · rw [hcon s hsi, Finsupp.single_eq_of_ne hsi]
        apply hd
        rw [hd', Finsupp.degree_single] at hdn
        rw [hd', hdn]
      have hz : (d.prod fun s e => (Pi.single i (1 : K) : ι → K) s ^ e) = 0 := by
        rw [Finsupp.prod]
        refine Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hs) ?_
        rw [Pi.single_eq_of_ne hsi, zero_pow hs]
      rw [hz, zero_mul, smul_zero]
    · rw [if_neg hdn, mul_zero, smul_zero]

/-- The vectors of three-space with the cross product as bracket: the Lie algebra of the
rotations. -/
def CrossAlgebra (K : Type*) : Type _ := Fin 3 → K

namespace CrossAlgebra

open Matrix

variable {K : Type*} [Field K]

instance : AddCommGroup (CrossAlgebra K) := inferInstanceAs (AddCommGroup (Fin 3 → K))

instance : Module K (CrossAlgebra K) := inferInstanceAs (Module K (Fin 3 → K))

instance : LieRing (CrossAlgebra K) :=
  { (inferInstance : AddCommGroup (CrossAlgebra K)) with
    bracket := fun u v => (u : Fin 3 → K) ⨯₃ v
    add_lie := LinearMap.map_add₂ crossProduct
    lie_add := fun u => LinearMap.map_add (crossProduct u)
    lie_self := cross_self
    leibniz_lie := leibniz_cross }

instance : LieAlgebra K (CrossAlgebra K) :=
  { (inferInstance : Module K (CrossAlgebra K)) with
    lie_smul := fun t u v => map_smul (crossProduct u) t v }

/-- The bracket is the cross product. -/
theorem lie_def (u v : CrossAlgebra K) : ⁅u, v⁆ = (u : Fin 3 → K) ⨯₃ v := rfl

/-- The standard basis of three-space. -/
noncomputable def basis (K : Type*) [Field K] : Basis (Fin 3) K (CrossAlgebra K) :=
  Pi.basisFun K (Fin 3)

/-- The `i`-th vector of the standard basis. -/
theorem basis_apply (i : Fin 3) : basis K i = (Pi.single i 1 : Fin 3 → K) :=
  Pi.basisFun_apply K (Fin 3) i

/-- The coordinates of a vector in the standard basis are its entries. -/
theorem basis_repr (y : CrossAlgebra K) : ⇑((basis K).repr y) = y :=
  funext fun i => Pi.basisFun_repr K (Fin 3) y i

/-- The dot product is a non-degenerate invariant symmetric form on the cross-product algebra,
which is thus metrized. -/
theorem exists_metric :
    ∃ B : LinearMap.BilinForm K (CrossAlgebra K),
      B.Nondegenerate ∧ B.IsSymm ∧ B.lieInvariant (CrossAlgebra K) := by
  refine ⟨dotProductBilin K K, ?_, ?_, ?_⟩
  · exact ⟨fun x h => dotProduct_eq_zero x h,
      fun y h => dotProduct_eq_zero y fun w => (dotProduct_comm _ _).trans (h w)⟩
  · exact ⟨fun u v => dotProduct_comm (u : Fin 3 → K) v⟩
  · have key : ∀ a b c : Fin 3 → K, (a ⨯₃ b) ⬝ᵥ c = -(b ⬝ᵥ (a ⨯₃ c)) := fun a b c => by
      rw [dotProduct_comm, triple_product_permutation, ← cross_anticomm c a, dotProduct_neg,
        triple_product_permutation, neg_neg]
    exact fun x y z => key x y z

/-- The matrix of `ad e₃` in the standard basis: the rotation generator about the third axis. -/
theorem toMatrix_ad :
    LinearMap.toMatrix (basis K) (basis K) (ad K (CrossAlgebra K) (basis K 2) :
      Module.End K (CrossAlgebra K)) = !![0, -1, 0; 1, 0, 0; 0, 0, 0] := by
  ext k l
  rw [LinearMap.toMatrix_apply, ad_apply, basis_repr, lie_def, basis_apply, basis_apply,
    cross_apply]
  fin_cases k <;> fin_cases l <;> simp

/-- The powers of the rotation generator: its square is minus the projection on the plane of
rotation, so its even powers are that projection up to sign. -/
theorem rotation_pow_even (m : ℕ) :
    (!![0, -1, 0; 1, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) K) ^ (2 * (m + 1)) =
      (-1 : K) ^ (m + 1) • !![1, 0, 0; 0, 1, 0; 0, 0, 0] := by
  have h2 : (!![0, -1, 0; 1, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) K) ^ 2 =
      (-1 : K) • !![1, 0, 0; 0, 1, 0; 0, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pow_two, Matrix.mul_apply, Fin.sum_univ_three]
  have hD : (!![1, 0, 0; 0, 1, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) K) *
      !![1, 0, 0; 0, 1, 0; 0, 0, 0] = !![1, 0, 0; 0, 1, 0; 0, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  induction m with
  | zero => simpa using h2
  | succ m ih =>
    rw [show 2 * (m + 1 + 1) = 2 * (m + 1) + 2 by ring, pow_add, ih, h2, Matrix.smul_mul,
      Matrix.mul_smul, hD, smul_smul, pow_succ (-1 : K) (m + 1)]

/-- **The value of `j` on the cross-product algebra.** Along the third axis
`j (T e₃) = (sin (T / 2) / (T / 2)) ^ 2`: the rotation generator `ad e₃` has the eigenvalues
`0`, `i` and `-i`. -/
theorem subst_line_jSeries_basis [CharZero K] :
    MvPowerSeries.subst (line (Pi.single (2 : Fin 3) (1 : K))) (jSeries (basis K)) =
      (PowerSeries.mk fun n =>
        if Even n then (-1 : K) ^ (n / 2) * ((2 : K) ^ n * (n + 1).factorial)⁻¹ else 0) ^ 2 := by
  have h := subst_line_jSeries (basis K) (basis K 2)
  rw [basis_repr, toMatrix_ad, basis_apply] at h
  rw [h]
  have hS : (Matrix.of fun k l => PowerSeries.mk fun n =>
      (if Even n then ((2 : K) ^ n * (n + 1).factorial)⁻¹ else 0) *
        ((!![0, -1, 0; 1, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) K) ^ n) k l) =
      Matrix.diagonal ![PowerSeries.mk fun n =>
          if Even n then (-1 : K) ^ (n / 2) * ((2 : K) ^ n * (n + 1).factorial)⁻¹ else 0,
        PowerSeries.mk fun n =>
          if Even n then (-1 : K) ^ (n / 2) * ((2 : K) ^ n * (n + 1).factorial)⁻¹ else 0,
        1] := by
    ext k l n
    rw [Matrix.of_apply, PowerSeries.coeff_mk]
    by_cases hn : Even n
    · obtain ⟨m, rfl⟩ := hn
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · fin_cases k <;> fin_cases l <;> simp [PowerSeries.coeff_one]
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
        have hpow := rotation_pow_even (K := K) m
        rw [show m + 1 + (m + 1) = 2 * (m + 1) by ring, hpow]
        fin_cases k <;> fin_cases l <;>
          simp [PowerSeries.coeff_one, PowerSeries.coeff_mk] <;> ring
    · have hn0 : n ≠ 0 := fun h0 => hn (h0 ▸ Even.zero)
      rw [if_neg hn, zero_mul]
      fin_cases k <;> fin_cases l <;>
        simp [PowerSeries.coeff_one, PowerSeries.coeff_mk, hn, hn0]
  rw [hS, Matrix.det_diagonal, Fin.prod_univ_three]
  simp [pow_two]

/-- On the cross-product algebra `j (x) = 1 - |x|² / 12 + |x|⁴ / 360 - ⋯`: the coefficients of
the square and of the fourth power of the third coordinate. -/
theorem coeff_jSeries_basis [CharZero K] :
    MvPowerSeries.coeff (Finsupp.single (2 : Fin 3) 2) (jSeries (basis K)) = -1 / 12 ∧
      MvPowerSeries.coeff (Finsupp.single (2 : Fin 3) 4) (jSeries (basis K)) = 1 / 360 := by
  refine ⟨?_, ?_⟩
  · rw [← coeff_subst_line_single, subst_line_jSeries_basis, pow_two, PowerSeries.coeff_mul]
    simp [Finset.Nat.antidiagonal_succ, PowerSeries.coeff_mk, Nat.factorial]
    norm_num
  · rw [← coeff_subst_line_single, subst_line_jSeries_basis, pow_two, PowerSeries.coeff_mul]
    simp [Finset.Nat.antidiagonal_succ, PowerSeries.coeff_mk, Nat.factorial]
    rw [if_pos (by decide)]
    norm_num

end CrossAlgebra

end LieAlgebra.JSeriesLine
