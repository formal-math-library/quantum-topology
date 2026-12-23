import Canon.FieldTheory.QuasiAlgClosed
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.Norm.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

open NNReal

namespace QuasiAlgClosedSanity

section NormForm

variable {k L ι : Type*} [Field k] [Field L] [Algebra k L] [Fintype ι] [DecidableEq ι]
  (b : Module.Basis ι k L)

/-- Characterisation: the norm form evaluated at `(x_1, …, x_n) ∈ k^n` is the field norm
`N_{L/k}(x_1 e_1 + ⋯ + x_n e_n)`.
Catalogue: nt-def-norm-form. -/
theorem eval_normForm (x : ι → k) :
    MvPolynomial.eval x (Algebra.normForm b) = Algebra.norm k (∑ i, x i • b i) := by
  rw [Algebra.norm_eq_matrix_det b, Algebra.normForm, RingHom.map_det]
  congr 1
  ext j l
  simp [RingHom.mapMatrix_apply, Matrix.sum_apply, map_sum]

/-- Characterisation: the norm form is a form of degree `n = [L : k]`.
Catalogue: nt-def-norm-form. -/
theorem isHomogeneous_normForm : (Algebra.normForm b).IsHomogeneous (Fintype.card ι) := by
  have hE : ∀ j l, ((∑ i, (MvPolynomial.X i : MvPolynomial ι k) •
      (Algebra.leftMulMatrix b (b i)).map (MvPolynomial.C : k →+* MvPolynomial ι k)) j l
        ).IsHomogeneous 1 := by
    intro j l
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    exact MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => by
      simpa only [add_zero] using
        (MvPolynomial.isHomogeneous_X (R := k) i).mul (MvPolynomial.isHomogeneous_C (σ := ι) _)
  rw [Algebra.normForm, Matrix.det_apply']
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun p _ => ?_
  have h0 : ((Equiv.Perm.sign p : ℤ) : MvPolynomial ι k).IsHomogeneous 0 := by
    rw [← map_intCast (MvPolynomial.C : k →+* MvPolynomial ι k)]
    exact MvPolynomial.isHomogeneous_C _ _
  have := h0.mul (MvPolynomial.IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun i _ => hE (p i) i)
  simpa only [zero_add, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] using this

/-- Characterisation: a norm form of a finite field extension is normic (the source's remark
after Definition 1.2.4).
Catalogue: nt-def-norm-form. -/
theorem isNormic_normForm : (Algebra.normForm b).IsNormic where
  isHomogeneous := isHomogeneous_normForm b
  ne_zero h := by
    have := eval_normForm b (b.repr 1)
    rw [h, map_zero, b.sum_repr, map_one] at this
    exact zero_ne_one this
  eq_zero_of_eval_eq_zero x hx := by
    have := Module.Free.of_basis b
    have := Module.Finite.of_basis b
    rw [eval_normForm, Algebra.norm_eq_zero_iff] at hx
    exact funext fun i => Fintype.linearIndependent_iff.mp b.linearIndependent x hx i

end NormForm

/-- Instance: `x² + y²` is normic over `ℝ` (degree `2` in `2` variables, no real zero but `0`); it
is the norm form of `ℂ/ℝ` in the basis `1, i`.
Catalogue: nt-def-normic-form. -/
theorem isNormic_sq_add_sq :
    (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℝ).IsNormic where
  isHomogeneous := by
    rw [Fintype.card_fin]
    exact (MvPolynomial.isHomogeneous_X_pow (R := ℝ) 0 2).add
      (MvPolynomial.isHomogeneous_X_pow (R := ℝ) 1 2)
  ne_zero h := by
    have := congrArg (MvPolynomial.eval (fun _ => (1 : ℝ))) h
    norm_num at this
  eq_zero_of_eval_eq_zero x hx := by
    simp only [map_add, map_pow, MvPolynomial.eval_X] at hx
    have h0 : x 0 = 0 :=
      pow_eq_zero_iff two_ne_zero |>.mp (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])
    have h1 : x 1 = 0 :=
      pow_eq_zero_iff two_ne_zero |>.mp (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])
    funext i
    fin_cases i <;> simp [h0, h1]

/-- Non-instance: `x² + y² + z²` over `ℝ` has only the trivial zero but degree `2 ≠ 3`, so it is not
normic.
Catalogue: nt-def-normic-form. -/
theorem not_isNormic_sum_sq_three :
    ¬ (∑ i, MvPolynomial.X i ^ 2 : MvPolynomial (Fin 3) ℝ).IsNormic := fun h => by
  have h2 : (∑ i, MvPolynomial.X i ^ 2 : MvPolynomial (Fin 3) ℝ).IsHomogeneous 2 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => MvPolynomial.isHomogeneous_X_pow (R := ℝ) i 2
  have := h2.inj_right h.isHomogeneous h.ne_zero
  simp at this

/-- Non-instance: `xy` has degree `2` in `2` variables but the nontrivial zero `(1, 0)`.
Catalogue: nt-def-normic-form. -/
theorem not_isNormic_X_mul_X :
    ¬ (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ).IsNormic := fun h => by
  have := h.eq_zero_of_eval_eq_zero ![1, 0] (by simp)
  simpa using congrFun this 0

/-- Degenerate: the zero polynomial in zero variables is not normic (its degree is not `0`).
Catalogue: nt-def-normic-form. -/
theorem not_isNormic_zero_fin_zero (k : Type*) [Field k] :
    ¬ (0 : MvPolynomial (Fin 0) k).IsNormic := fun h => h.ne_zero rfl

section BlockComp

variable {R ι κ : Type*} [CommSemiring R]

/-- Characterisation: `f(g|⋯|g)` evaluated at `(z_{(i,j)})` is `f` evaluated at the values of `g`
on the blocks `(z_{(i,j)})_j`.
Catalogue: nt-con-substitution-construction-f-g-g-g-on-homogeneous-forms. -/
theorem eval_blockComp (f : MvPolynomial ι R) (g : MvPolynomial κ R) (z : ι × κ → R) :
    MvPolynomial.eval z (f.blockComp g) =
      MvPolynomial.eval (fun i => MvPolynomial.eval (fun j => z (i, j)) g) f := by
  have h : ∀ i, MvPolynomial.eval (fun j => z (i, j)) g =
      MvPolynomial.aeval z (MvPolynomial.rename (fun j => (i, j)) g) := fun i => by
    rw [MvPolynomial.aeval_rename]; rfl
  simp only [h]
  exact MvPolynomial.aeval_bind₁ z _ f

/-- Characterisation: if `f` is a form of degree `d` and `g` one of degree `e`, then `f(g|⋯|g)` is
a form of degree `de`.
Catalogue: nt-con-substitution-construction-f-g-g-g-on-homogeneous-forms. -/
theorem isHomogeneous_blockComp {f : MvPolynomial ι R} {g : MvPolynomial κ R} {d e : ℕ}
    (hf : f.IsHomogeneous d) (hg : g.IsHomogeneous e) : (f.blockComp g).IsHomogeneous (d * e) := by
  rw [mul_comm, MvPolynomial.blockComp, ← MvPolynomial.aeval_eq_bind₁]
  exact hf.aeval _ fun _ => hg.rename_isHomogeneous

end BlockComp

private theorem eval_const_ne_zero {k ι : Type*} [Field k] [Fintype ι] {f : MvPolynomial ι k}
    (hf : f.IsNormic) {c : k} (hc : c ≠ 0) : MvPolynomial.eval (fun _ => c) f ≠ 0 := by
  cases isEmpty_or_nonempty ι with
  | inl hι =>
    have h0 : f.totalDegree = 0 := by
      have := hf.isHomogeneous.totalDegree_le
      rwa [Fintype.card_eq_zero, Nat.le_zero] at this
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h0
    rw [h0, MvPolynomial.eval_C]
    intro h
    exact hf.ne_zero (by rw [h0, h, map_zero])
  | inr hι =>
    intro h
    obtain ⟨i⟩ := hι
    exact hc (congrFun (hf.eq_zero_of_eval_eq_zero _ h) i)

/-- Characterisation: if `f` and `g` are normic, so is `f(g|⋯|g)` (Poonen, §1.2.1).
Catalogue: nt-con-substitution-construction-f-g-g-g-on-homogeneous-forms. -/
theorem isNormic_blockComp {k ι κ : Type*} [Field k] [Fintype ι] [Fintype κ]
    {f : MvPolynomial ι k} {g : MvPolynomial κ k} (hf : f.IsNormic) (hg : g.IsNormic) :
    (f.blockComp g).IsNormic where
  isHomogeneous := by
    rw [Fintype.card_prod]
    exact isHomogeneous_blockComp hf.isHomogeneous hg.isHomogeneous
  ne_zero h := by
    have := congrArg (MvPolynomial.eval (fun _ => (1 : k))) h
    rw [eval_blockComp, map_zero] at this
    exact eval_const_ne_zero hf (eval_const_ne_zero hg one_ne_zero) this
  eq_zero_of_eval_eq_zero z hz := by
    rw [eval_blockComp] at hz
    have h1 := hf.eq_zero_of_eval_eq_zero _ hz
    ext ⟨i, j⟩
    exact congrFun (hg.eq_zero_of_eval_eq_zero (fun j => z (i, j)) (congrFun h1 i)) j

/-- An algebraically closed field is `C_0`: a form of positive degree in `n ≥ 2` variables
has a nontrivial zero.
Catalogue: nt-def-c-r-field. -/
theorem isCr_zero_of_isAlgClosed (k : Type*) [Field k] [IsAlgClosed k] : IsCr 0 k := by
  intro n d f hd hf hn
  rw [NNReal.coe_zero, Real.rpow_zero] at hn
  have hn1 : 1 < n := by exact_mod_cast hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 0 < m := by omega
  obtain ⟨c, hc⟩ : ∃ c, c = MvPolynomial.coeff 0 ((MvPolynomial.finSuccEquiv k m f).coeff d) :=
    ⟨_, rfl⟩
  have hFd : (MvPolynomial.finSuccEquiv k m f).coeff d = MvPolynomial.C c := by
    have h0 : ((MvPolynomial.finSuccEquiv k m f).coeff d).IsHomogeneous 0 :=
      hf.finSuccEquiv_coeff_isHomogeneous d 0 (add_zero d)
    rw [hc]
    exact MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp h0.totalDegree_le)
  by_cases hc0 : c = 0
  · refine ⟨(Fin.cons (1 : k) (0 : Fin m → k) : Fin (m + 1) → k),
      fun h => by simpa using congrFun h 0, ?_⟩
    rw [MvPolynomial.eval_eq_eval_mv_eval']
    have hP : Polynomial.map (MvPolynomial.eval (0 : Fin m → k)) (MvPolynomial.finSuccEquiv k m f)
        = Polynomial.C c * Polynomial.X ^ d := by
      ext i
      rw [Polynomial.coeff_map, Polynomial.coeff_C_mul_X_pow]
      split_ifs with hi
      · subst hi; rw [hFd, MvPolynomial.eval_C]
      · rcases lt_or_gt_of_ne hi with hlt | hgt
        · have hi' : ((MvPolynomial.finSuccEquiv k m f).coeff i).IsHomogeneous (d - i) :=
            hf.finSuccEquiv_coeff_isHomogeneous i (d - i) (by omega)
          rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
          exact hi'.coeff_eq_zero (by rw [map_zero]; omega)
        · have : (MvPolynomial.finSuccEquiv k m f).coeff i = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by
              rw [MvPolynomial.natDegree_finSuccEquiv]
              exact lt_of_le_of_lt ((MvPolynomial.degreeOf_le_totalDegree f 0).trans
                hf.totalDegree_le) hgt)
          rw [this, map_zero]
    rw [hP]
    simp [hc0]
  · have hPd : (Polynomial.map (MvPolynomial.eval (fun _ : Fin m => (1 : k)))
        (MvPolynomial.finSuccEquiv k m f)).coeff d = c := by
      rw [Polynomial.coeff_map, hFd, MvPolynomial.eval_C]
    have hPdeg : (Polynomial.map (MvPolynomial.eval (fun _ : Fin m => (1 : k)))
        (MvPolynomial.finSuccEquiv k m f)).degree ≠ 0 := by
      intro h0
      have h1 := Polynomial.coeff_eq_zero_of_natDegree_lt
        (by rw [Polynomial.natDegree_eq_of_degree_eq_some h0]; exact hd)
      exact hc0 (hPd.symm.trans h1)
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root _ hPdeg
    refine ⟨(Fin.cons t (fun _ => (1 : k)) : Fin (m + 1) → k),
      fun h => one_ne_zero (by
        simpa only [Fin.cons_succ, Pi.zero_apply] using congrFun h (Fin.succ ⟨0, hm⟩)), ?_⟩
    rw [MvPolynomial.eval_eq_eval_mv_eval']
    exact ht

/-- Non-instance: `ℝ` is not `C_r` for any `r` (a sum of `n > 2^r` squares has no nontrivial real
zero).
Catalogue: nt-def-c-r-field. -/
theorem not_isCr_real (r : ℝ≥0) : ¬ IsCr r ℝ := by
  intro h
  obtain ⟨x, hx, hx0⟩ := h (⌊(2 : ℝ) ^ (r : ℝ)⌋₊ + 1) 2 (∑ i, MvPolynomial.X i ^ 2) two_pos
    (MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => MvPolynomial.isHomogeneous_X_pow (R := ℝ) i 2)
    (by push_cast; exact Nat.lt_floor_add_one _)
  apply hx
  simp only [map_sum, map_pow, MvPolynomial.eval_X] at hx0
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (x i)).mp hx0
  funext i
  exact (pow_eq_zero_iff two_ne_zero).mp (this i (Finset.mem_univ i))

/-- A `C_r^0` field is `C_r` (take `s = 1`).
Catalogue: nt-def-c-r-0-field. -/
theorem isCr_of_isCrZero {r : ℝ≥0} {k : Type*} [Field k] (h : IsCrZero r k) : IsCr r k := by
  intro n d f hd hf hn
  obtain ⟨x, hx, hx0⟩ :=
    h 1 n (fun _ => d) (fun _ => f) (fun _ => hd) (fun _ => hf) (by simpa using hn)
  exact ⟨x, hx, hx0 0⟩

/-- Characterisation (Chevalley's theorem): a finite field is `C_1^0`; forms of positive degrees
`d_i` in `n > ∑ d_i` variables have a nontrivial common zero.
Catalogue: nt-def-c-r-0-field. -/
theorem isCrZero_one_of_finite (K : Type*) [Field K] [Fintype K] : IsCrZero 1 K := by
  classical
  intro s n d f hd hf hn
  obtain ⟨p, hp⟩ := CharP.exists K
  have hpr : p.Prime := CharP.char_is_prime K p
  simp only [NNReal.coe_one, Real.rpow_one] at hn
  have hsum : ∑ i, d i < n := by exact_mod_cast hn
  have hdeg : ∑ i, (f i).totalDegree < Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    exact lt_of_le_of_lt (Finset.sum_le_sum fun i _ => (hf i).totalDegree_le) hsum
  have hdvd := char_dvd_card_solutions_of_fintype_sum_lt p hdeg
  have h0 : ∀ i, MvPolynomial.eval (0 : Fin n → K) (f i) = 0 := fun i => by
    rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
    exact (hf i).coeff_eq_zero (by rw [map_zero]; exact (hd i).ne)
  have hpos : 0 < Fintype.card { x : Fin n → K // ∀ i, MvPolynomial.eval x (f i) = 0 } :=
    Fintype.card_pos_iff.mpr ⟨⟨0, h0⟩⟩
  have hle : p ≤ Fintype.card { x : Fin n → K // ∀ i, MvPolynomial.eval x (f i) = 0 } :=
    Nat.le_of_dvd hpos (by convert hdvd)
  obtain ⟨⟨x, hx⟩, hne⟩ :=
    Fintype.exists_ne_of_one_lt_card (lt_of_lt_of_le hpr.one_lt hle) ⟨0, h0⟩
  exact ⟨x, fun h => hne (Subtype.ext h), hx⟩

/-- An algebraically closed field is quasi-algebraically closed: it is `C_0`
(`isCr_zero_of_isAlgClosed`), and for `n > d > 0` we have `d ^ 0 = 1 < n`.
Catalogue: nt-def-quasi-algebraically-closed-field. -/
theorem isQuasiAlgClosed_of_isAlgClosed (k : Type*) [Field k] [IsAlgClosed k] :
    IsQuasiAlgClosed k :=
  ⟨fun n d f hd hf hn => isCr_zero_of_isAlgClosed k n d f hd hf (by
    rw [NNReal.coe_zero, Real.rpow_zero]; exact_mod_cast (by omega : 1 < n))⟩

/-- Agreement: quasi-algebraically closed (Milne) is `C_1` (Poonen).
Catalogue: nt-def-quasi-algebraically-closed-field. -/
theorem isQuasiAlgClosed_iff_isCr_one (k : Type*) [Field k] : IsQuasiAlgClosed k ↔ IsCr 1 k := by
  constructor
  · intro h n d f hd hf hn
    rw [NNReal.coe_one, Real.rpow_one] at hn
    exact h.1 n d f hd hf (by exact_mod_cast hn)
  · intro h
    exact ⟨fun n d f hd hf hn => h n d f hd hf (by
      rw [NNReal.coe_one, Real.rpow_one]; exact_mod_cast hn)⟩

/-- Instance (Chevalley): a finite field is quasi-algebraically closed.
Catalogue: nt-def-quasi-algebraically-closed-field. -/
theorem isQuasiAlgClosed_of_finite (K : Type*) [Field K] [Fintype K] : IsQuasiAlgClosed K :=
  (isQuasiAlgClosed_iff_isCr_one K).mpr (isCr_of_isCrZero (isCrZero_one_of_finite K))

/-- Instance (Chevalley): the finite field `𝔽_3 = ZMod 3` is quasi-algebraically closed.
Catalogue: nt-def-quasi-algebraically-closed-field. -/
theorem isQuasiAlgClosed_zmod_three : IsQuasiAlgClosed (ZMod 3) :=
  isQuasiAlgClosed_of_finite (ZMod 3)

/-- Non-instance: `ℝ` is not quasi-algebraically closed (`x² + y² + z²`).
Catalogue: nt-def-quasi-algebraically-closed-field. -/
theorem not_isQuasiAlgClosed_real : ¬ IsQuasiAlgClosed ℝ := fun h =>
  not_isCr_real 1 ((isQuasiAlgClosed_iff_isCr_one ℝ).mp h)

end QuasiAlgClosedSanity
