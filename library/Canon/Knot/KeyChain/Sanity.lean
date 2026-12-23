/-
Tests for the key chain link.
-/
import Canon.Knot.KeyChain
import Canon.Knot.IntFramed.Sanity
import Canon.Knot.LinkingNumber.Sanity
import Canon.Knot.SurgerySignature
import Canon.Lemmas.Inertia.Basic
import Canon.Lemmas.Knot.LinkingDeterminant

/-!
# Tests of the key chain

* The components: the unit circle and meridian circles through explicit points.
* The linking number of each key with the unknot is `1`, and that of two keys is `0`.
* Without keys it is the unknot.
* As surgery data, with the framings `b` of the unknot and `e i` of the keys: the linking matrix,
  its determinant, which up to sign is the order of the first homology group of the surgered
  manifold, and the signature.
-/

noncomputable section

namespace Knot.KeyChainSanity

open scoped Manifold ContDiff

open HopfChainWitness

/-- The component `0` is the plane unit circle. -/
theorem keyChain_zero (n : ℕ) (t : ℝ) : keyChain n 0 t = unknotCurve t := rfl

/-- The first key starts at `(3/2, 0, 0)` and passes a quarter period later below the unknot. -/
theorem keyChain_one_apply (n : ℕ) :
    keyChain (n + 1) 1 0 = !₂[3 / 2, 0, 0] ∧
      keyChain (n + 1) 1 (Real.pi / 2) = !₂[1, 0, -1 / 2] := by
  have h : ∀ t, keyChain (n + 1) 1 t =
      meridian (2 * Real.pi * ((0 : Fin (n + 1)) : ℕ) / (n + 1 : ℕ)) (1 / 2) (-t) := fun t => rfl
  constructor <;> rw [h] <;> ext i <;> fin_cases i <;> simp [meridian] <;> norm_num

/-- The keys stand at equally spaced angles: with two keys the second one starts at
`(-3/2, 0, 0)`. -/
theorem keyChain_two_apply : keyChain 2 2 0 = !₂[-(3 / 2), 0, 0] := by
  have h : keyChain 2 2 0 = meridian (2 * Real.pi * ((1 : Fin 2) : ℕ) / (2 : ℕ)) (1 / 2) (-0) := rfl
  rw [h]
  ext i
  fin_cases i
  · simp [meridian]; norm_num
  · simp [meridian]
  · simp [meridian]

/-- The unknot and one key of a key chain are, with the key reversed, a pair isotopic to the Hopf
link. -/
theorem sublink_eq_reorient (n : ℕ) (i : Fin n) :
    keyChain n 0 = ((pair (2 * Real.pi * (i : ℕ) / n) (1 / 2) (by norm_num) (by norm_num)).reorient
        ![false, true]) 0 ∧
      keyChain n i.succ = ((pair (2 * Real.pi * (i : ℕ) / n) (1 / 2) (by norm_num)
        (by norm_num)).reorient ![false, true]) 1 := by
  constructor <;> funext t <;> simp [keyChain, keyChainCurve, pair, pairCurve, Link.flip]

/-- Each key has linking number `1` with the unknot. -/
theorem linkingNumber_keyChain_succ (n : ℕ) (i : Fin n) :
    (keyChain n).linkingNumber 0 i.succ = 1 := by
  refine LinkingNumberSanity.linkingNumber_eq_of_linkingIntegral_eq _ (Fin.succ_ne_zero i).symm (m := 1) ?_
  obtain ⟨h0, h1⟩ := sublink_eq_reorient n i
  rw [h0, h1, Link.linkingIntegral_reorient,
    (pair_isotopic_hopfLink _ _ _).linkingIntegral_eq (by decide),
    linkingIntegral_hopfLink (by decide)]
  simp

/-- Two keys have linking number `0`: the disc in the half-plane of one misses the other. -/
theorem linkingNumber_keyChain_keys (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    (keyChain n).linkingNumber i.succ j.succ = 0 := by
  have hne : i.succ ≠ j.succ := fun h => hij (Fin.succ_injective n h)
  refine LinkingNumberSanity.linkingNumber_eq_of_linkingIntegral_eq _ hne (m := 0) ?_
  have hle : (1 : WithTop ℕ∞) ≤ ∞ := ENat.LEInfty.out
  rw [linkingIntegral_eq_zero_of_disc (((keyChain n).contDiff i.succ).of_le hle)
    ((keyChain n).periodic i.succ) (((keyChain n).contDiff j.succ).of_le hle)
    (D := fun w : ℂ => !₂[(1 + 1 / 2 * w.re) * Real.cos (2 * Real.pi * (j : ℕ) / n),
      (1 + 1 / 2 * w.re) * Real.sin (2 * Real.pi * (j : ℕ) / n), -(1 / 2 * w.im)])
    (by fun_prop) ?_ ?_]
  · simp
  · intro t
    show _ = meridian (2 * Real.pi * (j : ℕ) / n) (1 / 2) (-t)
    ext k
    fin_cases k <;> simp [meridian, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  · rintro w hw ⟨s, hs⟩
    obtain ⟨-, hmeet⟩ : True ∧ meridian (2 * Real.pi * (i : ℕ) / n) (1 / 2) (-s) =
        !₂[(1 + 1 / 2 * w.re) * Real.cos (2 * Real.pi * (j : ℕ) / n),
          (1 + 1 / 2 * w.re) * Real.sin (2 * Real.pi * (j : ℕ) / n), -(1 / 2 * w.im)] :=
      ⟨trivial, hs⟩
    have hw1 : -1 ≤ w.re := by
      have h1 := Complex.abs_re_le_norm w
      rw [mem_closedBall_zero_iff] at hw
      linarith [neg_abs_le w.re]
    have h0 := congrArg (fun p => p 0) hmeet
    have h1 := congrArg (fun p => p 1) hmeet
    simp only [meridian] at h0 h1
    simp at h0 h1
    obtain ⟨k, hk⟩ : ∃ k : ℤ, (2 * Real.pi * (i : ℕ) / n) - (2 * Real.pi * (j : ℕ) / n) =
        k * (2 * Real.pi) := by
      have ha : 0 < 1 + 2⁻¹ * Real.cos s := by nlinarith [Real.neg_one_le_cos s]
      have hb : 0 < 1 + 2⁻¹ * w.re := by nlinarith
      have hsq : (1 + 2⁻¹ * Real.cos s) ^ 2 = (1 + 2⁻¹ * w.re) ^ 2 := by
        set θ := 2 * Real.pi * ((i : ℕ) : ℝ) / n
        set φ := 2 * Real.pi * ((j : ℕ) : ℝ) / n
        linear_combination ((1 + 2⁻¹ * Real.cos s) * Real.cos θ + (1 + 2⁻¹ * w.re) * Real.cos φ) * h0 +
          ((1 + 2⁻¹ * Real.cos s) * Real.sin θ + (1 + 2⁻¹ * w.re) * Real.sin φ) * h1 -
          (1 + 2⁻¹ * Real.cos s) ^ 2 * Real.sin_sq_add_cos_sq θ +
          (1 + 2⁻¹ * w.re) ^ 2 * Real.sin_sq_add_cos_sq φ
      rw [(sq_eq_sq₀ ha.le hb.le).1 hsq] at h0 h1
      exact exists_int_sub_eq_of_cos_eq_of_sin_eq (mul_left_cancel₀ hb.ne' h0)
        (mul_left_cancel₀ hb.ne' h1)
    have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
    have hd : ((i : ℕ) : ℝ) - (j : ℕ) = (k : ℝ) * n := by
      field_simp at hk
      nlinarith [Real.pi_pos]
    have hz : ((i : ℕ) : ℤ) - (j : ℕ) = k * n := by exact_mod_cast hd
    have hi : ((i : ℕ) : ℤ) < n := by exact_mod_cast i.isLt
    have hj : ((j : ℕ) : ℤ) < n := by exact_mod_cast j.isLt
    refine hij (Fin.ext ?_)
    rcases lt_trichotomy k 0 with hk0 | rfl | hk0
    · nlinarith
    · omega
    · nlinarith

/-- The key chain without keys is the unknot. -/
theorem keyChain_zero_eq_unknot : keyChain 0 = unknot :=
  Link.ext fun i t => by
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    rfl

section surgery

open Matrix

variable {n : ℕ} (b : ℤ) (e : Fin n → ℤ)

/-- The key chain in the 3-sphere with framing `b` on the unknot and `e i` on the keys has the
linking matrix of a star. -/
theorem linkingMatrix_keyChain :
    (keyChain n).toSphere.linkingMatrix (Fin.cons b e) = Matrix.of (Fin.cons
      (Fin.cons b fun _ => 1) fun i => Fin.cons 1 fun j => if i = j then e i else 0) := by
  ext a c
  refine (IntFramedLink.Sanity.linkingMatrix_toSphere ⟨keyChain n, Fin.cons b e⟩ a c).trans ?_
  cases a using Fin.cases <;> cases c using Fin.cases
  · simp
  · rename_i j
    simp [(Fin.succ_ne_zero j).symm, linkingNumber_keyChain_succ]
  · rename_i i
    simp only [if_neg (Fin.succ_ne_zero i), of_apply, Fin.cons_succ, Fin.cons_zero]
    exact ((keyChain n).linkingNumber_symm i.succ 0).trans (linkingNumber_keyChain_succ n i)
  · rename_i i j
    by_cases h : i = j
    · simp [h]
    · simp [h, linkingNumber_keyChain_keys n h]

/-- Completing the square in the linking matrix of the key chain. -/
theorem linkingMatrix_keyChain_eq_congr (he : ∀ i, e i ≠ 0) :
    ∃ P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, P.det = 1 ∧
      ((keyChain n).toSphere.linkingMatrix (Fin.cons b e)).map (Int.cast : ℤ → ℝ) =
        Pᵀ * diagonal (Fin.cons ((b : ℝ) - ∑ i, 1 / (e i : ℝ)) fun i => (e i : ℝ)) * P := by
  refine ⟨Matrix.of (Fin.cons (Fin.cons 1 0)
    fun i => Fin.cons (1 / (e i : ℝ)) fun j => if i = j then 1 else 0), ?_, ?_⟩
  · rw [det_of_isLowerTriangular _ ?_, Fin.prod_univ_succ]
    · simp
    · intro i j h
      cases i using Fin.cases with
      | zero => cases j using Fin.cases with
        | zero => exact absurd h (lt_irrefl _)
        | succ j => simp
      | succ i => cases j using Fin.cases with
        | zero => exact absurd h (Fin.zero_le _).not_gt
        | succ j =>
          have h' : i < j := Fin.succ_lt_succ_iff.1 (OrderDual.toDual_lt_toDual.1 h)
          simp [h'.ne]
  · have h0 : ∀ i, (e i : ℝ) ≠ 0 := fun i => by exact_mod_cast he i
    rw [linkingMatrix_keyChain]
    ext a c
    simp only [Matrix.map_apply, of_apply, Matrix.mul_apply, transpose_apply, diagonal_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, Fin.sum_univ_succ]
    cases a using Fin.cases <;> cases c using Fin.cases
    · simp [h0]
    · simp [h0]
    · simp [h0]
    · rename_i i j
      by_cases h : i = j <;> simp [h, Ne.symm]

/-- The determinant, up to sign the order of the first homology group of the surgered manifold, is
`(b - ∑ 1 / e i) ∏ e i`. -/
theorem det_linkingMatrix_keyChain (he : ∀ i, e i ≠ 0) :
    (((keyChain n).toSphere.linkingMatrix (Fin.cons b e)).det : ℝ) =
      ((b : ℝ) - ∑ i, 1 / (e i : ℝ)) * ∏ i, (e i : ℝ) := by
  obtain ⟨P, hP, hA⟩ := linkingMatrix_keyChain_eq_congr b e he
  have h := congrArg Matrix.det hA
  rw [det_mul, det_mul, det_transpose, hP, det_diagonal, Fin.prod_univ_succ] at h
  refine ((Int.castRingHom ℝ).map_det _).trans ?_
  simpa using h

/-- With one key of framing `p` on an unknot of framing `b`, surgery gives a lens space with first
homology of order `|b p - 1|`. -/
theorem det_linkingMatrix_keyChain_one (p : ℤ) :
    ((keyChain 1).toSphere.linkingMatrix ![b, p]).det = b * p - 1 := by
  have h := linkingMatrix_keyChain b ![p]
  rw [show (Fin.cons b ![p] : Fin 2 → ℤ) = ![b, p] from rfl] at h
  rw [h, det_fin_two]
  simp

/-- The signature of the framed key chain: the signs of the keys' framings and that of
`b - ∑ 1 / e i`. -/
theorem surgerySignature_keyChain (he : ∀ i, e i ≠ 0) :
    (IntFramedLink.toSphere ⟨keyChain n, Fin.cons b e⟩).surgerySignature =
      ((if 0 < (b : ℝ) - ∑ i, 1 / (e i : ℝ) then 1 else 0) -
          (if (b : ℝ) - ∑ i, 1 / (e i : ℝ) < 0 then 1 else 0)) +
        ∑ i, ((if 0 < e i then 1 else 0) - (if e i < 0 then 1 else 0)) := by
  obtain ⟨P, hP, hA⟩ := linkingMatrix_keyChain_eq_congr b e he
  show (((keyChain n).toSphere.linkingMatrix (Fin.cons b e)).map (Int.cast : ℤ → ℝ)).signature = _
  rw [hA, (isHermitian_diagonal _).signature_congr P (by rw [hP]; exact isUnit_one),
    Matrix.signature, posInertia_diagonal, negInertia_diagonal, Fintype.card_subtype,
    Fintype.card_subtype, Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ,
    Fin.sum_univ_succ]
  push_cast
  simp only [Fin.cons_zero, Fin.cons_succ, Int.cast_pos, Int.cast_lt_zero, Finset.sum_sub_distrib]
  ring

end surgery

end Knot.KeyChainSanity

end
