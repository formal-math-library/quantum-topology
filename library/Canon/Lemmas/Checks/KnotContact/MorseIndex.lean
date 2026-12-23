/-
The degree of a Reeb chord is a Morse index.
-/
import Canon.Lemmas.Analysis.SecondDerivativeApply
import Canon.Lemmas.KnotContact.OvalChords
import Canon.Lemmas.Manifold.Morse

/-!
# The degree of a Reeb chord as a Morse index

The degree of a Reeb chord of the unit conormal lift of a knot is read from the determinant and the
trace of a matrix of order two. At a nondegenerate chord it is the Morse index of the squared
distance on pairs of points of the knot, in the sense of `Manifold.morseIndexB`.

## Main results

* `Checks.ReebChordIndex.sigNeg_eq`: the number of negative squares of a form in two variables.
* `Checks.ReebChordIndex.isNondegenerateCriticalPoint_iff`: nondegenerate chords are nondegenerate
  critical points.
* `Checks.ReebChordIndex.degree_eq_morseIndex`: the degree is the Morse index.
-/

open Module QuadraticMap
open scoped Manifold ContDiff Matrix RealInnerProductSpace

noncomputable section

namespace Checks.ReebChordIndex

open KnotContact

/-- A form in two variables with negative determinant takes a negative value. -/
theorem exists_neg {p q r : ℝ} (h : p * r - q ^ 2 < 0) :
    ∃ a b : ℝ, p * a ^ 2 + 2 * q * a * b + r * b ^ 2 < 0 := by
  rcases lt_trichotomy p 0 with hp | rfl | hp
  · exact ⟨1, 0, by linarith⟩
  · have hq : q ≠ 0 := by
      rintro rfl
      simp at h
    refine ⟨-(r + 1) / (2 * q), 1, ?_⟩
    have e : 2 * q * (-(r + 1) / (2 * q)) = -(r + 1) := by field_simp
    linarith
  · exact ⟨-q, p, by nlinarith [mul_neg_of_pos_of_neg hp h]⟩

/-- The number of negative squares of a nondegenerate form in two variables is read from its
determinant and its trace. -/
theorem sigNeg_eq {Q : QuadraticForm ℝ (ℝ × ℝ)} {p q r : ℝ}
    (hQ : ∀ a b : ℝ, Q (a, b) = p * a ^ 2 + 2 * q * a * b + r * b ^ 2) (h : p * r - q ^ 2 ≠ 0) :
    sigNeg Q = if p * r - q ^ 2 < 0 then 1 else if p + r < 0 then 2 else 0 := by
  rcases h.lt_or_gt with h | h
  · rw [if_pos h]
    refine le_antisymm ?_ ?_
    · obtain ⟨W, hW, hneg⟩ := exists_finrank_eq_sigNeg_and_negDef Q
      by_contra h2
      have hT : W = ⊤ := Submodule.eq_top_of_finrank_eq
        (le_antisymm W.finrank_le (by rw [hW, finrank_prod, finrank_self]; omega))
      obtain ⟨a, b, hab⟩ := exists_neg (p := -p) (q := -q) (r := -r) (by linarith)
      have h0 : (a, b) ≠ (0 : ℝ × ℝ) := fun e => by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        simp at hab
      have h3 := hneg ⟨(a, b), hT ▸ Submodule.mem_top⟩ fun e => h0 (congrArg Subtype.val e)
      simp only [restrict_apply, neg_apply, hQ] at h3
      linarith
    · obtain ⟨a, b, hab⟩ := exists_neg h
      have h0 : (a, b) ≠ (0 : ℝ × ℝ) := fun e => by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        simp at hab
      have hneg : ((-Q).restrict (Submodule.span ℝ {(a, b)})).PosDef := fun ⟨w, hw⟩ hne => by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
        have hc : c ≠ 0 := fun e => hne (Subtype.ext (by simp [e]))
        have h1 : Q (c • (a, b)) = c * c * Q (a, b) := QuadraticMap.map_smul Q c (a, b)
        rw [restrict_apply, neg_apply, h1, hQ]
        nlinarith [mul_pos_of_neg_of_neg hab (neg_neg_of_pos (mul_self_pos.2 hc))]
      simpa [finrank_span_singleton h0] using le_sigNeg_of_negDef Q hneg
  · have hp : p ≠ 0 := by
      rintro rfl
      nlinarith [sq_nonneg q]
    have key (a b : ℝ) : p * (p * a ^ 2 + 2 * q * a * b + r * b ^ 2) =
        (p * a + q * b) ^ 2 + (p * r - q ^ 2) * b ^ 2 := by ring
    have hpr : 0 < p * r := by nlinarith [sq_nonneg q]
    rw [if_neg h.not_gt]
    rcases hp.lt_or_gt with hp | hp
    · rw [if_pos (by nlinarith), Manifold.sigNeg_eq_finrank_of_neg, finrank_prod, finrank_self]
      rintro ⟨a, b⟩ hab
      rw [hQ]
      by_contra hn
      have h1 := mul_nonpos_of_nonpos_of_nonneg hp.le (not_lt.1 hn)
      rw [key] at h1
      have h2 := mul_nonneg h.le (sq_nonneg b)
      have h3 : b = 0 := by
        by_contra hb
        nlinarith [sq_nonneg (p * a + q * b), mul_pos h (pow_pos (abs_pos.2 hb) 2), sq_abs b]
      have h4 : a = 0 := by
        subst h3
        by_contra ha
        nlinarith [mul_self_pos.2 (mul_ne_zero hp.ne ha)]
      exact hab (by rw [h3, h4]; rfl)
    · rw [if_neg (by nlinarith), Manifold.sigNeg_eq_zero_of_nonneg]
      rintro ⟨a, b⟩
      rw [hQ]
      refine le_of_mul_le_mul_left ?_ hp
      rw [mul_zero, key]
      nlinarith [mul_nonneg h.le (sq_nonneg b), sq_nonneg (p * a + q * b)]

/-- Half the squared distance of two points of the knot. -/
def halfSqDist (K : SpaceKnot) (x : ℝ × ℝ) : ℝ :=
  ‖K 0 x.1 - K 0 x.2‖ ^ 2 / 2

section Derivatives

variable (K : SpaceKnot) (x v w : ℝ × ℝ)

/-- Half the squared distance is a smooth function on pairs of parameters. -/
theorem contDiff_halfSqDist : ContDiff ℝ ∞ (halfSqDist K) :=
  have h := ((K.contDiff 0).comp contDiff_fst).sub ((K.contDiff 0).comp contDiff_snd)
  (h.norm_sq ℝ).div_const 2

/-- The affine function `r ↦ m + r c` has the derivative `c`. -/
theorem hasDerivAt_line (m c r : ℝ) : HasDerivAt (fun r : ℝ => m + r * c) c r := by
  simpa using ((hasDerivAt_id r).mul_const c).const_add m

/-- The derivative at time `0` of the difference of two points that move along the knot with the
velocities `v.1` and `v.2`. -/
theorem hasDerivAt_sub :
    HasDerivAt (fun r : ℝ => K 0 (x.1 + r * v.1) - K 0 (x.2 + r * v.2))
      (v.1 • deriv (K 0) x.1 - v.2 • deriv (K 0) x.2) 0 := by
  have hK (u : ℝ) : HasDerivAt (K 0) (deriv (K 0) u) u :=
    ((K.contDiff 0).differentiable (by simp) u).hasDerivAt
  have h : HasDerivAt (fun r : ℝ => K 0 (x.1 + r * v.1) - K 0 (x.2 + r * v.2))
      (v.1 • deriv (K 0) (x.1 + 0 * v.1) - v.2 • deriv (K 0) (x.2 + 0 * v.2)) 0 :=
    ((hK _).scomp 0 (hasDerivAt_line x.1 v.1 0)).sub ((hK _).scomp 0 (hasDerivAt_line x.2 v.2 0))
  simpa only [zero_mul, add_zero] using h

/-- The differential of half the squared distance is the inner product of the chord with the
difference of the velocities of its ends. -/
theorem fderiv_halfSqDist : fderiv ℝ (halfSqDist K) x v =
    ⟪K 0 x.1 - K 0 x.2, v.1 • deriv (K 0) x.1 - v.2 • deriv (K 0) x.2⟫ := by
  have h1 := ((contDiff_halfSqDist K).differentiable (by simp)
    (x.1 + 0 * v.1, x.2 + 0 * v.2)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_line x.1 v.1 0).prodMk (hasDerivAt_line x.2 v.2 0))
  have h2 := h1.unique ((hasDerivAt_sub K x v).norm_sq.div_const 2)
  simp only [zero_mul, add_zero] at h2
  exact h2.trans (by ring)

/-- The second derivative of half the squared distance. -/
theorem fderiv_fderiv_halfSqDist : fderiv ℝ (fderiv ℝ (halfSqDist K)) x v w =
    ⟪K 0 x.1 - K 0 x.2,
        w.1 • v.1 • deriv (deriv (K 0)) x.1 - w.2 • v.2 • deriv (deriv (K 0)) x.2⟫ +
      ⟪v.1 • deriv (K 0) x.1 - v.2 • deriv (K 0) x.2,
        w.1 • deriv (K 0) x.1 - w.2 • deriv (K 0) x.2⟫ := by
  have hK' (u : ℝ) : HasDerivAt (deriv (K 0)) (deriv (deriv (K 0)) u) u :=
    ((contDiff_infty_iff_deriv.1 (K.contDiff 0)).2.differentiable (by simp) u).hasDerivAt
  have h1 := SecondDerivative.hasDerivAt_fderiv_apply (s := 0) (contDiff_halfSqDist K).contDiffAt
    ((hasDerivAt_line x.1 v.1 0).prodMk (hasDerivAt_line x.2 v.2 0)) (hasDerivAt_const 0 w)
  have h2 : HasDerivAt (fun r : ℝ => w.1 • deriv (K 0) (x.1 + r * v.1) -
      w.2 • deriv (K 0) (x.2 + r * v.2)) (w.1 • v.1 • deriv (deriv (K 0)) (x.1 + 0 * v.1) -
        w.2 • v.2 • deriv (deriv (K 0)) (x.2 + 0 * v.2)) 0 :=
    (((hK' _).scomp 0 (hasDerivAt_line x.1 v.1 0)).const_smul w.1).sub
      (((hK' _).scomp 0 (hasDerivAt_line x.2 v.2 0)).const_smul w.2)
  have h3 := h1.unique (((hasDerivAt_sub K x v).inner ℝ h2).congr_of_eventuallyEq
    (.of_forall fun r => fderiv_halfSqDist K _ w))
  simpa only [zero_mul, add_zero, map_zero] using h3

end Derivatives

variable {K : SpaceKnot}

/-- A covector of the lift is normal to the knot at every parameter of its point. -/
theorem inner_deriv_eq_zero {x : Phase} (hx : x ∈ unitConormal K) {s : ℝ} (hs : K 0 s = x.1) :
    ⟪x.2, deriv (K 0) s⟫ = 0 := by
  obtain ⟨s', hs', -, h⟩ := hx
  rw [← h, ← (deriv_parameter K s).1, hs, ← hs', (deriv_parameter K s').1]

variable (c : ReebChord K) {s t : ℝ}

/-- The matrix of a chord is that of the second derivative. -/
theorem fderiv_fderiv_eq (hs : K 0 s = c.start.1) (ht : K 0 t = c.finish.1) (v w : Fin 2 → ℝ) :
    fderiv ℝ (fderiv ℝ (halfSqDist K)) (s, t) (v 0, v 1) (w 0, w 1) = v ⬝ᵥ c.hessian *ᵥ w := by
  have h : c.hessian = !![⟪deriv (K 0) s, deriv (K 0) s⟫ + ⟪K 0 s - K 0 t, deriv (deriv (K 0)) s⟫,
      -⟪deriv (K 0) s, deriv (K 0) t⟫; -⟪deriv (K 0) s, deriv (K 0) t⟫,
      ⟪deriv (K 0) t, deriv (K 0) t⟫ - ⟪K 0 s - K 0 t, deriv (deriv (K 0)) t⟫] := by
    rw [ReebChord.hessian, ← hs, ← ht, (deriv_parameter K s).1, (deriv_parameter K s).2,
      (deriv_parameter K t).1, (deriv_parameter K t).2]
  rw [fderiv_fderiv_halfSqDist, h]
  simp only [Matrix.vec2_dotProduct, Matrix.mulVec, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm (deriv (K 0) t) (deriv (K 0) s)]
  ring

/-- A chord is nondegenerate exactly when its ends are a nondegenerate critical point of half the
squared distance. -/
theorem isNondegenerateCriticalPoint_iff (hs : K 0 s = c.start.1) (ht : K 0 t = c.finish.1) :
    Manifold.IsNondegenerateCriticalPointB 𝓘(ℝ, ℝ × ℝ) (halfSqDist K) (s, t) ↔
      c.hessian.det ≠ 0 := by
  have h0 : fderiv ℝ (halfSqDist K) (s, t) = 0 := ContinuousLinearMap.ext fun v => by
    have h1 : K 0 s - K 0 t = -c.length • c.start.2 := by
      rw [hs, ht, ReebChord.finish, reebFlow, neg_smul, sub_add_cancel_left]
    rw [fderiv_halfSqDist, h1, real_inner_smul_left, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, inner_deriv_eq_zero c.start_mem hs,
      show ⟪c.start.2, deriv (K 0) t⟫ = 0 from inner_deriv_eq_zero c.finish_mem ht]
    simp
  rw [Manifold.isNondegenerateCriticalPoint_iff_fderiv, and_iff_right
    ⟨(contDiff_halfSqDist K).differentiable (by simp) _, h0⟩]
  constructor
  · intro h hdet
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
    obtain ⟨w, hw⟩ := h (v 0, v 1) fun e => hv (funext fun i => by
      fin_cases i
      exacts [congrArg Prod.fst e, congrArg Prod.snd e])
    refine hw ((fderiv_fderiv_eq c hs ht v ![w.1, w.2]).trans ?_)
    rw [Matrix.dotProduct_mulVec, hv0, zero_dotProduct]
  · intro hdet u hu
    have hv : ![u.1, u.2] ᵥ* c.hessian ≠ 0 := fun h => hdet (Matrix.exists_vecMul_eq_zero_iff.1
      ⟨![u.1, u.2], fun e => hu (Prod.ext (congrFun e 0) (congrFun e 1)), h⟩)
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
    refine ⟨((Pi.single j 1 : Fin 2 → ℝ) 0, (Pi.single j 1 : Fin 2 → ℝ) 1), fun h => hj ?_⟩
    have h1 := (fderiv_fderiv_eq c hs ht ![u.1, u.2] (Pi.single j 1)).symm.trans h
    rwa [Matrix.dotProduct_mulVec, dotProduct_single_one] at h1

/-- **The degree of a Reeb chord.** At a nondegenerate chord the degree is the Morse index of half
the squared distance at the parameters of its ends. -/
theorem degree_eq_morseIndex (hc : c.hessian.det ≠ 0) (hs : K 0 s = c.start.1)
    (ht : K 0 t = c.finish.1) :
    c.degree = Manifold.morseIndexB 𝓘(ℝ, ℝ × ℝ) (halfSqDist K) (s, t) := by
  have h10 : c.hessian 1 0 = c.hessian 0 1 := rfl
  have hd : c.hessian.det = c.hessian 0 0 * c.hessian 1 1 - c.hessian 0 1 ^ 2 := by
    rw [Matrix.det_fin_two, h10, pow_two]
  rw [Manifold.morseIndex_eq_sigNeg_fderiv, sigNeg_eq (fun a b => ?_) (hd ▸ hc), ReebChord.degree,
    hd, Matrix.trace_fin_two]
  refine (fderiv_fderiv_eq c hs ht ![a, b] ![a, b]).trans ?_
  simp only [Matrix.vec2_dotProduct, Matrix.mulVec, Matrix.cons_val_zero, Matrix.cons_val_one, h10]
  ring

end Checks.ReebChordIndex
