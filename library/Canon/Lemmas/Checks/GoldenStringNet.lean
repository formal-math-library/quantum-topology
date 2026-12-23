/-
The plaquette operators of the golden string net are the projections to trivial flux.
-/
import Canon.Lemmas.YangLeeNet.Model
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# The flux through a plaquette of the golden string net

Let `s⁴ = s² + 1` and let `d = s²` be the dimension of `τ`.  A `τ` loop fused into the boundary of a
plaquette measures the flux through it: without flux it is multiplication by `d`, and with the flux
`τ` it is multiplication by `-1/d`.  The plaquette operator is the projection to the states of the
first kind along those of the second kind.  In the Fibonacci model, where `s` is real, it is an
orthogonal projection, so that the term `1 - B` of the Hamiltonian is the orthogonal projection to
the states with the flux `τ`.
-/

namespace Checks.GoldenStringNet

open YangLee.StringNet YangLeeNet

variable {L : ℕ} [NeZero L] (p : Param ℂ) (hL : L ≠ 1) (f : ZMod L × ZMod L)
include hL

/-- The plaquette operator is idempotent. -/
theorem isIdempotentElem : IsIdempotentElem (plaquetteOperator p.s f) := by
  rw [plaquetteOperator_eq p hL]
  exact IsIdempotentElem.map (plaquetteMatrix_mul_self p hL hL f) (transport L)

omit [NeZero L] hL in
/-- The number `1 + d²` is not zero. -/
theorem one_add_pow_ne_zero : 1 + p.s ^ 4 ≠ 0 := by
  have := one_add_d_sq_ne_zero p
  rwa [Param.d, ← pow_mul] at this

/-- The plaquette operator in terms of the `τ` loop. -/
theorem smul_plaquetteOperator :
    (1 + p.s ^ 4) • plaquetteOperator p.s f = 1 + p.s ^ 2 • loopOperator p.s true f := by
  have h := one_add_pow_ne_zero p
  rw [plaquetteOperator, Fintype.sum_bool, loopOperator_eq p hL false, if_neg Bool.false_ne_true,
    map_one, smul_add, smul_smul, smul_smul, labelDim, labelDim, if_pos rfl,
    if_neg Bool.false_ne_true, mul_div_cancel₀ _ h, mul_div_cancel₀ _ h, one_smul, add_comm]

/-- **Trivial flux.**  The range of the plaquette operator consists of the states on which a `τ`
loop around the plaquette is multiplication by its dimension. -/
theorem mem_range_iff (v : EuclideanSpace ℂ (Labelling L)) :
    v ∈ LinearMap.range (plaquetteOperator p.s f) ↔ loopOperator p.s true f v = p.s ^ 2 • v := by
  have hB := congrArg (fun T => T v) (smul_plaquetteOperator p hL f)
  have hd : p.s ^ 2 ≠ 0 := p.isUnit_d.ne_zero
  simp only [LinearMap.smul_apply, LinearMap.add_apply, Module.End.one_apply] at hB
  rw [LinearMap.IsIdempotentElem.mem_range_iff (isIdempotentElem p hL f),
    ← smul_right_inj (one_add_pow_ne_zero p), hB, add_smul, one_smul, add_right_inj,
    show p.s ^ 4 • v = p.s ^ 2 • p.s ^ 2 • v by rw [smul_smul, ← pow_add], smul_right_inj hd]

/-- **Flux `τ`.**  The kernel of the plaquette operator consists of the states on which a `τ` loop
around the plaquette is multiplication by `-1/d`. -/
theorem mem_ker_iff (v : EuclideanSpace ℂ (Labelling L)) :
    v ∈ LinearMap.ker (plaquetteOperator p.s f) ↔
      loopOperator p.s true f v = -(p.s ^ 2)⁻¹ • v := by
  have hB := congrArg (fun T => T v) (smul_plaquetteOperator p hL f)
  have hd : p.s ^ 2 ≠ 0 := p.isUnit_d.ne_zero
  simp only [LinearMap.smul_apply, LinearMap.add_apply, Module.End.one_apply] at hB
  rw [LinearMap.mem_ker, ← smul_eq_zero_iff_right (one_add_pow_ne_zero p), hB, add_comm,
    add_eq_zero_iff_eq_neg, neg_smul, ← smul_neg, eq_inv_smul_iff₀ hd]

/-- **The Fibonacci model.**  For real `s` the plaquette operator is an orthogonal projection. -/
theorem isSymmetricProjection (hs : (starRingEnd ℂ) p.s = p.s) :
    (plaquetteOperator p.s f).IsSymmetricProjection := by
  refine ⟨isIdempotentElem p hL f, ?_⟩
  have hreal (l x y : Fin 6 → Bool) : (starRingEnd ℂ) (weight p l x y) = weight p l x y := by
    rw [weight, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold corner block
    split_ifs <;> simp [Param.d, Param.sInv, hs]
  have hM : (entryMatrix p hL hL f).IsHermitian := by
    ext ⟨c, hc⟩ ⟨c', hc'⟩
    simp only [Matrix.conjTranspose_apply, entryMatrix, Matrix.of_apply, entry]
    set h := face (a := L) (b := L) hL hL f
    have swap (c c' : TorusEdge L L → Bool) (H : h.relabel c' (c ∘ h.side) = c) :
        h.relabel c (c' ∘ h.side) = c' := by
      rw [← H, h.relabel_relabel, h.relabel_self]
    rw [h.loop_indicator, h.loop_indicator]
    by_cases H : h.relabel c (c' ∘ h.side) = c'
    · have hleg : c' ∘ h.leg = c ∘ h.leg := funext fun k => by
        rw [Function.comp_apply, ← H, h.relabel_leg, Function.comp_apply]
      rw [if_pos H, if_pos (swap c' c H), Hexagon.weightAt, Hexagon.weightAt, hleg, weight_comm]
      exact hreal _ _ _
    · rw [if_neg H, if_neg fun H' => H (swap c c' H'), star_zero]
  rw [plaquetteOperator_eq p hL, isSymmetric_transport_iff, plaquetteMatrix, Matrix.IsHermitian,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, hM.eq]
  congr 1
  · simp [Param.d, hs]
  · simp [Param.d, hs]

omit p in
/-- **The projection to the flux `τ`.**  In the Fibonacci model, at `s = √φ`, the term `1 - B` of a
plaquette is the orthogonal projection to the states with the flux `τ`, those on which a `τ` loop
around the plaquette is multiplication by `-1/φ`. -/
theorem one_sub_plaquetteOperator_goldenRatio :
    (1 - plaquetteOperator (√Real.goldenRatio : ℝ) f).IsSymmetricProjection ∧
      ∀ v : EuclideanSpace ℂ (Labelling L),
        v ∈ LinearMap.range (1 - plaquetteOperator (√Real.goldenRatio : ℝ) f) ↔
          loopOperator (√Real.goldenRatio : ℝ) true f v = -(Real.goldenRatio : ℂ)⁻¹ • v := by
  have h : ((√Real.goldenRatio : ℝ) : ℂ) ^ 2 = (Real.goldenRatio : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt Real.goldenRatio_pos.le]
  have hg : (Real.goldenRatio : ℂ) ^ 2 = (Real.goldenRatio : ℂ) + 1 := by
    exact_mod_cast Real.goldenRatio_sq
  let q : Param ℂ := ⟨(√Real.goldenRatio : ℝ), by rw [show 4 = 2 * 2 from rfl, pow_mul, h, hg]⟩
  have hq := isSymmetricProjection q hL f (Complex.conj_ofReal _)
  refine ⟨⟨hq.isIdempotentElem.one_sub, LinearMap.IsSymmetric.id.sub hq.isSymmetric⟩, fun v => ?_⟩
  rw [← LinearMap.IsIdempotentElem.ker_eq_range_one_sub hq.isIdempotentElem, mem_ker_iff q hL f v,
    ← h]

end Checks.GoldenStringNet
