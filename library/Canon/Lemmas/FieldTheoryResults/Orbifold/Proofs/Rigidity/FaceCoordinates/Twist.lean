/-
A framing of a straight segment turned by a diffeomorphism that keeps the segment.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.Motion
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Twisting a framing along an axis

Two fields of planar vectors along the axis of space that agree outside a segment and are at no
point opposite are carried to each other by a diffeomorphism with small support around the
segment which fixes the axis.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates.exists_twist`
-/

open Set Filter Function
open scoped Topology ContDiff Manifold

noncomputable section

namespace FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates

/-- The multiplication of the plane that carries `v` to `w`, less the identity. -/
def turn (v w z : ℝ × ℝ) : ℝ × ℝ :=
  ((((w.1 * v.1 + w.2 * v.2) * z.1 - (w.2 * v.1 - w.1 * v.2) * z.2) / (v.1 ^ 2 + v.2 ^ 2)) - z.1,
    (((w.2 * v.1 - w.1 * v.2) * z.1 + (w.1 * v.1 + w.2 * v.2) * z.2) / (v.1 ^ 2 + v.2 ^ 2)) - z.2)

theorem sq_add_sq_pos_of_ne {v : ℝ × ℝ} (hv : v ≠ 0) : 0 < v.1 ^ 2 + v.2 ^ 2 := by
  refine lt_of_le_of_ne (by positivity) fun h => hv ?_
  obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg v.1) (sq_nonneg v.2)).1 h.symm
  exact Prod.ext (pow_eq_zero_iff two_ne_zero |>.1 h1) (pow_eq_zero_iff two_ne_zero |>.1 h2)

theorem turn_self {v : ℝ × ℝ} (hv : v ≠ 0) (z : ℝ × ℝ) : turn v v z = 0 := by
  have h := (sq_add_sq_pos_of_ne hv).ne'
  ext <;> simp [turn] <;> field_simp <;> ring

theorem turn_apply {v : ℝ × ℝ} (hv : v ≠ 0) (w : ℝ × ℝ) (r : ℝ) :
    turn v w (r • v) = r • (w - v) := by
  have h := (sq_add_sq_pos_of_ne hv).ne'
  ext <;> simp [turn] <;> field_simp <;> ring

/-- **A framing of the axis twisted.** -/
theorem exists_twist {f g : ℝ → ℝ × ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {a : ℝ}
    (hfg : ∀ t, a < |t| → f t = g t) {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K)
    (hseg : ∀ t, |t| ≤ a → ((0, 0, t) : ℝ × ℝ × ℝ) ∈ interior K)
    (hne : ∀ t, ((0, 0, t) : ℝ × ℝ × ℝ) ∈ K → ∀ s ∈ Icc (0 : ℝ) 1,
      (1 - s) • f t + s • g t ≠ 0) :
    ∃ φ : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ),
      (∀ x ∉ K, φ x = x) ∧ (∀ x, 0 < (fderiv ℝ φ x).det) ∧
      ∀ t, φ (0, 0, t) = (0, 0, t) ∧ fderiv ℝ φ (0, 0, t) (0, 0, 1) = (0, 0, 1) ∧
        fderiv ℝ φ (0, 0, t) ((f t).1, (f t).2, 0) = ((g t).1, (g t).2, 0) := by
  let w : ℝ → ℝ → ℝ × ℝ := fun s t => (1 - s) • f t + s • g t
  let vec : ℝ → ℝ → ℝ × ℝ × ℝ := fun s t => ((w s t).1, (w s t).2, 0)
  let pos : ℝ → ℝ → ℝ × ℝ × ℝ := fun _ t => (0, 0, t)
  have hw : ∀ s, ContDiff ℝ ∞ (w s) := fun s => (hf.const_smul _).add (hg.const_smul _)
  obtain ⟨φ, hout, hdet, hφ⟩ := exists_motion pos vec hK (K₀ := (fun t => (0, 0, t)) '' Icc (-a) a)
    (isCompact_Icc.image (by fun_prop))
    (by
      rintro _ ⟨t, ht, rfl⟩
      exact hseg t (abs_le.2 ht))
    (fun t => by
      by_cases ht : |t| ≤ a
      · exact Or.inl fun s _ => ⟨t, abs_le.1 ht, rfl⟩
      · refine Or.inr fun s _ => ⟨rfl, ?_⟩
        simp only [vec, w, hfg t (not_le.1 ht)]
        ext <;> simp <;> ring)
    (fun s₀ hs₀ x hx => by
      by_cases hax : x.1 = 0 ∧ x.2.1 = 0
      · have hx' : x = (0, 0, x.2.2) := Prod.ext hax.1 (Prod.ext hax.2 rfl)
        set U : Set (ℝ × ℝ × ℝ) := {y | w s₀ y.2.2 ≠ 0}
        have hUo : IsOpen U :=
          isOpen_ne_fun ((hw s₀).continuous.comp (by fun_prop)) continuous_const
        let G : ℝ × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ := fun q =>
          ((turn (w s₀ q.2.2.2) (w q.1 q.2.2.2) (q.2.1, q.2.2.1)).1,
            (turn (w s₀ q.2.2.2) (w q.1 q.2.2.2) (q.2.1, q.2.2.1)).2, 0)
        have hGs : ContDiffOn ℝ ∞ G (univ ×ˢ U) := by
          have hd : ∀ q ∈ (univ : Set ℝ) ×ˢ U,
              (w s₀ q.2.2.2).1 ^ 2 + (w s₀ q.2.2.2).2 ^ 2 ≠ 0 := fun q hq =>
            (sq_add_sq_pos_of_ne hq.2).ne'
          simp only [G, turn]
          fun_prop (disch := exact hd)
        refine ⟨U, hUo.mem_nhds (hne _ (hx' ▸ hx) s₀ hs₀), G, hGs, fun y hy => ?_,
          fun s _ t ht => ⟨?_, ?_⟩⟩
        · simp [G, turn_self hy]
        · have e := turn_apply ht (w s t) 0
          simp only [zero_smul] at e
          simp only [G, pos, sub_self]
          rw [show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, e]
          rfl
        · have hd : DifferentiableAt ℝ (fun y => G (s, y)) (pos s₀ t) :=
            ((hGs.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun y hy =>
              ⟨mem_univ s, hy⟩).contDiffAt (hUo.mem_nhds ht)).differentiableAt (by simp)
          rw [← DifferentiableAt.lineDeriv_eq_fderiv hd]
          refine HasLineDerivAt.lineDeriv ?_
          show HasDerivAt (fun r : ℝ => G (s, pos s₀ t + r • vec s₀ t)) _ 0
          have e : (fun r : ℝ => G (s, pos s₀ t + r • vec s₀ t)) = fun r =>
              r • (vec s t - vec s₀ t) := by
            funext r
            have h := turn_apply (v := w s₀ t) ht (w s t) r
            simp only [G, pos, vec, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, zero_add,
              add_zero]
            rw [show (r * (w s₀ t).1, r * (w s₀ t).2) = r • w s₀ t from rfl, h]
            ext <;> simp
          rw [e]
          simpa using (hasDerivAt_id (0 : ℝ)).smul_const (vec s t - vec s₀ t)
      · refine ⟨{y | ¬(y.1 = 0 ∧ y.2.1 = 0)}, ?_, fun _ => 0, contDiffOn_const, fun y _ => rfl,
          fun s _ t ht => absurd ⟨rfl, rfl⟩ ht⟩
        exact ((isClosed_eq (by fun_prop) continuous_const).inter
          (isClosed_eq (by fun_prop) continuous_const)).isOpen_compl.mem_nhds hax)
  refine ⟨φ, hout, hdet, fun t => ⟨(hφ t).1, ?_, ?_⟩⟩
  · have hl : HasDerivAt (fun t : ℝ => ((0, 0, t) : ℝ × ℝ × ℝ)) (0, 0, 1) t :=
      (hasDerivAt_const t (0 : ℝ)).prodMk ((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id t))
    have h := ((φ.contMDiff.contDiff.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t hl
    exact h.unique (hl.congr_of_eventuallyEq (Eventually.of_forall fun t => (hφ t).1))
  · simpa [vec, w, pos] using (hφ t).2

end FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates

end
