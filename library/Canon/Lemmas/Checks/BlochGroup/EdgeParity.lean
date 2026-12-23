/-
The parity parameter at an edge of a flattened ideal tetrahedron.
-/
import Canon.RingTheory.KTheory.StrongFlattening

/-!
# The parity parameter at an edge

The log-parameter of a flattened ideal tetrahedron at an edge is a logarithm of the cross-ratio
that belongs to this edge plus an integer multiple of `πi`, and the parity of the integer is the
parity parameter there. The cross-ratio of an edge is that of the four vertices in an order of
positive sign that begins with the two ends of the edge.

## Main result

* `Checks.BlochGroup.exists_edgeParam_eq`: both statements, at every edge and for every logarithm.
-/

open Complex FlattenedBloch

open scoped Real

namespace Checks.BlochGroup

/-- The orders of positive sign of four vertices. -/
private theorem perm_cases : ∀ σ : Equiv.Perm (Fin 4), Equiv.Perm.sign σ = 1 →
    (σ 0, σ 1, σ 2, σ 3) ∈ ([(0, 1, 2, 3), (1, 0, 3, 2), (2, 3, 0, 1), (3, 2, 1, 0),
      (0, 3, 1, 2), (3, 0, 2, 1), (1, 2, 0, 3), (2, 1, 3, 0),
      (0, 2, 3, 1), (2, 0, 1, 3), (3, 1, 0, 2), (1, 3, 2, 0)] :
        List (Fin 4 × Fin 4 × Fin 4 × Fin 4)) := by
  decide

/-- The cross-ratios at the three pairs of opposite edges are `z`, `1 / (1 - z)` and `1 - 1 / z`. -/
theorem crossRatio_edge (v : Fin 4 → OnePoint ℂ) (hv : Function.Injective v)
    (σ : Equiv.Perm (Fin 4)) (hσ : Equiv.Perm.sign σ = 1) :
    PreBloch.crossRatio (v (σ 0)) (v (σ 1)) (v (σ 2)) (v (σ 3)) =
      ![(PreBloch.shape v hv).1, (1 - (PreBloch.shape v hv).1)⁻¹, 1 - (PreBloch.shape v hv).1⁻¹]
        (edgePair (σ 0) (σ 1)) := by
  have hd : ∀ i j : Fin 4, i ≠ j → PreBloch.det (v i) (v j) ≠ 0 := fun i j hij h =>
    hij (hv ((PreBloch.det_eq_zero_iff _ _).1 h))
  have hs : ∀ i j, PreBloch.det (v i) (v j) = -PreBloch.det (v j) (v i) := fun i j => by
    simp only [PreBloch.det]
    ring
  have h10 := hd 1 0 (by decide)
  have h20 := hd 2 0 (by decide)
  have h30 := hd 3 0 (by decide)
  have h21 := hd 2 1 (by decide)
  have h31 := hd 3 1 (by decide)
  have h32 := hd 3 2 (by decide)
  have key : 1 - (PreBloch.shape v hv).1 = PreBloch.det (v 1) (v 0) * PreBloch.det (v 3) (v 2) /
      (PreBloch.det (v 3) (v 1) * PreBloch.det (v 2) (v 0)) := by
    refine (PreBloch.crossRatio_spec (a := v 0) (b := v 1) (c := v 2) (d := v 3) ?_).2.2.trans ?_
    · rwa [show ![v 0, v 1, v 2, v 3] = v from funext fun i => by fin_cases i <;> rfl]
    · rw [hs 0 1, hs 2 3, neg_mul_neg]
  have hz : (PreBloch.shape v hv).1 = PreBloch.det (v 3) (v 0) * PreBloch.det (v 2) (v 1) /
      (PreBloch.det (v 3) (v 1) * PreBloch.det (v 2) (v 0)) := rfl
  have hz' : 1 - (PreBloch.shape v hv).1⁻¹ = -(1 - (PreBloch.shape v hv).1) /
      (PreBloch.shape v hv).1 := by
    have := (PreBloch.shape v hv).2.1
    field_simp
    ring
  have h := perm_cases σ hσ
  generalize σ 0 = a, σ 1 = b, σ 2 = c, σ 3 = d at h ⊢
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h <;>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h <;>
    simp only [PreBloch.crossRatio, edgePair, Matrix.cons_val, hz', key] <;>
    simp only [hz, hs 0 1, hs 0 2, hs 0 3, hs 1 2, hs 1 3, hs 2 3] <;> field_simp

/-- **The parity parameter.** For a flattening of the ideal tetrahedron with the vertices `v` and
the edge between two of them, let `w` be any logarithm of the cross-ratio of this edge. Then the
log-parameter at the edge is `w + s π i` for an integer `s`, and the parity parameter is `s` modulo
two. -/
theorem exists_edgeParam_eq (F : Flattening) (v : Fin 4 → OnePoint ℂ) (hv : Function.Injective v)
    (hF : F.z = PreBloch.shape v hv) (σ : Equiv.Perm (Fin 4)) (hσ : Equiv.Perm.sign σ = 1) (w : ℂ)
    (hw : exp w = PreBloch.crossRatio (v (σ 0)) (v (σ 1)) (v (σ 2)) (v (σ 3))) :
    ∃ s : ℤ, F.edgeParam (σ 0) (σ 1) = w + s * π * I ∧ F.edgeParity (σ 0) (σ 1) = s := by
  rw [crossRatio_edge v hv σ hσ, ← hF] at hw
  have h₀ : F.z.1 ≠ 0 := F.z.2.1
  have h₁ : 1 - F.z.1 ≠ 0 := sub_ne_zero.2 F.z.2.2.symm
  have two : (2 : ZMod 2) = 0 := rfl
  unfold Flattening.edgeParam Flattening.edgeParity
  generalize edgePair (σ 0) (σ 1) = k at hw ⊢
  fin_cases k
  · obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 (hw.trans (exp_log h₀).symm)
    refine ⟨F.p - 2 * n, ?_, ?_⟩
    · rw [hn]
      simp only [Flattening.logParam, Fin.zero_eta, Matrix.cons_val]
      push_cast
      ring
    · simp [Flattening.parity, two]
  · obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1
      (hw.trans (by rw [exp_neg, exp_log h₁]; rfl : _ = exp (-log (1 - F.z.1))))
    refine ⟨F.q - 2 * n, ?_, ?_⟩
    · rw [hn]
      simp only [Flattening.logParam, Fin.mk_one, Matrix.cons_val]
      push_cast
      ring
    · simp [Flattening.parity, two]
  · obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1
      (hw.trans (by
        rw [exp_add, exp_sub, exp_log h₁, exp_log h₀, exp_pi_mul_I]
        simp only [Fin.reduceFinMk, Matrix.cons_val]
        field_simp
        ring : _ = exp (log (1 - F.z.1) - log F.z.1 + π * I)))
    refine ⟨-F.p - F.q - 1 - 2 * n, ?_, ?_⟩
    · rw [hn]
      simp only [Flattening.logParam, Fin.reduceFinMk, Matrix.cons_val]
      push_cast
      ring
    · simp only [Flattening.parity, Fin.reduceFinMk, Matrix.cons_val]
      push_cast
      rw [two, zero_mul, sub_zero]
      generalize (F.p : ZMod 2) = a
      generalize (F.q : ZMod 2) = b
      revert a b
      decide

end Checks.BlochGroup
