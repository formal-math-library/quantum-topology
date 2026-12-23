/-
Order preserving diffeomorphisms of the line with compact support.
-/
import Canon.Lemmas.Clasper.TreeSurgery.Carry
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Moves of the line

Displacements `g` of the line with `-1 < g'` are those of order preserving diffeomorphisms.  Such
moves with compact support push an interval into a neighbourhood of a smaller one, keeping that
one, and carry a point of an interval to any other.

## Main results

* `DefectTQFT.FRS.exists_squeezeLine`: the squeezes.
* `DefectTQFT.FRS.exists_movePointLine`: the moves of one point.
-/

open Set Function Clasper
open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT.FRS

/-- The end of an isotopy of the line is smooth and increasing with positive derivative. -/
theorem exists_displacement_of_isotopy (ψ : SupportedIsotopy 𝓘(ℝ, ℝ) ℝ) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ x ∉ ψ.support, g x = 0) ∧ (∀ x, -1 < deriv g x) ∧
      (StrictMono fun x => x + g x) ∧ ∀ x, x + g x = ψ.toFun 1 x := by
  have hf : ContDiff ℝ ∞ (ψ.toFun 1) := (ψ.contMDiff 1).contDiff
  have hf' : ContDiff ℝ ∞ (ψ.invFun 1) := (ψ.contMDiff_inv 1).contDiff
  have hne : ∀ x, deriv (ψ.toFun 1) x ≠ 0 := fun x h0 => by
    have h := ((hf'.differentiable (by simp)) (ψ.toFun 1 x)).hasDerivAt.comp x
      ((hf.differentiable (by simp)) x).hasDerivAt
    rw [h0, mul_zero] at h
    exact zero_ne_one (h.unique ((hasDerivAt_id x).congr_of_eventuallyEq
      (f₁ := ψ.invFun 1 ∘ ψ.toFun 1) (.of_forall fun y => ψ.left_inv 1 y)))
  have hmono : StrictMono (ψ.toFun 1) := by
    refine (hf.continuous.strictMono_of_inj (LeftInverse.injective (ψ.left_inv 1))).resolve_right
      fun hanti => ?_
    obtain ⟨R, hR⟩ := ψ.isCompact_support.isBounded.subset_closedBall (0 : ℝ)
    have hout : ∀ x, R < |x| → ψ.toFun 1 x = x := fun x hx => ψ.fixed 1 x fun h => by
      have := hR h
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at this
      linarith
    have h := hanti (show max R 0 + 1 < max R 0 + 2 by linarith)
    have h1 : ∀ c, 0 < c → R < |max R 0 + c| := fun c hc => by
      linarith [le_abs_self (max R 0 + c), le_max_left R 0]
    rw [hout _ (h1 1 one_pos), hout _ (h1 2 two_pos)] at h
    linarith
  refine ⟨fun x => ψ.toFun 1 x - x, hf.sub contDiff_id,
    fun x hx => by simp [ψ.fixed 1 x hx], fun x => ?_, ?_, fun x => by simp⟩
  · rw [((((hf.differentiable (by simp)) x).hasDerivAt).fun_sub (hasDerivAt_id' x)).deriv]
    linarith [(hne x).symm.lt_of_le (hmono.monotone.deriv_nonneg (x := x))]
  · simpa using hmono

/-- **A squeeze of the line**: fixed on `[l, u]` and far away, it pushes `[a, b]` into a given
neighbourhood of `[l, u]`. -/
theorem exists_squeezeLine {a a' l u b b' δ : ℝ} (ha' : a' < a) (hal : a ≤ l) (hlu : l ≤ u)
    (hub : u ≤ b) (hb' : b < b') (hδ : 0 < δ) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, -1 < deriv g x) ∧ (StrictMono fun x => x + g x) ∧
      (∀ x ∈ Icc l u, g x = 0) ∧ (∀ x ∉ Ioo a' b', g x = 0) ∧
      ∀ x ∈ Icc a b, x + g x ∈ Ioo (l - δ) (u + δ) := by
  set d := min δ (l - a') / 2 with hd
  set e := min δ (b' - u) / 2 with he
  have hd0 : 0 < d := half_pos (lt_min hδ (by linarith))
  have he0 : 0 < e := half_pos (lt_min hδ (by linarith))
  have hd1 : 2 * d ≤ δ ∧ 2 * d ≤ l - a' :=
    ⟨by linarith [min_le_left δ (l - a')], by linarith [min_le_right δ (l - a')]⟩
  have he1 : 2 * e ≤ δ ∧ 2 * e ≤ b' - u :=
    ⟨by linarith [min_le_left δ (b' - u)], by linarith [min_le_right δ (b' - u)]⟩
  obtain ⟨ψ₁, hs₁, h₁⟩ := SupportedIsotopy.exists_compress (isOpen_Ioo (a := a') (b := l))
    ((convex_Ioo a' l).starConvex (show l - d ∈ Ioo a' l from ⟨by linarith, by linarith⟩))
    (isCompact_Icc (a := min a (l - d)) (b := l - d))
    (fun x hx => ⟨(lt_min ha' (by linarith)).trans_le hx.1, by linarith [hx.2]⟩)
    (Ioo_mem_nhds (show l - δ < l - d by linarith) (show l - d < l by linarith))
  obtain ⟨ψ₂, hs₂, h₂⟩ := SupportedIsotopy.exists_compress (isOpen_Ioo (a := u) (b := b'))
    ((convex_Ioo u b').starConvex (show u + e ∈ Ioo u b' from ⟨by linarith, by linarith⟩))
    (isCompact_Icc (a := u + e) (b := max b (u + e)))
    (fun x hx => ⟨by linarith [hx.1], hx.2.trans_lt (max_lt hb' (by linarith))⟩)
    (Ioo_mem_nhds (show u < u + e by linarith) (show u + e < u + δ by linarith))
  obtain ⟨g, hg, hgout, hgd, hgm, hge⟩ := exists_displacement_of_isotopy (ψ₁.trans ψ₂)
  have hsup : (ψ₁.trans ψ₂).support ⊆ Ioo a' l ∪ Ioo u b' := union_subset_union hs₁ hs₂
  refine ⟨g, hg, hgd, hgm, fun x hx => hgout x fun h => ?_, fun x hx => hgout x fun h => ?_,
    fun x hx => ?_⟩
  · rcases hsup h with h | h <;> linarith [hx.1, hx.2, h.1, h.2]
  · rcases hsup h with h | h
    · exact hx ⟨h.1, h.2.trans_le (by linarith)⟩
    · exact hx ⟨h.1.trans_le' (by linarith), h.2⟩
  have hfix : ∀ {y}, y ∈ Icc l u → y + g y = y := fun {y} hy => by
    rw [hgout y fun h => ?_, add_zero]
    rcases hsup h with h | h <;> linarith [hy.1, hy.2, h.1, h.2]
  have hlow : ∀ y ∈ Icc (min a (l - d)) (l - d), l - δ < y + g y := fun y hy => by
    rw [hge]
    show l - δ < ψ₂.toFun 1 (ψ₁.toFun 1 y)
    have h := h₁ y hy
    rw [ψ₂.fixed 1 _ fun hh => by linarith [(hs₂ hh).1, h.2]]
    exact h.1
  have hup : ∀ y ∈ Icc (u + e) (max b (u + e)), y + g y < u + δ := fun y hy => by
    rw [hge]
    show ψ₂.toFun 1 (ψ₁.toFun 1 y) < u + δ
    rw [ψ₁.fixed 1 _ fun hh => by linarith [(hs₁ hh).2, hy.1]]
    exact (h₂ y hy).2
  constructor
  · rcases le_or_gt x (l - d) with h | h
    · exact hlow x ⟨(min_le_left _ _).trans hx.1, h⟩
    · exact (hlow _ (right_mem_Icc.2 (min_le_right _ _))).trans (hgm h)
  · rcases le_or_gt (u + e) x with h | h
    · exact hup x ⟨h, hx.2.trans (le_max_left _ _)⟩
    · exact (hgm h).trans (hup _ (left_mem_Icc.2 (le_max_right _ _)))

/-- **A move of one point** of an interval to another, fixed off a compact part of it. -/
theorem exists_movePointLine {a b x₀ x₁ : ℝ} (hx₀ : x₀ ∈ Ioo a b) (hx₁ : x₁ ∈ Ioo a b) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, -1 < deriv g x) ∧ (StrictMono fun x => x + g x) ∧
      (∃ S, IsCompact S ∧ S ⊆ Ioo a b ∧ ∀ x ∉ S, g x = 0) ∧ x₀ + g x₀ = x₁ := by
  obtain ⟨ψ, hψ, -, -, he⟩ := SupportedIsotopy.exists_carry
    (κ := fun v x : ℝ => x + v * (x₁ - x₀)) (κ' := fun v x : ℝ => x - v * (x₁ - x₀))
    (by fun_prop) (by fun_prop) (fun v x => by ring) (fun v x => by ring) zero_le_one
    (isCompact_singleton (x := x₀)) isClosed_empty (isOpen_Ioo (a := a) (b := b))
    (fun _ _ _ _ => notMem_empty _) fun v hv x hx => by
      rw [mem_singleton_iff.1 hx]
      have := (convex_Ioo a b).add_smul_sub_mem hx₀ hx₁ hv
      simpa [smul_eq_mul] using this
  obtain ⟨g, hg, hgout, hgd, hgm, hge⟩ := exists_displacement_of_isotopy ψ
  refine ⟨g, hg, hgd, hgm, ⟨ψ.support, ψ.isCompact_support, hψ, hgout⟩, ?_⟩
  rw [hge]
  simpa using he x₀ rfl

end DefectTQFT.FRS

end
