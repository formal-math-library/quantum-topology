/-
Stretches of one drawing that are stretches of another.
-/
import Canon.Lemmas.Diagram.Raw.Drawing.ArcsIn

/-!
# Stretches outside a set

A continuous change of parameter between two drawings along which the velocities are positive
multiples of one another is increasing.  The parameters of a drawing that are not inside a set
with arcs are limits of parameters outside it.

## Main results

* `Diagram.RawPD.ComplexDrawing.strictMonoOn_of_velocity`;
* `Diagram.RawPD.ComplexDrawing.ArcsIn.mem_closure_outside`.
-/

open Set Filter ComplexCurve
open scoped Topology

noncomputable section

namespace Diagram.RawPD.ComplexDrawing

variable {P P' : RawPD} {o : P.Orientation} {o' : P'.Orientation} {k k' : ℕ}
  {A : P.ComplexDrawing o k} {B : P'.ComplexDrawing o' k'}

/-- A continuous change of parameter along which the velocities are positive multiples of one
another is increasing. -/
theorem strictMonoOn_of_velocity {i : Fin k} {j : Fin k'} {ψ : ℝ → ℝ} {a b : ℝ}
    (hψ : ContinuousOn ψ (Icc a b)) (heq : ∀ t ∈ Icc a b, B.curve j (ψ t) = A.curve i t)
    (hvel : ∀ t ∈ Icc a b, ∃ c : ℝ, 0 < c ∧ B.velocity j (ψ t) = c * A.velocity i t) :
    StrictMonoOn ψ (Icc a b) := by
  -- just after every parameter the change of parameter takes greater values
  have key : ∀ t ∈ Icc a b, t < b → ∀ᶠ t' in 𝓝[>] t, t' ∈ Icc a b ∧ ψ t < ψ t' := fun t ht htb => by
    obtain ⟨c, hc, hv⟩ := hvel t ht
    set w := A.velocity i t with hw
    let g : ℂ →L[ℝ] ℝ := w.re • Complex.reCLM + w.im • Complex.imCLM
    have hgw : 0 < g w := by
      show 0 < w.re * w.re + w.im * w.im
      rw [← Complex.normSq_apply]
      exact Complex.normSq_pos.2 (A.velocity_ne_zero i t)
    have hgv : 0 < g (B.velocity j (ψ t)) := by
      rw [hv, ← Complex.real_smul, map_smul]
      exact mul_pos hc hgw
    have hinc : ∀ (f : ℝ → ℝ) (d s : ℝ), HasDerivAt f d s → 0 < d →
        ∀ᶠ s' in 𝓝[≠] s, 0 < slope f s s' :=
      fun f d s hf hd => (hasDerivAt_iff_tendsto_slope.1 hf).eventually (lt_mem_nhds hd)
    have hA := hinc _ _ t (g.hasFDerivAt.comp_hasDerivAt t (A.hasDerivAt i t)) hgw
    have hB := hinc _ _ (ψ t) (g.hasFDerivAt.comp_hasDerivAt (ψ t) (B.hasDerivAt j (ψ t))) hgv
    have hIcc : ∀ᶠ t' in 𝓝[>] t, t' ∈ Icc a b :=
      mem_of_superset (Ioo_mem_nhdsGT htb) fun t' h => ⟨ht.1.trans h.1.le, h.2.le⟩
    have hcont : Tendsto ψ (𝓝[>] t) (𝓝 (ψ t)) :=
      (hψ t ht).mono_left (nhdsWithin_le_iff.2 hIcc)
    filter_upwards [hIcc, hcont.eventually (eventually_nhdsWithin_iff.1 hB),
      self_mem_nhdsWithin, nhdsWithin_mono t (fun x (hx : t < x) => hx.ne') hA]
      with t' ht' hB' hlt hA'
    refine ⟨ht', ?_⟩
    rw [slope_def_field] at hA'
    have hgA : g (A.curve i t) < g (A.curve i t') := by
      have := (div_pos_iff_of_pos_right (sub_pos.2 hlt)).1 hA'
      simpa using this
    by_contra hle
    rcases (not_lt.1 hle).lt_or_eq with hlt' | he
    · have h := hB' hlt'.ne
      rw [slope_def_field] at h
      have := (div_pos_iff.1 h).resolve_left fun h' => by linarith [h'.2]
      simp only [Function.comp_apply, sub_neg, heq t ht, heq t' ht'] at this
      linarith [this.1]
    · rw [← heq t ht, ← he, heq t' ht'] at hgA
      exact hgA.false
  intro x hx y hy hxy
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hxy.le)
    (hψ.mono (Icc_subset_Icc hx.1 hy.2))
  have hzy : z = y := by
    by_contra hne
    have hlt : z < y := lt_of_le_of_ne hz.2 hne
    obtain ⟨t', ⟨-, hgt⟩, ht'⟩ := ((key z ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩
      (hlt.trans_le hy.2)).and (Ioo_mem_nhdsGT hlt)).exists
    exact hgt.not_ge (hmax ⟨hz.1.trans ht'.1.le, ht'.2.le⟩)
  obtain ⟨t', ⟨-, hgt⟩, ht'⟩ :=
    ((key x hx (hxy.trans_le hy.2)).and (Ioo_mem_nhdsGT hxy)).exists
  exact hgt.trans_le (hzy ▸ hmax ⟨ht'.1.le, ht'.2.le⟩)

/-- The parameters not inside a set with arcs are limits of parameters outside it. -/
theorem ArcsIn.mem_closure_outside {K : Set ℂ} {p w : Fin 4 → ℂ} {out : Fin 4 → Bool}
    {τ : Fin 4 → Fin 4} (h : A.ArcsIn K p w out τ) (hh : h.LeavesAtEnds) {i : Fin k} {t : ℝ}
    (ht : A.curve i t ∉ interior K) : t ∈ closure {u | A.curve i u ∉ K} := by
  by_cases hK : A.curve i t ∈ K
  swap
  · exact subset_closure hK
  obtain ⟨q, θ, hθ, hs⟩ := h.covers i t hK
  obtain ⟨q', hq'⟩ : ∃ q', SameParam i (h.comp q') t (h.par q') := by
    rcases hθ.1.lt_or_eq with h0 | rfl
    · rcases hθ.2.lt_or_eq with h1 | rfl
      · exact absurd (A.curve_eq_of_sameParam hs ▸ h.mem_interior q θ ⟨h0, h1⟩) ht
      · exact ⟨τ q, hs.trans (h.sameParam_pair q).symm⟩
    · exact ⟨q, by simpa using hs⟩
  obtain ⟨rfl, m, hm⟩ := hq'
  rw [mem_closure_iff_frequently]
  have hlim : Tendsto (fun θ => t + dirSgn (out q') * θ) (𝓝[>] (0 : ℝ)) (𝓝 t) :=
    ((continuous_const.add (continuous_const.mul continuous_id)).tendsto' 0 t (by simp)).mono_left
      nhdsWithin_le_nhds
  refine hlim.frequently (Eventually.frequently ?_)
  filter_upwards [hh q'] with θ hout
  show A.curve (h.comp q') (t + dirSgn (out q') * θ) ∉ K
  rwa [A.curve_eq_of_sameParam (j := h.comp q') (t := h.par q' + dirSgn (out q') * θ)
    ⟨rfl, m, by linarith⟩]

end Diagram.RawPD.ComplexDrawing

end
