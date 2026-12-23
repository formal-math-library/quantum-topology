/-
Small changes of a transverse line where it crosses the surface or is away from it.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.EndBox

/-!
# Small changes of a line away from tangencies

If a direction crosses a surface at a point, then so do all near directions at near points.  So two
lines which differ only near such a direction are joined by a family of lines, and the two have the
same line sum.  The same holds near a point outside the surface.

## Main results

* `RefinedNotions.EmbeddedLocal.exists_isLine_add_smul`: the family of lines.
* `RefinedNotions.EmbeddedLocal.TubeTheory.exists_lineSum_eq_of_crossesAt`: the line sum does not see
  changes of a line away from tangencies.
-/

open Set Function Topology Filter FurtherNotions.AnnularCobordism
open scoped ContDiff

noncomputable section

namespace RefinedNotions.EmbeddedLocal

variable {U Ω : Set (ℂ × ℝ)} {l : ℂ × ℝ →L[ℝ] ℝ} {x v : ℂ × ℝ}

/-- A line does not stand still. -/
theorem IsLine.deriv_ne_zero {a b : ℝ} {p q : ℂ × ℝ} {γ : ℝ → ℂ × ℝ} (h : IsLine U Ω l a b p q γ)
    (t : ℝ) : deriv γ t ≠ 0 := fun h0 => by
  have h1 : HasDerivAt (fun t => l (γ t)) (l (deriv γ t)) t :=
    l.hasFDerivAt.comp_hasDerivAt t (h.contDiff.differentiable (by simp) t).hasDerivAt
  rw [show (fun t => l (γ t)) = id from funext h.apply_apply, h0, map_zero] at h1
  exact zero_ne_one (h1.unique (hasDerivAt_id t))

/-- Near a direction that crosses a surface, or near a point outside it, every direction crosses the
surface. -/
theorem eventually_crossesAt (hΩ : IsOpen Ω) (hU : IsOpen (Ω \ U)) (hx : x ∈ Ω)
    (h : x ∈ U → CrossesAt U v x) :
    ∀ᶠ y in 𝓝 (x, v), y.1 ∈ Ω ∧ (y.1 ∈ U → CrossesAt U y.2 y.1) := by
  refine (continuousAt_fst.eventually (hΩ.mem_nhds hx)).and ?_
  by_cases hxU : x ∈ U
  · obtain ⟨V, g, hV, hxV, hg, hgU, hd⟩ := h hxU
    have h1 : ContinuousAt (fun y : (ℂ × ℝ) × (ℂ × ℝ) => fderiv ℝ g y.1 y.2) (x, v) :=
      (((hg.continuousOn_fderiv_of_isOpen hV (by simp)).continuousAt
        (hV.mem_nhds hxV)).comp continuousAt_fst).clm_apply continuousAt_snd
    filter_upwards [h1.eventually_ne hd, continuousAt_fst.eventually (hV.mem_nhds hxV)]
      with y hy hyV _ using ⟨V, g, hV, hyV, hg, hgU, hy⟩
  · filter_upwards [continuousAt_fst.eventually (hU.mem_nhds ⟨hx, hxU⟩)] with y hy h
    exact absurd h hy.2

/-- **Small changes away from tangencies.**  Near a direction that crosses the surface, or near a
point outside it, two lines which differ only there are joined by a family of lines. -/
theorem exists_isLine_add_smul (hΩ : IsOpen Ω) (hU : IsOpen (Ω \ U)) (hx : x ∈ Ω)
    (h : x ∈ U → CrossesAt U v x) :
    ∃ N ∈ 𝓝 (x, v), ∀ a b p q f f', IsLine U Ω l a b p q f → IsLine U Ω l a b p q f' →
      ∀ c d, a ≤ c → c < d → d ≤ b → (∀ t ∈ Icc a b, t ∉ Ioo c d → f t = f' t) →
        (∀ t ∈ Icc c d, (f t, deriv f t) ∈ N ∧ (f' t, deriv f' t) ∈ N) →
          ∀ s ∈ Icc (0 : ℝ) 1, IsLine U Ω l a b p q fun t => f t + s • (f' t - f t) := by
  obtain ⟨r, hr, hN⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_crossesAt hΩ hU hx h)
  refine ⟨_, Metric.ball_mem_nhds _ hr, fun a b p q f f' hf hf' c d hac hcd hdb hff hjet s hs => ?_⟩
  have hft := fun t => hf.contDiff.differentiable (by simp) t
  have hft' := fun t => hf'.contDiff.differentiable (by simp) t
  have hd : ∀ t, deriv (fun t => f t + s • (f' t - f t)) t =
      deriv f t + s • (deriv f' t - deriv f t) := fun t => by
    have h : HasDerivAt (fun t => f t + s • (f' t - f t))
        (deriv f t + s • (deriv f' t - deriv f t)) t :=
      (hft t).hasDerivAt.add (((hft' t).hasDerivAt.sub (hft t).hasDerivAt).const_smul s)
    exact h.deriv
  have key : ∀ t ∈ Icc a b, f t + s • (f' t - f t) ∈ Ω ∧ (f t + s • (f' t - f t) ∈ U →
      CrossesAt U (deriv f t + s • (deriv f' t - deriv f t)) (f t + s • (f' t - f t))) := by
    intro t ht
    by_cases htc : t ∈ Icc c d
    · exact hN _ ((convex_ball (x, v) r).add_smul_sub_mem (hjet t htc).1 (hjet t htc).2 hs)
    · have h1 : f t = f' t := hff t ht fun h => htc (Ioo_subset_Icc_self h)
      have h2 : deriv f t = deriv f' t := by
        rw [mem_Icc, not_and_or, not_le, not_le] at htc
        rcases htc with htc | htc
        · exact deriv_eq_of_eqOn_Icc hf.contDiff hf'.contDiff (ht.1.trans_lt htc) (fun t ht => hff t
            ⟨ht.1, ht.2.trans (hcd.le.trans hdb)⟩ fun h => ht.2.not_gt h.1) ⟨ht.1, htc.le⟩
        · exact deriv_eq_of_eqOn_Icc hf.contDiff hf'.contDiff (htc.trans_le ht.2) (fun t ht => hff t
            ⟨hac.trans (hcd.le.trans ht.1), ht.2⟩ fun h => ht.1.not_gt h.2) ⟨htc.le, ht.2⟩
      rw [← h1, ← h2, sub_self, sub_self, smul_zero, add_zero, add_zero]
      exact ⟨hf.mem t ht, hf.crossesAt t ht⟩
  refine ⟨hf.contDiff.add ((hf'.contDiff.sub hf.contDiff).const_smul s), fun t => ?_, ?_, ?_,
    fun t ht => (key t ht).1, fun t ht hU => ?_⟩
  · simp [hf.apply_apply, hf'.apply_apply]
  · simp [hf.apply_left, hf'.apply_left]
  · simp [hf.apply_right, hf'.apply_right]
  · rw [hd]
    exact (key t ht).2 hU

/-- The line sum does not see changes of a line away from tangencies. -/
theorem TubeTheory.exists_lineSum_eq_of_crossesAt {V : Type*} [AddCommGroup V] (L : TubeTheory Ω V)
    (hU : L.IsSurface U) (hx : x ∈ Ω) (h : x ∈ U → CrossesAt U v x) :
    ∃ N ∈ 𝓝 (x, v), ∀ a b p q γ γ', IsLine U Ω l a b p q γ → IsLine U Ω l a b p q γ' → p ∈ U →
      q ∈ U → ∀ c d, a ≤ c → c < d → d ≤ b → (∀ t ∈ Icc a b, t ∉ Ioo c d → γ t = γ' t) →
        (∀ t ∈ Icc c d, (γ t, deriv γ t) ∈ N ∧ (γ' t, deriv γ' t) ∈ N) →
          ∀ F m F' m', AlongOn Ω U γ a b F m → AlongOn Ω U γ' a b F' m' →
            L.lineSum F U m = L.lineSum F' U m' := by
  have hΩU := L.isOpen.sdiff (L.isClosed hU)
  obtain ⟨N, hN, h⟩ := exists_isLine_add_smul (l := l) L.isOpen hΩU hx h
  refine ⟨N, hN, fun a b p q γ γ' hγ hγ' hp hq c d hac hcd hdb hff hjet F m F' m' hF hF' => ?_⟩
  have hline := h a b p q γ γ' hγ hγ' c d hac hcd hdb hff hjet
  have hab : a < b := hac.trans_lt (hcd.trans_le hdb)
  refine L.lineSum_eq_of_family hU (γ := fun s t => γ t + s • (γ' t - γ t)) ?_ hab
    (fun s hs => ?_) (fun s hs t _ => ?_)
    (fun s hs => (hline s hs).exists_alongOn L.isOpen hΩU hab.le hp hq) (by simpa using hF)
    (by simpa using hF')
  · exact (hγ.contDiff.comp contDiff_snd).add (contDiff_fst.smul
      ((hγ'.contDiff.comp contDiff_snd).sub (hγ.contDiff.comp contDiff_snd)))
  · exact (LeftInverse.injective (hline s hs).apply_apply).injOn
  · exact (hline s hs).deriv_ne_zero t

end RefinedNotions.EmbeddedLocal
