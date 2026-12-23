/-
Limits of embeddings of intervals in the smooth topology.
-/
import Canon.ConformalNet.Axioms
import Canon.Lemmas.ConformalNet.EmbeddingOrientation
import Canon.Lemmas.ConformalNet.EmbeddingEnds

/-!
# Smooth limits of embeddings

Embeddings near the limit have its orientation, and composites with a reflection converge too.

## Main results

* `ConformalNet.Interval.Emb.TendstoSmooth.eventually_isPreserving_iff`: the orientation of the
  limit.
* `ConformalNet.Interval.Emb.TendstoSmooth.comp_reflect`: composites with a reflection.
-/

open Filter Topology

noncomputable section

namespace ConformalNet

namespace Interval.Emb

variable {I J : Interval}

/-- Near the limit, embeddings have its orientation. -/
theorem TendstoSmooth.eventually_isPreserving_iff {f : ℕ → Emb I J} {g : Emb I J}
    (h : TendstoSmooth f g) : ∀ᶠ n in atTop, ((f n).IsPreserving ↔ g.IsPreserving) := by
  obtain ⟨F, G, -, -, hFf, hGg, hd⟩ := h
  have h0 := hd 0
  simp only [iteratedDeriv_zero] at h0
  have hlo := h0.tendsto_at I.lo_mem
  have hhi := h0.tendsto_at I.hi_mem
  rcases g.isPreserving_or_strictAnti with hg | hg
  · filter_upwards [hlo.eventually_lt hhi ((SmallNets.isPreserving_iff_lt g hGg).1 hg)] with n hn
    exact iff_of_true ((SmallNets.isPreserving_iff_lt (f n) (hFf n)).2 hn) hg
  · have hlt : G I.hi < G I.lo := by
      rw [hGg ⟨I.lo, I.lo_mem⟩, hGg ⟨I.hi, I.hi_mem⟩]
      exact hg (Interval.Emb.lo_lt_hi I)
    filter_upwards [hhi.eventually_lt hlo hlt] with n hn
    exact iff_of_false
      (fun hp => lt_asymm hn ((SmallNets.isPreserving_iff_lt (f n) (hFf n)).1 hp))
      fun hp => lt_asymm hlt ((SmallNets.isPreserving_iff_lt g hGg).1 hp)

/-- Composites with a reflection of the source converge too. -/
theorem TendstoSmooth.comp_reflect {f : ℕ → Emb I J} {g : Emb I J} (h : TendstoSmooth f g)
    (r : Emb I.reverse I) (hr : ∀ x, (r x : ℝ) = -x) :
    TendstoSmooth (fun n => (f n).comp r) (g.comp r) := by
  obtain ⟨F, G, hF, hG, hFf, hGg, hd⟩ := h
  refine ⟨fun n t => F n (-t), fun t => G (-t), fun n => (hF n).comp contDiff_neg,
    hG.comp contDiff_neg, fun n x => (congrArg (F n) (hr x)).symm.trans (hFf n (r x)),
    fun x => (congrArg G (hr x)).symm.trans (hGg (r x)), fun k => ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hd k) ε hε] with n hn t ht
  rw [iteratedDeriv_comp_neg, iteratedDeriv_comp_neg, smul_eq_mul, smul_eq_mul, Real.dist_eq,
    ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, ← Real.dist_eq]
  exact hn _ (neg_mem_of_reverse ht)

end Interval.Emb

end ConformalNet
