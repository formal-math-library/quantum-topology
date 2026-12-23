/-
The crossings and the generators of a bordered diagram are finite in number.
-/
import Canon.Lemmas.BorderedFloer.DomainFiniteness

/-!
# Finitely many crossings

Two differentiable arcs through a point with independent velocities meet nowhere else nearby, so
the crossings of the α-curves with the β-circles are isolated in a compact set, hence finite; so
are the generators, which are sets of crossings.

## Main results

* `BorderedFloer.finite_crossings`: finitely many crossings.
* `BorderedFloer.finite_generators`: finitely many generators.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter HeegaardFloer

namespace BorderedFloer

/-- Two differentiable arcs through one point with independent velocities meet only there. -/
theorem eventually_only_meet_at_zero {F G : ℝ → ℂ} {v w : ℂ} (hF : HasDerivAt F v 0)
    (hG : HasDerivAt G w 0) (h0 : F 0 = G 0) (hvw : (conj v * w).im ≠ 0) :
    ∃ r > 0, ∀ s t : ℝ, |s| < r → |t| < r → F s = G t → s = 0 := by
  set d : ℝ := |(conj v * w).im|
  have hd : 0 < d := abs_pos.2 hvw
  set ε : ℝ := d / (2 * (‖v‖ + ‖w‖ + 1))
  have hε : 0 < ε := by positivity
  obtain ⟨r₁, hr₁, h₁⟩ := Metric.eventually_nhds_iff.1
    ((Asymptotics.isLittleO_iff.1 (hasDerivAt_iff_isLittleO.1 hF)) hε)
  obtain ⟨r₂, hr₂, h₂⟩ := Metric.eventually_nhds_iff.1
    ((Asymptotics.isLittleO_iff.1 (hasDerivAt_iff_isLittleO.1 hG)) hε)
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun s t hs ht he => ?_⟩
  have e₁ := h₁ (y := s) (by simpa using lt_of_lt_of_le hs (min_le_left r₁ r₂))
  have e₂ := h₂ (y := t) (by simpa using lt_of_lt_of_le ht (min_le_right r₁ r₂))
  simp only [sub_zero, Real.norm_eq_abs] at e₁ e₂
  have hdiff : ‖s • v - t • w‖ ≤ ε * (|s| + |t|) := by
    calc ‖s • v - t • w‖ = ‖(G t - G 0 - t • w) - (F s - F 0 - s • v)‖ := by
          rw [he, h0]; congr 1; abel
      _ ≤ ‖G t - G 0 - t • w‖ + ‖F s - F 0 - s • v‖ := norm_sub_le _ _
      _ ≤ ε * |t| + ε * |s| := add_le_add e₂ e₁
      _ = ε * (|s| + |t|) := by ring
  have himv : (conj v * (s • v - t • w)).im = -t * (conj v * w).im := by
    rw [mul_sub, mul_smul_comm, mul_smul_comm, Complex.sub_im, Complex.smul_im, Complex.smul_im,
      ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_im, smul_eq_mul, smul_eq_mul]
    ring
  have himw : (conj w * (s • v - t • w)).im = -s * (conj v * w).im := by
    rw [mul_sub, mul_smul_comm, mul_smul_comm, Complex.sub_im, Complex.smul_im, Complex.smul_im,
      ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_im, smul_eq_mul, smul_eq_mul,
      show conj w * v = conj (conj v * w) by rw [map_mul, Complex.conj_conj, mul_comm],
      Complex.conj_im]
    ring
  have ht' : |t| * d ≤ ‖v‖ * ‖s • v - t • w‖ := by
    have h := Complex.abs_im_le_norm (conj v * (s • v - t • w))
    rwa [himv, abs_mul, abs_neg, norm_mul, Complex.norm_conj] at h
  have hs' : |s| * d ≤ ‖w‖ * ‖s • v - t • w‖ := by
    have h := Complex.abs_im_le_norm (conj w * (s • v - t • w))
    rwa [himw, abs_mul, abs_neg, norm_mul, Complex.norm_conj] at h
  have hsum : (|s| + |t|) * d ≤ (|s| + |t|) * (d / 2) := by
    have hb : (‖v‖ + ‖w‖) * ε ≤ d / 2 := by
      rw [show d / 2 = (‖v‖ + ‖w‖ + 1) * ε by simp only [ε]; field_simp]
      exact mul_le_mul_of_nonneg_right (by linarith) hε.le
    calc (|s| + |t|) * d ≤ (‖v‖ + ‖w‖) * ‖s • v - t • w‖ := by linarith
      _ ≤ (‖v‖ + ‖w‖) * (ε * (|s| + |t|)) :=
        mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = (‖v‖ + ‖w‖) * ε * (|s| + |t|) := by ring
      _ ≤ d / 2 * (|s| + |t|) := mul_le_mul_of_nonneg_right hb (by positivity)
      _ = (|s| + |t|) * (d / 2) := by ring
  have : |s| = 0 := le_antisymm (by nlinarith [abs_nonneg t]) (abs_nonneg s)
  exact abs_eq_zero.1 this

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

/-- A β-circle misses the puncture. -/
theorem puncture_notMem_betaSet : H.puncture ∉ H.betaSet := fun h => by
  obtain ⟨j, hj⟩ := mem_iUnion.1 h
  exact disjoint_left.1 (H.circle_spec.1 j).2 hj H.endChart_spec.1

/-- A crossing has a neighbourhood without another. -/
theorem eventually_eq_of_mem_crossings {p : H.Surface} (hp : p ∈ H.alphaSet ∩ H.betaSet) :
    ∀ᶠ x in 𝓝 p, x ∈ H.alphaSet ∩ H.betaSet → x = p := by
  have hne : p ≠ H.puncture := fun e => puncture_notMem_betaSet H (e ▸ hp.2)
  obtain ⟨i, s, rfl⟩ := DomainFiniteness.exists_alphaCurve H hp.1 hne
  obtain ⟨j, t, hjt⟩ := mem_iUnion.1 hp.2
  obtain ⟨hemb, hsm⟩ := DomainFiniteness.alphaCurve_spec H i
  obtain ⟨F, -, hFv, hF0, hFC⟩ := DomainFiniteness.exists_arc hemb (hsm s hne).1
  obtain ⟨G, -, hGw, hG0, hGC⟩ :=
    DomainFiniteness.exists_arc (H.circle_spec.1 j).1.isEmbedding
      ((H.circle_spec.1 j).1.contMDiff t)
  have hA := DomainFiniteness.eventually_mem_range_alphaCurve H hne (mem_range_self s)
  have hB := DomainFiniteness.eventually_mem_range_beta H (p := H.beta j t) (j := j)
    (mem_range_self t)
  rw [hjt] at hG0 hGC hB
  obtain ⟨r, hr, hmeet⟩ := eventually_only_meet_at_zero hFv hGw (hF0.trans hG0.symm) (by
    rcases i with i | i
    exacts [H.transverse.1 i j s t hjt.symm, H.transverse.2 i j s t hjt.symm])
  filter_upwards [hFC r hr, hGC r hr, hA, hB,
    (chartAt ℂ (DomainFiniteness.alphaCurve H i s)).open_source.mem_nhds (mem_chart_source ℂ _)]
    with x hxa hxb hxA hxB hxs hx
  obtain ⟨a, ha, ea⟩ := hxa (hxA hx.1)
  obtain ⟨b, hb, eb⟩ := hxb (hxB hx.2)
  obtain rfl := hmeet a b ha hb (ea.symm.trans eb)
  exact (chartAt ℂ _).injOn hxs (mem_chart_source ℂ _) (ea.trans hF0)

/-- There are only finitely many crossings. -/
theorem finite_crossings : (H.alphaSet ∩ H.betaSet).Finite :=
  ((DomainFiniteness.isClosed_alphaSet H).inter
    (DomainFiniteness.isClosed_betaSet H)).isCompact.finite
    (isDiscrete_iff_forall_mem_exists_isOpen.2 fun p hp => by
      obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.1 (eventually_eq_of_mem_crossings H hp)
      exact ⟨U, hUo, Set.ext fun x => ⟨fun hx => hU x hx.1 hx.2, fun hx => hx ▸ ⟨hpU, hp⟩⟩⟩)

/-- There are only finitely many generators. -/
theorem finite_generators : Finite H.Generator :=
  have : Finite ↥{x : Set H.Surface | x ⊆ H.alphaSet ∩ H.betaSet} :=
    (finite_crossings H).finite_subsets.to_subtype
  Finite.of_injective
    (fun x : H.Generator => (⟨x.1, fun _ ha => ⟨(x.2.1 ha).1.1, (x.2.1 ha).2⟩⟩ :
      ↥{x : Set H.Surface | x ⊆ H.alphaSet ∩ H.betaSet}))
    fun _ _ h => Subtype.ext (congrArg Subtype.val h :)

end BorderedFloer
