/-
Crossing charts at the crossings of a bordered diagram.
-/
import Canon.Lemmas.BorderedFloer.Crossings
import Canon.Lemmas.BorderedFloer.Gluing.Velocity
import Canon.Lemmas.FloerAnalysis.CLS.Straightening
import Canon.Manifold3.PointedHeegaardDiagram

/-!
# Crossings of a bordered diagram

At a common point of two embedded closed curves, each smooth near it, with independent velocities
there is a chart in which the two curves are the two axes.  So every crossing of the α-curves of
a bordered diagram with the β-circles has a crossing chart, the arcs being smooth off the
puncture.

## Main results

* `BorderedFloer.exists_isCrossingChart_of_velocity`: the chart for two curves.
* `BorderedFloer.AnalyticBorderedDiagram.exists_isCrossingChart`: the chart at a crossing.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Metric HeegaardFloer

noncomputable section

namespace BorderedFloer

section Curves

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

omit [ChartedSpace ℂ X] [RiemannSurface X] in
/-- Near `c s` the points of an embedded curve have parameters close to `s`. -/
theorem eventually_exists_parameter {c : Circle → X} (hc : Topology.IsEmbedding c) (s : Circle)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ x in 𝓝 (c s), x ∈ range c → ∃ θ : ℝ, |θ| < r ∧ c (s * Circle.exp θ) = x := by
  have ho : IsOpen ((fun u => s * u) '' (Circle.exp '' ball (0 : ℝ) r)) :=
    (Homeomorph.mulLeft s).isOpenMap _
      (Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap _ isOpen_ball)
  obtain ⟨O, hO, hOc⟩ := hc.isInducing.isOpen_iff.1 ho
  have hs : c s ∈ O := by
    have h : s ∈ c ⁻¹' O :=
      hOc.symm ▸ ⟨Circle.exp 0, mem_image_of_mem _ (mem_ball_self hr), by simp⟩
    exact h
  filter_upwards [hO.mem_nhds hs] with x hx hxc
  obtain ⟨u, rfl⟩ := hxc
  obtain ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩ : u ∈ (fun u => s * u) '' (Circle.exp '' ball (0 : ℝ) r) :=
    hOc ▸ hx
  exact ⟨θ, by simpa [Real.dist_eq] using hθ, rfl⟩

/-- A curve read in the chart at `c s`, run from `s` with speed `σ`, is continuously
differentiable near zero. -/
theorem eventually_contDiffAt_turn {c : Circle → X} {s : Circle}
    (hc : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ c s) (σ : ℝ) :
    ∀ᶠ u in 𝓝 (0 : ℝ), c (s * Circle.exp (σ * u)) ∈ (chartAt ℂ (c s)).source ∧
      ContDiffAt ℝ 1 (chartAt ℂ (c s) ∘ fun u => c (s * Circle.exp (σ * u))) u := by
  have hrot : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) 1 fun u : ℝ => s * Circle.exp (σ * u) :=
    contMDiff_const.mul ((contMDiff_circleExp.of_le le_top).comp
      (contDiff_const.mul contDiff_id).contMDiff)
  have h0 : s * Circle.exp (σ * 0) = s := by simp
  have hev : ∀ᶠ t in 𝓝 s, ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) 1 c t :=
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 (hc.of_le (by simp))
  have hcont : ContinuousAt (fun u : ℝ => c (s * Circle.exp (σ * u))) 0 :=
    ContinuousAt.comp (g := c) (by rw [h0]; exact hc.continuousAt) hrot.continuous.continuousAt
  filter_upwards [hcont.preimage_mem_nhds ((chartAt ℂ (c s)).open_source.mem_nhds (by simp)),
    (show Tendsto (fun u : ℝ => s * Circle.exp (σ * u)) (𝓝 0) (𝓝 s) by
      simpa using hrot.continuous.tendsto 0).eventually hev] with u hu hcu
  refine ⟨hu, contMDiffAt_iff_contDiffAt.1 ?_⟩
  exact (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) hu).comp u
    (ContMDiffAt.comp u (g := c) hcu (hrot u))

/-- **A chart at a crossing of two curves.** -/
theorem exists_isCrossingChart_of_velocity {A B : Set X} {a b : Circle → X} {s t : Circle}
    (ha : Topology.IsEmbedding a) (hb : Topology.IsEmbedding b)
    (has : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ a s) (hbt : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ b t)
    (h : a s = b t) (hv : (conj (velocity a s) * velocity b t).im ≠ 0)
    (haA : range a ⊆ A) (hbB : range b ⊆ B)
    (hA : ∀ᶠ x in 𝓝 (a s), x ∈ A → x ∈ range a) (hB : ∀ᶠ x in 𝓝 (a s), x ∈ B → x ∈ range b) :
    ∃ c, Manifold3.IsCrossingChart univ A B (a s) c := by
  obtain ⟨σ, hσ, hpos⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      0 < σ * (conj (velocity a s) * velocity b t).im := by
    rcases lt_or_gt_of_ne hv with hlt | hgt
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  set γ₁ : ℝ → X := fun u => a (s * Circle.exp (1 * u))
  set γ₂ : ℝ → X := fun u => b (t * Circle.exp (σ * u))
  have hd₁ : HasDerivAt (chartAt ℂ (a s) ∘ γ₁) (velocity a s) 0 := by
    simpa [γ₁, Function.comp_def] using Gluing.hasDerivAt_velocity has
  have hd₂ : HasDerivAt (chartAt ℂ (a s) ∘ γ₂) ((σ : ℂ) * velocity b t) 0 := by
    have h1 : HasDerivAt (fun u : ℝ => σ * u) σ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul σ
    have h2 := (Gluing.hasDerivAt_velocity hbt).scomp_of_eq (0 : ℝ) h1 (by simp)
    rw [Complex.real_smul] at h2
    rw [h]
    exact h2
  obtain ⟨r, ρ, hr, hrρ, -, Ψ, hΨ, hsub, hsa, hsb, haxis⟩ :=
    FloerAnalysis.exists_straightening_pair (n := 1) one_ne_zero (p := a s) (γ₁ := γ₁) (γ₂ := γ₂)
      (by simp [γ₁]) (by simp [γ₂, h]) (eventually_contDiffAt_turn has 1)
      (by rw [h]; exact eventually_contDiffAt_turn hbt σ) hd₁ hd₂
      (by rwa [mul_left_comm, Complex.im_ofReal_mul])
      (U := fun ρ => {x | (x ∈ A → ∃ θ : ℝ, |θ| < ρ ∧ a (s * Circle.exp θ) = x) ∧
        (x ∈ B → ∃ θ : ℝ, |θ| < ρ ∧ b (t * Circle.exp θ) = x)})
      (fun ρ hρ => by
        filter_upwards [hA, hB, eventually_exists_parameter ha s hρ,
          h ▸ eventually_exists_parameter hb t hρ] with x h1 h2 h3 h4
        exact ⟨fun hx => h3 (h1 hx), fun hx => h4 (h2 hx)⟩)
      one_pos
  refine ⟨(Homeomorph.Set.univ X).toOpenPartialHomeomorph.trans Ψ, ?_, ?_, fun z hz => ?_⟩
  · simp [hΨ.target_eq]
  · simpa [hΨ.map_self] using Ψ.left_inv hΨ.mem_source
  have hzt : z ∈ Ψ.target := hΨ.target_eq ▸ hz
  obtain ⟨hxA, hxB⟩ := hsub (Ψ.map_target hzt)
  have hn : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  show (Ψ.symm z ∈ A ↔ z.im = 0) ∧ (Ψ.symm z ∈ B ↔ z.re = 0)
  refine ⟨⟨fun hm => ?_, fun h0 => ?_⟩, ⟨fun hm => ?_, fun h0 => ?_⟩⟩
  · obtain ⟨θ, hθ, he⟩ := hxA hm
    have := (haxis _ (Ψ.map_target hzt) θ hθ).1 (by simpa [γ₁] using he)
    rwa [Ψ.right_inv hzt] at this
  · rw [show z = (z.re : ℂ) from Complex.ext rfl (by simp [h0]),
      hsa _ ((Complex.abs_re_le_norm z).trans_lt hn)]
    exact haA (mem_range_self _)
  · obtain ⟨θ, hθ, he⟩ := hxB hm
    have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have := (haxis _ (Ψ.map_target hzt) (σ * θ)
      (by rcases hσ with rfl | rfl <;> simpa using hθ)).2
      (by rw [show γ₂ (σ * θ) = b (t * Circle.exp (σ * (σ * θ))) from rfl, ← mul_assoc, hσσ,
        one_mul, he])
    rwa [Ψ.right_inv hzt] at this
  · rw [show z = (z.im : ℂ) * Complex.I from Complex.ext (by simp [h0]) (by simp),
      hsb _ ((Complex.abs_im_le_norm z).trans_lt hn)]
    exact hbB (mem_range_self _)

end Curves

namespace AnalyticBorderedDiagram

open DomainFiniteness

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

/-- **The crossings of a bordered diagram have crossing charts.** -/
theorem exists_isCrossingChart {p : H.Surface} (hp : p ∈ H.alphaSet ∩ H.betaSet) :
    ∃ c, Manifold3.IsCrossingChart univ H.alphaSet H.betaSet p c := by
  have hne : p ≠ H.puncture := fun e => puncture_notMem_betaSet H (e ▸ hp.2)
  obtain ⟨i, s, hs⟩ := exists_alphaCurve H hp.1 hne
  obtain ⟨j, t, ht⟩ : ∃ j t, H.beta j t = p := by simpa [betaSet] using hp.2
  subst hs
  obtain ⟨ha, has⟩ := alphaCurve_spec H i
  obtain ⟨hb, -⟩ := H.circle_spec.1 j
  refine exists_isCrossingChart_of_velocity ha hb.isEmbedding (has s hne).1 (hb.contMDiff t)
    ht.symm ?_ ?_ (subset_iUnion (fun j => range (H.beta j)) j)
    (eventually_mem_range_alphaCurve H hne (mem_range_self s))
    (eventually_mem_range_beta H ⟨t, ht⟩)
  · rcases i with i | i
    exacts [H.transverse.1 i j s t ht.symm, H.transverse.2 i j s t ht.symm]
  · rcases i with i | i
    exacts [(subset_iUnion (fun i => range (H.alpha i)) i).trans
      (subset_union_right.trans subset_union_left),
      (subset_iUnion (fun i => range (H.arc i)) i).trans subset_union_right]

end AnalyticBorderedDiagram

end BorderedFloer

end
