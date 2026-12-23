/-
The change between two chart families along a disc.
-/
import Canon.Lemmas.FloerAnalysis.TR.DiscChart

/-!
# The change between two chart families along a disc

Two families of inverse charts `Φ`, `Φ'` over the plane differ by a change of coordinates.  For
two chart families along the strip from `x` to `y` this is the family of maps
`τ (p, v) = Ψ' (p, Φ (p, v))` of open sets of `ℂ^d`.  It is static in the time at both ends, fixes
zero there, takes real vectors to real vectors on the edges, and the expressions of the equation
in the two families differ by the derivative of `τ` along the fibre.

## Main results

* `FloerAnalysis.GLUA.IsChartFamily`: a smooth family of inverse charts over the plane.
* `FloerAnalysis.GLUA.transition`, `FloerAnalysis.GLUA.transitionDomain`: the change of charts.
* `FloerAnalysis.GLUA.chart_expression_transition`: the two expressions of the equation.
* `FloerAnalysis.GLUA.exists_bound_on_graph`: a continuous function that is static at both ends is
  bounded along a section that tends to zero.
* `FloerAnalysis.GLUA.exists_bound_transition`: this for the derivatives of the change.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric ContinuousLinearMap HeegaardFloer

noncomputable section

namespace FloerAnalysis.GLUA

variable {d : ℕ} {X : Type*} [TopologicalSpace X]

/-- The change from the chart family `Φ` to the family with inverse `Ψ'`. -/
def transition (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (Ψ' : (ℝ × ℝ) × X → Fin d → ℂ)
    (q : (ℝ × ℝ) × (Fin d → ℂ)) : Fin d → ℂ :=
  Ψ' (q.1, Φ q)

/-- The points of `V` whose image lies in the range `W'` of the other family. -/
def transitionDomain (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (V : Set ((ℝ × ℝ) × (Fin d → ℂ)))
    (W' : Set ((ℝ × ℝ) × X)) : Set ((ℝ × ℝ) × (Fin d → ℂ)) :=
  V ∩ (fun q => (q.1, Φ q)) ⁻¹' W'

section Static

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {O : Set ((ℝ × ℝ) × E)} {f : (ℝ × ℝ) × E → F}

/-- If a function on an open set does not depend on the time while this stays in an open set of
times, then neither does its derivative. -/
theorem fderiv_eq_of_static (hO : IsOpen O) {I : Set ℝ} (hI : IsOpen I)
    (h : ∀ q ∈ O, ∀ t : ℝ, q.1.2 ∈ I → t ∈ I →
      ((q.1.1, t), q.2) ∈ O ∧ f ((q.1.1, t), q.2) = f q)
    {q : (ℝ × ℝ) × E} (hq : q ∈ O) {t : ℝ} (hqI : q.1.2 ∈ I) (ht : t ∈ I) :
    fderiv ℝ f ((q.1.1, t), q.2) = fderiv ℝ f q := by
  set c : (ℝ × ℝ) × E := (((0 : ℝ), t - q.1.2), (0 : E))
  have hc : q + c = ((q.1.1, t), q.2) := by simp [c, Prod.ext_iff]
  have hev : f =ᶠ[𝓝 q] fun q' => f (q' + c) := by
    have h₂ : Tendsto (fun q' : (ℝ × ℝ) × E => q'.1.2) (𝓝 q) (𝓝 q.1.2) :=
      (continuous_snd.comp continuous_fst).tendsto q
    have h₃ : Tendsto (fun q' : (ℝ × ℝ) × E => q'.1.2 + (t - q.1.2)) (𝓝 q) (𝓝 t) := by
      simpa using h₂.add_const (t - q.1.2)
    filter_upwards [hO.mem_nhds hq, h₂.eventually_mem (hI.mem_nhds hqI),
      h₃.eventually_mem (hI.mem_nhds ht)] with q' h₁' h₂' h₃'
    rw [show q' + c = ((q'.1.1, q'.1.2 + (t - q.1.2)), q'.2) by simp [c, Prod.ext_iff],
      (h q' h₁' _ h₂' h₃').2]
  rw [hev.fderiv_eq, fderiv_comp_add_right, hc]

variable [FiniteDimensional ℝ E]

/-- A function that is continuous on an open set and static in the time at both ends is bounded
along a section that stays in the set and tends to zero at both ends. -/
theorem exists_bound_on_graph {G : Type*} [NormedAddCommGroup G] {g : (ℝ × ℝ) × E → G}
    (hO : IsOpen O) (hg : ContinuousOn g O) {ξ : ℝ × ℝ → E} (hξ : ContinuousOn ξ strip)
    (hgraph : ∀ p ∈ strip, (p, ξ p) ∈ O) {R : ℝ}
    (hpos : ∀ q ∈ O, ∀ t : ℝ, q.1.2 ∈ Ioi R → t ∈ Ioi R →
      ((q.1.1, t), q.2) ∈ O ∧ g ((q.1.1, t), q.2) = g q)
    (hneg : ∀ q ∈ O, ∀ t : ℝ, q.1.2 ∈ Iio (-R) → t ∈ Iio (-R) →
      ((q.1.1, t), q.2) ∈ O ∧ g ((q.1.1, t), q.2) = g q)
    (hzero : ∀ p ∈ strip, R < |p.2| → (p, (0 : E)) ∈ O)
    (hend : ∀ ε > 0, ∃ T : ℝ, ∀ p ∈ strip, T ≤ |p.2| → ‖ξ p‖ ≤ ε) :
    ∃ C : ℝ, ∀ p ∈ strip, ‖g (p, ξ p)‖ ≤ C := by
  set T₀ := |R| + 1 with hT₀
  have hRT : R < T₀ := (le_abs_self R).trans_lt (lt_add_one _)
  have hT₀' : 0 < T₀ := by positivity
  set K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ {T₀, -T₀}
  have hK : IsCompact K := isCompact_Icc.prod ((toFinite {T₀, -T₀}).isCompact)
  have hsub : K ×ˢ ({0} : Set E) ⊆ O := by
    rintro ⟨⟨s, t⟩, v⟩ ⟨⟨hs, ht⟩, hv⟩
    obtain rfl : v = 0 := hv
    refine hzero _ ⟨hs, mem_univ _⟩ (hRT.trans_le ?_)
    rcases ht with ht | ht <;>
      simp only [show t = _ from ht, abs_neg, abs_of_pos hT₀', le_refl]
  obtain ⟨A, B, -, hB, hKA, hB0, hAB⟩ := generalized_tube_lemma hK isCompact_singleton hO hsub
  obtain ⟨r, hr, hrB⟩ :=
    nhds_basis_closedBall.mem_iff.1 (hB.mem_nhds (hB0 (mem_singleton (0 : E))))
  obtain ⟨T, hT⟩ := hend r hr
  obtain ⟨C₁, hC₁⟩ := (isCompact_Icc.prod (isCompact_Icc (a := -max T T₀) (b := max T T₀))
      ).exists_bound_of_continuousOn
    (hg.comp ((continuousOn_id.prodMk hξ).mono
      (prod_mono (subset_refl (Icc (0 : ℝ) 1)) (subset_univ _)))
      fun p hp => hgraph p ⟨hp.1, mem_univ _⟩)
  obtain ⟨C₂, hC₂⟩ := (hK.prod (isCompact_closedBall (0 : E) r)).exists_bound_of_continuousOn
    (hg.mono ((prod_mono hKA hrB).trans hAB))
  refine ⟨max C₁ C₂, fun p hp => ?_⟩
  by_cases hpt : |p.2| ≤ max T T₀
  · exact (hC₁ p ⟨hp.1, abs_le.1 hpt⟩).trans (le_max_left _ _)
  have hlt := not_le.1 hpt
  have hv : ξ p ∈ closedBall (0 : E) r :=
    mem_closedBall_zero_iff.2 (hT p hp ((le_max_left _ _).trans hlt.le))
  rcases lt_abs.1 ((le_max_right T T₀).trans_lt hlt) with h | h
  · have h' := (hpos (p, ξ p) (hgraph p hp) T₀ (hRT.trans h) hRT).2
    exact h' ▸ (hC₂ ((p.1, T₀), ξ p) ⟨⟨hp.1, Or.inl rfl⟩, hv⟩).trans (le_max_right _ _)
  · have h₁ : p.2 < -R := by linarith
    have h' := (hneg (p, ξ p) (hgraph p hp) (-T₀) h₁ (neg_lt_neg hRT)).2
    exact h' ▸ (hC₂ ((p.1, -T₀), ξ p) ⟨⟨hp.1, Or.inr rfl⟩, hv⟩).trans (le_max_right _ _)

end Static

variable [ChartedSpace (Fin d → ℂ) X]

/-- A family `Φ` of inverse charts over the plane with inverse `Ψ`: smooth with invertible fibre
derivative on the open set `V`, with smooth inverse on the open set `W`. -/
structure IsChartFamily (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (Ψ : (ℝ × ℝ) × X → Fin d → ℂ)
    (V : Set ((ℝ × ℝ) × (Fin d → ℂ))) (W : Set ((ℝ × ℝ) × X)) : Prop where
  isOpen_source : IsOpen V
  isOpen_target : IsOpen W
  contMDiffOn : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ Φ V
  isInvertible : ∀ q ∈ V, (GLUB.fibreDeriv Φ q).IsInvertible
  contMDiffOn_inverse :
    ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ Ψ W
  left_inv : ∀ q ∈ V, (q.1, Φ q) ∈ W ∧ Ψ (q.1, Φ q) = q.2
  right_inv : ∀ q ∈ W, (q.1, Ψ q) ∈ V ∧ Φ (q.1, Ψ q) = q.2

variable {Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ Ψ' : (ℝ × ℝ) × X → Fin d → ℂ}
  {V V' : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W W' : Set ((ℝ × ℝ) × X)}

/-- A chart family along a disc is a family of inverse charts. -/
theorem _root_.FloerAnalysis.TR.IsDiscChart.isChartFamily {Tα Tβ : Set X} {x y : X} {ρ R : ℝ}
    (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) : IsChartFamily Φ Ψ V W :=
  ⟨h.isOpen_source, h.isOpen_target, h.contMDiffOn, h.isInvertible, h.contMDiffOn_inverse,
    h.left_inv, h.right_inv⟩

section Families

variable (h : IsChartFamily Φ Ψ V W) (h' : IsChartFamily Φ' Ψ' V' W')

include h h'

/-- The change of charts is defined on an open set. -/
theorem isOpen_transitionDomain : IsOpen (transitionDomain Φ V W') :=
  (continuousOn_fst.prodMk h.contMDiffOn.continuousOn).isOpen_inter_preimage h.isOpen_source
    h'.isOpen_target

/-- The change of charts is smooth. -/
theorem contDiffOn_transition : ContDiffOn ℝ ∞ (transition Φ Ψ') (transitionDomain Φ V W') :=
  contMDiffOn_iff_contDiffOn.1 <| h'.contMDiffOn_inverse.comp
    ((contMDiffOn_iff_contDiffOn.2 contDiff_fst.contDiffOn).prodMk
      (h.contMDiffOn.mono inter_subset_left)) fun _ hq => hq.2

omit h in
/-- The changed value is the value in the other family. -/
theorem apply_transition {q : (ℝ × ℝ) × (Fin d → ℂ)} (hq : q ∈ transitionDomain Φ V W') :
    (q.1, transition Φ Ψ' q) ∈ V' ∧ Φ' (q.1, transition Φ Ψ' q) = Φ q :=
  h'.right_inv _ hq.2

omit h in
/-- Two values of one point are changed into each other. -/
theorem transition_eq_of_eq {q : (ℝ × ℝ) × (Fin d → ℂ)} (hq : q ∈ V) {w : Fin d → ℂ}
    (hw : (q.1, w) ∈ V') (he : Φ' (q.1, w) = Φ q) :
    q ∈ transitionDomain Φ V W' ∧ transition Φ Ψ' q = w := by
  obtain ⟨hW, hΨ⟩ := h'.left_inv _ hw
  rw [he] at hW hΨ
  exact ⟨⟨hq, hW⟩, hΨ⟩

/-- The change back undoes the change. -/
theorem transition_transition {q : (ℝ × ℝ) × (Fin d → ℂ)} (hq : q ∈ transitionDomain Φ V W') :
    (q.1, transition Φ Ψ' q) ∈ transitionDomain Φ' V' W ∧
      transition Φ' Ψ (q.1, transition Φ Ψ' q) = q.2 :=
  transition_eq_of_eq h (apply_transition h' hq).1 hq.1 (apply_transition h' hq).2.symm

/-- The derivative of a family through the other one and the change. -/
theorem flatDeriv_transition {q : (ℝ × ℝ) × (Fin d → ℂ)} (hq : q ∈ transitionDomain Φ V W')
    (w : (ℝ × ℝ) × (Fin d → ℂ)) :
    (GLUB.flatDeriv Φ q w : Fin d → ℂ) =
      GLUB.flatDeriv Φ' (q.1, transition Φ Ψ' q) (w.1, fderiv ℝ (transition Φ Ψ') q w) := by
  set τ := transition Φ Ψ'
  have hO := isOpen_transitionDomain h h'
  have hτd : DifferentiableAt ℝ τ q :=
    ((contDiffOn_transition h h').contDiffAt (hO.mem_nhds hq)).differentiableAt (by simp)
  have hg : HasFDerivAt (fun q : (ℝ × ℝ) × (Fin d → ℂ) => (q.1, τ q))
      ((fst ℝ (ℝ × ℝ) (Fin d → ℂ)).prod (fderiv ℝ τ q)) q :=
    hasFDerivAt_fst.prodMk hτd.hasFDerivAt
  have hΦ' : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ' (q.1, τ q) :=
    (h'.contMDiffOn.contMDiffAt (h'.isOpen_source.mem_nhds (apply_transition h' hq).1)
      ).mdifferentiableAt (by simp)
  have hev : Φ =ᶠ[𝓝 q] fun q' => Φ' (q'.1, τ q') :=
    mem_of_superset (hO.mem_nhds hq) fun q' hq' => (apply_transition h' hq').2.symm
  have hc := mfderiv_comp (I := 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)))
    (I' := 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ))) (I'' := 𝓘(ℝ, Fin d → ℂ)) q hΦ'
    hg.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, hg.fderiv] at hc
  show mfderiv 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ q w = _
  rw [hev.mfderiv_eq]
  exact ContinuousLinearMap.ext_iff.1 hc w

/-- The derivative of the change along the fibre is the quotient of those of the two families. -/
theorem fibreDeriv_transition {q : (ℝ × ℝ) × (Fin d → ℂ)} (hq : q ∈ transitionDomain Φ V W')
    (v : Fin d → ℂ) :
    GLUB.fibreDeriv Φ q v =
      GLUB.fibreDeriv Φ' (q.1, transition Φ Ψ' q) (fderiv ℝ (transition Φ Ψ') q (0, v)) :=
  flatDeriv_transition h h' hq _

/-- The derivatives along the fibre of the two changes of charts are inverse to each other. -/
theorem fderiv_transition_fderiv_transition {q : (ℝ × ℝ) × (Fin d → ℂ)}
    (hq : q ∈ transitionDomain Φ V W') (w : Fin d → ℂ) :
    fderiv ℝ (transition Φ' Ψ) (q.1, transition Φ Ψ' q)
      (0, fderiv ℝ (transition Φ Ψ') q (0, w)) = w := by
  obtain ⟨hm, he⟩ := transition_transition h h' hq
  refine (h.isInvertible q hq.1).bijective.1 ?_
  have h₂ := fibreDeriv_transition h' h hm (fderiv ℝ (transition Φ Ψ') q (0, w))
  rw [he] at h₂
  exact h₂.symm.trans (fibreDeriv_transition h h' hq w).symm

/-- The derivative along the strip of a family through the other one and the change. -/
theorem baseDeriv_transition {q : (ℝ × ℝ) × (Fin d → ℂ)} (hq : q ∈ transitionDomain Φ V W')
    (w : ℝ × ℝ) :
    GLUB.baseDeriv Φ q w = GLUB.baseDeriv Φ' (q.1, transition Φ Ψ' q) w +
      GLUB.fibreDeriv Φ' (q.1, transition Φ Ψ' q) (fderiv ℝ (transition Φ Ψ') q (w, 0)) := by
  refine (flatDeriv_transition h h' hq (w, 0)).trans ?_
  show _ = GLUB.flatDeriv Φ' _ (w, 0) + GLUB.flatDeriv Φ' _ (0, _)
  rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  rfl

/-- The expressions of the equation in the two families: if `(g, k)` are derivatives of a value
`v`, then those of the changed value are the derivative of the change at `((1, 0), g)` and
`((0, 1), k)`, and the new expression is the fibre derivative of the change of the old one. -/
theorem chart_expression_transition
    (J : ℝ → ∀ z : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) z)
    {q : (ℝ × ℝ) × (Fin d → ℂ)} (hq : q ∈ transitionDomain Φ V W') (g k : Fin d → ℂ) :
    fderiv ℝ (transition Φ Ψ') q ((1, 0), g) +
        GLUB.chartA Φ' J (q.1, transition Φ Ψ' q)
          (fderiv ℝ (transition Φ Ψ') q ((0, 1), k)) +
        GLUB.chartB Φ' J (q.1, transition Φ Ψ' q) =
      fderiv ℝ (transition Φ Ψ') q
        (0, g + GLUB.chartA Φ J q k + GLUB.chartB Φ J q) := by
  set τ := transition Φ Ψ'
  have hf' : (GLUB.fibreDeriv Φ' (q.1, τ q)).IsInvertible :=
    h'.isInvertible _ (apply_transition h' hq).1
  have he : Φ' (q.1, τ q) = Φ q := (apply_transition h' hq).2
  have hf := h.isInvertible _ hq.1
  refine hf'.bijective.1 ?_
  have hsplit : ∀ (w : ℝ × ℝ) (v : Fin d → ℂ),
      GLUB.fibreDeriv Φ' (q.1, τ q) (fderiv ℝ τ q (w, v)) =
        GLUB.baseDeriv Φ q w - GLUB.baseDeriv Φ' (q.1, τ q) w + GLUB.fibreDeriv Φ q v := by
    intro w v
    have he : (w, v) = (w, (0 : Fin d → ℂ)) + (0, v) := by simp
    rw [baseDeriv_transition h h' hq, fibreDeriv_transition h h' hq, he, map_add, map_add]
    abel
  rw [← fibreDeriv_transition h h' hq]
  simp only [map_add, GLUB.chartA, GLUB.chartB, ContinuousLinearMap.comp_apply,
    hf.self_apply_inverse, hf'.self_apply_inverse, hsplit, map_sub, he]
  abel

/-- Where both families read one set as the real vectors, the derivative of the change along the
fibre takes real vectors to real vectors. -/
theorem fderiv_transition_mem_realVectors {S : Set X} {ρ ρ' : ℝ} {p : ℝ × ℝ}
    (hS : ∀ v ∈ ball (0 : Fin d → ℂ) ρ, Φ (p, v) ∈ S ↔ v ∈ realVectors d)
    (hS' : ∀ v ∈ ball (0 : Fin d → ℂ) ρ', Φ' (p, v) ∈ S ↔ v ∈ realVectors d)
    {v : Fin d → ℂ} (hv : v ∈ ball 0 ρ) (hvr : v ∈ realVectors d)
    (hm : (p, v) ∈ transitionDomain Φ V W') (hv' : transition Φ Ψ' (p, v) ∈ ball 0 ρ')
    {w : Fin d → ℂ} (hw : w ∈ realVectors d) :
    fderiv ℝ (transition Φ Ψ') (p, v) (0, w) ∈ realVectors d := by
  set τ := transition Φ Ψ'
  have hO := isOpen_transitionDomain h h'
  set c : ℝ → (ℝ × ℝ) × (Fin d → ℂ) := fun r => (p, v + r • w)
  have hc : HasDerivAt c (0, w) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) p).prodMk
      (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v)
  have hc0 : c 0 = (p, v) := by simp [c]
  have hτd : DifferentiableAt ℝ τ (p, v) :=
    ((contDiffOn_transition h h').contDiffAt (hO.mem_nhds hm)).differentiableAt (by simp)
  have hd : HasDerivAt (fun r => τ (c r)) (fderiv ℝ τ (p, v) (0, w)) 0 :=
    hτd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc hc0.symm
  have hcont : Tendsto c (𝓝 0) (𝓝 (p, v)) := hc0 ▸ hc.continuousAt.tendsto
  have hb : ∀ᶠ r in 𝓝 (0 : ℝ), v + r • w ∈ ball (0 : Fin d → ℂ) ρ :=
    ((continuous_snd.tendsto (p, v)).comp hcont).eventually_mem (isOpen_ball.mem_nhds hv)
  have hb' : ∀ᶠ r in 𝓝 (0 : ℝ), τ (c r) ∈ ball (0 : Fin d → ℂ) ρ' :=
    (hτd.continuousAt.tendsto.comp hcont).eventually_mem (isOpen_ball.mem_nhds hv')
  have hreal : ∀ᶠ r in 𝓝 (0 : ℝ), τ (c r) ∈ realVectors d := by
    filter_upwards [hb, hb', hcont.eventually_mem (hO.mem_nhds hm)] with r hr hr' hrO
    have hrv : v + r • w ∈ realVectors d := fun k => by simp [hvr k, hw k]
    have he := (apply_transition h' hrO).2
    exact (hS' _ hr').1 (he ▸ (hS _ hr).2 hrv)
  intro k
  have him := (Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℂ) k)
    ).hasFDerivAt.comp_hasDerivAt 0 hd
  exact him.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
    (hreal.mono fun r hr => hr k))

end Families

section Disc

variable {Tα Tβ : Set X} {x y : X} {ρ ρ' R R' : ℝ}
  (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (h' : TR.IsDiscChart Tα Tβ x y Φ' Ψ' V' W' ρ' R')

include h h'

/-- The change does not depend on the time after both families stop to. -/
theorem transition_static_pos {R₁ : ℝ} (hR : R ≤ R₁) (hR' : R' ≤ R₁) :
    ∀ q ∈ transitionDomain Φ V W', ∀ t : ℝ, q.1.2 ∈ Ioi R₁ → t ∈ Ioi R₁ →
      ((q.1.1, t), q.2) ∈ transitionDomain Φ V W' ∧
        transition Φ Ψ' ((q.1.1, t), q.2) = transition Φ Ψ' q := by
  intro q hq t hqt ht
  obtain ⟨hV, hΦ⟩ := h.static_pos q t hq.1 (hR.trans_lt hqt) (hR.trans_lt ht)
  obtain ⟨hV', hΦ'⟩ := h'.static_pos _ t (apply_transition h'.isChartFamily hq).1
    (hR'.trans_lt hqt) (hR'.trans_lt ht)
  exact transition_eq_of_eq h'.isChartFamily hV hV'
    (hΦ'.symm.trans ((apply_transition h'.isChartFamily hq).2.trans hΦ))

/-- The change does not depend on the time before both families start to. -/
theorem transition_static_neg {R₁ : ℝ} (hR : R ≤ R₁) (hR' : R' ≤ R₁) :
    ∀ q ∈ transitionDomain Φ V W', ∀ t : ℝ, q.1.2 ∈ Iio (-R₁) → t ∈ Iio (-R₁) →
      ((q.1.1, t), q.2) ∈ transitionDomain Φ V W' ∧
        transition Φ Ψ' ((q.1.1, t), q.2) = transition Φ Ψ' q := by
  intro q hq t hqt ht
  obtain ⟨hV, hΦ⟩ := h.static_neg q t hq.1 (hqt.trans_le (neg_le_neg hR))
    (ht.trans_le (neg_le_neg hR))
  obtain ⟨hV', hΦ'⟩ := h'.static_neg _ t (apply_transition h'.isChartFamily hq).1
    (hqt.trans_le (neg_le_neg hR')) (ht.trans_le (neg_le_neg hR'))
  exact transition_eq_of_eq h'.isChartFamily hV hV'
    (hΦ'.symm.trans ((apply_transition h'.isChartFamily hq).2.trans hΦ))

/-- Zero is changed into zero at both ends. -/
theorem transition_zero {p : ℝ × ℝ} (hp : p ∈ strip) (hR : R < |p.2|) (hR' : R' < |p.2|) :
    (p, (0 : Fin d → ℂ)) ∈ transitionDomain Φ V W' ∧ transition Φ Ψ' (p, 0) = 0 := by
  have hm : (p, (0 : Fin d → ℂ)) ∈ V := h.subset_source ⟨hp, mem_ball_self h.radius_pos⟩
  have hm' : (p, (0 : Fin d → ℂ)) ∈ V' := h'.subset_source ⟨hp, mem_ball_self h'.radius_pos⟩
  refine transition_eq_of_eq h'.isChartFamily hm hm' ?_
  rcases le_total 0 p.2 with hs | hs
  · rw [abs_of_nonneg hs] at hR hR'
    rw [h.zero_pos p hm hR, h'.zero_pos p hm' hR']
  · rw [abs_of_nonpos hs] at hR hR'
    rw [h.zero_neg p hm (by linarith), h'.zero_neg p hm' (by linarith)]

/-- The change and its first two derivatives are bounded along a section that stays where it is
defined and tends to zero. -/
theorem exists_bound_transition {ξ : ℝ × ℝ → Fin d → ℂ} (hξ : ContinuousOn ξ strip)
    (hgraph : ∀ p ∈ strip, (p, ξ p) ∈ transitionDomain Φ V W')
    (hend : ∀ ε > 0, ∃ T : ℝ, ∀ p ∈ strip, T ≤ |p.2| → ‖ξ p‖ ≤ ε) :
    ∃ C : ℝ, ∀ p ∈ strip, ‖fderiv ℝ (transition Φ Ψ') (p, ξ p)‖ ≤ C ∧
      ‖fderiv ℝ (fderiv ℝ (transition Φ Ψ')) (p, ξ p)‖ ≤ C := by
  set R₁ := max R R'
  have hO := isOpen_transitionDomain h.isChartFamily h'.isChartFamily
  have hτ := contDiffOn_transition h.isChartFamily h'.isChartFamily
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ (transition Φ Ψ')) (transitionDomain Φ V W') :=
    hτ.fderiv_of_isOpen hO le_rfl
  have hz : ∀ p ∈ strip, R₁ < |p.2| → (p, (0 : Fin d → ℂ)) ∈ transitionDomain Φ V W' :=
    fun p hp hpR => (transition_zero h h' hp ((le_max_left _ _).trans_lt hpR)
      ((le_max_right _ _).trans_lt hpR)).1
  have hp₁ := transition_static_pos h h' (le_max_left R R') (le_max_right R R')
  have hn₁ := transition_static_neg h h' (le_max_left R R') (le_max_right R R')
  have hp₂ : ∀ q ∈ transitionDomain Φ V W', ∀ t : ℝ, q.1.2 ∈ Ioi R₁ → t ∈ Ioi R₁ →
      ((q.1.1, t), q.2) ∈ transitionDomain Φ V W' ∧
        fderiv ℝ (transition Φ Ψ') ((q.1.1, t), q.2) = fderiv ℝ (transition Φ Ψ') q :=
    fun q hq t hqt ht => ⟨(hp₁ q hq t hqt ht).1, fderiv_eq_of_static hO isOpen_Ioi hp₁ hq hqt ht⟩
  have hn₂ : ∀ q ∈ transitionDomain Φ V W', ∀ t : ℝ, q.1.2 ∈ Iio (-R₁) → t ∈ Iio (-R₁) →
      ((q.1.1, t), q.2) ∈ transitionDomain Φ V W' ∧
        fderiv ℝ (transition Φ Ψ') ((q.1.1, t), q.2) = fderiv ℝ (transition Φ Ψ') q :=
    fun q hq t hqt ht => ⟨(hn₁ q hq t hqt ht).1, fderiv_eq_of_static hO isOpen_Iio hn₁ hq hqt ht⟩
  obtain ⟨C₁, hC₁⟩ := exists_bound_on_graph hO hd.continuousOn hξ hgraph hp₂ hn₂ hz hend
  obtain ⟨C₂, hC₂⟩ := exists_bound_on_graph hO (hd.continuousOn_fderiv_of_isOpen hO (by simp))
    hξ hgraph
    (fun q hq t hqt ht => ⟨(hp₁ q hq t hqt ht).1,
      fderiv_eq_of_static hO isOpen_Ioi hp₂ hq hqt ht⟩)
    (fun q hq t hqt ht => ⟨(hn₁ q hq t hqt ht).1,
      fderiv_eq_of_static hO isOpen_Iio hn₂ hq hqt ht⟩) hz hend
  exact ⟨max C₁ C₂, fun p hp => ⟨(hC₁ p hp).trans (le_max_left _ _),
    (hC₂ p hp).trans (le_max_right _ _)⟩⟩

end Disc

end FloerAnalysis.GLUA
