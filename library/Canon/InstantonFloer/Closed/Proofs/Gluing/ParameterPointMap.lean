/-
Small decaying corrections with a parameter as points of the moduli space of a contraction.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.ContractionPoints
import Canon.InstantonFloer.Closed.Proofs.Gluing.IndexOneCorrections
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PointMap

/-!
# Corrections with a parameter as points of the moduli space of a contraction

Along a contraction at fixed frames let corrections of a smooth path between transforms of
representatives, indexed by a set in a normed group, come with parameters inside the interval and
be decaying sections that solve the equation at their parameter with one line of kernel with it,
of the size of the index and Lipschitz in it.  Their transforms to the temporal gauge, with the
parameters, are points of the moduli space, Lipschitz on bounded sets, and the products with
bounded forms orthogonal to the orbit of the path read them to first order, uniformly in time.

## Main results

* `FarTopology.InstantonClosed.exists_parameterPointMap`: the map to the moduli space.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  {H : Homotopy P π P' π'} {K : Homotopy P' π' P π} {T : ℝ} {c : ℝ → ℝ → ℕ → ℝ}
  {F : ℝ → OrientedFrame o} {R₀ : ℝ} {d : OrientationData P π}
  {a z : IrreducibleCriticalClass P π}

/-- **Corrections with a parameter as points**: the map to the moduli space of the contraction,
Lipschitz on bounded sets, with the path itself at zero, and read to first order. -/
theorem exists_parameterPointMap
    (hF : ∀ i j, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × M => e.transition (F p.1) p.2 i j)
    (hFT : ∀ t, R₀ ≤ |t| → F t = e) (x₀ : parametrisedModuli H K T c (fun _ => F) d a z)
    {g₀ : M → ℍ[ℝ]} (hg₀ : g₀ ∈ gaugeGroup M) {A : ℝ → Form M}
    (hA : IsEndPath e (d.rep a) (gaugeTransform e g₀ (d.rep z)) A) {Ha : ℝ}
    (hAb : ∀ t i x, ‖A t i x‖ ≤ Ha) {X : Type*} [NormedAddCommGroup X] {W : Set X} {r : X → ℝ}
    (hr : ∀ w ∈ W, r w ∈ Ioo (0 : ℝ) 1) (hrc : ContinuousOn r W) (v : X → PairPath M) {δ C : ℝ}
    (hδ : 0 < δ) (hC : 0 ≤ C) (hsec : ∀ w ∈ W, v w ∈ sections e)
    (heq : ∀ w ∈ W, ∀ t i x, deriv (fun s => A s i x) t -
        pathField e F (contractionGradient H K T c (r w)) t (A t) i x +
      (pathLinearization e F (contractionGradient H K T c (r w)) A (v w) t).2 i x -
        (pathRemainder e F (contractionGradient H K T c (r w)) t (A t) (v w t)).2 i x = 0)
    (hline : ∀ w ∈ W, ∃ (τ₀ : ℝ) (k : PairPath M), k ∈ sections e ∧ (τ₀ ≠ 0 ∨ k ≠ 0) ∧
      pathLinearization e F (contractionGradient H K T c (r w)) (fun t => A t + (v w t).2) k +
          timeBracket (fun t => (v w t).1) k +
        τ₀ • parameterColumn e (fun _ => F) (contractionGradient H K T c) (r w)
          (fun t => A t + (v w t).2) = 0 ∧
      ∀ τ, ∀ l ∈ sections e,
        pathLinearization e F (contractionGradient H K T c (r w)) (fun t => A t + (v w t).2) l +
            timeBracket (fun t => (v w t).1) l +
          τ • parameterColumn e (fun _ => F) (contractionGradient H K T c) (r w)
            (fun t => A t + (v w t).2) = 0 →
          ∃ s : ℝ, τ = s * τ₀ ∧ l = s • k)
    (hsize : ∀ w ∈ W, ∀ t x, ‖(v w t).1 x‖ ≤ C * ‖w‖ * Real.exp (-δ * |t|) ∧
      ∀ i, ‖e.deriv i (v w t).1 x‖ ≤ C * ‖w‖ * Real.exp (-δ * |t|) ∧
        ‖(v w t).2 i x‖ ≤ C * ‖w‖)
    (hdiff : ∀ w ∈ W, ∀ w' ∈ W, ∀ t x,
      ‖(v w t).1 x - (v w' t).1 x‖ ≤ C * ‖w - w'‖ * Real.exp (-δ * |t|) ∧
      ∀ i, ‖e.deriv i (v w t).1 x - e.deriv i (v w' t).1 x‖ ≤
          C * ‖w - w'‖ * Real.exp (-δ * |t|) ∧
        ‖(v w t).2 i x - (v w' t).2 i x‖ ≤ C * ‖w - w'‖) :
    ∃ Θ : X → parametrisedModuli H K T c (fun _ => F) d a z,
      (∀ w ∈ W, (Θ w).1.1 = r w ∧ ∃ u : ℝ → M → ℍ[ℝ], IsSmoothFamily u ∧
        (∀ t, u t ∈ gaugeGroup M) ∧
        (∀ t x, HasDerivAt (fun s => u s x) (-(v w t).1 x * u t x) t) ∧
        (∀ x, Tendsto (fun t => u t x) atBot (𝓝 1)) ∧
        ∀ t x i, (Θ w).1.2 (t, x) i = gaugeTransform (F t) (u t) (A t + (v w t).2) i x) ∧
      (∀ R, ∃ L, ∀ w ∈ W, ∀ w' ∈ W, ‖w‖ ≤ R → ‖w'‖ ≤ R → ∀ p i,
        ‖(Θ w).1.2 p i - (Θ w').1.2 p i‖ ≤ L * ‖w - w'‖) ∧
      ContinuousOn Θ W ∧
      ((0 : X) ∈ W → ∀ t x i, (Θ 0).1.2 (t, x) i = A t i x) ∧
      ∀ Hh : ℝ, ∃ C' ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ t (h : Form M), IsConnection h →
        (∀ i x, ‖h i x‖ ≤ Hh) →
        (∀ ψ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ →
          l2Inner e (fun i x => covDeriv (F t) (A t) ψ i x) h = 0) →
        ∀ w ∈ W, ∀ w' ∈ W, ‖w‖ ≤ ρ₀ → ‖w'‖ ≤ ρ₀ →
          |l2Inner e (pathForm (Θ w).1.2 t) h - l2Inner e (pathForm (Θ w').1.2 t) h -
              l2Inner e ((v w t).2 - (v w' t).2) h| ≤ C' * max ‖w‖ ‖w'‖ * ‖w - w'‖ := by
  classical
  choose! u Q hQ hu hug hud hlim hform using fun (w : X) (hw : w ∈ W) =>
    exists_mem_parametrisedModuli_of_section hF hFT (hr w hw) hg₀ hA (hsec w hw) (heq w hw)
      (hline w hw)
  set Θ : X → parametrisedModuli H K T c (fun _ => F) d a z := fun w =>
    if hw : w ∈ W then ⟨(r w, Q w), hQ w hw⟩ else x₀
  have hΘ : ∀ w (hw : w ∈ W), (Θ w).1.1 = r w ∧ ∀ t x i,
      (Θ w).1.2 (t, x) i = gaugeTransform (F t) (u w t) (A t + (v w t).2) i x := by
    intro w hw
    simp only [Θ, dif_pos hw]
    exact ⟨trivial, hform w hw⟩
  obtain ⟨Λ, hΛ0, hΛ⟩ := exists_abs_transition_le (e := e) hF (a₀ := -|R₀|) (b₀ := |R₀|)
    (fun t ht => by
      rw [hFT t ((le_abs_self R₀).trans ((le_neg_of_le_neg ht).trans (neg_le_abs t))),
        hFT _ ((le_abs_self R₀).trans (by rw [abs_neg, abs_abs]))])
    (fun t ht => by
      rw [hFT t (((le_abs_self R₀).trans ht).trans (le_abs_self t)),
        hFT _ ((le_abs_self R₀).trans (le_abs_self _))])
  have hU := fun w (hw : w ∈ W) => And.intro (hu w hw) (And.intro (hug w hw)
    (And.intro (hud w hw) (hlim w hw)))
  have hlip : ∀ R, ∃ L, ∀ w ∈ W, ∀ w' ∈ W, ‖w‖ ≤ R → ‖w'‖ ≤ R → ∀ p i,
      ‖(Θ w).1.2 p i - (Θ w').1.2 p i‖ ≤ L * ‖w - w'‖ := fun R => by
    obtain ⟨L, hL⟩ := exists_norm_temporalPoint_sub_le (e := e) hΛ hAb hδ hC hsec hsize hdiff hU R
    refine ⟨L, fun w hw w' hw' hR hR' ⟨t, x⟩ i => ?_⟩
    rw [(hΘ w hw).2, (hΘ w' hw').2]
    exact hL w hw w' hw' hR hR' t x i
  refine ⟨Θ, fun w hw => ⟨(hΘ w hw).1, u w, hu w hw, hug w hw, hud w hw, hlim w hw, (hΘ w hw).2⟩,
    hlip, Topology.IsInducing.subtypeVal.continuousOn_iff.2
      ((hrc.congr fun w hw => (hΘ w hw).1).prodMk (continuousOn_of_norm_sub_le hlip)),
    fun h0 t x i => ?_, fun Hh => ?_⟩
  · rw [(hΘ 0 h0).2, gaugeTransform_of_zero_section (fun s y => ⟨norm_le_zero_iff.1 (by
      simpa using (hsize 0 h0 s y).1), fun j => norm_le_zero_iff.1 (by
        simpa using ((hsize 0 h0 s y).2 j).2)⟩) (hud 0 h0) (hlim 0 h0)]
  · obtain ⟨C', ρ₀, hρ₀, hread⟩ := exists_abs_temporalPoint_reading_sub_le hΛ hAb hδ hC hsec hsize
      hdiff hU hΛ0 hA.1 Hh
    refine ⟨C', ρ₀, hρ₀, fun t h hh hhb horth w hw w' hw' hρ hρ' => ?_⟩
    rw [l2Inner_pathForm_sub _ _ t fun i => (hh i).1.continuous]
    simp only [pathForm, (hΘ w hw).2, (hΘ w' hw').2]
    exact hread t h hh hhb horth w hw w' hw' hρ hρ'

end FarTopology.InstantonClosed

end
