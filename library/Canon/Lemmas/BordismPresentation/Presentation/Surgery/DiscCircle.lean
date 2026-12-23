/-
The boundary of an embedded up disc is an upper circle.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.SlabPiece

/-!
# Boundaries of up discs

An up disc which is continuous on the closed unit disc and lies there, off its centre, above the
level of the centre has an upper circle as boundary: the circles about the centre shrink to the
small ones above that level.  Such a disc lifts through an embedding which is a local
diffeomorphism at the centre and whose range contains it.

## Main results

* `BordismPresentation.Surgery.IsUpDisc.exists_upperCircle`: the boundary.
* `BordismPresentation.Surgery.IsUpDisc.exists_lift`: the lift.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Function

noncomputable section

namespace BordismPresentation.Surgery

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W] {f : W → ℝ} {p : W}

/-- The circles `r • u`, `0 ≤ r ≤ 1`, stay in the closed disc. -/
theorem smul_discBoundary_mem {r : ℝ} (h₀ : 0 ≤ r) (h₁ : r ≤ 1) (u : Circle) :
    r • (discBoundary u : EuclideanSpace ℝ (Fin 2)) ∈ closedBall 0 1 := by
  rw [mem_closedBall_zero_iff, norm_smul, norm_discBoundary, mul_one, Real.norm_of_nonneg h₀]
  exact h₁

namespace IsUpDisc

/-- **The boundary of an up disc**, continuous on the closed disc and above the level of its
centre there, is an upper circle. -/
theorem exists_upperCircle {δ : EuclideanSpace ℝ (Fin 2) → W} (h : IsUpDisc I f p δ)
    (hc : ContinuousOn δ (closedBall 0 1))
    (habove : ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, v ≠ 0 → f p < f (δ v)) :
    ∃ σ : C(Circle, W), (∀ u, σ u = δ (discBoundary u)) ∧ IsUpperCircle I f p σ := by
  have hb : Continuous fun u => (discBoundary u : EuclideanSpace ℝ (Fin 2)) :=
    continuous_subtype_val.comp continuous_discBoundary
  let σ : C(Circle, W) := ⟨fun u => δ (discBoundary u),
    hc.comp_continuous hb fun u => (discBoundary u).2⟩
  refine ⟨σ, fun u => rfl, δ, h, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with r hr
  -- the radius at the time `t`
  let ρ : unitInterval → ℝ := fun t => r + (t : ℝ) * (1 - r)
  have hρ : ∀ t, 0 < ρ t ∧ ρ t ≤ 1 := fun t =>
    ⟨by nlinarith [t.2.1, hr.1, hr.2], by nlinarith [t.2.2, hr.2]⟩
  let K : C(unitInterval × Circle, W) :=
    ⟨fun q => δ (ρ q.1 • (discBoundary q.2 : EuclideanSpace ℝ (Fin 2))), hc.comp_continuous
      (((continuous_const.add ((continuous_subtype_val.comp continuous_fst).mul
        continuous_const))).smul (hb.comp continuous_snd))
      fun q => smul_discBoundary_mem (hρ q.1).1.le (hρ q.1).2 q.2⟩
  have hK : ∀ q, f p < f (K q) := fun q => habove _
    (smul_discBoundary_mem (hρ q.1).1.le (hρ q.1).2 q.2)
    (smul_ne_zero (hρ q.1).1.ne' fun e => by simpa [e] using norm_discBoundary q.2)
  let a : C(Circle, W) := ⟨fun u => K (0, u), K.continuous.comp (by fun_prop)⟩
  refine ⟨a, fun u => by simp [a, K, ρ], ?_⟩
  let L : C(unitInterval × Circle, {x | f p < f x}) :=
    ⟨fun q => ⟨K q, hK q⟩, K.continuous.subtype_mk _⟩
  refine ⟨L.comp ⟨fun u => (0, u), by fun_prop⟩, L.comp ⟨fun u => (1, u), by fun_prop⟩,
    fun u => rfl, fun u => by simp [L, K, ρ, σ], .inl ⟨⟨L, fun u => rfl, fun u => rfl⟩⟩⟩

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {V : Type*} [TopologicalSpace V]
  [ChartedSpace H' V] [CompactSpace V] [T2Space W]

/-- **Lifts of up discs.**  An up disc on the closed unit disc whose image lies in the range of an
embedding lifts to an up disc of the function pulled back, when the embedding is a local
diffeomorphism at the point over the centre. -/
theorem exists_lift {n : ℕ} {δ : EuclideanSpace ℝ (Fin n) → W} {j : V → W} (hj : Continuous j)
    (hinj : Injective j) {p₁ : V} (hp : j p₁ = p) (h : IsUpDisc I f p δ)
    (hc : ContinuousOn δ (closedBall 0 1))
    (hrange : MapsTo δ (closedBall 0 1) (range j))
    (hloc : ∃ g : W → V, MDifferentiableAt I J g p ∧ ∀ᶠ y in 𝓝 p, y ∈ range j → j (g y) = y) :
    ∃ δ' : EuclideanSpace ℝ (Fin n) → V, IsUpDisc J (f ∘ j) p₁ δ' ∧
      ContinuousOn δ' (closedBall 0 1) ∧ ∀ v ∈ closedBall 0 1, j (δ' v) = δ v := by
  have : Nonempty V := ⟨p₁⟩
  obtain ⟨g, hg, hgj⟩ := hloc
  let δ' : EuclideanSpace ℝ (Fin n) → V := fun v => invFun j (δ v)
  have heq : ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, j (δ' v) = δ v := fun v hv =>
    invFun_eq (hrange hv)
  have hδ' : ContinuousOn δ' (closedBall 0 1) :=
    (hj.isClosedEmbedding hinj).isInducing.continuousOn_iff.2 (hc.congr fun v hv => heq v hv)
  have hball : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ∈ 𝓝 0 := closedBall_mem_nhds _ one_pos
  have hev : δ' =ᶠ[𝓝 0] g ∘ δ := by
    filter_upwards [hball, h.tendsto.eventually hgj] with v hv hv'
    exact hinj ((heq v hv).trans (hv' (hrange hv)).symm)
  have h0 : δ' 0 = p₁ := hinj ((heq 0 (mem_closedBall_self zero_le_one)).trans
    (h.apply_zero.trans hp.symm))
  refine ⟨δ', ⟨h0, ?_, ?_, ?_⟩, hδ', heq⟩
  · filter_upwards [ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) one_pos] with v hv
    exact hδ'.continuousAt (mem_of_superset (isOpen_ball.mem_nhds hv) ball_subset_closedBall)
  · exact (MDifferentiableAt.comp 0 (h.apply_zero.symm ▸ hg) h.mdifferentiableAt
      ).congr_of_eventuallyEq hev
  · obtain ⟨c, hc₀, hgrow⟩ := h.exists_growth
    refine ⟨c, hc₀, ?_⟩
    filter_upwards [hball, hgrow] with v hv hv'
    simpa [heq v hv, hp] using hv'

end IsUpDisc

end BordismPresentation.Surgery
