import Canon.Lemmas.Bordism.FlowLineGlobal
import Canon.Lemmas.Bordism.Boundary
import Canon.Lemmas.Manifold.HalfLineProd
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.CollarTwist

/-!
# The flow of a gradient-like field from the incoming end

Let `f` be an adapted Morse function on a two-dimensional bordism `W` with values in `[a, b]`
and `X` a gradient-like field of `f`.  Below the lowest critical level `T` the flow of `X` from
the incoming end is defined for all times `s < T - a`, and the map
`Ψ (s, y) = ` the point reached from `W.inCollar (0, y)` in time `s` is an orientation-preserving
local diffeomorphism of `[0, T - a) × M` into `W` which extends the in-collar.

## Main results

* `BordismB.IsGradientLike.exists_flowsTo_of_lt`: a point flows for as long as it stays below the
  lowest critical level.
* `BordismB.IsGradientLike.exists_flow_inCollar`: the flow from the incoming end below the lowest
  critical level.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter

noncomputable section

namespace Manifold

section Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Every time map of a smooth flow is a local diffeomorphism. -/
theorem isLocalDiffeomorph_of_flow {Θ : ℝ → M → M}
    (hΘ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => Θ q.1 q.2))
    (h0 : ∀ x, Θ 0 x = x) (hadd : ∀ s t x, Θ (s + t) x = Θ s (Θ t x)) (τ : ℝ) :
    IsLocalDiffeomorph I I ∞ (Θ τ) := by
  have hsm : ∀ τ, ContMDiff I I ∞ (Θ τ) := fun τ =>
    hΘ.comp (contMDiff_const.prodMk contMDiff_id)
  let Φ : M ≃ₘ^∞⟮I, I⟯ M :=
    { toFun := Θ τ
      invFun := Θ (-τ)
      left_inv := fun x => by rw [← hadd, neg_add_cancel, h0]
      right_inv := fun x => by rw [← hadd, add_neg_cancel, h0]
      contMDiff_toFun := hsm τ
      contMDiff_invFun := hsm (-τ) }
  exact Φ.isLocalDiffeomorph

end Flow

section Shift

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {N : Type} [TopologicalSpace N] [ChartedSpace G N]

/-- The shift `(t, y) ↦ (t - τ, y)` of the product of the half line with a manifold is a local
diffeomorphism at the points whose half-line coordinate is greater than `τ ≥ 0`. -/
theorem isLocalDiffeomorphAt_prod_halfLineMk_coord_sub {τ : ℝ} (hτ : 0 ≤ τ)
    {p : EuclideanHalfSpace 1 × N} (hp : τ < halfLineCoord p.1) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞
      (fun p : EuclideanHalfSpace 1 × N => (halfLineMk (halfLineCoord p.1 - τ), p.2)) p :=
  isRealCoord_halfLine.isLocalDiffeomorphAt_prod (I := J) (N := N) isRealCoord_halfLine
    (U := Ioi τ) (V := Ioi 0) isOpen_Ioi isOpen_Ioi (φ := fun t => t - τ) (ψ := fun s => s + τ)
    (contDiff_id.sub contDiff_const).contDiffOn (contDiff_id.add contDiff_const).contDiffOn
    (fun t ht _ => ⟨by change 0 < t - τ; linarith [show τ < t from ht],
      by change 0 ≤ t - τ; linarith [show τ < t from ht]⟩)
    (fun s hs _ => ⟨by change τ < s + τ; linarith [show (0 : ℝ) < s from hs],
      by change 0 ≤ s + τ; linarith [show (0 : ℝ) < s from hs]⟩)
    (fun t _ _ => by ring) (fun s _ _ => by ring) (p := p) hp

end Shift

end Manifold

namespace BordismB

variable {M N : ClosedOrientedManifold 1} {W : BordismB M N} {f : W.carrier → ℝ} {a b : ℝ}
  {X : (x : W.carrier) → TangentSpace (𝓡∂ 2) x}

/-- An adapted Morse function takes the value `a` on the incoming end. -/
theorem IsMorseOn.apply_inCollar_zero (h : IsMorseOn W f a b) (y : M.carrier) :
    f (W.inCollar (halfLineMk 0, y)) = a := by
  obtain ⟨ε, hε, hf⟩ := h.inCollar
  have h0 : ((halfLineMk 0, y) : EuclideanHalfSpace 1 × M.carrier).1.1 0 = 0 := by
    change halfLineCoord (halfLineMk 0) = 0
    simp
  rw [hf (halfLineMk 0, y) (by rw [h0]; exact hε), h0, add_zero]

/-- Below the lowest critical level a point flows for as long as it stays below that level. -/
theorem IsGradientLike.exists_flowsTo_of_lt (h : IsMorseOn W f a b) (hX : IsGradientLike W f X)
    {T : ℝ} (hT : T ≤ b) (hcrit : ∀ x ∈ criticalSet W f, T ≤ f x) {x : W.carrier} {s : ℝ}
    (hs0 : 0 ≤ s) (hs : f x + s < T) : ∃ x', FlowsTo W f X s x x' := by
  have hx : x ∉ criticalSet W f := fun hx => by linarith [hcrit x hx]
  have hU : IsOpen {z : W.carrier | (f x + s + T) / 2 < f z} :=
    isOpen_lt continuous_const h.contMDiff.continuous
  have hcU : criticalSet W f ⊆ {z | (f x + s + T) / 2 < f z} := fun z hz => by
    have := hcrit z hz
    show (f x + s + T) / 2 < f z
    linarith
  rcases hX.exists_flowsTo_of_isOpen' h hU hcU hx with ⟨y, hy⟩ | ⟨τ, x₁, hx₁, hτ⟩
  · obtain ⟨z, hz, -⟩ := hy.exists_split (σ := s) ⟨hs0, by linarith⟩
    exact ⟨z, hz⟩
  · have hfx₁ : f x₁ = f x + τ := hτ.apply_eq hX
    have hlt : (f x + s + T) / 2 < f x₁ := hx₁
    obtain ⟨z, hz, -⟩ := hτ.exists_split (σ := s) ⟨hs0, by linarith⟩
    exact ⟨z, hz⟩

/-- Below the lowest critical level the flow from the incoming end is an
orientation-preserving local diffeomorphism of the product of the half-line with the incoming
end into the bordism. -/
theorem IsGradientLike.exists_flow_inCollar (h : IsMorseOn W f a b) (hX : IsGradientLike W f X)
    {T : ℝ} (hT : T ≤ b) (hcrit : ∀ x ∈ criticalSet W f, T ≤ f x) :
    ∃ Ψ : EuclideanHalfSpace 1 × M.carrier → W.carrier,
      (∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < T - a →
        FlowsTo W f X (p.1.1 0) (W.inCollar (halfLineMk 0, p.2)) (Ψ p)) ∧
      ContMDiffOn ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ Ψ {p | p.1.1 0 < T - a} ∧
      (∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < T - a →
        IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ Ψ p) ∧
      ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < T - a →
        (BordismB.halfLine.prod M.orientation).PreservesAt W.orientation Ψ p := by
  classical
  have hex : ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < T - a →
      ∃ x', FlowsTo W f X (p.1.1 0) (W.inCollar (halfLineMk 0, p.2)) x' := fun p hp =>
    hX.exists_flowsTo_of_lt h hT hcrit (halfLineCoord_nonneg p.1)
      (by rw [h.apply_inCollar_zero]; linarith)
  let Ψ : EuclideanHalfSpace 1 × M.carrier → W.carrier := fun p =>
    if hp : p.1.1 0 < T - a then (hex p hp).choose else W.inCollar p
  have hΨ : ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < T - a →
      FlowsTo W f X (p.1.1 0) (W.inCollar (halfLineMk 0, p.2)) (Ψ p) := fun p hp => by
    simp only [Ψ, dif_pos hp]
    exact (hex p hp).choose_spec
  have huniq : ∀ (p : EuclideanHalfSpace 1 × M.carrier) (x' : W.carrier), p.1.1 0 < T - a →
      FlowsTo W f X (p.1.1 0) (W.inCollar (halfLineMk 0, p.2)) x' → Ψ p = x' :=
    fun p x' hp hx' => (hΨ p hp).unique_right h hX hx'
  obtain ⟨ε, hε, hcol⟩ := hX.exists_flowsTo_inCollar h
  -- near the incoming end the flow is the in-collar
  have hnear : ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < T - a → p.1.1 0 < ε →
      Ψ p = W.inCollar p := by
    intro p hp hpε
    refine huniq p _ hp ?_
    have key := hcol 0 (p.1.1 0) p.2 le_rfl (halfLineCoord_nonneg p.1) hpε
    rw [sub_zero, show halfLineMk (p.1.1 0) = p.1 from halfLineMk_coord p.1] at key
    exact key
  have hcont : Continuous fun p : EuclideanHalfSpace 1 × M.carrier => p.1.1 0 :=
    continuous_halfLineCoord.comp continuous_fst
  have hopen : IsOpen {p : EuclideanHalfSpace 1 × M.carrier | p.1.1 0 < T - a} :=
    isOpen_lt hcont continuous_const
  have hopenε : IsOpen {p : EuclideanHalfSpace 1 × M.carrier | p.1.1 0 < ε} :=
    isOpen_lt hcont continuous_const
  -- the flow is a local diffeomorphism
  have hloc : ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < T - a →
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ Ψ p := by
    intro p₀ hp₀
    by_cases hs₀ : p₀.1.1 0 < ε
    · refine isLocalDiffeomorphAt_congr_of_eventuallyEq (W.isLocalDiffeomorph_inCollar p₀) ?_
      filter_upwards [hopen.mem_nhds hp₀, hopenε.mem_nhds hs₀] with p hp hpε
      exact (hnear p hp hpε).symm
    · -- away from the incoming end: a global flow carries a point of the collar to `Ψ p₀`
      rw [not_lt] at hs₀
      have hσ0 : 0 < ε / 2 := by positivity
      have hσε : ε / 2 < ε := by linarith
      have hτ₀pos : 0 < p₀.1.1 0 - ε / 2 := by linarith
      have h1 : FlowsTo W f X (ε / 2) (W.inCollar (halfLineMk 0, p₀.2))
          (W.inCollar (halfLineMk (ε / 2), p₀.2)) := by
        have key := hcol 0 (ε / 2) p₀.2 le_rfl hσ0.le hσε
        rwa [sub_zero] at key
      obtain ⟨z, hz1, hz2⟩ := (hΨ p₀ hp₀).exists_split (σ := ε / 2) ⟨hσ0.le, by linarith⟩
      rw [hz1.unique_right h hX h1] at hz2
      have hfx₀ : f (W.inCollar (halfLineMk (ε / 2), p₀.2)) = a + ε / 2 := by
        rw [h1.apply_eq hX, h.apply_inCollar_zero]
      have hfx₁ : f (Ψ p₀) = a + p₀.1.1 0 := by
        rw [(hΨ p₀ hp₀).apply_eq hX, h.apply_inCollar_zero]
      have hb₀ : W.inCollar (halfLineMk (ε / 2), p₀.2) ∉ (𝓡∂ 2).boundary W.carrier :=
        h.notMem_boundary_of_mem_Ioo ⟨by linarith, by linarith⟩
      have hb₁ : Ψ p₀ ∉ (𝓡∂ 2).boundary W.carrier :=
        h.notMem_boundary_of_mem_Ioo ⟨by linarith, by linarith⟩
      obtain ⟨Θ, U, δ, hΘ, hΘ0, hΘadd, hU, hx₀U, hδ, hflow⟩ := hz2.exists_flow h hX hb₀ hb₁
      set sh : EuclideanHalfSpace 1 × M.carrier → EuclideanHalfSpace 1 × M.carrier :=
        fun p => (halfLineMk (halfLineCoord p.1 - (p₀.1.1 0 - ε / 2)), p.2) with hsh
      have hsh₀ : sh p₀ = (halfLineMk (ε / 2), p₀.2) := by
        have : halfLineCoord p₀.1 - (p₀.1.1 0 - ε / 2) = ε / 2 := by
          change p₀.1.1 0 - (p₀.1.1 0 - ε / 2) = ε / 2
          ring
        simp only [hsh, this]
      have hshc : Continuous sh :=
        (continuous_halfLineMk.comp ((continuous_halfLineCoord.comp continuous_fst).sub
          continuous_const)).prodMk continuous_snd
      have hG : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞
          (Θ (p₀.1.1 0 - ε / 2) ∘ W.inCollar ∘ sh) p₀ := by
        have e1 : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) ∞ sh p₀ :=
          isLocalDiffeomorphAt_prod_halfLineMk_coord_sub (J := 𝓡 1) (N := M.carrier) hτ₀pos.le
            (p := p₀) (by change p₀.1.1 0 - ε / 2 < p₀.1.1 0; linarith)
        have e2 := IsLocalDiffeomorphAt.comp (𝓡∂ 2) W.carrier e1
          (W.isLocalDiffeomorph_inCollar (sh p₀))
        exact IsLocalDiffeomorphAt.comp (𝓡∂ 2) W.carrier e2
          (isLocalDiffeomorph_of_flow hΘ hΘ0 hΘadd _ _)
      refine isLocalDiffeomorphAt_congr_of_eventuallyEq hG ?_
      have hV1 : ∀ᶠ p in 𝓝 p₀, W.inCollar (sh p) ∈ U :=
        (W.continuous_inCollar.comp hshc).continuousAt (hU.mem_nhds (by
          show W.inCollar (sh p₀) ∈ U
          rw [hsh₀]; exact hx₀U))
      have hV2 : ∀ᶠ p in 𝓝 p₀, halfLineCoord p.1 - (p₀.1.1 0 - ε / 2) ∈ Ioo 0 ε := by
        have hc : Continuous fun p : EuclideanHalfSpace 1 × M.carrier =>
            halfLineCoord p.1 - (p₀.1.1 0 - ε / 2) :=
          (continuous_halfLineCoord.comp continuous_fst).sub continuous_const
        refine hc.continuousAt (isOpen_Ioo.mem_nhds ?_)
        change p₀.1.1 0 - (p₀.1.1 0 - ε / 2) ∈ Ioo 0 ε
        constructor <;> linarith
      filter_upwards [hopen.mem_nhds hp₀, hV1, hV2] with p hp hpU hpu
      symm
      refine huniq p _ hp ?_
      have f1 := hcol 0 (halfLineCoord p.1 - (p₀.1.1 0 - ε / 2)) p.2 le_rfl hpu.1.le hpu.2
      rw [sub_zero] at f1
      have f2 := hflow _ hpU (p₀.1.1 0 - ε / 2) hτ₀pos.le (by linarith)
      have f3 := f1.trans f2
      have e : halfLineCoord p.1 - (p₀.1.1 0 - ε / 2) + (p₀.1.1 0 - ε / 2) = p.1.1 0 := by
        change p.1.1 0 - (p₀.1.1 0 - ε / 2) + (p₀.1.1 0 - ε / 2) = p.1.1 0
        ring
      rw [e] at f3
      exact f3
  refine ⟨Ψ, hΨ, fun p hp => (hloc p hp).contMDiffAt.contMDiffWithinAt, hloc, fun p₀ hp₀ => ?_⟩
  -- orientation: propagate from the incoming end along the flow line
  have hTa : 0 < T - a := lt_of_le_of_lt (halfLineCoord_nonneg p₀.1) hp₀
  have hS : IsPreconnected ((fun s : ℝ =>
      ((halfLineMk s, p₀.2) : EuclideanHalfSpace 1 × M.carrier)) '' Icc 0 (p₀.1.1 0)) :=
    isPreconnected_Icc.image _ (continuous_halfLineMk.prodMk continuous_const).continuousOn
  have h0 : ((halfLineMk 0, p₀.2) : EuclideanHalfSpace 1 × M.carrier).1.1 0 = 0 := by
    change halfLineCoord (halfLineMk 0) = 0
    simp
  refine Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) hS
    ?_ (x₀ := (halfLineMk 0, p₀.2)) ⟨0, ⟨le_rfl, halfLineCoord_nonneg p₀.1⟩, rfl⟩ ?_
    ⟨p₀.1.1 0, ⟨halfLineCoord_nonneg p₀.1, le_rfl⟩, ?_⟩
  · rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩
    refine hloc _ ?_
    show halfLineCoord (halfLineMk s) < T - a
    rw [halfLineCoord_mk_of_nonneg hs0]
    linarith
  · refine (W.preserves_inCollar _).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds (show _ ∈ {p : EuclideanHalfSpace 1 × M.carrier |
        p.1.1 0 < T - a} by rw [Set.mem_ofPred_eq, h0]; exact hTa),
      hopenε.mem_nhds (show _ ∈ {p : EuclideanHalfSpace 1 × M.carrier | p.1.1 0 < ε} by
        rw [Set.mem_ofPred_eq, h0]; exact hε)] with p hp hpε
    exact (hnear p hp hpε).symm
  · show (halfLineMk (p₀.1.1 0), p₀.2) = p₀
    rw [show halfLineMk (p₀.1.1 0) = p₀.1 from halfLineMk_coord p₀.1]

end BordismB
