/-
Labels for the sheets of one limit of bare maps.
-/
import Canon.Lemmas.BareCurves.Labels
import Canon.Lemmas.BareCurves.Sheets.SheetMeans

/-!
# Labels for sheets

A perturbation near a limit `u` of nearly holomorphic maps may act on one sheet of `u` only.  For
this the sheets of `u` over a small ball have labels, which depend continuously on the map, and are
exactly `0` or `1` for the maps near `u`.

## Main result

* `BareCurves.exists_sheetLabels`
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {i : M → X} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {w : X → V} {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J : ℝ → EndoField E X}

/-- **Labels for sheets.** Let `u` be a limit of nearly holomorphic maps, smooth or not, whose fibre
over `x₀` is totally disconnected.  There are labels, and a set `G` of maps that contains `u`, such
that over a neighbourhood `N` of `x₀` the labels of the maps in `G` are `0` or `1`, and the same for
all maps near them on the same domain with another complex structure.  The sheets of `u` are as
small as we wish. -/
theorem exists_sheetLabels (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hJ : ∀ t, IsSmoothFamily J t) (hσ : ∀ t, (σ t).IsTamed (J t)) (hσ' : IsContinuousFamily σ J)
    (hi : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i)) {t : ℝ}
    {u : BareMap (range i)} {P₀ : Finset u.carrier} (hu : (nearly (σ t) (J t) u P₀).NeBot) {x₀ : X}
    (hx₀ : x₀ ∉ range i) (hfib : IsTotallyDisconnected (u.toFun ⁻¹' {x₀}))
    {Q : Set (u.carrier × u.carrier)} (hQ : IsOpen Q) (hQ' : ∀ p, (p, p) ∈ Q) :
    ∃ N ∈ 𝓝 x₀, ∃ (n : ℕ) (D : Labels σ J (range i) n ℝ) (G : Set (ℝ × BareMap (range i))),
      (∀ t v k p, D.label t v k p ∈ Icc (0 : ℝ) 1) ∧ (t, u) ∈ G ∧
      (∀ k p q, D.label t u k p ≠ 0 → D.label t u k q ≠ 0 → (p, q) ∈ Q) ∧
      ∀ q ∈ G, (∀ p, q.2.toFun p ∈ N → ∃ k, (fun k' => D.label q.1 q.2 k' p) = Pi.single k 1) ∧
        ∀ P : Finset q.2.carrier, ∃ O, IsOpen O ∧ ↑P ⊆ O ∧ ∃ δ > 0,
          ∀ᶠ q' in 𝓝 q.1 ×ˢ nearly (σ q.1) (J q.1) q.2 P, ∀ θ : q.2.carrier ≃ₜ q'.2.1.carrier,
            (∀ p ∉ O, θ p = q'.2.2 p) →
            (∀ p, ‖w (q'.2.1.toFun (θ p)) - w (q.2.toFun p)‖ ≤ δ) → (q'.1, q'.2.1) ∈ G ∧
              ∃ π : Equiv.Perm (Fin n), ∀ k p, q.2.toFun p ∈ N →
                D.label q'.1 q'.2.1 (π k) (θ p) = D.label q.1 q.2 k p := by
  obtain ⟨a, κ, ha, hwin, ⟨c, hc0, hac⟩, ν, n, φ, hν, hφ, ⟨s, hs0, hexact⟩, hsmall⟩ :=
    Sheets.exists_isLabelled hw hJ hσ hσ' hi hc hu hx₀ hfib hQ hQ'
  have hfin := hν.1
  have hb : Continuous fun x => ‖w x - w x₀‖ :=
    (hw.isEmbedding.continuous.sub continuous_const).norm
  have hC := Sheets.isStable_cutoff ha hwin
  -- a smooth step
  set S : ℝ → ℝ := fun x => Real.smoothTransition ((x - s) / (2 * s))
  have hS0 {x : ℝ} (hx : x < s) : S x = 0 := Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hS1 {x : ℝ} (hx : 3 * s < x) : S x = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))
  have hSc : ContDiff ℝ ∞ S := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hSI (x : ℝ) : S x ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  set m : ℝ → ∀ v : BareMap (range i), Fin n → v.carrier → ℝ :=
    fun t v k => Sheets.localMean a κ v (ν t v) (φ t v k)
  have hm (t v k) : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (m t v k) :=
    Sheets.contMDiff_localMean ha v (ν t v) (hφ.continuous t v k)
  refine ⟨{x | ‖w x - w x₀‖ < s}, (isOpen_lt hb continuous_const).mem_nhds (by simpa using hs0), n,
    ⟨fun t v k p => S (m t v k p), fun t v k => hSc.contMDiff.comp (hm t v k),
      (hφ.integral hν hC hSc.continuous hSI).continuity⟩,
    {q | Sheets.IsLabelled (fun x => ‖w x - w x₀‖) s s q.2 (m q.1 q.2)}, fun _ _ _ _ => hSI _,
    hexact, fun k p q hp hq => ?_, ?_⟩
  · have h1 {p : u.carrier} (hp : S (m t u k p) ≠ 0) : m t u k p ≠ 0 := fun h =>
      hp (hS0 (h.trans_lt hs0))
    exact hsmall k p q (h1 hp) (h1 hq)
  · rintro ⟨t', v⟩ hq
    refine ⟨fun p hp => ?_, fun P => ?_⟩
    · obtain ⟨k, hk, hk'⟩ := hq p (le_of_lt hp)
      refine ⟨k, funext fun k' => ?_⟩
      rcases eq_or_ne k' k with rfl | h
      · exact (hS1 hk).trans (by simp)
      · exact (hS0 (hk' k' h)).trans (by simp [h])
    · obtain ⟨δ, hδ, h1⟩ := hq.exists_forall_isLabelled hb fun k => (hm t' v k).continuous
      obtain ⟨O, hO, hPO, δ', hδ', h2⟩ := hφ.exists_forall_homeomorph hν hC (w := a)
        (fun O₁ hO₁ hPO₁ ε hε => Sheets.exists_forall_homeomorph_kernel ha hwin hO₁ hPO₁ hε) hδ
      refine ⟨O, hO, hPO, min δ (δ' / c), by positivity, ?_⟩
      filter_upwards [h2] with q' h2 θ hθ hθ'
      obtain ⟨π, hπ⟩ := h2 θ hθ fun p => (hac _ _).trans
        ((le_div_iff₀' hc0).1 ((hθ' p).trans (min_le_right _ _)))
      have h3 (p : v.carrier) : |‖w (q'.2.1.toFun (θ p)) - w x₀‖ - ‖w (v.toFun p) - w x₀‖| ≤ δ := by
        refine ((abs_norm_sub_norm_le _ _).trans_eq ?_).trans ((hθ' p).trans (min_le_left _ _))
        rw [sub_sub_sub_cancel_right]
      obtain ⟨h4, h5⟩ := h1 q'.2.1 (m q'.1 q'.2.1) θ π h3 hπ
      refine ⟨h4, π, fun k p hp => ?_⟩
      rcases h5 k p (le_of_lt hp) with h6 | h6
      · exact (hS1 h6.1).trans (hS1 h6.2).symm
      · exact (hS0 h6.1).trans (hS0 h6.2).symm

end BareCurves
