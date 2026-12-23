/-
The branches of a curve with multiplicities in a fibred chart.
-/
import Canon.Lemmas.EmbeddedContact.SheetedEnd.ChartMap
import Canon.Lemmas.EmbeddedContact.SheetedEnd.LocalSheets
import Canon.Lemmas.Manifold.LocalDiffeomorphAtInjOn

/-!
# Branches in a chart

Near each point a curve with multiplicities consists of finitely many holomorphic discs. In a fibred
chart these are discs in the coordinates near a closed orbit.

## Main definitions

* `EmbeddedContact.Ends.IsBranches K μ p f k`: the discs `f` are the branches through the point `p`.

## Main results

* `EmbeddedContact.Ends.IsFibredChart.exists_lift`: a holomorphic disc in the coordinates.
* `EmbeddedContact.Ends.IsFibredChart.exists_isBranches`: the branches of a curve.
-/

open Complex Filter Topology Metric Set FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact.Ends

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {σ : ℤˣ} {C : Set M}
  {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {Φ : ℝ × ℝ × ℂ → ℝ × M}

/-- The branches through the point `p` of a curve with multiplicity `μ`, in the coordinates near a
closed orbit. -/
structure IsBranches (K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) (μ : ℝ × ℝ × ℂ → ℕ)
    (p : ℝ × ℝ × ℂ) {n : ℕ} (f : Fin n → ℂ → ℝ × ℝ × ℂ) (k : Fin n → ℕ) : Prop where
  apply_zero (j : Fin n) : f j 0 = p
  pos (j : Fin n) : 0 < k j
  contDiffAt (j : Fin n) : ∀ᶠ ζ in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ (f j) ζ
  equation (j : Fin n) :
    ∀ᶠ ζ in 𝓝 (0 : ℂ), fderiv ℝ (f j) ζ I = K (f j ζ).2 (fderiv ℝ (f j) ζ 1)
  apply_ne (j : Fin n) : ∀ᶠ ζ in 𝓝 (0 : ℂ), ζ ≠ 0 → f j ζ ≠ p ∧ μ (f j ζ) = k j
  exists_injOn : ∃ N ∈ 𝓝 (0 : ℂ), InjOn (fun x : Fin n × ℂ => f x.1 x.2) {x | x.2 ∈ N ∧ x.2 ≠ 0}
  eventually_exists (U : Set ℂ) :
    U ∈ 𝓝 (0 : ℂ) → ∀ᶠ q in 𝓝 p, μ q ≠ 0 → ∃ j, ∃ ζ ∈ U, f j ζ = q
  apply_eq : μ p = ∑ j, k j

/-- **A holomorphic disc** through a point of a fibred chart, in the coordinates. -/
theorem IsFibredChart.exists_lift (h : IsFibredChart α X σ C K Φ) {p : ℝ × ℝ × ℂ}
    (hp : ‖p.2.2‖ < 1) {φ : ℂ → ℝ × M} (hφ : IsHolomorphicMap X (ball 0 1) φ) (h0 : φ 0 = Φ p) :
    ∃ f : ℂ → ℝ × ℝ × ℂ, f 0 = p ∧ ∀ᶠ ζ in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ f ζ ∧ Φ (f ζ) = φ ζ ∧
      fderiv ℝ f ζ I = K (f ζ).2 (fderiv ℝ f ζ 1) := by
  have hl := h.isLocalDiffeomorphAt hp
  let f (ζ : ℂ) : ℝ × ℝ × ℂ := hl.localInverse (φ ζ)
  have hf0 : f 0 = p := by
    simp only [f, h0]
    exact hl.localInverse_left_inv hl.localInverse_mem_target
  have h1 {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ φ ζ :=
    hφ.1.contMDiffAt (isOpen_ball.mem_nhds hζ)
  have h2 : ∀ᶠ ζ in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ f ζ ∧ Φ (f ζ) = φ ζ := by
    have h3 : ∀ᶠ ζ in 𝓝 (0 : ℂ), φ ζ ∈ hl.localInverse.source :=
      (h1 (mem_ball_self one_pos)).continuousAt.eventually_mem
        (hl.localInverse_open_source.mem_nhds (h0 ▸ hl.localInverse_mem_source))
    filter_upwards [h3, ball_mem_nhds (0 : ℂ) one_pos] with ζ h4 h5
    exact ⟨((hl.localInverse_contMDiffOn.contMDiffAt
      (hl.localInverse_open_source.mem_nhds h4)).comp ζ (h1 h5)).contDiffAt,
        hl.localInverse_right_inv h4⟩
  have h3 : ContinuousAt f 0 := h2.self_of_nhds.1.continuousAt
  refine ⟨f, hf0, ?_⟩
  filter_upwards [h2, h2.eventually_nhds, ball_mem_nhds (0 : ℂ) one_pos,
    h3.snd.snd.norm.eventually_lt continuousAt_const (by rwa [hf0])] with ζ h4 h5 h6 h7
  refine ⟨h4.1, h4.2, h.injective_chartDeriv _ h7 ?_⟩
  have h8 (v : ℂ) : pairDeriv φ ζ v = chartDeriv Φ (f ζ) (fderiv ℝ f ζ v) := by
    have e1 : (fun z => (φ z).1) =ᶠ[𝓝 ζ] fun z => (Φ (f z)).1 :=
      h5.mono fun z hz => congrArg Prod.fst hz.2.symm
    have e2 : (fun z => (φ z).2) =ᶠ[𝓝 ζ] fun z => (Φ (f z)).2 :=
      h5.mono fun z hz => congrArg Prod.snd hz.2.symm
    rw [← h.pairDeriv_comp (h4.1.differentiableAt (by simp))]
    unfold pairDeriv
    rw [e1.mfderiv_eq, e2.mfderiv_eq]
  have h9 : pairDeriv φ ζ I = X (φ ζ).2 (pairDeriv φ ζ 1) := by
    have h10 := hφ.2 ζ h6 1
    rwa [mul_one] at h10
  rw [← h8, h9, h8, ← h4.2]
  exact (DFunLike.congr_fun (h.chartDeriv_comp (f ζ) h7) _).symm

/-- **The branches** of a curve with multiplicities, in the coordinates. -/
theorem IsFibredChart.exists_isBranches (h : IsFibredChart α X σ C K Φ) {Ω : Set (ℝ × M)}
    {m : ℝ × M → ℕ} (hm : IsWeightedCurve X Ω m) {p : ℝ × ℝ × ℂ} (hp : ‖p.2.2‖ < 1)
    (hΩ : Φ p ∈ Ω) : ∃ (n : ℕ) (f : Fin n → ℂ → ℝ × ℝ × ℂ) (k : Fin n → ℕ),
      IsBranches K (fun q => m (Φ q)) p f k := by
  obtain ⟨n, φ, k, h1, h2, h3, h4, h5⟩ := hm _ hΩ
  choose f hf using fun j => h.exists_lift hp (h1 j).2.2 (h1 j).2.1
  obtain ⟨V, hV, hVi⟩ := (h.isLocalDiffeomorphAt hp).exists_injOn
  have hfV (j : Fin n) : ∀ᶠ ζ in 𝓝 (0 : ℂ), f j ζ ∈ V :=
    (hf j).2.self_of_nhds.1.continuousAt.eventually_mem (by rwa [(hf j).1])
  have hb : ball (0 : ℂ) 1 ∈ 𝓝 0 := ball_mem_nhds _ one_pos
  refine ⟨n, f, k, fun j => (hf j).1, fun j => (h1 j).1, fun j => (hf j).2.mono fun ζ hζ => hζ.1,
    fun j => (hf j).2.mono fun ζ hζ => hζ.2.2, fun j => ?_, ?_, fun U hU => ?_, h5⟩
  · filter_upwards [(hf j).2, hb] with ζ h6 h7 h8
    obtain ⟨h9, h10⟩ := h3 j ζ ⟨h7, h8⟩
    refine ⟨fun h11 => h9 ?_, ?_⟩
    · rw [← h6.2.1, h11]
    · simpa only [h6.2.1] using h10
  · refine ⟨{ζ | ∀ j, Φ (f j ζ) = φ j ζ} ∩ ball 0 1,
      inter_mem (eventually_all.2 fun j => (hf j).2.mono fun ζ hζ => hζ.2.1) hb, ?_⟩
    rintro ⟨i, z⟩ ⟨⟨h6, h7⟩, h8⟩ ⟨j, w⟩ ⟨⟨h9, h10⟩, h11⟩ h12
    refine h2 ⟨h7, h8⟩ ⟨h10, h11⟩ ?_
    have h13 := congrArg Φ h12
    exact (h6 i).symm.trans (h13.trans (h9 j))
  · have h6 := h4 (U ∩ {ζ | ∀ j, Φ (f j ζ) = φ j ζ ∧ f j ζ ∈ V}) (inter_mem hU
      (eventually_all.2 fun j => ((hf j).2.mono fun ζ hζ => hζ.2.1).and (hfV j)))
    filter_upwards [h.contMDiff.continuous.continuousAt.eventually h6, hV] with q h7 h8 h9
    obtain ⟨j, ζ, ⟨h10, h11⟩, h12⟩ := h7 h9
    exact ⟨j, ζ, h10, hVi (h11 j).2 h8 ((h11 j).1.trans h12)⟩

end EmbeddedContact.Ends
