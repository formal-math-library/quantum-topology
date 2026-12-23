import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Defs

noncomputable section
open CategoryTheory Geometry Geometry.SimplicialComplex Set Topology TensorProduct
open ExtendedSurface ModularFunctor.LabelSet

namespace DijkgraafWitten

variable (n : ℕ) [NeZero n]

namespace BoundaryLocal

/-- a continuous map with values in the range of an embedding factors through it -/
theorem lift_emb {X X' Y : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y]
    {j : X → X'} (hj : IsEmbedding j) (H : C(Y, X')) (hH : range H ⊆ range j) :
    ∃ H' : C(Y, X), ∀ y, j (H' y) = H y := by
  choose f hf using fun y => hH (mem_range_self (f := H) y)
  have hc : Continuous f := by
    rw [hj.isInducing.continuous_iff]
    have : j ∘ f = H := funext hf
    rw [this]; exact H.continuous
  exact ⟨⟨f, hc⟩, hf⟩

end BoundaryLocal

theorem bdLocal : BdLocal := by
  intro X X' _ _ j hj x
  constructor
  · intro hB N hN
    obtain ⟨N'', hN'', hP⟩ := hB (j '' N) (hj.image_mem_nhds.2 hN)
    refine ⟨j ⁻¹' N'', hj.continuous.continuousAt.preimage_mem_nhds hN'', ?_⟩
    intro a γ hγ
    have hγ' : range (γ.map hj.continuous) ⊆ N'' \ {j x} := by
      rintro _ ⟨t, rfl⟩
      obtain ⟨h1, h2⟩ := hγ (mem_range_self t)
      exact ⟨h1, fun h => h2 (hj.injective h)⟩
    obtain ⟨H, h0, hs, h1, hr⟩ := hP _ _ hγ'
    obtain ⟨H', hH'⟩ := BoundaryLocal.lift_emb hj.isEmbedding H (by
      rintro _ ⟨p, rfl⟩
      obtain ⟨y, -, hy⟩ := (hr (mem_range_self p)).1
      exact ⟨y, hy⟩)
    refine ⟨H', fun t => hj.injective ?_, fun s => hj.injective ?_, fun t => hj.injective ?_, ?_⟩
    · rw [hH', h0]; rfl
    · rw [hH', hH', hs]
    · rw [hH', hH', h1]
    · rintro _ ⟨p, rfl⟩
      obtain ⟨⟨y, hy, hyp⟩, hne⟩ := hr (mem_range_self p)
      rw [← hH'] at hyp hne
      refine ⟨hj.injective hyp ▸ hy, fun h => hne ?_⟩
      rw [mem_singleton_iff] at h ⊢
      rw [h]
  · intro hB N hN
    obtain ⟨N', hN', hP⟩ := hB (j ⁻¹' N) (hj.continuous.continuousAt.preimage_mem_nhds hN)
    refine ⟨j '' N', hj.image_mem_nhds.2 hN', ?_⟩
    intro a γ hγ
    obtain ⟨g, hg⟩ := BoundaryLocal.lift_emb hj.isEmbedding γ.toContinuousMap (by
      rintro _ ⟨t, rfl⟩
      obtain ⟨y, -, hy⟩ := (hγ (mem_range_self t)).1
      exact ⟨y, hy⟩)
    let γ' : Path (g 0) (g 0) :=
      { toContinuousMap := g
        source' := rfl
        target' := hj.injective (by
          change j (g 1) = j (g 0)
          rw [hg, hg]; simp) }
    have hγ' : range γ' ⊆ N' \ {x} := by
      rintro _ ⟨t, rfl⟩
      obtain ⟨⟨y, hy, hyt⟩, hne⟩ := hγ (mem_range_self t)
      have e : j (γ' t) = γ t := hg t
      rw [← e] at hyt hne
      refine ⟨hj.injective hyt ▸ hy, fun h => hne ?_⟩
      rw [mem_singleton_iff] at h ⊢
      rw [h]
    obtain ⟨H', h0, hs, h1, hr⟩ := hP _ γ' hγ'
    refine ⟨(⟨j, hj.continuous⟩ : C(X, X')).comp H', fun t => ?_, fun s => ?_, fun t => ?_, ?_⟩
    · simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      rw [h0]; exact hg t
    · simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]; rw [hs]
    · simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]; rw [h1]
    · rintro _ ⟨p, rfl⟩
      obtain ⟨h1, h2⟩ := hr (mem_range_self p)
      exact ⟨h1, fun h => h2 (hj.injective h)⟩

theorem bdConvex : BdConvex := by
  intro T hT ⟨c₀, hc₀⟩ p hp N hN
  obtain ⟨u, hu, huN⟩ := mem_nhds_subtype T p N |>.1 hN
  obtain ⟨r, hr, hru⟩ := Metric.mem_nhds_iff.1 hu
  have hlim : Filter.Tendsto (fun δ : ℝ => (p : ℂ) + δ • (c₀ - p)) (𝓝[>] 0) (𝓝 (p : ℂ)) := by
    have : Continuous (fun δ : ℝ => (p : ℂ) + δ • (c₀ - p)) := by fun_prop
    have h := this.tendsto 0
    simp only [zero_smul, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  obtain ⟨δ, hδb, hδI⟩ :=
    ((hlim.eventually (Metric.ball_mem_nhds _ hr)).and (Ioc_mem_nhdsGT one_pos)).exists
  set c : ℂ := (p : ℂ) + δ • (c₀ - p) with hc
  have hc' : c = (1 - δ) • (p : ℂ) + δ • c₀ := by
    rw [hc, sub_smul, one_smul, smul_sub]; abel
  have hcI : c ∈ interior T := by
    rw [hc']
    exact hT.combo_self_interior_mem_interior p.2 hc₀ (by linarith [hδI.2]) hδI.1 (by ring)
  have hcT : c ∈ T := interior_subset hcI
  refine ⟨Subtype.val ⁻¹' Metric.ball (p : ℂ) r,
    (Metric.isOpen_ball.preimage continuous_subtype_val).mem_nhds (Metric.mem_ball_self hr), ?_⟩
  intro a γ hγ
  have hmem : ∀ q : unitInterval × unitInterval,
      (1 - (q.1 : ℝ)) • ((γ q.2 : T) : ℂ) + (q.1 : ℝ) • c ∈ T := fun q =>
    hT (γ q.2).2 hcT (by linarith [q.1.2.2]) q.1.2.1 (by ring)
  let H : C(unitInterval × unitInterval, T) :=
    ⟨fun q => ⟨_, hmem q⟩, by fun_prop⟩
  refine ⟨H, fun t => Subtype.ext ?_, fun s => Subtype.ext ?_, fun t => Subtype.ext ?_, ?_⟩
  · simp [H]
  · simp [H]
  · simp [H]
  · rintro _ ⟨q, rfl⟩
    have hγq := hγ (mem_range_self q.2)
    refine ⟨huN (hru ?_), ?_⟩
    · exact (convex_ball (p : ℂ) r) hγq.1 hδb (by linarith [q.1.2.2]) q.1.2.1 (by ring)
    · intro hq
      have hq' : (1 - (q.1 : ℝ)) • ((γ q.2 : T) : ℂ) + (q.1 : ℝ) • c = p :=
        congrArg Subtype.val (mem_singleton_iff.1 hq)
      rcases q.1.2.1.eq_or_lt with h0 | h0
      · rw [← h0] at hq'
        simp only [sub_zero, one_smul, zero_smul, add_zero] at hq'
        exact hγq.2 (mem_singleton_iff.2 (Subtype.ext hq'))
      · apply hp
        rw [← hq']
        exact hT.combo_self_interior_mem_interior (γ q.2).2 hcI (by linarith [q.1.2.2]) h0
          (by ring)

end DijkgraafWitten
