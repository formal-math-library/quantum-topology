/-
Holomorphic curves of nearby structures at large heights as functions with several values.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.ChartHeights
import Canon.Lemmas.EmbeddedContact.Nearby.LargeHeights
import Canon.Lemmas.EmbeddedContact.SheetedEnd.EndWindings
import Canon.Lemmas.EmbeddedContact.WeightedCurve.OneCurve

/-!
# Nearby curves at large heights

Holomorphic curves of structures that tend to that of a symplectisation, and that tend to a current,
are at large heights near a closed orbit the graphs of functions with several small values. This
holds above a height that does not depend on the curve.

## Main results

* `EmbeddedContact.TendstoCurrent.exists_forall_norm_lt`: the values are small.
* `EmbeddedContact.TendstoCurrent.exists_forall_isSheeted`: the functions.
-/

open Filter Function Manifold3 Metric Set Topology FarFloer.Taubes EmbeddedContact.Ends
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {L : ℝ}
  {α' : ℕ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X' : ℕ → M → ℝ × Space →L[ℝ] ℝ × Space} {P N : Set M →₀ ℕ} {𝒟 : Set (ℝ × M) →₀ ℕ}
  {v : ℕ → Parametrisation M} {C U : Set M} {σ : ℤˣ} {θ : ℝ}
  {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {Φ : ℝ × ℝ × ℂ → ℝ × M}
  {K' : ℕ → ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {Φ' : ℕ → ℝ × ℝ × ℂ → ℝ × M}

omit [T2Space M] in
/-- **At large heights** the curves are near the orbit, uniformly. -/
theorem TendstoCurrent.exists_forall_norm_lt (h : TendstoCurrent α J α' X' v P N 𝒟)
    (hΦ : TendstoChart α J σ C θ U K Φ α' X' K' Φ')
    (hU : ∀ C' ∈ (P + N).support, C' ≠ C → Disjoint (closure U) C') {r : ℝ} (hr : 0 < r) :
    ∃ S : ℝ, ∀ᶠ m in atTop, ∀ p : ℝ × ℝ × ℂ, S < p.1 → ‖p.2.2‖ < 1 / 2 →
      Φ' m p ∈ (v m).image → ‖p.2.2‖ < r := by
  obtain ⟨W, hW, h1⟩ := hΦ.eventually_exists (min r 1) (lt_min hr one_pos)
  obtain ⟨S₁, h2⟩ := h.exists_forall_mem (σ := σ) (U := W ∪ (closure U)ᶜ) fun C' hC' => by
    by_cases hCC : C' = C
    · exact hCC ▸ mem_of_superset hW subset_union_left
    · have hC'' : C' ∈ (P + N).support := by
        rw [Finsupp.mem_support_iff] at hC' ⊢
        rw [Finsupp.add_apply]
        split_ifs at hC' <;> omega
      exact mem_of_superset (isClosed_closure.isOpen_compl.mem_nhdsSet.2
        (disjoint_left.1 (hU C' hC'' hCC).symm)) subset_union_right
  obtain ⟨S₂, h3⟩ := hΦ.exists_forall_height S₁
  refine ⟨S₂, ?_⟩
  filter_upwards [h1, h2, h3] with m hm1 hm2 hm3 p hp hp2 hpv
  have hp1 : ‖p.2.2‖ < 1 := hp2.trans (by norm_num)
  have h4 := (hm2 _ hpv ((hm3 p hp2).1 hp)).resolve_right fun h4 =>
    h4 (subset_closure ((hΦ.mem p hp1).2 m))
  obtain ⟨q, hq, hqp⟩ := hm1 (Φ' m p).1 _ h4
  obtain ⟨k, rfl⟩ := (hΦ.forall_isFibredChart m).exists_eq_add q p (hq.trans_le (min_le_right _ _))
    hp1 hqp
  simpa using hq.trans_le (min_le_left _ _)

/-- **Near a closed orbit** the curves are at large heights the graphs of functions with several
values. -/
theorem TendstoCurrent.exists_forall_isSheeted
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hs : IsNearSequence o α J L α' X') (h : TendstoCurrent α J α' X' v P N 𝒟)
    (hΦ : TendstoChart α J σ C θ U K Φ α' X' K' Φ')
    (hU : ∀ C' ∈ (P + N).support, C' ≠ C → Disjoint (closure U) C') : ∃ S : ℝ, ∀ᶠ m in atTop,
      ∃ (l : ℕ) (Y : ℝ × ℝ → Fin l → ℂ) (Y' : ℝ × ℝ → Fin l → ℝ × ℝ →L[ℝ] ℂ),
        IsSheeted (K' m) S Y Y' ∧ ∀ x : ℝ × ℝ, S < x.1 →
          {z | ‖z‖ < 1 / 2 ∧ Φ' m (x.1, x.2, z) ∈ (v m).image} = range (Y x) := by
  obtain ⟨S, hS⟩ := h.exists_forall_norm_lt hΦ hU (r := 1 / 4) (by norm_num)
  refine ⟨S, ?_⟩
  filter_upwards [hS] with m hm
  have hΦm := hΦ.forall_isFibredChart m
  obtain ⟨w, hw, hwv⟩ := (h.isTamedCurve m).exists_isWeightedCurve (hs.isContactForm m) he
    (hs.isTamedStructure m)
  have hwv' (p : ℝ × M) : w p ≠ 0 ↔ p ∈ (v m).image := Set.ext_iff.1 hwv p
  obtain ⟨l, Y, Y', hY, hYw, -⟩ := hw.exists_isSheetedOn hΦm (isOpen_Ioi (a := S))
    isPreconnected_Ioi (r := 1 / 2) (by norm_num) fun s hs t z hz => ⟨trivial, fun h1 => by
      linarith [hm (s, t, z) hs hz ((hwv' _).1 h1)]⟩
  simp only [hwv'] at hYw
  refine ⟨l, Y, Y', ⟨hY, ?_⟩, hYw⟩
  -- the values tend to zero, because the ends of the curve are graphs
  obtain ⟨l', s', y, y', hy, hyv⟩ := Parametrisation.exists_isSheeted (hs.isContactForm m)
    (h.isTamedCurve m) (h.hasEnds m) hw hwv hΦm (fun p hp => (hΦ.mem p hp).2 m) hU
  refine tendsto_pi_nhds.2 fun i => Metric.tendsto_nhds.2 fun ε hε => ?_
  have h1 := hy.tendsto_zero.norm
  rw [norm_zero] at h1
  filter_upwards [h1.eventually_lt_const hε,
    tendsto_comap.eventually (eventually_gt_atTop (max S s'))] with x h2 h3
  obtain ⟨h4, h5⟩ := (hYw x ((le_max_left _ _).trans_lt h3)).superset (mem_range_self i)
  obtain ⟨j, hj⟩ := (hyv x ((le_max_right _ _).trans_lt h3)).subset
    (show Y x i ∈ _ from ⟨h4.trans (by norm_num), h5⟩)
  rw [Pi.zero_apply, dist_zero_right, ← hj]
  exact (norm_le_pi_norm (y x) j).trans_lt h2

end EmbeddedContact
