/-
Curves of nearby structures that are unbranched near a closed orbit.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.ChartHeights
import Canon.Lemmas.EmbeddedContact.Nearby.LargeHeights
import Canon.Lemmas.EmbeddedContact.Nearby.TangentPlanes
import Canon.Lemmas.EmbeddedContact.SheetedEnd.GraphPoints
import Canon.Lemmas.EmbeddedContact.SheetedEnd.SmallSlope

/-!
# Unbranched curves near a closed orbit

Let the structures of a convergent sequence carry holomorphic curves that are, near the cylinder
over a closed orbit and at large heights, graphs of distinct functions.  The functions and their
derivatives are then small at large heights.  Hence there the curves are nearly vertical, and they
take each value once.

## Main results

* `EmbeddedContact.TendstoCurrent.exists_forall_of_isSheeted`
-/

open Filter FarFloer.Taubes Function Manifold3 Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

open Ends

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {L : ℝ}
  {α' : ℕ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X' : ℕ → M → ℝ × Space →L[ℝ] ℝ × Space} {P N : Set M →₀ ℕ} {𝒟 : Set (ℝ × M) →₀ ℕ}
  {v : ℕ → Parametrisation M} {C U : Set M} {σ : ℤˣ} {θ : ℝ}
  {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {Φ : ℝ × ℝ × ℂ → ℝ × M}
  {K' : ℕ → ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {Φ' : ℕ → ℝ × ℝ × ℂ → ℝ × M}

omit [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
theorem mem_support_add_of_mem (hC : C ∈ (if σ = 1 then P else N).support) :
    C ∈ (P + N).support := by
  rw [Finsupp.mem_support_iff] at hC ⊢
  rw [Finsupp.add_apply]
  split_ifs at hC <;> omega

/-- **Unbranched curves near a closed orbit** are nearly vertical and embedded at large heights. -/
theorem TendstoCurrent.exists_forall_of_isSheeted (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) (hs : IsNearSequence o α J L α' X')
    (h : TendstoCurrent α J α' X' v P N 𝒟) (hΦ : TendstoChart α J σ C θ U K Φ α' X' K' Φ')
    (hU : ∀ C' ∈ (P + N).support, C' ≠ C → Disjoint (closure U) C') {S : ℝ} {d : ℕ}
    (hy : ∀ᶠ n in atTop, ∃ (y : ℝ × ℝ → Fin d → ℂ) (y' : ℝ × ℝ → Fin d → ℝ × ℝ →L[ℝ] ℂ),
      IsSheeted (K' n) S y y' ∧ ∀ x : ℝ × ℝ, S < x.1 → Injective (y x) ∧
        {z | ‖z‖ < 1 / 2 ∧ Φ' n (x.1, x.2, z) ∈ (v n).image} = range (y x)) {η : ℝ} (hη : 0 < η) :
    ∃ W ∈ 𝓝ˢ C, ∃ S' : ℝ, ∀ᶠ n in atTop, ∀ ζ ∈ (v n).interior,
      S' < (σ : ℤ) * ((v n).map ζ).1 → ((v n).map ζ).2 ∈ W → IsNearlyVertical α J (v n) η ζ ∧
        ∀ ζ' ∈ (v n).interior, (v n).map ζ' = (v n).map ζ → ζ' = ζ := by
  obtain ⟨δ, hδ, h1⟩ := hΦ.exists_forall_metricLength_lt hα hJ hs.toTendstoStructure hη
  obtain ⟨B, hB⟩ := hΦ.exists_norm_le
  obtain ⟨ρ, hρ, h2⟩ := exists_forall_norm_fderiv_le B hδ
  obtain ⟨r, hr, hr2, hrρ, hrδ⟩ : ∃ r > 0, r ≤ 1 / 2 ∧ r ≤ ρ ∧ r ≤ δ :=
    ⟨min (1 / 2) (min ρ δ), by positivity, min_le_left _ _, (min_le_right _ _).trans
      (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨W, hW, h3⟩ := hΦ.eventually_exists r hr
  obtain ⟨S₁, h4⟩ := h.exists_forall_mem (σ := σ) (U := W ∪ (closure U)ᶜ) fun C' hC' => by
    by_cases hCC : C' = C
    · exact hCC ▸ mem_of_superset hW subset_union_left
    · exact mem_of_superset (isClosed_closure.isOpen_compl.mem_nhdsSet.2
        (disjoint_left.1 (hU C' (mem_support_add_of_mem hC') hCC).symm)) subset_union_right
  obtain ⟨S₂, h5⟩ := hΦ.exists_forall_height S₁
  obtain ⟨S₃, h6⟩ := hΦ.exists_forall_height (max S S₂ + 1)
  refine ⟨W, hW, S₃, ?_⟩
  filter_upwards [h1, h3, h4, h5, h6, hy] with n hn1 hn3 hn4 hn5 hn6 ⟨y, y', hy, hyx⟩ ζ hζ hζS hζW
  have hΦn := hΦ.forall_isFibredChart n
  obtain ⟨p, hp, hpζ⟩ := hn3 ((v n).map ζ).1 _ hζW
  have hp1 : max S S₂ + 1 < p.1 := (hn6 p (hp.trans_le hr2)).2 (by rwa [hpζ])
  have hball (x : ℝ × ℝ) (hx : x ∈ ball (p.1, p.2.1) (1 / 2)) : max S S₂ < x.1 := by
    have h7 := (norm_fst_le _).trans_lt (mem_ball_iff_norm.1 hx)
    have h8 := neg_abs_le (x.1 - p.1)
    have h9 : |x.1 - p.1| < 1 / 2 := h7
    linarith
  obtain ⟨f, hf, hfy, h7, h8⟩ := hΦn.exists_sheet (hs.isTamedStructure n).toIsInvariantStructure
    (h.isTamedCurve n) (r := 1 / 2) (by norm_num) hy (V := ball (p.1, p.2.1) (1 / 2)) isOpen_ball
    (convex_ball _ _) (fun x hx => ⟨(le_max_left _ _).trans_lt (hball x hx),
      hyx x ((le_max_left _ _).trans_lt (hball x hx))⟩) (mem_ball_self (by norm_num))
    (hp.trans_le hr2) hζ hpζ.symm
  have h9 (x : ℝ × ℝ) (hx : x ∈ ball (p.1, p.2.1) (1 / 2)) : ‖f x‖ < ρ := by
    obtain ⟨hx1, hx2⟩ := (hyx x ((le_max_left _ _).trans_lt (hball x hx))).2.superset (hfy x hx).1
    have hx3 : ‖f x‖ < 1 := hx1.trans (by norm_num)
    have h10 := (hn4 _ hx2 ((hn5 (x.1, x.2, f x) hx1).1
      ((le_max_right _ _).trans_lt (hball x hx)))).resolve_right fun h10 =>
        h10 (subset_closure ((hΦ.mem (x.1, x.2, f x) hx3).2 n))
    obtain ⟨q, hq, hqx⟩ := hn3 (Φ' n (x.1, x.2, f x)).1 _ h10
    obtain ⟨k, hk⟩ := hΦn.exists_eq_add q (x.1, x.2, f x) (hq.trans (by linarith)) hx3 hqx
    have h11 : f x = q.2.2 + 0 := congrArg (fun p => p.2.2) hk
    rw [h11, add_zero]
    exact hq.trans_le hrρ
  have h10 := h2 (K' n) hΦn.toIsFibredTube (fun q hq => (hB n (0, q) hq).1) f (p.1, p.2.1) hf
    fun x hx => ⟨h9 x hx, (hfy x hx).2⟩
  refine ⟨fun w hw => ?_, h7⟩
  obtain ⟨a, ha, h11⟩ := h8 w hw
  have h12 := hn1 p (hp.trans_le hrδ) _ h10 a ha
  rw [← h11, hpζ] at h12
  exact h12

end EmbeddedContact
