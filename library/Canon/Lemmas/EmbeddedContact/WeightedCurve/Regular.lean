/-
Regular points of curves with multiplicities.
-/
import Canon.Lemmas.EmbeddedContact.Index.Volume
import Canon.Lemmas.EmbeddedContact.WeightedCurve.PlaneMaps
import Mathlib.Analysis.Complex.OpenMapping

/-!
# Regular points

If the support of a curve with multiplicities lies near a point in an immersed disc, then there is
one branch through the point.

## Main results

* `EmbeddedContact.IsWeightedCurve.eventually_eq`: the multiplicity near such a point.
* `EmbeddedContact.TendstoCurve.congr`: multiplicities at isolated points do not matter for
  convergence.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric FarFloer.Taubes

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {φ : ℂ → ℝ × M} {m m' : ℝ × M → ℕ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The support of a curve has no isolated points. -/
theorem IsWeightedCurve.frequently_ne_zero (hm : IsWeightedCurve X univ m) {p : ℝ × M}
    (hp : m p ≠ 0) : ∃ᶠ q in 𝓝[≠] p, m q ≠ 0 := by
  obtain ⟨n, ψ, k, h1, -, h3, -, h5⟩ := hm p (mem_univ _)
  obtain ⟨j, -⟩ : ∃ j : Fin n, k j ≠ 0 := by
    by_contra h
    push Not at h
    exact hp (h5.trans (Finset.sum_eq_zero fun j _ => h j))
  have hb : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ one_pos
  have h6 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ ball (0 : ℂ) 1 \ {0} :=
    (eventually_nhdsWithin_of_eventually_nhds hb).and self_mem_nhdsWithin
  have h7 : Tendsto (ψ j) (𝓝[≠] 0) (𝓝[≠] p) := tendsto_nhdsWithin_iff.2
    ⟨(h1 j).2.1 ▸ ((h1 j).2.2.1.contMDiffAt hb).continuousAt.mono_left nhdsWithin_le_nhds,
      h6.mono fun z hz => (h3 j z hz).1⟩
  exact h7.frequently (h6.mono fun z hz => (h3 j z hz).2 ▸ (h1 j).1.ne').frequently

/-- **A regular point**: if the support of a curve lies near a point in an immersed disc, then the
multiplicity is constant near the point. -/
theorem IsWeightedCurve.eventually_eq (hX : IsInvariantStructure X) (hm : IsWeightedCurve X univ m)
    (hφ : IsHolomorphicMap X (ball 0 1) φ) (hd : curveDeriv (planeMap ∅ φ) (0 : ℂ) ≠ 0)
    (h : ∀ U ∈ 𝓝 (0 : ℂ), ∀ᶠ q in 𝓝 (φ 0), m q ≠ 0 → ∃ z ∈ U, φ z = q) :
    ∀ᶠ q in 𝓝 (φ 0), m q ≠ 0 → m q = m (φ 0) := by
  obtain ⟨n, ψ, k, h1, h2, h3, h4, h5⟩ := hm (φ 0) (mem_univ _)
  have hb : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ one_pos
  have hc (j : Fin n) : Tendsto (ψ j) (𝓝 0) (𝓝 (φ 0)) := by
    rw [← (h1 j).2.1]
    exact ((h1 j).2.2.1.contMDiffAt hb).continuousAt
  have hne {P : ℂ → Prop} (hP : ∀ᶠ z in 𝓝 0, P z) : ∃ z ≠ 0, P z :=
    (eventually_mem_nhdsWithin.and (eventually_nhdsWithin_of_eventually_nhds (s := {0}ᶜ) hP)).exists
  -- each branch runs in the disc
  have h6 (j : Fin n) : ∃ θ : ℂ → ℂ, θ 0 = 0 ∧ 𝓝 0 ≤ map θ (𝓝 0) ∧
      ∀ᶠ z in 𝓝 0, ψ j z = φ (θ z) := by
    rcases (h1 j).2.2.exists_factor hX isOpen_ball hφ isOpen_ball (mem_ball_self one_pos)
      (mem_ball_self one_pos) (h1 j).2.1 hd with ⟨N, hN, N', hN', h7⟩ | ⟨θ, h7, h8, h9⟩
    · obtain ⟨z, hz0, hz, hzN, hzb⟩ := hne (((hc j).eventually (h N' hN')).and (inter_mem hN hb))
      obtain ⟨w, hw, hwz⟩ := hz ((h3 j z ⟨hzb, hz0⟩).2 ▸ (h1 j).1.ne')
      exact (hz0 (h7 z hzN w hw hwz.symm)).elim
    · refine ⟨θ, h8, (h7.eventually_constant_or_nhds_le_map_nhds.resolve_left
        fun h10 => ?_).trans_eq' (by rw [h8]), h9⟩
      obtain ⟨z, hz0, hz, hz', hzb⟩ := hne (h10.and (h9.and hb))
      exact (h3 j z ⟨hzb, hz0⟩).1 (by rw [hz', hz, h8])
  choose θ h7 h8 h9 using h6
  -- so there is one of them
  have h10 : Subsingleton (Fin n) := ⟨fun i j => by
    have h11 (j : Fin n) : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ∃ z ∈ ball (0 : ℂ) 1 \ {0}, ψ j z = φ w := by
      have h12 : ∀ᶠ w in 𝓝 (0 : ℂ), ∃ z, (ψ j z = φ (θ j z) ∧ z ∈ ball (0 : ℂ) 1) ∧ θ j z = w :=
        h8 j (image_mem_map ((h9 j).and hb))
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds h12, self_mem_nhdsWithin] with w
        ⟨z, hz, hzw⟩ hw
      exact ⟨z, ⟨hz.2, fun h => hw (hzw ▸ h.symm ▸ h7 j)⟩, hzw ▸ hz.1⟩
    obtain ⟨w, ⟨z, hz, hzw⟩, z', hz', hzw'⟩ := ((h11 i).and (h11 j)).exists
    exact congrArg Prod.fst (h2 (x₁ := (i, z)) (x₂ := (j, z')) hz hz' (hzw.trans hzw'.symm))⟩
  filter_upwards [h4 _ hb] with q hq hq0
  obtain ⟨j, z, hz, rfl⟩ := hq hq0
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [(h1 j).2.1]
  · rw [(h3 j z ⟨hz, hz0⟩).2, h5, Fintype.sum_subsingleton _ j]

/-- **Multiplicities at isolated points** do not matter for convergence. -/
theorem TendstoCurve.congr {Z : ℕ → Set (ℝ × M)} {c : ℕ → (ℂ → ℝ × M) → ℤ} {a : ℕ → ℝ}
    (hX : IsInvariantStructure X) (hm : IsWeightedCurve X univ m)
    (h : TendstoCurve α X univ Z c a m) (h0 : ∀ x, m' x = 0 ↔ m x = 0)
    (h1 : ∀ x, ∀ᶠ y in 𝓝[≠] x, m' y = m y) : TendstoCurve α X univ Z c a m' := by
  refine ⟨fun K hK hKΩ hmK => h.eventually_notMem K hK hKΩ fun p hp => (h0 p).1 (hmK p hp),
    fun φ D hφ hD hDΩ hDφ hr hm0 hs => ?_⟩
  have hd : curveDeriv (planeMap ∅ φ) (0 : ℂ) ≠ 0 := fun hd => hs (by
    have h2 : pairDeriv φ 0 1 = 0 := DFunLike.congr_fun hd 1
    rw [intersectionSign, ← volumeForm_apply, (volumeForm α _).map_coord_zero 0 h2, sign_zero]
    rfl)
  have h2 (U : Set ℂ) (hU : U ∈ 𝓝 0) : ∀ᶠ q in 𝓝 (φ 0), m q ≠ 0 → ∃ z ∈ U, φ z = q :=
    (hr U hU).mono fun q hq hmq => (hq ((h0 q).not.2 hmq)).2
  have h3 := hm.eventually_eq hX hφ hd h2
  -- the multiplicities agree at the point
  have h4 : m' (φ 0) = m (φ 0) := by
    have h5 : m' (φ 0) ≠ 0 := hDφ ▸ (hm0 0 (mem_closedBall_self zero_le_one)).2 rfl
    obtain ⟨q, hq, hq1, hq3, hqr⟩ := ((hm.frequently_ne_zero ((h0 _).not.1 h5)).and_eventually
      ((h1 (φ 0)).and ((eventually_nhdsWithin_of_eventually_nhds h3).and
        (eventually_nhdsWithin_of_eventually_nhds (hr univ univ_mem))))).exists
    rw [← hq3 hq, ← hq1, (hqr ((h0 q).not.2 hq)).1]
  rw [h4]
  refine h.eventually_eq φ D hφ hD hDΩ hDφ (fun U hU => ?_) 
    (fun z hz => (h0 _).not.symm.trans (hm0 z hz)) hs
  filter_upwards [h3, h2 U hU] with q hq hq2 hq0 using ⟨hq hq0, hq2 hq0⟩

end EmbeddedContact
