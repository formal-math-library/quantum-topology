/-
Discs about the punctures of a holomorphic curve between two heights.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.FarPoints
import Canon.Lemmas.FloerApplications.Taubes.Frames.EndHeight

/-!
# Discs about the punctures

Near a puncture the height of a holomorphic curve is a multiple of the logarithm of the distance, up
to a constant and a small error.  So for each large number `S` there are discs about the punctures
on which the absolute value of the height is larger than `S`, and off which it is at most `S + 1`.

## Main definitions

* `EmbeddedContact.endDisc`: a punctured disc about a puncture.

## Main results

* `EmbeddedContact.exists_tendsto_height`: the height near a puncture.
* `EmbeddedContact.eventually_exists_endDiscs`: the discs.
-/

universe u

open EmbeddedContact FarFloer.Taubes Filter Manifold3 Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {u : Parametrisation M}

variable (u) in
/-- The points at distance at most `r` from the puncture `p`, in the chart there. -/
def endDisc (p : u.Domain) (r : ℝ) : Set u.Domain :=
  (chartAt ℂ p).source ∩ chartAt ℂ p ⁻¹' (closedBall (chartAt ℂ p p) r \ {chartAt ℂ p p})

omit [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
/-- A disc about a puncture is closed in the punctured surface. -/
theorem closure_endDisc_subset [T2Space u.Domain] {p : u.Domain} {r : ℝ}
    (h : closedBall (chartAt ℂ p p) r ⊆ (chartAt ℂ p).target) :
    closure (endDisc u p r) ⊆ insert p (endDisc u p r) := by
  refine (closure_minimal (t := (chartAt ℂ p).symm '' closedBall (chartAt ℂ p p) r) (fun z hz =>
    ⟨_, hz.2.1, (chartAt ℂ p).left_inv hz.1⟩) ((isCompact_closedBall _ r).image_of_continuousOn
      ((chartAt ℂ p).continuousOn_symm.mono h)).isClosed).trans ?_
  rintro _ ⟨b, hb, rfl⟩
  rw [mem_insert_iff, or_iff_not_imp_left]
  refine fun hbp => ⟨(chartAt ℂ p).map_target (h hb), ?_⟩
  rw [mem_preimage, (chartAt ℂ p).right_inv (h hb)]
  exact ⟨hb, fun h' => hbp (by rw [h', (chartAt ℂ p).left_inv (mem_chart_source ℂ p)])⟩

variable (hα : IsContactForm o α) (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J)
  (hu : u.IsCurve α J) {p : u.Domain}

include hα hn hJ hu

/-- **The height near a puncture** is a multiple of the logarithm of the distance. -/
theorem exists_tendsto_height {s : ℤˣ} {C : Set M} {k : ℕ} (hC : u.IsEnd α p s C k) :
    ∃ κ > 0, ∃ b : ℝ, Tendsto (fun z => (s : ℤ) * (u.map z).1 +
      κ * Real.log ‖chartAt ℂ p z - chartAt ℂ p p‖) (𝓝[≠] p) (𝓝 b) := by
  obtain ⟨θ, T, Ψ, K, U, R, hT, h⟩ := exists_isEndLift_of_isEnd hα hn hJ hu hC
  obtain ⟨a₀, ha₀⟩ := h.exists_tendsto
  refine ⟨T / (2 * Real.pi), by positivity, (s : ℤ) * T * a₀, ?_⟩
  have ht : Tendsto (endCoordinate u p s) (𝓝[≠] p) (comap (fun ζ : ℂ => (s : ℤ) * ζ.re) atTop) :=
    tendsto_comap_iff.2 (tendsto_re_endCoordinate p s)
  have hs : ((s : ℤ) : ℝ) * (s : ℤ) = 1 := by
    rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
  have h1 : Tendsto (fun z => (s : ℤ) * T * ((U (endCoordinate u p s z)).1 -
      ((endCoordinate u p s z).re + a₀)) + (s : ℤ) * T * a₀) (𝓝[≠] p) (𝓝 ((s : ℤ) * T * a₀)) := by
    have h2 := (((continuous_fst.tendsto (0 : ℝ × ℝ × ℂ)).comp (ha₀.comp ht)).const_mul
      ((s : ℤ) * T : ℝ)).add_const ((s : ℤ) * T * a₀ : ℝ)
    simpa using h2
  refine h1.congr' ?_
  filter_upwards [(tendsto_re_endCoordinate p s).eventually_gt_atTop R, self_mem_nhdsWithin,
    nhdsWithin_le_nhds ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p))]
    with z hz hzp hzs
  have h2 := congrArg Prod.fst (h.map_endMap hz)
  rw [endMap_endCoordinate s hzs hzp] at h2
  rw [h2, re_endCoordinate]
  field_simp
  linear_combination Real.log ‖chartAt ℂ p z - chartAt ℂ p p‖ * hs

/-- A disc about one puncture. -/
private theorem exists_eventually_radius (hp : p ∈ u.punctures) {N : Set u.Domain} (hN : N ∈ 𝓝 p) :
    ∃ N' ∈ 𝓝 p, N' ⊆ N ∩ (chartAt ℂ p).source ∧ ∀ᶠ S : ℝ in atTop, ∃ r > 0,
      closedBall (chartAt ℂ p p) r ⊆ (chartAt ℂ p).target ∩ (chartAt ℂ p).symm ⁻¹' N' ∧
      ∀ z ∈ N', z ≠ p →
        (chartAt ℂ p z ∈ closedBall (chartAt ℂ p p) r → S < |(u.map z).1|) ∧
        (chartAt ℂ p z ∉ ball (chartAt ℂ p p) r → |(u.map z).1| ≤ S + 1) := by
  obtain ⟨s, C, k, hC⟩ := hu.2.2.2.2.2.2.1 p hp
  obtain ⟨κ, hκ, b, h⟩ := exists_tendsto_height hα hn hJ hu hC
  have h1 := eventually_nhdsWithin_iff.1 (Metric.tendsto_nhds.1 h (1 / 4) (by norm_num))
  have hs := (chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p)
  set N' := {z | z ∈ N ∧ z ∈ (chartAt ℂ p).source ∧ (z ∈ ({p}ᶜ : Set u.Domain) → dist ((s : ℤ) *
    (u.map z).1 + κ * Real.log ‖chartAt ℂ p z - chartAt ℂ p p‖) b < 1 / 4) ∧
      (z ≠ p → 0 < (s : ℤ) * (u.map z).1)}
  have hN' : N' ∈ 𝓝 p := by
    filter_upwards [hN, hs, h1, hC.eventually_height 0] with z h2 h3 h4 h5 using ⟨h2, h3, h4, h5⟩
  refine ⟨N', hN', fun z hz => ⟨hz.1, hz.2.1⟩, ?_⟩
  obtain ⟨ε, hε, hεN⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem
    ((chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p))
    ((chartAt ℂ p).tendsto_symm (mem_chart_source ℂ p) hN'))
  filter_upwards [eventually_ge_atTop (b - 1 / 2 - κ * Real.log ε)] with S hS
  have hr : Real.exp ((b - S - 1 / 2) / κ) ≤ ε := by
    rw [← Real.le_log_iff_exp_le hε, div_le_iff₀ hκ]
    linarith
  refine ⟨_, Real.exp_pos _, (closedBall_subset_closedBall hr).trans hεN, fun z hz hzp => ?_⟩
  have h2 := abs_lt.1 (Real.dist_eq .. ▸ hz.2.2.1 hzp)
  have h3 := hz.2.2.2 hzp
  have h4 : |(u.map z).1| = (s : ℤ) * (u.map z).1 := by
    rw [← abs_of_pos h3, abs_mul]
    rcases Int.units_eq_one_or s with h | h <;> simp [h]
  have h5 : 0 < ‖chartAt ℂ p z - chartAt ℂ p p‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h =>
    hzp ((chartAt ℂ p).injOn hz.2.1 (mem_chart_source ℂ p) h))
  rw [mem_closedBall_iff_norm, mem_ball_iff_norm, not_lt, h4, ← Real.log_le_iff_le_exp h5,
    ← Real.le_log_iff_exp_le h5, le_div_iff₀ hκ, div_le_iff₀ hκ]
  constructor <;> intro h6 <;> linarith

/-- **Discs about the punctures** between two heights. -/
theorem eventually_exists_endDiscs : ∀ᶠ S : ℝ in atTop, ∃ r : u.Domain → ℝ,
    (∀ p ∈ u.punctures, 0 < r p ∧ closedBall (chartAt ℂ p p) (r p) ⊆ (chartAt ℂ p).target ∧
      ∀ z ∈ endDisc u p (r p), z ∈ u.interior ∧ S < |(u.map z).1|) ∧
    (u.punctures : Set u.Domain).PairwiseDisjoint (fun p => endDisc u p (r p)) ∧
    ∀ z ∈ u.interior, (∀ p ∈ u.punctures, z ∈ endDisc u p (r p) →
      chartAt ℂ p z ∈ sphere (chartAt ℂ p p) (r p)) → |(u.map z).1| ≤ S + 1 := by
  have : T2Space u.Domain := hu.2.1
  obtain ⟨W, hW, hWd⟩ := u.punctures.finite_toSet.t2_separation
  choose! N hN hNW hr using fun p (hp : p ∈ u.punctures) => exists_eventually_radius hα hn hJ hu hp
    ((hW p).2.mem_nhds (hW p).1)
  obtain ⟨S₀, hS₀⟩ := (hu.isTamedCurve hα hJ).exists_forall_of_eventually
    (A := fun z => ∃ p ∈ u.punctures, z ∈ N p)
    fun p hp => nhdsWithin_le_nhds (mem_of_superset (hN p hp) fun z hz => ⟨p, hp, hz⟩)
  filter_upwards [eventually_ge_atTop S₀, (eventually_all_finset u.punctures).2 hr] with S hS h
  choose! r hr h1 h2 using h
  have h3 (p) (hp : p ∈ u.punctures) (z) (hz : z ∈ endDisc u p (r p)) : z ∈ N p ∧ z ≠ p := by
    refine ⟨?_, fun h => hz.2.2 (congrArg _ h)⟩
    have h4 := (h1 p hp hz.2.1).2
    rwa [mem_preimage, (chartAt ℂ p).left_inv hz.1] at h4
  refine ⟨r, fun p hp => ⟨hr p hp, (h1 p hp).trans inter_subset_left, fun z hz => ?_⟩,
    fun p hp q hq hpq => ?_, fun z hz h4 => ?_⟩
  · obtain ⟨h4, h5⟩ := h3 p hp z hz
    refine ⟨fun h6 => ?_, (h2 p hp z h4 h5).1 hz.2.1⟩
    exact disjoint_left.1 (hWd hp h6 h5.symm) (hNW p hp h4).1 (hW z).1
  · exact (hWd hp hq hpq).mono (fun z hz => (hNW p hp (h3 p hp z hz).1).1)
      fun z hz => (hNW q hq (h3 q hq z hz).1).1
  by_cases h5 : S₀ < |(u.map z).1|
  · obtain ⟨p, hp, h6⟩ := hS₀ z hz h5
    have hzp : z ≠ p := fun h => hz (h ▸ hp)
    refine (h2 p hp z h6 hzp).2 fun h7 => ?_
    have h8 := h4 p hp ⟨(hNW p hp h6).2, ball_subset_closedBall h7, fun h =>
      hzp ((chartAt ℂ p).injOn (hNW p hp h6).2 (mem_chart_source ℂ p) h)⟩
    exact (mem_ball.1 h7).ne (mem_sphere.1 h8)
  · linarith

end EmbeddedContact
