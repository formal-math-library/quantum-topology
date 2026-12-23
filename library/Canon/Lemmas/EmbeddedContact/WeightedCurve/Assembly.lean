/-
Limits of curves in a symplectisation that are near each point unions of discs.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.RegularConvergence

/-!
# Curves with multiplicities from branches

If the limit of a sequence of curves in a symplectisation is near each point a union of finitely
many holomorphic discs with multiplicities, then these multiplicities fit together: the limit is a
curve with multiplicities, and the sequence tends to it.

## Main results

* `EmbeddedContact.exists_isWeightedCurve_of_hasBranches`: this statement.
-/

open Complex Filter Metric Set Topology FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

/-- A set which is near a point a union of discs that meet only there is a disc near other points of
them. -/
theorem eventually_forall_exists_eq {Y : Type*} [TopologicalSpace Y] [T2Space Y] {S : Set Y} {n : ℕ}
    {ψ : Fin n → ℂ → Y} {p : Y} (hψ : ∀ j, ContinuousOn (ψ j) (ball 0 1)) (h0 : ∀ j, ψ j 0 = p)
    (h1 : InjOn (fun x : Fin n × ℂ => ψ x.1 x.2) {x | x.2 ∈ ball 0 1 \ {0}})
    (h2 : ∀ j, ∀ z ∈ ball (0 : ℂ) 1 \ {0}, ψ j z ≠ p)
    (h3 : ∀ U ∈ 𝓝 (0 : ℂ), ∀ᶠ q in 𝓝 p, q ∈ S → ∃ j, ∃ z ∈ U, ψ j z = q) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ j, ∀ U ∈ 𝓝 z, ∀ᶠ q in 𝓝 (ψ j z), q ∈ S → ∃ z' ∈ U, ψ j z' = q := by
  have h4 : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ j, ∀ᶠ q in 𝓝 (ψ j z), q ∈ S →
      ∃ i, ∃ z' ∈ closedBall (0 : ℂ) (1 / 2), ψ i z' = q := eventually_all.2 fun j => by
    have h5 := (hψ j).continuousAt (ball_mem_nhds 0 one_pos)
    rw [ContinuousAt, h0] at h5
    exact h5.eventually (h3 _ (closedBall_mem_nhds 0 one_half_pos)).eventually_nhds
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds h4, eventually_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (ball_mem_nhds (0 : ℂ) one_half_pos)]
    with z h4 hz0 hz j U hU
  obtain ⟨O, hOU, hO, hzO⟩ := _root_.mem_nhds_iff.1 hU
  have hz1 : z ∈ ball (0 : ℂ) 1 \ {0} := ⟨ball_subset_ball one_half_lt_one.le hz, hz0⟩
  have h5 (i : Fin n) (z' : ℂ) (hz' : z' ∈ closedBall (0 : ℂ) (1 / 2)) (h : ψ i z' = ψ j z) :
      i = j ∧ z' = z := by
    by_cases h6 : z' = 0
    · rw [h6, h0] at h
      exact absurd h.symm (h2 j z hz1)
    · exact Prod.mk.inj (h1 (x₁ := (i, z')) ⟨closedBall_subset_ball one_half_lt_one hz', h6⟩
        (x₂ := (j, z)) hz1 h)
  let K (i : Fin n) : Set ℂ := closedBall 0 (1 / 2) \ {z' | i = j ∧ z' ∈ O}
  have hK (i : Fin n) : IsCompact (K i) := (isCompact_closedBall _ _).diff (by
    by_cases h : i = j <;> simp [h, hO])
  have h6 : ∀ᶠ q in 𝓝 (ψ j z), ∀ i, q ∉ ψ i '' K i := eventually_all.2 fun i => by
    refine ((hK i).image_of_continuousOn ((hψ i).mono fun z' hz' =>
      closedBall_subset_ball one_half_lt_one hz'.1)).isClosed.isOpen_compl.mem_nhds ?_
    rintro ⟨z', hz', h7⟩
    obtain ⟨h8, h9⟩ := h5 i z' hz'.1 h7
    exact hz'.2 ⟨h8, h9 ▸ hzO⟩
  filter_upwards [h4 j, h6] with q h4 h6 hq
  obtain ⟨i, z', hz', rfl⟩ := h4 hq
  by_contra h7
  refine h6 i ⟨z', ⟨hz', ?_⟩, rfl⟩
  rintro ⟨rfl, h8⟩
  exact h7 ⟨z', hOU h8, rfl⟩


variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {Z : ℕ → Set (ℝ × M)} {c : ℕ → (ℂ → ℝ × M) → ℤ}

/-- The other points of branches are regular. -/
theorem eventually_isRegularLimit {q : ℝ × M} {l : ℕ} {φ : Fin l → ℂ → ℝ × M} {k : Fin l → ℕ}
    (h0 : ∀ j, φ j 0 = q ∧ IsHolomorphicMap X (ball 0 1) (φ j))
    (h1 : InjOn (fun x : Fin l × ℂ => φ x.1 x.2) {x | x.2 ∈ ball 0 1 \ {0}})
    (h2 : ∀ U ∈ 𝓝 (0 : ℂ), ∀ᶠ p in 𝓝 q, p ∈ limitSet Z → ∃ j, ∃ z ∈ U, φ j z = p)
    (h3 : ∀ j, ∀ z ∈ ball (0 : ℂ) 1 \ {0}, φ j z ≠ q ∧ ∃ D : ℂ → ℝ × M,
      ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ D ∧ D 0 = φ j z ∧
        intersectionSign α (φ j) D z 0 = 1 ∧
          ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ᶠ n in atTop, c n (fun w => D (s * w)) = k j) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ j, IsRegularLimit α X Z c (φ j z) (k j) := by
  filter_upwards [eventually_forall_exists_eq (fun j => (h0 j).2.1.continuousOn) (fun j => (h0 j).1)
    h1 (fun j z hz => (h3 j z hz).1) h2, eventually_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (ball_mem_nhds (0 : ℂ) one_pos)] with z h4 hz0 hz j
  obtain ⟨-, D, hD, hD0, h5, h6⟩ := h3 j z ⟨hz, hz0⟩
  obtain ⟨δ, hδ, h7⟩ := Metric.isOpen_iff.1 isOpen_ball z hz
  have h8 {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) : z + δ * ζ ∈ ball (0 : ℂ) 1 := h7 (by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg hδ.le]
    exact mul_lt_of_lt_one_right hδ (mem_ball_zero_iff.1 hζ))
  have hδ' : (δ : ℂ) ≠ 0 := ofReal_ne_zero.2 hδ.ne'
  refine ⟨fun ζ => φ j (z + δ * ζ), D, (h0 j).2.comp_add_mul isOpen_ball fun ζ => h8, by simp,
    fun U hU => ?_, hD, hD0, ?_, h6⟩
  · have h9 : Tendsto (fun z' : ℂ => (δ : ℂ)⁻¹ * (z' - z)) (𝓝 z) (𝓝 0) := by
      have : Continuous fun z' : ℂ => (δ : ℂ)⁻¹ * (z' - z) := by fun_prop
      simpa using this.tendsto z
    refine (h4 j _ (h9 hU)).mono fun p h10 hp => ?_
    obtain ⟨z', hz', rfl⟩ := h10 hp
    exact ⟨_, hz', by simp only [mul_inv_cancel_left₀ hδ', add_sub_cancel]⟩
  · rw [intersectionSign_add_mul_left hδ.ne' ((h0 j).2.mdifferentiableAt isOpen_ball
      (h8 (mem_ball_self one_pos))), mul_zero, add_zero, h5]


/-- **Curves from branches**: if the limit set is near each point a union of holomorphic discs with
multiplicities, it is a curve with multiplicities. -/
theorem exists_isWeightedCurve_of_hasBranches (hX : IsTamedStructure α X)
    (hc : ∀ n, IsDiscCount (Z n) (c n)) {Ω : Set (ℝ × M)} (hΩ : IsOpen Ω)
    (h : ∀ p ∈ Ω, HasBranches α X Z c p) :
    ∃ m, IsWeightedCurve X Ω m ∧ TendstoCurve α X Ω Z c 0 m := by
  have h1 (p : ℝ × M) : ∃ μ : ℕ, p ∈ Ω →
      (∀ K, 0 < K → IsRegularLimit α X Z c p K → μ = K) ∧
      ∃ (l : ℕ) (φ : Fin l → ℂ → ℝ × M) (k : Fin l → ℕ),
        (∀ j, 0 < k j ∧ φ j 0 = p ∧ IsHolomorphicMap X (ball 0 1) (φ j)) ∧
        InjOn (fun x : Fin l × ℂ => φ x.1 x.2) {x | x.2 ∈ ball 0 1 \ {0}} ∧
        (∀ U ∈ 𝓝 (0 : ℂ), ∀ᶠ q in 𝓝 p, q ∈ limitSet Z → ∃ j, ∃ z ∈ U, φ j z = q) ∧
        (∀ j, ∀ z ∈ ball (0 : ℂ) 1 \ {0}, φ j z ≠ p) ∧
        (∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ j, IsRegularLimit α X Z c (φ j z) (k j)) ∧ μ = ∑ j, k j := by
    by_cases hp : p ∈ Ω
    · by_cases hK : ∃ K, 0 < K ∧ IsRegularLimit α X Z c p K
      · obtain ⟨K, hK, h2⟩ := hK
        obtain ⟨φ, hφ, rfl, hi, hS, h3⟩ := h2.exists_branch hX hc
        have h4 : InjOn (fun x : Fin 1 × ℂ => φ x.2) {x | x.2 ∈ ball 0 1 \ {0}} :=
          fun x hx y hy hxy => Prod.ext (Subsingleton.elim _ _) (hi hx.1 hy.1 hxy)
        have h5 (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1 \ {0}) : φ z ≠ φ 0 :=
          fun h => hz.2 (hi hz.1 (mem_ball_self one_pos) h)
        have h6 (U : Set ℂ) (hU : U ∈ 𝓝 0) : ∀ᶠ q in 𝓝 (φ 0), q ∈ limitSet Z →
            ∃ _ : Fin 1, ∃ z ∈ U, φ z = q := (hS U hU).mono fun q hq h => ⟨0, hq h⟩
        exact ⟨K, fun _ => ⟨fun K' _ h7 => h2.eq hX hc h7, 1, fun _ => φ, fun _ => K,
          fun _ => ⟨hK, rfl, hφ⟩, h4, h6, fun _ => h5, eventually_isRegularLimit
            (fun _ => ⟨rfl, hφ⟩) h4 h6 fun _ z hz => ⟨h5 z hz, h3 z hz⟩, by simp⟩⟩
      · obtain ⟨l, φ, k, h2, h3, h4, h5⟩ := h p hp
        exact ⟨∑ j, k j, fun _ => ⟨fun K h6 h7 => (hK ⟨K, h6, h7⟩).elim, l, φ, k, h2, h3, h4,
          fun j z hz => (h5 j z hz).1, eventually_isRegularLimit (fun j => (h2 j).2) h3 h4 h5, rfl⟩⟩
    · exact ⟨0, fun h => (hp h).elim⟩
  choose m hm using h1
  -- the support
  have hS (p : ℝ × M) (hp : p ∈ Ω) : m p ≠ 0 ↔ p ∈ limitSet Z := by
    obtain ⟨-, l, φ, k, h2, -, h3, -, h4, h5⟩ := hm p hp
    refine ⟨fun h6 => ?_, fun h6 => ?_⟩
    · obtain ⟨j, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h5 ▸ h6)
      have h7 : Tendsto (φ j) (𝓝[≠] 0) (𝓝 p) := by
        rw [← (h2 j).2.1]
        exact ((h2 j).2.2.1.continuousOn.continuousAt (ball_mem_nhds 0 one_pos)).mono_left
          nhdsWithin_le_nhds
      exact (isClosed_limitSet Z).mem_of_tendsto h7 (h4.mono fun z hz =>
        (hz j).mem_limitSet hc (h2 j).1)
    · obtain ⟨j, -⟩ := (h3 univ univ_mem).self_of_nhds h6
      rw [h5]
      exact (Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨j, Finset.mem_univ j, (h2 j).1⟩).ne'
  refine ⟨m, fun p hp => ?_, tendstoCurve_of_isRegularLimit hX hc hΩ (fun p hp => (hS p hp).2)
    fun p hp hp0 => ?_⟩
  · obtain ⟨-, l, φ, k, h2, h3, h4, h5, h6, h7⟩ := hm p hp
    have h8 : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ j, φ j z ∈ Ω := eventually_all.2 fun j =>
      ((h2 j).2.2.1.continuousOn.continuousAt (ball_mem_nhds 0 one_pos)).eventually
        (hΩ.eventually_mem ((h2 j).2.1 ▸ hp))
    obtain ⟨ρ, hρ, h9⟩ := Metric.eventually_nhds_iff_ball.1
      (((eventually_nhdsWithin_iff.1 h6).and h8).and (ball_mem_nhds (0 : ℂ) one_pos))
    have hρ' : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
    have h10 {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 + ρ * z ∈ ball (0 : ℂ) ρ := by
      rw [zero_add, mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hρ.le]
      exact mul_lt_of_lt_one_right hρ (mem_ball_zero_iff.1 hz)
    have h11 {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1 \ {0}) : 0 + ρ * z ∈ ball (0 : ℂ) 1 \ {0} :=
      ⟨(h9 _ (h10 hz.1)).2, by simpa [hρ'] using hz.2⟩
    refine ⟨l, fun j z => φ j (0 + ρ * z), k, fun j => ⟨(h2 j).1, by simpa using (h2 j).2.1,
      (h2 j).2.2.comp_add_mul isOpen_ball fun z hz => (h9 _ (h10 hz)).2⟩, ?_, fun j z hz => ?_,
        fun U hU => ?_, h7⟩
    · rintro ⟨i, z⟩ hz ⟨j, z'⟩ hz' h12
      obtain ⟨rfl, h13⟩ := Prod.mk.inj (h3 (x₁ := (i, 0 + ρ * z)) (h11 hz) (x₂ := (j, 0 + ρ * z'))
        (h11 hz') h12)
      exact Prod.ext rfl (mul_left_cancel₀ hρ' (add_left_cancel h13))
    · obtain ⟨⟨h12, h13⟩, -⟩ := h9 _ (h10 hz.1)
      exact ⟨h5 j _ (h11 hz), (hm _ (h13 j)).1 _ (h2 j).1 (h12 (h11 hz).2 j)⟩
    · have h12 : Tendsto (fun z : ℂ => (ρ : ℂ)⁻¹ * z) (𝓝 0) (𝓝 0) := by
        simpa using (tendsto_id (x := 𝓝 (0 : ℂ))).const_mul (ρ : ℂ)⁻¹
      filter_upwards [h4 _ (h12 hU), hΩ.eventually_mem hp] with q hq hqΩ hq0
      obtain ⟨j, z, hz, rfl⟩ := hq ((hS q hqΩ).1 hq0)
      exact ⟨j, _, hz, by simp only [zero_add, mul_inv_cancel_left₀ hρ']⟩
  · obtain ⟨-, l, φ, k, h2, -, -, -, h3, h4⟩ := hm p hp
    obtain ⟨j, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h4 ▸ hp0)
    have h5 : Tendsto (φ j) (𝓝[≠] 0) (𝓝 p) := by
      rw [← (h2 j).2.1]
      exact ((h2 j).2.2.1.continuousOn.continuousAt (ball_mem_nhds 0 one_pos)).mono_left
        nhdsWithin_le_nhds
    refine h5.frequently ((h3.and (h5.eventually (hΩ.eventually_mem hp))).mono
      fun z hz => ?_).frequently
    rw [(hm _ hz.2).1 _ (h2 j).1 (hz.1 j)]
    exact ⟨(h2 j).1.ne', hz.1 j⟩

end EmbeddedContact
