/-
Discs with null meridians in an open set.
-/
import Canon.Lemmas.DiscEmbedding.Grope.Negligible
import Canon.Lemmas.DiscEmbedding.Grope.PlumbedMeridians
import Canon.Lemmas.DiscEmbedding.Grope.Slide.Strip

/-!
# Null meridians

Let the open discs of a plumbed family lie in an open set which misses the rims.  The family is
negligible there as soon as one small fibre circle of each disc dies off the discs, and then all
small fibre circles at simple points do.  So negligibility passes to larger open sets missing the
rims.

## Main results

* `DiscEmbedding.PlumbedDiscs.isNegligible_support_of_null_circles`: the criterion.
* `DiscEmbedding.PlumbedDiscs.exists_null_meridians`: small circles die off negligible discs.
* `DiscEmbedding.PlumbedDiscs.isNegligible_support_mono`: larger open sets.
-/

open Set Metric
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace DiscEmbedding.PlumbedDiscs

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [T2Space M] [IsManifold J ∞ M]
  [LocallyPathConnectedSpace M] {ι : Type*} [Finite ι] {D : PlumbedDiscs J M ι} {U W : Set M}

/-- **Null meridians make discs negligible.**  The open set holds the open discs, misses the rims,
and a small fibre circle of each disc dies in it off the discs. -/
theorem isNegligible_support_of_null_circles (hW : IsOpen W)
    (hrim : ∀ i x, ‖x‖ = 1 → D.toFun i (x, 0) ∉ W) (hc : IsPathConnected W)
    (hball : ∀ i x, ‖x‖ < 1 → D.toFun i (x, 0) ∈ W)
    (hnull : ∀ i, ∃ (x : ℂ) (ρ : ℝ), D.IsMeridian Wᶜ i x ρ ∧
      ∃ γ : C(Circle, ↥(W \ D.support)),
        (∀ z : Circle, (γ z : M) = D.toFun i (x, (ρ : ℂ) * z)) ∧ γ.Nullhomotopic) :
    IsNegligible W D.support := by
  refine isNegligible_support_of_isOpen hW hrim hc (fun i => ?_) fun i => ?_
  · rw [show {x : ℂ | ‖x‖ < 1 ∧ D.toFun i (x, 0) ∈ W} = ball 0 1 from
      Set.ext fun x => ⟨fun h => mem_ball_zero_iff.2 h.1,
        fun h => ⟨mem_ball_zero_iff.1 h, hball i x (mem_ball_zero_iff.1 h)⟩⟩]
    exact (convex_ball 0 1).isPreconnected
  obtain ⟨x, ρ, hm, γ, hγ, hn⟩ := hnull i.1
  let μ : Path (γ 1) (γ 1) :=
    { toFun := fun t => γ (Circle.exp (2 * Real.pi * t))
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp [Circle.exp_two_pi] }
  refine ⟨x, ρ, γ 1, μ, hm, fun t => (hγ _).trans ?_,
    (FundamentalGroup.representsLoop_fromPath μ γ fun t => rfl).eq_one_iff_nullhomotopic.2 hn⟩
  simp [Circle.coe_exp]

omit [LocallyPathConnectedSpace M] in
/-- **Small fibre circles die** off discs which are negligible in an open set missing their rims,
at some simple point of each disc. -/
theorem exists_null_meridians (hU : IsOpen U)
    (hrim : ∀ i x, ‖x‖ = 1 → D.toFun i (x, 0) ∉ U)
    (hball : ∀ i x, ‖x‖ < 1 → D.toFun i (x, 0) ∈ U) (hneg : IsNegligible U D.support) (i : ι) :
    ∃ x : ℂ, ‖x‖ < 1 ∧ x ∉ D.centres i ∧ ∃ ε > (0 : ℝ), ∀ ρ, 0 < ρ → ρ ≤ ε →
      D.IsMeridian Uᶜ i x ρ ∧ ∃ γ : C(Circle, ↥(U \ D.support)),
        (∀ z : Circle, (γ z : M) = D.toFun i (x, (ρ : ℂ) * z)) ∧ γ.Nullhomotopic := by
  obtain ⟨x, hx, hxc⟩ := ((Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1)).mem_nhds
    (mem_ball_self one_pos) |> infinite_of_mem_nhds (0 : ℂ)).exists_notMem_finset
      (D.finite_centres i).toFinset
  rw [Finite.mem_toFinset] at hxc
  rw [mem_ball_zero_iff] at hx
  obtain ⟨ε, hε, hm⟩ := exists_isMeridian_of_isOpen hU hrim hx (hball i x hx) fun pq hpq =>
    ⟨fun h => hxc ⟨pq, hpq, Or.inl h.symm⟩, fun h => hxc ⟨pq, hpq, Or.inr h.symm⟩⟩
  refine ⟨x, hx, hxc, ε, hε, fun ρ hρ hρε => ⟨hm ρ hρ hρε, ?_⟩⟩
  have hm := hm ρ hρ hρε
  have hnorm : ∀ (t : ℝ) (z : Circle), t ∈ Icc (0 : ℝ) 1 → ‖((t * ρ : ℝ) : ℂ) * z‖ ≤ ρ :=
    fun t z ht => by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg ht.1 hρ.le)]
      exact mul_le_of_le_one_left hρ.le ht.2
  have hin : ∀ z : ℂ, ‖z‖ ≤ ρ → D.toFun i (x, z) ∈ U := fun z hz => not_not.1 (hm.notMem z hz)
  have hz : ∀ z : Circle, ‖(ρ : ℂ) * z‖ ≤ ρ := fun z => by
    simpa using hnorm 1 z (right_mem_Icc.2 zero_le_one)
  have hcont : ∀ {S : Type} [TopologicalSpace S] (g : S → ℂ), Continuous g →
      (∀ s, ‖g s‖ ≤ ρ) → Continuous fun s => D.toFun i (x, g s) := fun g hg h =>
    (D.contMDiffOn i).continuousOn.comp_continuous (continuous_const.prodMk hg) fun s =>
      ⟨mem_ball_zero_iff.2 (hx.trans one_lt_two),
        mem_ball_zero_iff.2 ((h s).trans_lt hm.radius_mem.2)⟩
  let γ : C(Circle, ↥(U \ D.support)) :=
    ⟨fun z => ⟨_, hin _ (hz z), hm.notMem_support _ (hz z)
      (mul_ne_zero (Complex.ofReal_ne_zero.2 hρ.ne') (Circle.coe_ne_zero z))⟩,
      Continuous.subtype_mk (hcont _ (by fun_prop) hz) _⟩
  refine ⟨γ, fun z => rfl, hneg γ ⟨⟨_, hin 0 (by simpa using hρ.le)⟩, ⟨{
    toContinuousMap := ⟨fun q => ⟨_, hin _ (hnorm (σ q.1 : ℝ) q.2 (σ q.1).2)⟩,
      Continuous.subtype_mk (hcont (fun q : I × Circle => (((σ q.1 : ℝ) * ρ : ℝ) : ℂ) * q.2)
        (by fun_prop) fun q => hnorm _ q.2 (σ q.1).2) _⟩
    map_zero_left := fun z => Subtype.ext ?_
    map_one_left := fun z => Subtype.ext ?_ }⟩⟩⟩
  · show D.toFun i (x, (((σ 0 : I) : ℝ) * ρ : ℝ) * (z : ℂ)) = D.toFun i (x, (ρ : ℂ) * z)
    simp
  · show D.toFun i (x, (((σ 1 : I) : ℝ) * ρ : ℝ) * (z : ℂ)) = D.toFun i (x, 0)
    simp

/-- **Negligible discs stay negligible** in larger open sets missing the rims. -/
theorem isNegligible_support_mono (hU : IsOpen U) (hW : IsOpen W) (hUW : U ⊆ W)
    (hrim : ∀ i x, ‖x‖ = 1 → D.toFun i (x, 0) ∉ W) (hc : IsPathConnected W)
    (hball : ∀ i x, ‖x‖ < 1 → D.toFun i (x, 0) ∈ U) (hneg : IsNegligible U D.support) :
    IsNegligible W D.support :=
  isNegligible_support_of_null_circles hW hrim hc (fun i x hx => hUW (hball i x hx)) fun i => by
    obtain ⟨x, -, -, ε, hε, h⟩ :=
      exists_null_meridians hU (fun j y hy h => hrim j y hy (hUW h)) hball hneg i
    obtain ⟨hm, γ, hγ, hn⟩ := h ε hε le_rfl
    exact ⟨x, ε, { hm with notMem := fun z hz h => hm.notMem z hz fun h' => h (hUW h') },
      (ContinuousMap.inclusion (sdiff_subset_sdiff_left hUW)).comp γ, fun z => hγ z,
      hn.comp_right _⟩

end DiscEmbedding.PlumbedDiscs
