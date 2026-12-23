/-
What the laws of a sum with spheres, of a frame and of a uniform end say.
-/
import Canon.HeegaardFloer.Holomorphic.Orientation
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Insertion.Intertwining
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Sums with spheres and deformations of representatives

Coherent orientations change by the complex orientation when spheres are spliced in, and go along
with deformations of the operator.  Here the laws of these two relations are put to work.

## Main results

* `Checks.SphereSums.exists_coordinate_eq`: the coordinate on the cokernel at a point is unique up
  to a complex factor.
* `Checks.SphereSums.ncard_not_bijective`: the points are as many as the zeros of the map.
* `Checks.SphereSums.potential_eq`: the map determines the operator of the sum.
* `Checks.SphereSums.apply_infty_eq`: the sphere meets the disk at the centre, by continuity.
* `Checks.SphereSums.hasUniformEnd_iff`: a uniform end is uniform convergence at the end;
  `Checks.SphereSums.not_hasUniformEnd_escaping`: continuity in all variables is less.
-/

open Set Filter SingularInstanton HeegaardFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace Checks.SphereSums

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

section Sum

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {n : ℕ} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {r r' : StripRep d X} {M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {p : Fin n → ℝ × ℝ}
  {v v' : Fin n → (Fin d → ℂ) →L[ℝ] ℂ}

/-- The points of a sum lie in the interior of the strip. -/
theorem mem_interior (h : r.IsSphereSum J r' M p v) (k : Fin n) :
    p k ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := by
  obtain ⟨S, c, ρ, hS, hk, -⟩ := h.exists_sphere
  exact hS.2.1 _ (hk k).le

/-- Two coordinates on the cokernel at a point differ by a complex factor, so that its complex
orientation does not depend on the coordinate. -/
theorem exists_coordinate_eq (h : r.IsSphereSum J r' M p v) (h' : r.IsSphereSum J r' M p v')
    (k : Fin n) : ∃ c : ℂ, c ≠ 0 ∧ ∀ w, v' k w = c * v k w := by
  obtain ⟨w₁, h1⟩ := h.surjective k 1
  set w₂ : Fin d → ℂ := r'.coframe (p k) (J (p k).1 (r'.map (p k)) (r'.frame (p k) w₁)) with hw₂
  have h2 : v k w₂ = Complex.I := by rw [hw₂, h.apply_complexStructure, h1, mul_one]
  have h2' : v' k w₂ = Complex.I * v' k w₁ := h'.apply_complexStructure k w₁
  have key : ∀ w, v' k w = v' k w₁ * v k w := fun w => by
    have h0 : v k (w - (v k w).re • w₁ - (v k w).im • w₂) = 0 := by
      rw [map_sub, map_sub, map_smul, map_smul, h1, h2]
      apply Complex.ext <;> simp
    have h0' := (h'.eq_zero_iff k _).2 ((h.eq_zero_iff k _).1 h0)
    rw [map_sub, map_sub, map_smul, map_smul, h2', sub_sub, sub_eq_zero] at h0'
    rw [h0']
    conv_rhs => rw [← Complex.re_add_im (v k w)]
    simp only [Complex.real_smul]
    ring
  refine ⟨v' k w₁, fun h0 => ?_, key⟩
  obtain ⟨w, hw⟩ := h'.surjective k 1
  rw [key w, h0, zero_mul] at hw
  exact zero_ne_one hw

/-- At a point the map has a kernel. -/
theorem not_bijective (h : r.IsSphereSum J r' M p v) (k : Fin n) :
    ¬ Function.Bijective (M (p k)) := fun hb => by
  obtain ⟨w, hw, hne, -⟩ := h.simpleZero k
  refine hne ?_
  rw [hb.1 (hw.trans (map_zero _).symm), map_zero, map_zero]

/-- The points are as many as the places where the map is not invertible: none is listed twice. -/
theorem ncard_not_bijective (h : r.IsSphereSum J r' M p v) :
    {q ∈ strip | ¬ Function.Bijective (M q)}.ncard = n := by
  have e : {q ∈ strip | ¬ Function.Bijective (M q)} = range p := by
    ext q
    refine ⟨fun hq => by_contra fun hp => hq.2 (h.bijective q hq.1 hp), ?_⟩
    rintro ⟨k, rfl⟩
    exact ⟨⟨Ioo_subset_Icc_self (mem_interior h k).1, mem_univ _⟩, not_bijective h k⟩
  rw [e, ← image_univ, ncard_image_of_injective _ h.injective, ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- The map is complex linear, so its kernel at a point is a complex subspace. -/
theorem apply_complexStructure_eq_zero (h : r.IsSphereSum J r' M p v) {q : ℝ × ℝ} (hq : q ∈ strip)
    {w : Fin d → ℂ} (hw : M q w = 0) :
    M q (r.coframe q (J q.1 (r.map q) (r.frame q w))) = 0 := by
  rw [h.map_complexStructure q hq, hw, map_zero]
  exact (congrArg _ (map_zero (J q.1 (r'.map q)))).trans (map_zero _)

/-- The map carries the operator along: with the same map and frame, the sum has only one term of
order zero away from the points. -/
theorem potential_eq {B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (h : r.IsSphereSum J r' M p v)
    (h' : r.IsSphereSum J (r'.map, r'.frame, r'.coframe, B) M p v') {q : ℝ × ℝ}
    (hq : q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (hp : q ∉ range p) : B q = r'.potential q := by
  have hs : q ∈ strip := ⟨Ioo_subset_Icc_self hq.1, hq.2⟩
  refine ContinuousLinearMap.ext fun w => ?_
  obtain ⟨w', rfl⟩ := (h.bijective q hs hp).2 w
  obtain ⟨ξ, hξ, hw, -⟩ := FloerAnalysis.Orientation.exists_bumpSection hq univ_mem w'
  have e := congrFun ((h'.operator_comp ξ hξ).trans (h.operator_comp ξ hξ).symm) q
  simp only [StripRep.operator, if_pos hs, hw.self_of_nhds] at e
  exact add_left_cancel e

end Sum

section Spliced

variable {u u' : ℝ × ℝ → X} {S : C(OnePoint ℂ, X)} {c : ℝ × ℝ} {ρ : ℝ}

/-- Continuity of the disk with the sphere attached makes the sphere meet the disk at the centre,
with its point at infinity. -/
theorem apply_infty_eq [T2Space X] (hρ : 0 < ρ)
    (h : ∀ q, StripRep.distFrom c q ≤ ρ → q ∈ strip)
    (hcont : ContinuousOn (StripRep.attachSphere u S c ρ) strip) : S OnePoint.infty = u c := by
  let γ : ℝ → ℝ × ℝ := fun x => (c.1 + x, c.2)
  have hz : ∀ x : ℝ, Complex.equivRealProd.symm (γ x) - Complex.equivRealProd.symm c = (x : ℂ) :=
    fun x => by apply Complex.ext <;> simp [γ]
  have hd : ∀ x : ℝ, 0 ≤ x → StripRep.distFrom c (γ x) = x := fun x hx => by
    rw [StripRep.distFrom, hz, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]
  have hγ : ∀ x ∈ Icc 0 (ρ / 2), γ x ∈ strip := fun x hx =>
    h _ ((hd x hx.1).trans_le (by linarith [hx.2]))
  have hlim : Tendsto (fun x => StripRep.attachSphere u S c ρ (γ x)) (𝓝[<] (ρ / 2))
      (𝓝 (StripRep.attachSphere u S c ρ (γ (ρ / 2)))) := by
    have h1 : ContinuousWithinAt (StripRep.attachSphere u S c ρ) strip (γ (ρ / 2)) :=
      hcont _ (hγ _ ⟨by linarith, le_rfl⟩)
    refine h1.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact ((by fun_prop : Continuous γ).tendsto _).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (show 0 < ρ / 2 by linarith)] with x hx
      exact hγ x ⟨hx.1.le, hx.2.le⟩
  have hval : StripRep.attachSphere u S c ρ (γ (ρ / 2)) = u c := by
    simp only [StripRep.attachSphere, hz, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (show 0 < ρ / 2 by linarith)]
    rw [if_neg (by linarith), if_pos le_rfl, show 2 - ρ / (ρ / 2) = 0 by field_simp; ring,
      zero_smul, add_zero]
  have hS : Tendsto (fun x : ℝ => S ((x / (ρ / 2 - x) : ℝ) : ℂ)) (𝓝[<] (ρ / 2))
      (𝓝 (S OnePoint.infty)) := by
    refine (S.continuous.tendsto _).comp (OnePoint.tendsto_coe_infty.comp ?_)
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact,
      ← tendsto_norm_atTop_iff_cobounded]
    have h0 : Tendsto (fun x : ℝ => x * (ρ / 2 - x)⁻¹) (𝓝[<] (ρ / 2)) atTop := by
      refine Tendsto.pos_mul_atTop (show 0 < ρ / 2 by linarith)
        (tendsto_id.mono_left nhdsWithin_le_nhds) (tendsto_inv_nhdsGT_zero.comp ?_)
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun x : ℝ => ρ / 2 - x) (𝓝 (ρ / 2)) (𝓝 (ρ / 2 - ρ / 2)) :=
          tendsto_const_nhds.sub tendsto_id
        rw [sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact mem_Ioi.2 (sub_pos.2 (mem_Iio.1 hx))
    refine tendsto_atTop_mono (fun x => ?_) h0
    rw [Complex.norm_real, Real.norm_eq_abs, ← div_eq_mul_inv]
    exact le_abs_self _
  refine tendsto_nhds_unique (hS.congr' ?_) (hval ▸ hlim)
  filter_upwards [Ioo_mem_nhdsLT (show 0 < ρ / 2 by linarith)] with x hx
  simp only [StripRep.attachSphere, hz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx.1]
  rw [if_neg (by linarith [hx.2]), if_neg (by linarith [hx.2])]
  push_cast
  rfl

end Spliced

section Frame

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {r : StripRep d X}

/-- At each point of the strip the frame is an isomorphism onto the tangent space. -/
theorem exists_equiv_of_isFramed (h : r.IsFramed) {q : ℝ × ℝ} (hq : q ∈ strip) :
    ∃ e : (Fin d → ℂ) ≃L[ℝ] (Fin d → ℂ),
      (e : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) = r.frame q ∧
        (e.symm : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) = r.coframe q :=
  ⟨ContinuousLinearEquiv.equivOfInverse (r.frame q) (r.coframe q)
    (fun w => DFunLike.congr_fun (h.1 q hq).2 w) (fun w => DFunLike.congr_fun (h.1 q hq).1 w),
    rfl, rfl⟩

/-- The map of a representative with a smooth frame is smooth on the strip. -/
theorem contMDiffOn_map (h : r.IsFramed) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ r.map strip :=
  (Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, Fin d → ℂ) (M := X))).comp_contMDiffOn
    (h.2.comp (contMDiffOn_id.prodMk_space (contMDiffOn_const (c := (0 : Fin d → ℂ))))
      fun _ hq => ⟨hq, mem_univ _⟩)

end Frame

section End

/-- A function of the time and of parameters is uniformly close to itself late exactly when it
converges uniformly in the parameters. -/
theorem uniformlyClose_iff {ι E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {A : Set ι}
    {f : ι → ℝ → E} {σ : ℤˣ} :
    (∀ ε > 0, ∃ R : ℝ, ∀ a ∈ A, ∀ t t' : ℝ, R ≤ ((σ : ℤ) : ℝ) * t → R ≤ ((σ : ℤ) : ℝ) * t' →
      ‖f a t - f a t'‖ < ε) ↔
    ∃ l : ι → E, TendstoUniformlyOn (fun t a => f a (((σ : ℤ) : ℝ) * t)) l atTop A := by
  have hσ : ∀ t : ℝ, ((σ : ℤ) : ℝ) * (((σ : ℤ) : ℝ) * t) = t := fun t => by
    rw [← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
      Int.cast_one, one_mul]
  have key : (∀ ε > 0, ∃ R : ℝ, ∀ a ∈ A, ∀ t t' : ℝ, R ≤ ((σ : ℤ) : ℝ) * t →
      R ≤ ((σ : ℤ) : ℝ) * t' → ‖f a t - f a t'‖ < ε) ↔
      UniformCauchySeqOn (fun t a => f a (((σ : ℤ) : ℝ) * t)) atTop A := by
    rw [Metric.uniformCauchySeqOn_iff]
    refine forall₂_congr fun ε _ => exists_congr fun R => ⟨fun h t ht t' ht' a ha => ?_,
      fun h a ha t t' ht ht' => ?_⟩
    · rw [dist_eq_norm]
      exact h a ha _ _ ((hσ t).symm ▸ ht) ((hσ t').symm ▸ ht')
    · have := h _ ht _ ht' a ha
      rwa [hσ, hσ, dist_eq_norm] at this
  rw [key]
  refine ⟨fun h => ?_, fun ⟨l, hl⟩ => hl.uniformCauchySeqOn⟩
  have hlim : ∀ a, ∃ x, a ∈ A →
      Tendsto (fun t => f a (((σ : ℤ) : ℝ) * t)) atTop (𝓝 x) := fun a => by
    by_cases ha : a ∈ A
    · obtain ⟨x, hx⟩ := cauchy_map_iff_exists_tendsto.1 (h.cauchy_map ha)
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose l hl using hlim
  exact ⟨l, h.tendstoUniformlyOn_of_tendsto hl⟩

/-- A family of representatives has a uniform end exactly when late maps lie in the chart at the
end point and the maps, the frames and the terms of order zero, read there, converge at the end
uniformly in the parameter. -/
theorem hasUniformEnd_iff {r : ℝ → StripRep d X} {z : X} {σ : ℤˣ} :
    StripRep.HasUniformEnd r z σ ↔
      (∃ R : ℝ, ∀ a ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ t : ℝ, R ≤ ((σ : ℤ) : ℝ) * t →
        (r a.1).map (a.2, t) ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) ∧
      (∃ l, TendstoUniformlyOn (fun t (a : ℝ × ℝ) =>
        extChartAt 𝓘(ℝ, Fin d → ℂ) z ((r a.1).map (a.2, ((σ : ℤ) : ℝ) * t))) l atTop
          (Icc 0 1 ×ˢ Icc 0 1)) ∧
      (∃ l, TendstoUniformlyOn (fun t (a : ℝ × ℝ) =>
        (r a.1).frameInChart z (a.2, ((σ : ℤ) : ℝ) * t)) l atTop (Icc 0 1 ×ˢ Icc 0 1)) ∧
      ∃ l, TendstoUniformlyOn (fun t (a : ℝ × ℝ) =>
        (r a.1).potential (a.2, ((σ : ℤ) : ℝ) * t)) l atTop (Icc 0 1 ×ˢ Icc 0 1) := by
  rw [← uniformlyClose_iff (f := fun (a : ℝ × ℝ) t =>
      extChartAt 𝓘(ℝ, Fin d → ℂ) z ((r a.1).map (a.2, t))),
    ← uniformlyClose_iff (f := fun (a : ℝ × ℝ) t => (r a.1).frameInChart z (a.2, t)),
    ← uniformlyClose_iff (f := fun (a : ℝ × ℝ) t => (r a.1).potential (a.2, t))]
  constructor
  · intro h
    refine ⟨?_, fun ε hε => ?_, fun ε hε => ?_, fun ε hε => ?_⟩
    · obtain ⟨R, hR⟩ := h 1 one_pos
      exact ⟨R, fun a ha t ht => (hR a.1 ha.1 a.2 ha.2 t t ht ht).1⟩
    all_goals
      obtain ⟨R, hR⟩ := h ε hε
      refine ⟨R, fun a ha t t' ht ht' => ?_⟩
      obtain ⟨-, h1, h2, h3⟩ := hR a.1 ha.1 a.2 ha.2 t t' ht ht'
      assumption
  · rintro ⟨⟨R₀, h0⟩, h1, h2, h3⟩ ε hε
    obtain ⟨R₁, h1⟩ := h1 ε hε
    obtain ⟨R₂, h2⟩ := h2 ε hε
    obtain ⟨R₃, h3⟩ := h3 ε hε
    refine ⟨max (max R₀ R₁) (max R₂ R₃), fun τ hτ s hs t t' ht ht' => ?_⟩
    simp only [sup_le_iff] at ht ht'
    exact ⟨h0 (τ, s) ⟨hτ, hs⟩ t ht.1.1, h1 (τ, s) ⟨hτ, hs⟩ t t' ht.1.2 ht'.1.2,
      h2 (τ, s) ⟨hτ, hs⟩ t t' ht.2.1 ht'.2.1, h3 (τ, s) ⟨hτ, hs⟩ t t' ht.2.2 ht'.2.2⟩

/-- Terms of order zero with a bump that runs off to the end as the parameter tends to zero: each
is static late, and they depend continuously on all variables. -/
def escapingPotential (χ : ContDiffBump (3 : ℝ)) (τ : ℝ) (q : ℝ × ℝ) :
    (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) :=
  χ (τ * q.2) • ContinuousLinearMap.id ℝ (Fin 1 → ℂ)

/-- The escaping terms of order zero are continuous in all variables. -/
theorem continuous_escapingPotential (χ : ContDiffBump (3 : ℝ)) :
    Continuous fun a : ℝ × ℝ × ℝ => escapingPotential χ a.1 a.2 :=
  (χ.continuous.comp (by fun_prop)).smul continuous_const

/-- Operators whose terms of order zero escape to the end form no continuous family: continuity in
all variables does not make the end uniform. -/
theorem not_hasUniformEnd_escaping (χ : ContDiffBump (3 : ℝ)) (hχ : χ.rOut ≤ 2) :
    ¬ StripRep.HasUniformEnd (fun τ => ((fun _ => 0, fun _ => ContinuousLinearMap.id ℝ _,
      fun _ => ContinuousLinearMap.id ℝ _, escapingPotential χ τ) :
        StripRep 1 (Fin 1 → ℂ))) 0 1 := by
  intro h
  obtain ⟨R, hR⟩ := h 1 one_pos
  have hτ : 1 ≤ 1 + |R| := by linarith [abs_nonneg R]
  have h0 : (1 + |R|)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hτ
  have hl : ∀ x : ℝ, 1 ≤ x → R ≤ (((1 : ℤˣ) : ℤ) : ℝ) * (x * (1 + |R|)) := fun x hx => by
    have := mul_le_mul_of_nonneg_right hx (zero_le_one.trans hτ)
    simp only [Units.val_one, Int.cast_one, one_mul] at this ⊢
    linarith [le_abs_self R]
  have := (hR (1 + |R|)⁻¹ ⟨by positivity, h0⟩ 0 ⟨le_rfl, zero_le_one⟩ (3 * (1 + |R|))
    (5 * (1 + |R|)) (hl 3 (by norm_num)) (hl 5 (by norm_num))).2.2.2
  have hx : ∀ x : ℝ, (1 + |R|)⁻¹ * (x * (1 + |R|)) = x := fun x => by field_simp
  simp only [StripRep.potential, escapingPotential, hx] at this
  rw [χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le),
    χ.zero_of_le_dist (by rw [Real.dist_eq]; norm_num; exact hχ), one_smul,
    show (0 : ℝ) • ContinuousLinearMap.id ℝ (Fin 1 → ℂ) = 0 from
      ContinuousLinearMap.ext fun w => zero_smul ℝ w, sub_zero, ContinuousLinearMap.norm_id] at this
  exact lt_irrefl _ this

end End

end Checks.SphereSums
