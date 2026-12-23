/-
Perturbations of a family of almost complex structures over a parameter space.
-/
import Canon.Lemmas.FloerAnalysis.TR.Perturbation
import Canon.Lemmas.FloerAnalysis.TRI.FamilyCoefficients

/-!
# Perturbations of a family of almost complex structures

For a family `J z` of fields of almost complex structures, `z` in a subset `D` of a normed space,
finitely many fields of endomorphisms `Y i` and functions `ψ i` with values in the unit interval
give, for small parameters `a`, the conjugates `(1 + Σ aᵢ ψᵢ(z) Y i) J z (1 + Σ aᵢ ψᵢ(z) Y i)⁻¹`.
For the triangle the structure depends on the point, so these directions need no injective point.

## Main results

* `FloerAnalysis.exists_conjugate_family`: the conjugates, their smoothness and their derivative.
* `FloerAnalysis.exists_family_direction`: the directions near a point.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer HeegaardFloer.PathCoefficients

namespace FloerAnalysis

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {ι : Type*} [Fintype ι]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- Small multiples of finitely many functions with values in the unit interval are small. -/
theorem norm_mul_apply_le {ψ : ι → P → ℝ} (hψ : ∀ i z, ψ i z ∈ Icc (0 : ℝ) 1) (a : ι → ℝ)
    (z : P) : ‖fun i => a i * ψ i z‖ ≤ ‖a‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg a)).2 fun i => ?_
  rw [norm_mul, Real.norm_of_nonneg (hψ i z).1]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hψ i z).2).trans (norm_le_pi_norm a i)

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The coefficients at time zero depend on the fields at time zero only. -/
theorem coefficients_static (A : EndomorphismPath 𝓘(ℝ, E) X) (x₀ : X) (y : E) :
    coefficients (fun _ => A 0) x₀ (0, y) = coefficients A x₀ (0, y) :=
  rfl

/-- Conjugates of a family `J` by `1 + Σ aᵢ ψᵢ Y i`, for small `a`: families of almost complex
structures with smooth coefficients, equal to `J` where every `ψᵢ Y i` vanishes, with derivative
the commutator with `Σ aᵢ ψᵢ Y i`. -/
theorem exists_conjugate_family [FiniteDimensional ℝ E] [CompactSpace X] {D : Set P}
    {J : P → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJsq : ∀ z ∈ D, ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x), J z x (J z x v) = -v)
    (hJ : ∀ x₀ : X, ContDiffOn ℝ ∞ (fun q : P × E => coefficients (fun _ => J q.1) x₀ (0, q.2))
      (D ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target))
    {Y : ι → EndomorphismPath 𝓘(ℝ, E) X}
    (hY : ∀ i x₀, ContDiffOn ℝ ∞ (coefficients (Y i) x₀)
      (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target))
    {ψ : ι → P → ℝ} (hψ : ∀ i, ContDiff ℝ ∞ (ψ i)) (hψI : ∀ i z, ψ i z ∈ Icc (0 : ℝ) 1) :
    ∃ (U : Set (ι → ℝ)) (Jt : (ι → ℝ) → P → ∀ x : X,
        TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x),
      IsOpen U ∧ 0 ∈ U ∧ Jt 0 = J ∧
      (∀ a ∈ U, ∀ z ∈ D, ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x), Jt a z x (Jt a z x v) = -v) ∧
      (∀ a z x, (∀ i, ψ i z = 0 ∨ Y i 0 x = 0) → Jt a z x = J z x) ∧
      (∀ x₀ : X, ContDiffOn ℝ ∞
        (fun b : (ι → ℝ) × (P × E) => coefficients (fun _ => Jt b.1 b.2.1) x₀ (0, b.2.2))
        (U ×ˢ (D ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target))) ∧
      ∀ (x₀ : X) (q : P × E), q ∈ D ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target → ∀ a : ι → ℝ,
        HasDerivAt (fun r : ℝ => coefficients (fun _ => Jt (r • a) q.1) x₀ (0, q.2))
          (∑ i, (a i * ψ i q.1) • ((coefficients (Y i) x₀ (0, q.2)).comp
              (coefficients (fun _ => J q.1) x₀ (0, q.2)) -
            (coefficients (fun _ => J q.1) x₀ (0, q.2)).comp
              (coefficients (Y i) x₀ (0, q.2)))) 0 := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set β : (ι → ℝ) → P → ι → ℝ := fun a z i => a i * ψ i z with hβ
  set B : (ι → ℝ) → P → EndomorphismPath 𝓘(ℝ, E) X :=
    fun a z s x => ContinuousLinearMap.id ℝ _ + ∑ i, β a z i • Y i s x with hB
  set A : (ι → ℝ) → P → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x :=
    fun a z => B a z 0 with hA
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_isInvertible hY)
  set U := Metric.ball (0 : ι → ℝ) r with hU
  have hinvp : ∀ a ∈ U, ∀ z x, (A a z x).IsInvertible := fun a ha z x => hball (by
    rw [dist_zero_right]
    exact (norm_mul_apply_le hψI a z).trans_lt (mem_ball_zero_iff.1 ha))
    0 (left_mem_Icc.2 zero_le_one) x
  set Jt : (ι → ℝ) → P → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x :=
    fun a z x => (A a z x).comp ((J z x).comp (A a z x).inverse) with hJt
  have htriv : ∀ a z x, A a z x = ContinuousLinearMap.id ℝ _ → Jt a z x = J z x := fun a z x h =>
    by simp [hJt, h]
  have hcA : ∀ a z (x₀ : X) (y : E), y ∈ (extChartAt 𝓘(ℝ, E) x₀).target →
      coefficients (fun _ => A a z) x₀ (0, y) =
        ContinuousLinearMap.id ℝ E + ∑ i, β a z i • coefficients (Y i) x₀ (0, y) :=
    fun a z x₀ y hy => (coefficients_static (B a z) x₀ y).trans
      (coefficients_id_add_sum Y (β a z) x₀ (p := (0, y)) hy)
  have hcJ : ∀ a ∈ U, ∀ z (x₀ : X) (y : E), y ∈ (extChartAt 𝓘(ℝ, E) x₀).target →
      coefficients (fun _ => Jt a z) x₀ (0, y) = (coefficients (fun _ => A a z) x₀ (0, y)).comp
        ((coefficients (fun _ => J z) x₀ (0, y)).comp
          (coefficients (fun _ => A a z) x₀ (0, y)).inverse) := by
    intro a ha z x₀ y hy
    rw [hJt]
    rw [coefficients_comp (fun _ => A a z) (fun _ x => (J z x).comp (A a z x).inverse) x₀
        (p := (0, y)) hy,
      coefficients_comp (fun _ => J z) (fun _ x => (A a z x).inverse) x₀ (p := (0, y)) hy,
      coefficients_inverse (A := fun _ => A a z) (p := (0, y)) hy (hinvp a ha z _)]
  have hinv : ∀ a ∈ U, ∀ z (x₀ : X) (y : E), y ∈ (extChartAt 𝓘(ℝ, E) x₀).target →
      (coefficients (fun _ => A a z) x₀ (0, y)).IsInvertible := by
    intro a ha z x₀ y hy
    have hxs : (extChartAt 𝓘(ℝ, E) x₀).symm y ∈ (chartAt E x₀).source := by
      have := (extChartAt 𝓘(ℝ, E) x₀).map_target hy
      rwa [extChartAt_source] at this
    have h1 := mfderiv_extChartAt_comp_symm hxs
    have h2 := mfderiv_extChartAt_symm_comp hxs
    rw [(extChartAt 𝓘(ℝ, E) x₀).right_inv hy] at h1 h2
    exact (ContinuousLinearMap.IsInvertible.of_inverse h1 h2).comp
      ((hinvp a ha z _).comp (ContinuousLinearMap.IsInvertible.of_inverse h2 h1))
  refine ⟨U, Jt, Metric.isOpen_ball, Metric.mem_ball_self hr, ?_, ?_, ?_, ?_, ?_⟩
  · funext z x
    exact htriv 0 z x (by simp [hA, hB, hβ])
  · intro a ha z hz x v
    have hB := hinvp a ha z x
    show A a z x (J z x ((A a z x).inverse (A a z x (J z x ((A a z x).inverse v))))) = -v
    rw [hB.inverse_apply_self, hJsq z hz x, map_neg, hB.self_apply_inverse]
  · intro a z x h
    refine htriv a z x ?_
    have h0 : ∀ i, β a z i • Y i 0 x = 0 := fun i => by
      rcases h i with h | h <;> simp [hβ, h]
    simp [hA, hB, h0]
  · intro x₀
    set W := U ×ˢ (D ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target) with hW
    have hmap : ∀ b ∈ W, ((0 : ℝ), b.2.2) ∈ Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target :=
      fun b hb => ⟨left_mem_Icc.2 zero_le_one, hb.2.2⟩
    have hAs : ContDiffOn ℝ ∞
        (fun b : (ι → ℝ) × (P × E) => coefficients (fun _ => A b.1 b.2.1) x₀ (0, b.2.2)) W := by
      refine (contDiffOn_const.add (ContDiffOn.sum (s := Finset.univ)
        fun i _ => ?_)).congr fun b hb => hcA b.1 b.2.1 x₀ b.2.2 hb.2.2
      exact (((contDiff_apply ℝ ℝ i).comp contDiff_fst).mul
        ((hψ i).comp (contDiff_fst.comp contDiff_snd))).contDiffOn.smul
        ((hY i x₀).comp (contDiff_const.prodMk (contDiff_snd.comp contDiff_snd)).contDiffOn hmap)
    have hAi : ContDiffOn ℝ ∞ (fun b : (ι → ℝ) × (P × E) =>
        (coefficients (fun _ => A b.1 b.2.1) x₀ (0, b.2.2)).inverse) W := fun b hb => by
      obtain ⟨e, he⟩ := hinv b.1 hb.1 b.2.1 x₀ b.2.2 hb.2.2
      have hd : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse
          (coefficients (fun _ => A b.1 b.2.1) x₀ (0, b.2.2)) := he ▸ contDiffAt_map_inverse e
      exact hd.comp_contDiffWithinAt b (hAs b hb)
    exact (hAs.clm_comp (((hJ x₀).comp contDiff_snd.contDiffOn fun b hb => hb.2).clm_comp
      hAi)).congr fun b hb => hcJ b.1 hb.1 b.2.1 x₀ b.2.2 hb.2.2
  · rintro x₀ ⟨z, y⟩ ⟨hz, hy⟩ a
    set c := coefficients (fun _ => J z) x₀ (0, y) with hc
    set L := ∑ i, β a z i • coefficients (Y i) x₀ (0, y) with hL
    have hline : ∀ t : ℝ, coefficients (fun _ => A (t • a) z) x₀ (0, y) =
        ContinuousLinearMap.id ℝ E + t • L := fun t => by
      rw [hcA _ z x₀ y hy, hL, Finset.smul_sum]
      simp [hβ, smul_smul, mul_assoc]
    have hev : ∀ᶠ t : ℝ in 𝓝 0, t • a ∈ U :=
      (Metric.isOpen_ball.preimage (continuous_id.smul continuous_const)).mem_nhds
        (by simp [hr])
    refine ((hasDerivAt_conjugate hline c).congr_of_eventuallyEq
      (hev.mono fun t ht => hcJ _ ht z x₀ y hy)).congr_deriv ?_
    simp [hL, hβ, smul_sub, ContinuousLinearMap.finsetSum_comp,
      ContinuousLinearMap.comp_finsetSum]

omit [Fintype ι] in
/-- Near a point `(z₀, x)` a family has a direction of perturbation, supported in any given
neighbourhood of the point, whose commutator with the family sends a given non-zero vector at
the point to any given one, in the chart at `x`. -/
theorem exists_family_direction [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] [T2Space X]
    {J : P → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {z₀ : P} {x : X}
    (hJ : ∀ v : TangentSpace 𝓘(ℝ, E) x, J z₀ x (J z₀ x v) = -v)
    {O : Set (P × X)} (hO : O ∈ 𝓝 (z₀, x)) {v : E} (hv : v ≠ 0) (w : E) :
    ∃ (ψ : P → ℝ) (Y : EndomorphismPath 𝓘(ℝ, E) X), ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      (∀ z, ψ z ∈ Icc (0 : ℝ) 1) ∧ ψ z₀ = 1 ∧
      (∀ x₁, ContDiffOn ℝ ∞ (coefficients Y x₁)
        (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₁).target)) ∧
      (∀ z y, z ∈ tsupport ψ → Y 0 y ≠ 0 → (z, y) ∈ O) ∧
      coefficients Y x (0, extChartAt 𝓘(ℝ, E) x x)
          (coefficients (fun _ => J z₀) x (0, extChartAt 𝓘(ℝ, E) x x) v) -
        coefficients (fun _ => J z₀) x (0, extChartAt 𝓘(ℝ, E) x x)
          (coefficients Y x (0, extChartAt 𝓘(ℝ, E) x x) v) = w := by
  set φ := extChartAt 𝓘(ℝ, E) x with hφ
  have hsq : ∀ u, coefficients (fun _ => J z₀) x (0, φ x)
      (coefficients (fun _ => J z₀) x (0, φ x) u) = -u := fun u => by
    rw [hφ, coefficients_self (fun _ => J z₀) 0 x]
    exact hJ u
  obtain ⟨L, hL⟩ := exists_commutator_eq hsq hv w
  obtain ⟨O₁, hO₁, O₂, hO₂, hsub⟩ := mem_nhds_prod_iff.1 hO
  obtain ⟨δ, hδ, hδsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hO₁
  set ψ : ContDiffBump z₀ := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  have hψs : tsupport ψ ⊆ Metric.closedBall z₀ δ := by rw [ψ.tsupport_eq]
  set p₀ : ℝ × E := (0, φ x) with hp₀
  have hg : ContinuousAt (fun p : ℝ × E => φ.symm p.2) p₀ :=
    (continuousAt_extChartAt_symm x).comp' (f := Prod.snd (α := ℝ)) (x := p₀)
      continuous_snd.continuousAt
  have hpre : (fun p : ℝ × E => φ.symm p.2) ⁻¹' O₂ ∩ univ ×ˢ φ.target ∈ 𝓝 p₀ := by
    refine Filter.inter_mem (hg ?_) (prod_mem_nhds univ_mem (extChartAt_target_mem_nhds x))
    show O₂ ∈ 𝓝 (φ.symm (φ x))
    rwa [show φ.symm (φ x) = x from φ.left_inv (mem_extChartAt_source x)]
  obtain ⟨r, hr, hrsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hpre
  set f : ContDiffBump p₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩ with hf
  have hts : tsupport f ⊆ Metric.closedBall p₀ r := by rw [f.tsupport_eq]
  refine ⟨ψ, chartEndomorphism x f L, ψ.contDiff, ψ.hasCompactSupport,
    fun z => ⟨ψ.nonneg, ψ.le_one⟩,
    ψ.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hδ).le),
    fun x₁ => contDiffOn_coefficients_chartEndomorphism f.contDiff
      f.hasCompactSupport (hts.trans fun p hp => (hrsub hp).2) L x₁, fun z y hz hy => ?_, ?_⟩
  · refine hsub ⟨hδsub (hψs hz), ?_⟩
    by_contra hy2
    refine hy (chartEndomorphism_eq_zero fun hys => ?_)
    by_contra hne
    have h := (hrsub (hts (subset_tsupport f hne))).1
    rw [mem_preimage, show φ.symm (φ y) = y from φ.left_inv (by rwa [hφ, extChartAt_source])] at h
    exact hy2 h
  · have h1 : f p₀ = 1 := f.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hr).le)
    rw [coefficients_chartEndomorphism_self (mem_extChartAt_target x), h1, one_smul]
    exact hL

end FloerAnalysis
