/-
Closures of the powers of generic elements of compact Lie groups.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.PreimageLimit
import Canon.Lemmas.Goldman.Ergodicity.OneParameter

/-!
# The powers of a generic element fill the one-parameter subgroups that it fixes

For almost every element `c` of a compact Lie group and every vector `X` fixed by `Ad c`, the
one-parameter subgroup of `X` lies in the closure of the powers of `c ^ m`.

No maximal torus is used.  On `G × G` the distance from the second entry to the closure of the
powers of the first is invariant under the shear `(c, y) ↦ (c, c ^ m * y)`; shifting the first
entry by the `m n`-th part of a vector and shearing `n` times tends to the multiplication of the
second entry by the exponential of the part of the vector fixed by `Ad c`, so this leaves the
distance invariant too.

## Main results

* `Goldman.CompactErgodicity.exists_fixedPart`: the part of a vector fixed by `Ad c`.
* `Goldman.CompactErgodicity.tendsto_rep_pow_mul_inv_pow`: the limit of the sheared shifts.
* `Goldman.CompactErgodicity.ae_forall_fixed_mem_closure_zpow`: the theorem.
-/

open Filter Function MeasureTheory NormedSpace Set
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator

noncomputable section

namespace Goldman.CompactErgodicity

open LieGroup LieGroup.ChartCalculus

/-- Powers of two elements of norm at most one differ at most by the number of factors times the
difference of the elements. -/
theorem norm_pow_sub_pow_le {A : Type*} [SeminormedRing A] {a b : A}
    (ha : ∀ k, ‖a ^ k‖ ≤ 1) (hb : ‖b‖ ≤ 1) (k : ℕ) : ‖a ^ k - b ^ k‖ ≤ k * ‖a - b‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : a ^ (k + 1) - b ^ (k + 1) = a ^ k * (a - b) + (a ^ k - b ^ k) * b := by
      rw [pow_succ, pow_succ]
      noncomm_ring
    calc ‖a ^ (k + 1) - b ^ (k + 1)‖
        ≤ ‖a ^ k * (a - b)‖ + ‖(a ^ k - b ^ k) * b‖ := e ▸ norm_add_le _ _
      _ ≤ ‖a - b‖ + ‖a ^ k - b ^ k‖ :=
        add_le_add ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (ha k)))
          ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hb))
      _ ≤ _ := by push_cast; linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G] [T2Space G] {N : ℕ} {ι : G →* Matrix (Fin N) (Fin N) ℂ} (hι : Continuous ι)
  (hinj : Injective ι) (hu : ∀ g, ι g ∈ Matrix.unitaryGroup (Fin N) ℂ)

omit [TopologicalSpace G] [ChartedSpace E G] [CompactSpace G] [T2Space G] in
include hu in
/-- The values of a unitary representation have norm at most one. -/
theorem norm_rep_le_one (g : G) : ‖ι g‖ ≤ 1 := by
  rcases subsingleton_or_nontrivial (Matrix (Fin N) (Fin N) ℂ) with h | h
  · simp [Subsingleton.elim (ι g) 0]
  · exact (CStarRing.norm_of_mem_unitary (hu g)).le

include hι hinj hu in
/-- **The part of a vector fixed by `Ad c`.** A linear projection to the vectors fixed by `Ad c`
whose complement consists of the differences `Ad c⁻¹ ζ - ζ`. -/
theorem exists_fixedPart (c : G) :
    ∃ P : E →ₗ[ℝ] E, ∀ X,
      chartAd 𝓘(ℝ, E) c (P X) = P X ∧ (chartAd 𝓘(ℝ, E) c X = X → P X = X) ∧
        ∃ ζ, X = P X + (chartAd 𝓘(ℝ, E) c⁻¹ ζ - ζ) := by
  set L : E →ₗ[ℝ] E := (chartAd 𝓘(ℝ, E) c⁻¹ : E →L[ℝ] E).toLinearMap - LinearMap.id with hL
  have hLapp : ∀ v, L v = chartAd 𝓘(ℝ, E) c⁻¹ v - v := fun _ => rfl
  have hker : ∀ v, v ∈ LinearMap.ker L ↔ chartAd 𝓘(ℝ, E) c v = v := fun v => by
    rw [LinearMap.mem_ker, hLapp, sub_eq_zero]
    constructor <;> intro h
    · conv_lhs => rw [← h]
      rw [← ContinuousLinearMap.comp_apply, ← chartAd_mul, mul_inv_cancel, chartAd_one,
        ContinuousLinearMap.id_apply]
    · conv_lhs => rw [← h]
      rw [← ContinuousLinearMap.comp_apply, ← chartAd_mul, inv_mul_cancel, chartAd_one,
        ContinuousLinearMap.id_apply]
  have hdisj : Disjoint (LinearMap.ker L) (LinearMap.range L) := by
    rw [Submodule.disjoint_def]
    rintro v hv ⟨y, rfl⟩
    set d := L y
    have hd : chartAd 𝓘(ℝ, E) c⁻¹ d = d := by
      rw [← sub_eq_zero, ← hLapp]
      exact hv
    have hy : chartAd 𝓘(ℝ, E) c⁻¹ y = y + d := by rw [show d = L y from rfl, hLapp]; abel
    have hk : ∀ k : ℕ, chartAd 𝓘(ℝ, E) (c⁻¹ ^ k) y = y + (k : ℝ) • d := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', chartAd_mul, ContinuousLinearMap.comp_apply, ih, map_add, map_smul, hd, hy]
        push_cast
        rw [add_smul, one_smul]
        abel
    have hb : ∀ g : G, ‖repDeriv ι (chartAd 𝓘(ℝ, E) g y)‖ ≤ ‖repDeriv (E := E) ι y‖ := fun g => by
      rw [repDeriv_chartAd hι]
      exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
        (norm_rep_le_one hu _)).trans ((norm_mul_le _ _).trans
          (mul_le_of_le_one_left (norm_nonneg _) (norm_rep_le_one hu _))))
    have hbound : ∀ k : ℕ, (k : ℝ) * ‖repDeriv (E := E) ι d‖ ≤ 2 * ‖repDeriv (E := E) ι y‖ :=
      fun k => by
        have h := hb (c⁻¹ ^ k)
        rw [hk, map_add, map_smul] at h
        have h' := norm_sub_le (repDeriv ι y + (k : ℝ) • repDeriv ι d) (repDeriv ι y)
        rw [add_sub_cancel_left, norm_smul, Real.norm_natCast] at h'
        linarith
    refine repDeriv_injective hι hinj ?_
    rw [map_zero]
    by_contra hne
    obtain ⟨k, hk'⟩ := exists_nat_gt (2 * ‖repDeriv (E := E) ι y‖ / ‖repDeriv (E := E) ι d‖)
    rw [div_lt_iff₀ (norm_pos_iff.2 hne)] at hk'
    linarith [hbound k]
  have hcompl : IsCompl (LinearMap.ker L) (LinearMap.range L) := by
    refine ⟨hdisj, codisjoint_iff.2 (Submodule.eq_top_of_finrank_eq ?_)⟩
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker L) (LinearMap.range L)
    rw [hdisj.eq_bot, finrank_bot, add_zero, add_comm, L.finrank_range_add_finrank_ker] at h1
    exact h1
  refine ⟨(LinearMap.ker L).subtype.comp ((LinearMap.ker L).projectionOnto _ hcompl),
    fun X => ⟨(hker _).1 (Subtype.mem _), fun hX => ?_, ?_⟩⟩
  · exact congrArg Subtype.val
      (Submodule.projectionOnto_apply_left hcompl ⟨X, (hker X).2 hX⟩)
  · obtain ⟨ζ, hζ⟩ : X - ((LinearMap.ker L).projectionOnto _ hcompl X : E) ∈ LinearMap.range L := by
      refine (Submodule.projectionOnto_apply_eq_zero_iff hcompl).1 ?_
      rw [map_sub, Submodule.projectionOnto_apply_left, sub_self]
    exact ⟨ζ, by rw [← hLapp, hζ]; simp⟩

include hι hinj hu in
/-- **Sheared shifts.** If `X = P + (Ad c⁻¹ ζ - ζ)` with `Ad c P = P`, then the quotient of the
`k`-th powers of `c exp (X / k)` and of `c` tends to `exp P`. -/
theorem tendsto_rep_pow_mul_inv_pow {c : G} {X P ζ : E} (hP : chartAd 𝓘(ℝ, E) c P = P)
    (hX : X = P + (chartAd 𝓘(ℝ, E) c⁻¹ ζ - ζ)) {z : ℕ → G}
    (hz : ∀ k, ι (z k) = exp ((k : ℝ)⁻¹ • repDeriv ι X)) :
    Tendsto (fun k => ι ((c * z k) ^ k * (c ^ k)⁻¹)) atTop (𝓝 (exp (repDeriv ι P))) := by
  obtain ⟨γP, hγP, -, -, hPadd, hPfix, -⟩ := exists_oneParameter_of_injective hι hinj P
  obtain ⟨γζ, hγζ, hζc, hζ0, hζadd, -, -⟩ := exists_oneParameter_of_injective hι hinj ζ
  have hcomm : ∀ t, Commute c (γP t) := (hPfix c).1 hP
  have hζinv : ∀ t, (γζ t)⁻¹ = γζ (-t) := fun t =>
    inv_eq_of_mul_eq_one_right (by rw [← hζadd, add_neg_cancel, hζ0])
  set u := ι c with hu'
  set w := repDeriv (E := E) ι ζ
  set p := repDeriv (E := E) ι P
  set d := repDeriv (E := E) ι X
  have hd : u * d = w * u + u * p - u * w := by
    rw [show d = repDeriv ι P + (ι c⁻¹ * w * u - w) by
      rw [show d = repDeriv ι (P + (chartAd 𝓘(ℝ, E) c⁻¹ ζ - ζ)) from congrArg _ hX, map_add,
        map_sub, repDeriv_chartAd hι, inv_inv], mul_add, mul_sub, ← mul_assoc, ← mul_assoc,
      hu', ← map_mul, mul_inv_cancel, map_one, one_mul]
    abel
  -- the two curves agree to first order
  have hexp : ∀ a : Matrix (Fin N) (Fin N) ℂ, HasDerivAt (fun t : ℝ => exp (t • a)) a 0 :=
    fun a => by simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) a (0 : ℝ)
  have hdiff : HasDerivAt (fun t : ℝ => u * exp (t • d) -
      exp (t • w) * (u * exp (t • p)) * exp ((-t) • w)) 0 0 := by
    have hm : HasDerivAt (fun t : ℝ => exp ((-t) • w)) (-w) 0 := by simpa using hexp (-w)
    refine (((hexp d).const_mul u).fun_sub
      (((hexp w).fun_mul ((hexp p).const_mul u)).fun_mul hm)).congr_deriv ?_
    simp only [neg_zero, zero_smul, exp_zero, mul_one, one_mul, hd, mul_neg]
    abel
  have hlittle : Tendsto (fun k : ℕ => (k : ℝ) * ‖ι (c * z k) -
      ι (γζ (k : ℝ)⁻¹ * (c * γP (k : ℝ)⁻¹) * (γζ (k : ℝ)⁻¹)⁻¹)‖) atTop (𝓝 0) := by
    have h := (hdiff.tendsto_slope_zero.norm).comp
      (tendsto_nhdsWithin_iff.2 ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop,
        (eventually_gt_atTop 0).mono fun k (hk : 0 < k) => by simp; omega⟩)
    rw [norm_zero] at h
    refine h.congr fun k => ?_
    simp only [Function.comp_apply, zero_add, zero_smul, neg_zero, exp_zero, mul_one, one_mul,
      sub_self, sub_zero, norm_smul, inv_inv, Real.norm_natCast, map_mul, hz, hγζ, hγP, hζinv,
      hu']
  set x := fun k : ℕ => c * z k
  set y := fun k : ℕ => γζ (k : ℝ)⁻¹ * (c * γP (k : ℝ)⁻¹) * (γζ (k : ℝ)⁻¹)⁻¹ with hy
  have hpow : ∀ k : ℕ, ‖ι (x k ^ k) - ι (y k ^ k)‖ ≤ k * ‖ι (x k) - ι (y k)‖ := fun k => by
    rw [map_pow, map_pow]
    exact norm_pow_sub_pow_le (fun j => by rw [← map_pow]; exact norm_rep_le_one hu _)
      (norm_rep_le_one hu _) k
  have hnat : ∀ (k : ℕ) (t : ℝ), γP t ^ k = γP (k * t) := fun k t => by
    induction k with
    | zero =>
      rw [pow_zero, Nat.cast_zero, zero_mul]
      exact hinj (by rw [hγP, zero_smul, exp_zero, map_one])
    | succ k ih => rw [pow_succ, ih, ← hPadd]; push_cast; ring_nf
  have hmain : ∀ k : ℕ, 0 < k → y k ^ k * (c ^ k)⁻¹ =
      γζ (k : ℝ)⁻¹ * (c ^ k * γP 1 * (γζ (k : ℝ)⁻¹)⁻¹ * (c ^ k)⁻¹) := fun k hk => by
    rw [hy]
    simp only [conj_pow, (hcomm _).mul_pow, hnat,
      mul_inv_cancel₀ (show (k : ℝ) ≠ 0 by positivity)]
    group
  have hclose : Tendsto (fun k => ι (y k ^ k * (c ^ k)⁻¹)) atTop (𝓝 (exp p)) := by
    have hh : Tendsto (fun k : ℕ => γζ (k : ℝ)⁻¹) atTop (𝓝 1) :=
      hζ0 ▸ (hζc.tendsto 0).comp (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    have hbound : Tendsto (fun k : ℕ => ‖ι (γζ (k : ℝ)⁻¹) - 1‖ +
        ‖ι (γζ (-(k : ℝ)⁻¹)) - 1‖) atTop (𝓝 0) := by
      have h2 : Tendsto (fun k : ℕ => γζ (-(k : ℝ)⁻¹)) atTop (𝓝 1) := by
        have h0 : Tendsto (fun k : ℕ => -(k : ℝ)⁻¹) atTop (𝓝 0) := by
          simpa using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).neg
        exact hζ0 ▸ (hζc.tendsto 0).comp h0
      have f1 := (((hι.tendsto 1).comp hh).sub_const (1 : Matrix (Fin N) (Fin N) ℂ)).norm
      have f2 := (((hι.tendsto 1).comp h2).sub_const (1 : Matrix (Fin N) (Fin N) ℂ)).norm
      simpa using f1.add f2
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun k =>
      norm_nonneg _) ((eventually_gt_atTop 0).mono fun k hk => ?_) hbound)
    have hcP : c ^ k * γP 1 * (c ^ k)⁻¹ = γP 1 := by
      rw [((hcomm 1).pow_left k).eq, mul_inv_cancel_right]
    set h := γζ (k : ℝ)⁻¹
    set M := c ^ k * γP 1 * h⁻¹ * (c ^ k)⁻¹
    have e : ι (y k ^ k * (c ^ k)⁻¹) - exp p = (ι h - 1) * ι M +
        ι (c ^ k * γP 1) * (ι (γζ (-(k : ℝ)⁻¹)) - 1) * ι (c ^ k)⁻¹ := by
      rw [hmain k hk, ← hζinv, mul_sub, mul_one, sub_mul, sub_mul, one_mul, ← map_mul, ← map_mul,
        ← map_mul, ← map_mul, show exp p = ι (c ^ k * γP 1 * (c ^ k)⁻¹) by
          rw [hcP, hγP, one_smul]]
      abel
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (norm_rep_le_one hu _))) ?_)
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (norm_rep_le_one hu _)).trans ((norm_mul_le _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (norm_rep_le_one hu _))))
  refine hclose.congr_dist (squeeze_zero (fun k => dist_nonneg) (fun k => ?_) hlittle)
  rw [dist_eq_norm, map_mul _ (y k ^ k), map_mul _ ((c * z k) ^ k), ← sub_mul]
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (norm_rep_le_one hu _)).trans ?_)
  rw [norm_sub_rev]
  exact hpow k

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  [μ.IsMulRightInvariant]

include hι hinj hu in
/-- **The powers of a generic element fill what it fixes.** For almost every `c` of a compact Lie
group, for every vector `X` fixed by `Ad c`, the elements represented by `exp (t X)` lie in the
closure of the powers of `c ^ m`. -/
theorem ae_forall_fixed_mem_closure_zpow {m : ℕ} (hm : 0 < m) :
    ∀ᵐ c ∂μ, ∀ X, chartAd 𝓘(ℝ, E) c X = X → ∀ (t : ℝ) (z : G),
      ι z = exp (t • repDeriv ι X) → z ∈ closure (range fun k : ℤ => c ^ ((m : ℤ) * k)) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have hemb := hι.isClosedEmbedding hinj
  have : TopologicalSpace.MetrizableSpace G := hemb.isEmbedding.metrizableSpace
  have : SecondCountableTopology G := by
    have : ProperSpace E := FiniteDimensional.proper ℝ E
    exact ChartedSpace.secondCountable_of_sigmaCompact E G
  choose P hfix hid hdec using exists_fixedPart (E := E) hι hinj hu
  choose γ hγ hγc _hγ0 _hγadd _hγfix _hγd using
    fun v : E => exists_oneParameter_of_injective hι hinj v
  let f : G × G → ℝ := fun p => ⨅ k : ℤ, dist (ι p.2) (ι (p.1 ^ ((m : ℤ) * k)))
  have hfinf : ∀ c y, f (c, y) =
      Metric.infDist (ι y) (range fun k : ℤ => ι (c ^ ((m : ℤ) * k))) := fun c y => by
    rw [Metric.infDist_eq_iInf]
    exact (iInf_range' (fun a => dist (ι y) a) _).symm
  have hfm : Measurable f := by
    refine Measurable.iInf fun k => Continuous.measurable ?_
    exact (hι.comp continuous_snd).dist (hι.comp (continuous_fst.zpow _))
  have hinv : ∀ (c y : G) (j : ℤ), f (c, c ^ ((m : ℤ) * j) * y) = f (c, y) := fun c y j => by
    have hiso : Isometry fun a => ι (c ^ ((m : ℤ) * j)) * a :=
      (AddMonoidHomClass.isometry_iff_norm (AddMonoidHom.mulLeft (ι (c ^ ((m : ℤ) * j))))).2
        fun a => CStarRing.norm_mem_unitary_mul a (hu _)
    rw [hfinf, hfinf, ← Metric.infDist_image hiso (x := ι y), map_mul, ← range_comp]
    congr 1
    rw [← (Equiv.addLeft j).surjective.range_comp fun k => ι (c ^ ((m : ℤ) * k))]
    congr 1
    funext k
    simp [mul_add, zpow_add]
  obtain ⟨C, hC⟩ := (isCompact_range hι).isBounded.exists_norm_le
  have hfi : Integrable f (μ.prod μ) := by
    refine Integrable.of_bound hfm.aestronglyMeasurable (C + C) (Eventually.of_forall ?_)
    rintro ⟨c, y⟩
    rw [Real.norm_eq_abs, hfinf, abs_of_nonneg Metric.infDist_nonneg]
    exact (Metric.infDist_le_dist_of_mem (mem_range_self 0)).trans
      ((dist_le_norm_add_norm _ _).trans (add_le_add (hC _ ⟨_, rfl⟩) (hC _ ⟨_, rfl⟩)))
  -- one vector
  have hone : ∀ X, ∀ᵐ c ∂μ, γ (P c X) 1 ∈ closure (range fun k : ℤ => c ^ ((m : ℤ) * k)) := by
    intro X
    set z : ℕ → G := fun n => γ X (((m * n : ℕ) : ℝ)⁻¹)
    set R : ℕ → G × G → G × G :=
      fun n p => (p.1 * z n, ((p.1 * z n) ^ (m * n) * (p.1 ^ (m * n))⁻¹) * p.2)
    set R₀ : G × G → G × G := fun p => (p.1, γ (P p.1 X) 1 * p.2)
    set S : ℕ → G × G → G × G := fun n p => (p.1 * z n, p.2)
    set U : ℕ → G × G → G × G := fun n p => (p.1, (p.1 ^ (m * n))⁻¹ * p.2)
    have hR : ∀ n, MeasurePreserving (R n) (μ.prod μ) (μ.prod μ) := fun n =>
      (measurePreserving_mul_right μ (z n)).skew_product
        (g := fun c y => ((c * z n) ^ (m * n) * (c ^ (m * n))⁻¹) * y)
        (Continuous.measurable (by fun_prop))
        (Eventually.of_forall fun c => (measurePreserving_mul_left μ _).map_eq)
    have hS : ∀ n, MeasurePreserving (S n) (μ.prod μ) (μ.prod μ) := fun n =>
      (measurePreserving_mul_right μ (z n)).prod (MeasurePreserving.id μ)
    have hU : ∀ n, MeasurePreserving (U n) (μ.prod μ) (μ.prod μ) := fun n =>
      (MeasurePreserving.id μ).skew_product (g := fun c y => (c ^ (m * n))⁻¹ * y)
        (Continuous.measurable (by fun_prop))
        (Eventually.of_forall fun c => (measurePreserving_mul_left μ _).map_eq)
    have hmn : Tendsto (fun n => m * n) atTop atTop :=
      tendsto_id.const_mul_atTop' hm
    have hz1 : Tendsto z atTop (𝓝 1) := by
      have h0 : γ X 0 = 1 := hinj (by rw [hγ, zero_smul, exp_zero, map_one])
      exact h0 ▸ ((hγc X).tendsto 0).comp
        ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp hmn)
    have hlim : ∀ p, Tendsto (fun n => R n p) atTop (𝓝 (R₀ p)) := fun p => by
      obtain ⟨ζ, hζ⟩ := hdec p.1 X
      have h := (tendsto_rep_pow_mul_inv_pow hι hinj hu (hfix p.1 X) hζ
        (z := fun k => γ X (k : ℝ)⁻¹) fun k => hγ X _).comp hmn
      rw [show exp (repDeriv ι (P p.1 X)) = ι (γ (P p.1 X) 1) by rw [hγ, one_smul]] at h
      have hc1 : Tendsto (fun n => p.1 * z n) atTop (𝓝 p.1) := by
        simpa using hz1.const_mul p.1
      exact hc1.prodMk_nhds ((hemb.isInducing.tendsto_nhds_iff.2 h).mul_const p.2)
    have hR₀ : Measurable R₀ :=
      measurable_of_tendsto_metrizable (fun n => (hR n).measurable) (tendsto_pi_nhds.2 hlim)
    have hR₀' := measurePreserving_of_tendsto hR hR₀ (Eventually.of_forall hlim)
    have hA := tendsto_integral_abs_sub_comp hR hR₀ (Eventually.of_forall hlim) hfi
    have hB : Tendsto (fun n => ∫ p, |f (R n p) - f p| ∂μ.prod μ) atTop (𝓝 0) := by
      refine (tendsto_integral_abs_sub_comp hS measurable_id (R₀ := id) (Eventually.of_forall
        fun p => ?_) hfi).congr fun n => ?_
      · simpa [S] using ((hz1.const_mul p.1).prodMk_nhds
          (tendsto_const_nhds (x := p.2)) : Tendsto (fun n => (p.1 * z n, p.2)) atTop _)
      have hm' : AEStronglyMeasurable (fun p => |f (S n p) - f (id p)|) ((μ.prod μ).map (U n)) :=
        (continuous_abs.measurable.comp ((hfm.comp (hS n).measurable).sub hfm)).aestronglyMeasurable
      conv_lhs => rw [← (hU n).map_eq]
      rw [integral_map (hU n).measurable.aemeasurable hm']
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      have e1 : f (R n p) = f (S n (U n p)) := by
        show f (p.1 * z n, (p.1 * z n) ^ (m * n) * (p.1 ^ (m * n))⁻¹ * p.2) = _
        rw [mul_assoc, show (p.1 * z n) ^ (m * n) = (p.1 * z n) ^ ((m : ℤ) * n) by
          rw [← Nat.cast_mul, zpow_natCast], hinv]
      have e2 : f (U n p) = f p := by
        show f (p.1, (p.1 ^ (m * n))⁻¹ * p.2) = _
        rw [show (p.1 ^ (m * n))⁻¹ = p.1 ^ ((m : ℤ) * -(n : ℤ)) by
          rw [mul_neg, ← Nat.cast_mul, zpow_neg, zpow_natCast], hinv]
      simp only [e1, e2, id_eq]
    have hi : Integrable (fun p => |f p - f (R₀ p)|) (μ.prod μ) :=
      (hfi.sub ((hR₀'.integrable_comp hfi.aestronglyMeasurable).2 hfi)).abs
    have hzero : ∫ p, |f p - f (R₀ p)| ∂μ.prod μ = 0 := by
      refine le_antisymm (ge_of_tendsto' (by simpa using hA.add hB) fun n => ?_)
        (integral_nonneg fun p => abs_nonneg _)
      have i1 : Integrable (fun p => |f (R n p) - f (R₀ p)|) (μ.prod μ) :=
        (((hR n).integrable_comp hfi.aestronglyMeasurable).2 hfi |>.sub
          ((hR₀'.integrable_comp hfi.aestronglyMeasurable).2 hfi)).abs
      have i2 : Integrable (fun p => |f (R n p) - f p|) (μ.prod μ) :=
        (((hR n).integrable_comp hfi.aestronglyMeasurable).2 hfi |>.sub hfi).abs
      rw [← integral_add i1 i2]
      refine integral_mono hi (i1.add i2) fun p => ?_
      simpa using abs_sub_le (f p) (f (R n p)) (f (R₀ p)) |>.trans
        (by rw [abs_sub_comm (f p) (f (R n p)), add_comm])
    have hae : ∀ᵐ p ∂μ.prod μ, f p = f (R₀ p) :=
      ((integral_eq_zero_iff_of_nonneg (fun p => abs_nonneg _) hi).1 hzero).mono fun p hp =>
        sub_eq_zero.1 (abs_eq_zero.1 hp)
    filter_upwards [Measure.ae_ae_of_ae_prod hae] with c hc
    have hcont : Continuous fun y => f (c, y) := by
      simp only [hfinf]
      exact (Metric.continuous_infDist_pt _).comp hι
    have h1 := congrFun ((hcont.ae_eq_iff_eq μ
      (hcont.comp (continuous_const_mul (γ (P c X) 1)))).1 hc) 1
    simp only [Function.comp_apply, mul_one, hfinf] at h1
    rw [hemb.isInducing.closure_eq_preimage_closure_image, mem_preimage, ← range_comp]
    refine (Metric.mem_closure_iff_infDist_zero (range_nonempty _)).2 ?_
    refine h1.symm.trans (Metric.infDist_zero_of_mem ⟨0, ?_⟩)
    simp
  -- all vectors
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense E
  filter_upwards [(ae_ball_iff hDc).2 fun X _ => hone X] with c hc X hX t w hw
  have hclosed : IsClosed {Y : E |
      exp (repDeriv ι (P c Y)) ∈ ι '' closure (range fun k : ℤ => c ^ ((m : ℤ) * k))} := by
    let +nondep : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) ℂ) := .restrictScalars ℚ ℝ _
    exact (isClosed_closure.isCompact.image hι).isClosed.preimage
      (exp_continuous.comp ((repDeriv ι).continuous.comp
        (LinearMap.continuous_of_finiteDimensional (P c))))
  have hall := hclosed.closure_subset_iff.2
    (fun Y hY => ⟨_, hc Y hY, by rw [hγ, one_smul]⟩) (hDd (t • X))
  rw [Set.mem_ofPred_eq, hid c (t • X) (by rw [map_smul, hX]), map_smul, ← hw] at hall
  obtain ⟨a, ha, hae⟩ := hall
  exact hinj hae ▸ ha

end Goldman.CompactErgodicity
