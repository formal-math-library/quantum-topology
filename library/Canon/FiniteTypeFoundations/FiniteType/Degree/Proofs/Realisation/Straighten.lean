/-
Straightening the cores of the leaves of the flat Y-clasper.
-/
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Realisation.LeafModel
import Canon.Lemmas.Manifold.SupportedPerturbation

/-!
# Straightening the cores of the leaves

A diffeomorphism of `ℝ × ℂ`, supported in the region of the flat Y-clasper, contracts each leaf
radially about its hole so that the band between the core and its parallel becomes the round band
between the radii `1` and `101/100`.  It is an iterate of a small perturbation of the identity:
along the rays every step divides the distance from the hole by the same small power of
`FiniteTypeFoundations.leafRadius`.

## Main results

* `FiniteTypeFoundations.exists_straightening`: the diffeomorphism.
-/

open Set Clasper Function
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

/-- The coordinates in the chart of the leaf at a slot. -/
private def leafCoord (i : Fin 3) (y : ℝ × ℂ) : ℝ × ℂ :=
  (y.1, 26 / 5 - (starRingEnd ℂ) (slotDir i) * y.2)

private theorem leafCoord_flatYChart (i : Fin 3) (p : ℝ × ℂ) :
    leafCoord i (flatYChart (Sum.inl i) p) = p := by
  have h : (starRingEnd ℂ) (slotDir i) * slotDir i = 1 := by
    rw [Complex.conj_mul', slotDir, Complex.norm_exp_ofReal_mul_I]
    simp
  simp [leafCoord, flatYChart, slotRot, stdFlip, ← mul_assoc, h]

private theorem flatYChart_leafCoord (i : Fin 3) (y : ℝ × ℂ) :
    flatYChart (Sum.inl i) (leafCoord i y) = y := by
  have h : slotDir i * (starRingEnd ℂ) (slotDir i) = 1 := by
    rw [Complex.mul_conj', slotDir, Complex.norm_exp_ofReal_mul_I]
    simp
  simp [leafCoord, flatYChart, slotRot, stdFlip, ← mul_assoc, h]

/-- The radius of the core is positive in every direction. -/
private theorem leafRadius_pos (u : ℂ) : 0 < leafRadius u := by
  have h : |u.re| < √(3 + u.re ^ 2) := by
    rw [Real.lt_sqrt (abs_nonneg _), sq_abs]
    linarith
  have := (abs_lt.1 h).1
  unfold leafRadius
  linarith

/-- The relative displacement of a point of a leaf in a step of length `s`. -/
private def squash (χ : ℝ × ℂ → ℝ) (q : ℝ × ℝ × ℂ) : ℝ :=
  χ q.2 * (Real.exp (-q.1 * Real.log (leafRadius ((‖q.2.2‖⁻¹ : ℝ) • q.2.2))) - 1)

private theorem contDiff_squash {χ : ℝ × ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) {C : Set (ℝ × ℂ)}
    (hC : IsClosed C) (hC0 : ∀ p ∈ C, p.2 ≠ 0) (h0 : ∀ p ∉ C, χ p = 0) :
    ContDiff ℝ ∞ (squash χ) := by
  refine contDiff_iff_contDiffAt.2 fun q => ?_
  by_cases hq : q.2 ∈ C
  · have hne : q.2.2 ≠ 0 := hC0 _ hq
    have hw : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℂ => q.2.2) q := by fun_prop
    have hu : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℂ => ((‖q.2.2‖⁻¹ : ℝ) • q.2.2).re) q :=
      (Complex.reCLM.contDiff (n := ∞)).contDiffAt.comp q
        (((hw.norm ℂ hne).inv (norm_ne_zero_iff.2 hne)).smul hw)
    have hρ : ContDiffAt ℝ ∞
        (fun q : ℝ × ℝ × ℂ => leafRadius ((‖q.2.2‖⁻¹ : ℝ) • q.2.2)) q :=
      hu.add (((contDiffAt_const (c := (3 : ℝ))).add (hu.pow 2)).sqrt (by positivity))
    exact (hχ.contDiffAt.comp q contDiff_snd.contDiffAt).mul
      (((contDiff_fst.contDiffAt.neg).mul (hρ.log (leafRadius_pos _).ne')).exp.sub
        contDiffAt_const)
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(hC.preimage continuous_snd).isOpen_compl.mem_nhds hq] with p hp
    simp [squash, h0 _ hp]

/-- The displacement of a point of `ℝ × ℂ` in a step of length `s`. -/
private def contraction (χ : ℝ × ℂ → ℝ) (s : ℝ) (y : ℝ × ℂ) : ℝ × ℂ :=
  ∑ i, ((0 : ℝ), -(slotDir i * (squash χ (s, leafCoord i y) • (leafCoord i y).2)))

private theorem contDiff_contraction {χ : ℝ × ℂ → ℝ} (hg : ContDiff ℝ ∞ (squash χ)) :
    ContDiff ℝ ∞ (uncurry (contraction χ)) := by
  show ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => contraction χ q.1 q.2
  unfold contraction
  refine ContDiff.sum fun i _ => contDiff_const.prodMk ?_
  have hc : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => (q.1, leafCoord i q.2) := by
    unfold leafCoord
    fun_prop
  have hc' : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => (leafCoord i q.2).2 := hc.snd.snd
  exact (contDiff_const.mul ((hg.comp hc).smul hc')).neg

/-- In the chart of a leaf one step is radial. -/
private theorem add_contraction_flatYChart {χ : ℝ × ℂ → ℝ}
    (h0 : ∀ p ∉ leafDomain, χ p = 0) (i : Fin 3) {p : ℝ × ℂ} (hp : p ∈ leafDomain) (s : ℝ) :
    flatYChart (Sum.inl i) p + contraction χ s (flatYChart (Sum.inl i) p) =
      flatYChart (Sum.inl i) (p.1, (1 + squash χ (s, p)) • p.2) := by
  rw [contraction, Finset.sum_eq_single i, leafCoord_flatYChart]
  · refine Prod.ext (by simp [flatYChart, slotRot, stdFlip]) ?_
    simp [flatYChart, slotRot, stdFlip]
    ring
  · intro j _ hj
    have hout : leafCoord j (flatYChart (Sum.inl i) p) ∉ leafDomain := fun hm => by
      rcases ((isAtlas_flatY (∅ : Set (ℝ × ℂ)) (fun _ _ _ => id) fun _ _ => id).2.2.2.2.2.2.1
        (Sum.inl i) (Sum.inl j) p _ hp hm).1 (flatYChart_leafCoord j _).symm with
        ⟨hc, -⟩ | ⟨x, y, hxy, he, hx, hy, -⟩
      · exact hj (Sum.inl_injective hc).symm
      · rcases x with a | a | a <;> simp [endConstituent] at hx
        rcases y with b | b | b <;> simp [endConstituent] at hy
        exact absurd (congrArg Sum.inl (show a = b by simpa [flatYEnds] using he)) hxy
    simp [squash, h0 _ hout]
  · simp

/-- The band swept between the core with its parallel and the round band. -/
private def sweptBand : Set (ℝ × ℂ) :=
  (fun q : Circle × ℝ × ℝ => ((0 : ℝ),
    (((q.2.2 * Real.exp ((1 - q.2.1) * Real.log (leafRadius q.1)) : ℝ) : ℂ) * q.1))) ''
      univ ×ˢ Icc 0 1 ×ˢ Icc 1 (101 / 100)

private theorem isCompact_sweptBand : IsCompact sweptBand := by
  refine (isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)).image ?_
  have : Continuous fun q : Circle × ℝ × ℝ => Real.log (leafRadius q.1) :=
    (show Continuous fun q : Circle × ℝ × ℝ => leafRadius q.1 by
      unfold leafRadius; fun_prop).log fun q => (leafRadius_pos _).ne'
  fun_prop

private theorem sweptBand_subset : sweptBand ⊆ leafDomain := by
  rintro _ ⟨⟨z, τ, r⟩, ⟨-, hτ, hr⟩, rfl⟩
  have hl := (leafRadius_mem z).1
  have hlog : 0 ≤ Real.log (leafRadius z) := Real.log_nonneg hl
  set c := r * Real.exp ((1 - τ) * Real.log (leafRadius z))
  have hc1 : 1 ≤ c :=
    one_le_mul_of_one_le_of_one_le hr.1 (Real.one_le_exp (mul_nonneg (by linarith [hτ.2]) hlog))
  have hc2 : c ≤ 101 / 100 * leafRadius z := by
    refine mul_le_mul hr.2 ?_ (Real.exp_pos _).le (by norm_num)
    calc _ ≤ Real.exp (Real.log (leafRadius z)) := Real.exp_le_exp.2 (by nlinarith [hτ.1])
      _ = _ := Real.exp_log (leafRadius_pos _)
  refine mem_leafDomain_of_near (by norm_num) ?_ ?_
  · show 2 / 5 < ‖(c : ℂ) * z‖
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    linarith
  · let L : ℝ →ₗ[ℝ] ℂ := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (z : ℂ)
    have hconv : Convex ℝ (L ⁻¹' Metric.ball 1 (53 / 25)) :=
      (convex_ball _ _).linear_preimage L
    have h1 : (1 : ℝ) ∈ L ⁻¹' Metric.ball 1 (53 / 25) := by
      simp only [L, mem_preimage, LinearMap.smulRight_apply, LinearMap.id_apply, one_smul,
        Metric.mem_ball, dist_eq_norm]
      calc ‖(z : ℂ) - 1‖ ≤ ‖(z : ℂ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ < 53 / 25 := by rw [Circle.norm_coe, norm_one]; norm_num
    have h2 : 101 / 100 * leafRadius z ∈ L ⁻¹' Metric.ball 1 (53 / 25) := by
      simp only [L, mem_preimage, LinearMap.smulRight_apply, LinearMap.id_apply,
        Metric.mem_ball, dist_eq_norm, Complex.real_smul]
      have e : ((101 / 100 * leafRadius z : ℝ) : ℂ) * z - 1 =
          ((leafRadius z : ℂ) * z - 1) + ((leafRadius z / 100 : ℝ) : ℂ) * z := by
        push_cast
        ring
      rw [e]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_leafRadius_mul_sub_one, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith [(leafRadius_mem z).2]
    have h := hconv.ordConnected.out h1 h2 ⟨hc1, hc2⟩
    simp only [L, mem_preimage, LinearMap.smulRight_apply, LinearMap.id_apply, Metric.mem_ball,
      dist_eq_norm, Complex.real_smul] at h
    exact h

/-- **Straightening of the leaves.** An orientation preserving diffeomorphism of `ℝ × ℂ`,
supported in a compact subset of the region of the flat Y-clasper, divides the radii between the
cores and their parallels by the radius of the core. -/
theorem exists_straightening :
    ∃ Ψ : ℝ × ℂ → ℝ × ℂ, ∃ K ⊆ flatYDomain, IsCompact K ∧
      Function.Bijective Ψ ∧ ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ Ψ ∧
      (∀ y, stdOr.PreservesAt stdOr Ψ y) ∧ EqOn Ψ id Kᶜ ∧
      ∀ (i : Fin 3) (z : Circle), ∀ r ∈ Icc (1 : ℝ) (101 / 100),
        Ψ (flatYChart (Sum.inl i) (0, ((r * leafRadius z : ℝ) : ℂ) * z)) =
          flatYChart (Sum.inl i) (0, (r : ℂ) * z) := by
  obtain ⟨C, hC, hBC, hCD⟩ :=
    exists_compact_between isCompact_sweptBand isOpen_leafDomain sweptBand_subset
  obtain ⟨f, hf1, hf0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤)
    𝓘(ℝ, ℝ × ℂ) isCompact_sweptBand.isClosed hBC
  have hG := contDiff_contraction (contDiff_squash (contMDiff_iff_contDiff.1 f.contMDiff)
    hC.isClosed (fun p hp he => by
      have := (hCD hp).2
      rw [he, norm_zero] at this
      linarith)
    hf0)
  set K := ⋃ i : Fin 3, flatYChart (Sum.inl i) '' C
  have hK : IsCompact K := isCompact_iUnion fun i => hC.image (by
    show Continuous fun p => slotRot i (stdFlip false p)
    simp only [slotRot, stdFlip, Bool.false_eq_true, if_false]
    fun_prop)
  have hKD : K ⊆ flatYDomain := iUnion_subset fun i => by
    rintro _ ⟨p, hp, rfl⟩
    exact flatYChart_inl_mem_flatYDomain i (hCD hp)
  have hG0 : ∀ s, ∀ y ∉ K, contraction f s y = 0 := fun s y hy =>
    Finset.sum_eq_zero fun i _ => by
      have : f (leafCoord i y) = 0 := hf0 _ fun h =>
        hy (mem_iUnion.2 ⟨i, _, h, flatYChart_leafCoord i y⟩)
      simp [squash, this]
  obtain ⟨δ, hδ, hfam⟩ := Manifold.exists_forall_isSupportedFamily_add hG
    (fun y => Finset.sum_eq_zero fun i _ => by simp [squash]) hK hKD hG0
  obtain ⟨N, hN⟩ := exists_nat_gt δ⁻¹
  have hN0 : 0 < (N : ℝ) := (inv_pos.2 hδ).trans hN
  set s : ℝ := (N : ℝ)⁻¹
  have hsδ : |s| < δ := by
    rw [abs_of_pos (inv_pos.2 hN0)]
    exact (inv_lt_comm₀ hN0 hδ).2 hN
  let Θ : ℝ → ℝ × ℂ → ℝ × ℂ := fun t y => y + contraction f (s * Real.sin (Real.pi / 2 * t)) y
  have hΘ : Manifold.IsSupportedFamily flatYDomain Θ :=
    hfam _ (by fun_prop) (by simp) fun t => by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg s) (Real.abs_sin_le_one _)).trans_lt hsδ
  have hiter : ∀ n : ℕ, Manifold.IsSupportedFamily flatYDomain fun t y => (Θ t)^[n] y := fun n => by
    induction n with
    | zero => simpa using Manifold.IsSupportedFamily.refl flatYDomain
    | succ n ih => simpa [iterate_succ_apply'] using hΘ.comp ih
  obtain ⟨-, -, -, K', hK', hK'D, hid⟩ := hiter N
  refine ⟨(Θ 1)^[N], K', hK'D, hK', (hiter N).bijective 1, ((hiter N).contDiff 1).contMDiff,
    fun y => Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ((hiter N).det_fderiv_pos 1 y),
    fun y hy => hid 1 y hy, fun i z r hr => ?_⟩
  -- after `j` steps the radius is `r` times the power `1 - j / N` of that of the core
  set l := Real.log (leafRadius z)
  suffices h : ∀ j ≤ N,
      (Θ 1)^[j] (flatYChart (Sum.inl i) (0, ((r * leafRadius z : ℝ) : ℂ) * z)) =
        flatYChart (Sum.inl i) (0, ((r * Real.exp ((1 - j * s) * l) : ℝ) : ℂ) * z) by
    simpa [s, mul_inv_cancel₀ hN0.ne'] using h N le_rfl
  intro j hj
  induction j with
  | zero => simp [l, Real.exp_log (leafRadius_pos _)]
  | succ j ih =>
    set c := r * Real.exp ((1 - j * s) * l)
    have hc : 0 < c := mul_pos (by linarith [hr.1]) (Real.exp_pos _)
    have hτ : (j : ℝ) * s ∈ Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      rw [mul_inv_le_iff₀ hN0, one_mul]
      exact_mod_cast (Nat.le_of_succ_le hj)
    have hmem : ((0, (c : ℂ) * z) : ℝ × ℂ) ∈ sweptBand :=
      ⟨(z, j * s, r), ⟨mem_univ _, hτ, hr⟩, rfl⟩
    rw [iterate_succ_apply', ih (Nat.le_of_succ_le hj)]
    show _ + contraction f (s * Real.sin (Real.pi / 2 * 1)) _ = _
    rw [add_contraction_flatYChart (fun p hp => hf0 p fun h => hp (hCD h)) i
      (sweptBand_subset hmem), mul_one, Real.sin_pi_div_two, mul_one]
    have hu : (‖(c : ℂ) * (z : ℂ)‖⁻¹ : ℝ) • ((c : ℂ) * (z : ℂ)) = (z : ℂ) := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc,
        Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hc.ne',
        Complex.ofReal_one, one_mul]
    have hsq : 1 + squash f (s, ((0, (c : ℂ) * z) : ℝ × ℂ)) = Real.exp (-s * l) := by
      simp only [squash, hf1.self_of_nhdsSet _ hmem, hu]
      simp [l]
    rw [hsq, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
    congr 4
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    push_cast
    ring

end FiniteTypeFoundations

end
