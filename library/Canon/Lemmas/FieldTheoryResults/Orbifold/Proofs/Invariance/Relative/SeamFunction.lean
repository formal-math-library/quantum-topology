/-
A smooth function with the signs of a given one, regular at its zeros.
-/
import Canon.Topology.ThreeManifold.Moise.Proofs.Smoothing.SmoothTriangulation
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# A smooth function with given signs

A continuous function on a closed smooth 3-manifold, which near each of its zeros has the sign of
the first coordinate of a chart, has the signs of a smooth function with nonzero differential at
the zeros: the first coordinates and the constants one and minus one are joined by a partition of
unity, and in one chart at a zero all of them increase along the first axis.

## Main results

* `Manifold3.exists_contMDiff_sign_eq`: the smooth function.
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Manifold3

/-- A function on the line that vanishes at zero and is positive after it has a nonnegative
derivative there. -/
theorem deriv_nonneg_of_pos_right {u : ℝ → ℝ} {d : ℝ} (hu : HasDerivAt u d 0) (h0 : u 0 = 0)
    (hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < u t) : 0 ≤ d := by
  have h : Tendsto (fun t => t⁻¹ • (u (0 + t) - u 0)) (𝓝[>] (0 : ℝ)) (𝓝 d) :=
    hu.tendsto_slope_zero.mono_left (nhdsWithin_mono _ fun t ht => ne_of_gt ht)
  refine ge_of_tendsto h ?_
  filter_upwards [hpos, self_mem_nhdsWithin] with t ht ht0
  simp only [zero_add, h0, sub_zero, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.2 (le_of_lt ht0)) ht.le

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- **A smooth function with given signs.**  A continuous function which near each zero has the
sign of the first coordinate of a chart has the signs of a smooth function with nonzero
differential at the zeros. -/
theorem exists_contMDiff_sign_eq {h : M → ℝ} (hh : Continuous h)
    (hchart : ∀ p, h p = 0 → ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, p ∈ φ.source ∧
      ∀ q ∈ φ.source, SignType.sign (φ q 0) = SignType.sign (h q)) :
    ∃ g : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g ∧
      (∀ p, SignType.sign (g p) = SignType.sign (h p)) ∧
      ∀ p, g p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g p ≠ 0 := by
  classical
  have hchart' : ∀ p, ∃ φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)), h p = 0 →
      φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M ∧ p ∈ φ.source ∧
        ∀ q ∈ φ.source, SignType.sign (φ q 0) = SignType.sign (h q) := fun p => by
    by_cases hp : h p = 0
    · exact (hchart p hp).imp fun φ hφ _ => hφ
    · exact ⟨chartAt _ p, fun h0 => absurd h0 hp⟩
  choose φ hφ' using hchart'
  have hφ := fun p hp => (hφ' p hp).1
  have hφs := fun p hp => (hφ' p hp).2.1
  have hsign := fun p hp => (hφ' p hp).2.2
  -- the open sets and the functions on them
  let Z := {p : M // h p = 0}
  let U : Z ⊕ Bool → Set M := Sum.elim (fun p => (φ p.1).source) fun b =>
    bif b then {q | 0 < h q} else {q | h q < 0}
  let H : Z ⊕ Bool → M → ℝ := Sum.elim (fun p q => φ p.1 q 0) fun b _ => bif b then 1 else -1
  have hUo : ∀ i, IsOpen (U i) := by
    rintro (p | _ | _)
    exacts [(φ p.1).open_source, isOpen_lt hh continuous_const, isOpen_lt continuous_const hh]
  have hcov : (univ : Set M) ⊆ ⋃ i, U i := fun q _ => by
    rcases lt_trichotomy (h q) 0 with hq | hq | hq
    · exact mem_iUnion.2 ⟨Sum.inr false, hq⟩
    · exact mem_iUnion.2 ⟨Sum.inl ⟨q, hq⟩, hφs q hq⟩
    · exact mem_iUnion.2 ⟨Sum.inr true, hq⟩
  have hHs : ∀ i, ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (H i) (U i) := by
    rintro (p | b)
    · exact (EuclideanSpace.proj (0 : Fin 3)).contDiff.contMDiff.comp_contMDiffOn
        (contMDiffOn_of_mem_maximalAtlas (hφ p.1 p.2))
    · exact contMDiffOn_const
  have hHsign : ∀ i, ∀ q ∈ U i, SignType.sign (H i q) = SignType.sign (h q) := by
    rintro (p | _ | _) q hq
    · exact hsign p.1 p.2 q hq
    · exact (sign_neg (show (-1 : ℝ) < 0 by norm_num)).trans (sign_neg (show h q < 0 from hq)).symm
    · exact (sign_pos one_pos).trans (sign_pos (show 0 < h q from hq)).symm
  obtain ⟨ρ, hρ⟩ :=
    SmoothPartitionOfUnity.exists_isSubordinate (𝓡 3) isClosed_univ U hUo hcov
  set g : M → ℝ := fun q => ∑ᶠ i, ρ i q • H i q
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g := ρ.contMDiff_finsum_smul fun i q hq =>
    (hHs i).contMDiffAt ((hUo i).mem_nhds (hρ i hq))
  -- a finite sum near each point, over the functions defined there
  have hloc : ∀ p, ∃ I : Finset (Z ⊕ Bool), (∀ i ∈ I, p ∈ U i) ∧ (∑ i ∈ I, ρ i p = 1) ∧
      ∀ᶠ q in 𝓝 p, g q = ∑ i ∈ I, ρ i q • H i q := fun p => by
    refine ⟨ρ.fintsupport p, fun i hi => hρ i ((ρ.mem_fintsupport_iff p i).1 hi),
      ρ.sum_finsupport' p (mem_univ p) (ρ.finsupport_subset_fintsupport p), ?_⟩
    filter_upwards [ρ.eventually_finsupport_subset p] with q hq
    exact ((ρ.sum_finsupport_smul_eq_finsum q (fun i q => H i q)).symm.trans
      (Finset.sum_subset hq fun i _ hi => by
        have h0 : ρ i q = 0 := by
          by_contra h0
          exact hi ((ρ.mem_finsupport q).2 h0)
        rw [h0, zero_smul]))
  have hgsign : ∀ p, SignType.sign (g p) = SignType.sign (h p) := fun p => by
    obtain ⟨I, hI, hsum, heq⟩ := hloc p
    rw [heq.self_of_nhds]
    simp only [smul_eq_mul]
    refine (sign_sum_eq (fun i _ => ρ.nonneg i p) (fun i hi => hHsign i p (hI i hi))
      ((le_total 0 (h p)).imp (fun h0 _ _ => h0) fun h0 _ _ => h0)).trans ?_
    rw [← Finset.sum_mul, hsum, one_mul]
  refine ⟨g, hg, hgsign, fun p hgp => ?_⟩
  have hp : h p = 0 := sign_eq_zero_iff.1 ((hgsign p).symm.trans (by rw [hgp, sign_zero]))
  obtain ⟨I, hI, hsum, heq⟩ := hloc p
  -- in the chart at the point all the functions increase along the first axis
  set χ := φ p
  set z := χ p
  set e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have hzt : z ∈ χ.target := χ.map_source (hφs p hp)
  have hχp : χ.symm z = p := χ.left_inv (hφs p hp)
  have hz0 : z 0 = 0 := sign_eq_zero_iff.1 ((hsign p hp p (hφs p hp)).trans (by rw [hp, sign_zero]))
  have hline : ∀ v : EuclideanSpace ℝ (Fin 3),
      Tendsto (fun t : ℝ => z + t • v) (𝓝 0) (𝓝 z) := fun v => by
    have hc : Continuous fun t : ℝ => z + t • v := by fun_prop
    simpa using hc.tendsto 0
  have hsg : ∀ v, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i ∈ I,
      SignType.sign (H i (χ.symm (z + t • v))) = SignType.sign ((z + t • v) 0) := fun v => by
    have hc : Tendsto (fun t : ℝ => χ.symm (z + t • v)) (𝓝 0) (𝓝 p) := by
      rw [← hχp]
      exact (χ.continuousAt_symm hzt).tendsto.comp (hline v)
    filter_upwards [(hline v).eventually_mem (χ.open_target.mem_nhds hzt),
      (Finset.eventually_all I).2 fun i hi => hc.eventually_mem ((hUo i).mem_nhds (hI i hi))]
      with t htt hti i hi
    rw [hHsign i _ (hti i hi), ← hsign p hp _ (χ.map_target htt), χ.right_inv htt]
  have hd : ∀ i ∈ I, ∃ d : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
      HasFDerivAt (fun y => H i (χ.symm y)) d z ∧ 0 < d e₀ := by
    intro i hi
    rcases i with q | b
    swap
    · exfalso
      have h0 := hI _ hi
      cases b
      exacts [(show h p < 0 from h0).ne hp, (show 0 < h p from h0).ne' hp]
    obtain ⟨B, hB, hBinj⟩ := isC1Atlas_maximalAtlas.strict_change χ (hφ p hp) (φ q.1)
      (hφ q.1 q.2) p (hφs p hp) (hI _ hi)
    set d : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := (EuclideanSpace.proj (0 : Fin 3)).comp B
    have hd : HasFDerivAt (fun y => φ q.1 (χ.symm y) 0) d z :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp z hB.hasFDerivAt
    refine ⟨d, hd, ?_⟩
    set u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun v t => φ q.1 (χ.symm (z + t • v)) 0
    have hu : ∀ v, HasDerivAt (u v) (d v) 0 := fun v => by
      have hl : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
      exact (show HasFDerivAt (fun y => φ q.1 (χ.symm y) 0) d (z + (0 : ℝ) • v) by
        simpa using hd).comp_hasDerivAt 0 hl
    have hu0 : ∀ v : EuclideanSpace ℝ (Fin 3), v 0 = 0 → d v = 0 := fun v hv => by
      refine (hu v).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
      filter_upwards [hsg v] with t ht
      exact sign_eq_zero_iff.1 ((ht _ hi).trans (by simp [hz0, hv]))
    have hne : d e₀ ≠ 0 := fun h0 => by
      have hall : ∀ v, d v = 0 := fun v => by
        have : v = (v 0) • e₀ + (v - (v 0) • e₀) := (add_sub_cancel _ _).symm
        rw [this, map_add, map_smul, h0, smul_zero, zero_add]
        exact hu0 _ (by simp [e₀])
      obtain ⟨w, hw⟩ := LinearMap.surjective_of_injective (f := B.toLinearMap) hBinj e₀
      have := hall w
      rw [show d w = (B w) 0 from rfl, show B w = e₀ from hw] at this
      simp [e₀] at this
    refine lt_of_le_of_ne (deriv_nonneg_of_pos_right (hu e₀) ?_ ?_) (Ne.symm hne)
    · show φ q.1 (χ.symm (z + (0 : ℝ) • e₀)) 0 = 0
      rw [zero_smul, add_zero, hχp]
      exact sign_eq_zero_iff.1 ((hHsign _ p (hI _ hi)).trans (by rw [hp, sign_zero]))
    · filter_upwards [(hsg e₀).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0
      refine sign_eq_one_iff.1 ((ht _ hi).trans (sign_pos ?_))
      simpa [hz0, e₀] using (show (0 : ℝ) < t from ht0)
  choose! d hd hdpos using hd
  have hH0 : ∀ i ∈ I, H i (χ.symm z) = 0 := fun i hi => by
    rw [hχp]
    exact sign_eq_zero_iff.1 ((hHsign i p (hI i hi)).trans (by rw [hp, sign_zero]))
  -- the derivative of the sum at the zero
  have hρd : ∀ i, DifferentiableAt ℝ (fun y => ρ i (χ.symm y)) z := fun i =>
    (mdifferentiableAt_iff_differentiableAt.1 <| ((ρ i).contMDiff.contMDiffAt.comp z
      (((contMDiffOn_symm_of_mem_maximalAtlas (hφ p hp)).contMDiffAt
        (χ.open_target.mem_nhds hzt)))).mdifferentiableAt (by simp))
  have hG : HasFDerivAt (fun y => g (χ.symm y)) (∑ i ∈ I, ρ i p • d i) z := by
    have hev : (fun y => g (χ.symm y)) =ᶠ[𝓝 z]
        fun y => ∑ i ∈ I, ρ i (χ.symm y) • H i (χ.symm y) := by
      refine (χ.continuousAt_symm hzt).tendsto.eventually
        (p := fun q => g q = ∑ i ∈ I, ρ i q • H i q) ?_
      rw [hχp]
      exact heq
    refine HasFDerivAt.congr_of_eventuallyEq (HasFDerivAt.fun_sum fun i hi => ?_) hev
    refine ((hρd i).hasFDerivAt.smul (hd i hi)).congr_fderiv ?_
    ext v
    simp [hχp, show H i p = 0 from hχp ▸ hH0 i hi]
  intro h0
  have hpos : 0 < (∑ i ∈ I, ρ i p • d i) e₀ := by
    rw [sum_apply]
    obtain ⟨i, hi, hiρ⟩ : ∃ i ∈ I, 0 < ρ i p := by
      by_contra! hle
      have := Finset.sum_nonpos hle
      linarith
    exact Finset.sum_pos' (fun j hj => mul_nonneg (ρ.nonneg j p) (hdpos j hj).le)
      ⟨i, hi, mul_pos hiρ (hdpos i hi)⟩
  have hm : MDifferentiableAt (𝓡 3) (𝓡 3) χ.symm z :=
    ((contMDiffOn_symm_of_mem_maximalAtlas (hφ p hp)).contMDiffAt
      (χ.open_target.mem_nhds hzt)).mdifferentiableAt (by simp)
  have hzero : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (g ∘ χ.symm) z = 0 := by
    rw [mfderiv_comp z (hg.mdifferentiableAt (by simp)) hm]
    have h1 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g (χ.symm z) = 0 := by rw [hχp]; exact h0
    rw [h1, ContinuousLinearMap.zero_comp]
  rw [mfderiv_eq_fderiv] at hzero
  have hzero' : (∑ i ∈ I, ρ i p • d i) = 0 := hG.fderiv.symm.trans hzero
  exact hpos.ne' (by rw [hzero', zero_apply])

end Manifold3
