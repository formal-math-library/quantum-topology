/-
The standard three-fold covering is a simple three-fold model.
-/
import Canon.Lemmas.BranchedCover.ThreeFold.CubicFibre
import Canon.Lemmas.BranchedCover.ThreeFold.Model
import Canon.Lemmas.BranchedCover.ThreeFold.Slices
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The standard covering is a three-fold model

At a critical point `z = ε`, `ε = ± 1`, the coordinate `(z - ε) κ √(ε z + 2)`, `κ² = ε`, turns the
cubic into the square; the other preimage of a branch point is a regular point.  Along the circle
`z₂ = 0` the unnormalised covering is a diffeomorphism of the pair `(cubic in z₁, z₂)` followed by
`b ↦ b |b|²`, so it is a local homeomorphism there.

## Main results

* `BranchedCover.isThreeFoldModel_cubicCover`, `BranchedCover.isLocalHomeomorphOn_cubicCover`.
* `BranchedCover.isSmoothCurves_cubicBranch`, `BranchedCover.isClosed_cubicBranch`,
  `BranchedCover.cubicBranch_nonempty`.
* `BranchedCover.isStandardSlice_cubicCover`.
-/

open Metric Set Function Knot.OpenBook
open scoped Manifold ContDiff Topology

noncomputable section

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

namespace BranchedCover

/-! ### Along the circle `z₂ = 0` -/

/-- The unnormalised covering is homogeneous of degree three for positive factors. -/
theorem cubicPair_smul {c : ℝ} (hc : 0 ≤ c) (v : ℂ × ℂ) :
    cubicPair (c • v) = c ^ 3 • cubicPair v := by
  have hn : (‖(c : ℂ) * v.2‖ : ℂ) = c * ‖v.2‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc, Complex.ofReal_mul]
  refine Prod.ext ?_ ?_
  · simp only [cubicPair, cubicNum, Prod.smul_fst, Prod.smul_snd, Complex.real_smul, hn]
    push_cast
    ring
  · simp only [cubicPair, Prod.smul_snd, Complex.real_smul, hn]
    push_cast
    ring

/-- The map `b ↦ b |b|²` is injective. -/
theorem injective_mul_norm_sq : Injective fun b : ℂ => b * (‖b‖ : ℂ) ^ 2 := by
  intro b b' h
  have hn : ‖b‖ ^ 3 = ‖b'‖ ^ 3 := by
    have := congrArg (‖·‖) h
    simpa [pow_succ', pow_zero, mul_assoc] using this
  have hn' : ‖b‖ = ‖b'‖ := (pow_left_inj₀ (norm_nonneg b) (norm_nonneg b') (by norm_num)).1 hn
  by_cases hb : b = 0
  · subst hb
    simpa [eq_comm] using hn'.symm
  · simp only at h
    rw [← hn'] at h
    exact mul_right_cancel₀ (pow_ne_zero 2 (by simpa using hb)) h

/-- Near zero `b ↦ b |b|²` takes every small value. -/
theorem exists_mul_norm_sq_eq {r : ℝ} (hr : 0 < r) {c : ℂ} (hc : ‖c‖ < r ^ 3) :
    ∃ b : ℂ, ‖b‖ < r ∧ b * (‖b‖ : ℂ) ^ 2 = c := by
  by_cases hc0 : c = 0
  · exact ⟨0, by simpa using hr, by simp [hc0]⟩
  obtain ⟨t, ht, ht3⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ^ 3 = ‖c‖ :=
    ⟨‖c‖ ^ ((3 : ℕ) : ℝ)⁻¹, Real.rpow_nonneg (norm_nonneg c) _,
      Real.rpow_inv_natCast_pow (norm_nonneg c) (by norm_num)⟩
  have hcn : (‖c‖ : ℂ) ≠ 0 := by simpa using hc0
  have hb : ‖(t : ℂ) * (c / ‖c‖)‖ = t := by
    rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, norm_norm,
      div_self (by simpa using hc0), mul_one, Real.norm_of_nonneg ht]
  refine ⟨(t : ℂ) * (c / ‖c‖), ?_, ?_⟩
  · rw [hb]
    exact lt_of_pow_lt_pow_left₀ 3 hr.le (ht3 ▸ hc)
  · rw [hb, show (t : ℂ) * (c / ‖c‖) * (t : ℂ) ^ 2 = ((t ^ 3 : ℝ) : ℂ) * (c / ‖c‖) by
      push_cast; ring, ht3, mul_div_cancel₀ _ hcn]

/-- At a point with `z₂ = 0` the unnormalised covering is injective nearby and open. -/
theorem exists_injOn_cubicPair {a : ℂ} (ha : a ≠ 0) :
    ∃ U : Set (ℂ × ℂ), IsOpen U ∧ (a, 0) ∈ U ∧ InjOn cubicPair U ∧
      ∀ S ∈ 𝓝 (a, (0 : ℂ)), cubicPair '' S ∈ 𝓝 (cubicPair (a, 0)) := by
  set k : ℂ × ℂ → ℂ × ℂ := fun p => (cubicNum p, p.2) with hk
  have hkd : ContDiff ℝ ∞ k := (contDiff_fst.comp contDiff_cubicPair).prodMk contDiff_snd
  have hd : HasFDerivAt k
      (((3 * a ^ 2) • (1 : ℂ →L[ℝ] ℂ)).prodMap (ContinuousLinearMap.id ℝ ℂ)) (a, 0) := by
    have h1 : HasFDerivAt (fun p : ℂ × ℂ => ‖p.2‖ ^ 2) (0 : ℂ × ℂ →L[ℝ] ℝ) (a, 0) := by
      have := (hasFDerivAt_snd (𝕜 := ℝ) (p := (a, (0 : ℂ)))).norm_sq
      simpa using this
    have h2 : HasFDerivAt (fun p : ℂ × ℂ => ((‖p.2‖ ^ 2 : ℝ) : ℂ)) (0 : ℂ × ℂ →L[ℝ] ℂ)
        (a, 0) := by
      exact (Complex.ofRealCLM.hasFDerivAt.comp (a, (0 : ℂ)) h1).congr_fderiv (by simp)
    have h3 : HasFDerivAt (fun p : ℂ × ℂ => p.1) (ContinuousLinearMap.fst ℝ ℂ ℂ) (a, 0) :=
      hasFDerivAt_fst
    have h4 : HasFDerivAt (fun p : ℂ × ℂ => p.1 ^ 3)
        (((3 * a ^ 2) • (1 : ℂ →L[ℝ] ℂ)).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) (a, 0) := by
      have h5 : HasDerivAt (fun z : ℂ => z ^ 3) (3 * a ^ 2) a := by
        simpa using hasDerivAt_pow 3 a
      exact h5.complexToReal_fderiv.comp (a, (0 : ℂ)) h3
    have h6 := (h4.sub ((h3.const_mul (3 : ℂ)).mul h2)).prodMk
      (hasFDerivAt_snd (𝕜 := ℝ) (p := (a, (0 : ℂ))))
    convert! h6 using 1
    · funext p
      simp [k, cubicNum, mul_assoc]
    · refine ContinuousLinearMap.ext fun v => Prod.ext ?_ ?_ <;> simp [mul_assoc]
  have h0 : (3 * a ^ 2 : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 ha)
  have hbij : Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) k (a, 0)) := by
    rw [mfderiv_eq_fderiv, hd.fderiv]
    refine ⟨fun u v huv => ?_, fun v => ⟨((3 * a ^ 2)⁻¹ * v.1, v.2), ?_⟩⟩
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 huv
      exact Prod.ext (mul_left_cancel₀ h0 h1) h2
    · refine Prod.ext ?_ rfl
      show 3 * a ^ 2 * ((3 * a ^ 2)⁻¹ * v.1) = v.1
      rw [mul_inv_cancel_left₀ h0]
  obtain ⟨Φ, hΦ, hkΦ⟩ : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ k (a, 0) :=
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Filter.Eventually.of_forall fun y => hkd.contMDiff y) hbij
  refine ⟨Φ.source, Φ.open_source, hΦ, fun u hu v hv h => ?_, fun S hS => ?_⟩
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    have h3 : k u = k v := Prod.ext h1 (injective_mul_norm_sq h2)
    exact Φ.toOpenPartialHomeomorph.injOn hu hv ((hkΦ hu).symm.trans (h3.trans (hkΦ hv)))
  · have hk0 : k '' S ∈ 𝓝 (k (a, 0)) := by
      have hmap := Φ.toOpenPartialHomeomorph.map_nhds_eq hΦ
      rw [hkΦ hΦ]
      change k '' S ∈ 𝓝 (Φ.toOpenPartialHomeomorph (a, 0))
      rw [← hmap, Filter.mem_map]
      refine Filter.mem_of_superset (Filter.inter_mem hS (Φ.open_source.mem_nhds hΦ)) ?_
      rintro u ⟨huS, hu⟩
      exact ⟨u, huS, hkΦ hu⟩
    obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.1 hk0
    obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.1 hW
    refine Filter.mem_of_superset (prod_mem_nhds
      (show V ∈ 𝓝 (cubicPair (a, 0)).1 from hV)
      (show ball (0 : ℂ) (r ^ 3) ∈ 𝓝 (cubicPair (a, 0)).2 by
        simpa [cubicPair] using ball_mem_nhds (0 : ℂ) (pow_pos hr 3))) ?_
    rintro ⟨A, c⟩ ⟨hA, hc⟩
    obtain ⟨b, hbr, hbc⟩ := exists_mul_norm_sq_eq hr (mem_ball_zero_iff.1 hc)
    obtain ⟨u, hu, huk⟩ := hVW (mk_mem_prod hA (hrW (mem_ball_zero_iff.2 hbr)))
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 huk
    simp only [k] at h1 h2
    exact ⟨u, hu, Prod.ext h1 (by simp only [cubicPair, h2, hbc])⟩

/-- The pair of complex coordinates of a point of the sphere. -/
def coordPair (x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) : ℂ × ℂ :=
  (z₁ x.1, z₂ x.1)

/-- The coordinates are continuous. -/
theorem continuous_coordPair : Continuous coordPair :=
  (contMDiff_z₁.prodMk_space contMDiff_z₂).continuous

/-- The pair of complex coordinates is a unit vector. -/
theorem pairLength_coordPair (x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    pairLength (coordPair x).1 (coordPair x).2 = 1 := by
  rw [pairLength, coordPair, sq_add_sq_of_mem_sphere, Real.sqrt_one]

/-- The length of a positive multiple. -/
theorem pairLength_smul {c : ℝ} (hc : 0 ≤ c) (v : ℂ × ℂ) :
    pairLength (c • v).1 (c • v).2 = c * pairLength v.1 v.2 := by
  rw [pairLength, pairLength, Prod.smul_fst, Prod.smul_snd, norm_smul, norm_smul,
    Real.norm_of_nonneg hc, mul_pow, mul_pow, ← mul_add, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq hc]

/-- The unnormalised covering is the covering scaled. -/
theorem cubicPair_coordPair (x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    cubicPair (coordPair x) =
      pairLength (cubicPair (coordPair x)).1 (cubicPair (coordPair x)).2 •
        coordPair (cubicCover x) := by
  set L := pairLength (cubicPair (coordPair x)).1 (cubicPair (coordPair x)).2
  have hL : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (pairLength_pos (cubicCover_ne_zero x)).ne'
  refine Prod.ext ?_ ?_
  · show _ = L • z₁ (cubicCover x).1
    rw [z₁_cubicCover, Complex.real_smul, Complex.ofReal_inv, ← mul_assoc]
    exact ((congrArg (· * _) (mul_inv_cancel₀ hL)).trans (one_mul _)).symm
  · show _ = L • z₂ (cubicCover x).1
    rw [z₂_cubicCover, Complex.real_smul, Complex.ofReal_inv, ← mul_assoc]
    exact ((congrArg (· * _) (mul_inv_cancel₀ hL)).trans (one_mul _)).symm

/-- Near a point of the circle `z₂ = 0` the covering is injective and is open there. -/
theorem exists_injOn_cubicCover {x₀ : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hx : z₂ x₀.1 = 0) :
    (∃ V, IsOpen V ∧ x₀ ∈ V ∧ InjOn cubicCover V) ∧
      ∀ S ∈ 𝓝 x₀, cubicCover '' S ∈ 𝓝 (cubicCover x₀) := by
  have ha : z₁ x₀.1 ≠ 0 := fun h => by
    have := mem_axis_iff_norm_z₁.1 (show x₀ ∈ axis from hx)
    simp [h] at this
  have hv₀ : coordPair x₀ = (z₁ x₀.1, 0) := Prod.ext rfl hx
  obtain ⟨U, hU, hxU, hinj, hopen⟩ := exists_injOn_cubicPair ha
  rw [← hv₀] at hxU hopen
  set L : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → ℝ := fun x =>
    pairLength (cubicPair (coordPair x)).1 (cubicPair (coordPair x)).2
  have hLpos : ∀ x, 0 < L x := fun x => pairLength_pos (cubicCover_ne_zero x)
  have hLc : Continuous L := by
    have h := contDiff_cubicPair.continuous.comp continuous_coordPair
    exact ((h.fst.norm.pow 2).add (h.snd.norm.pow 2)).sqrt
  refine ⟨?_, fun S hS => ?_⟩
  · set f : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ×
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → ℂ × ℂ := fun p =>
      ((L p.1 / L p.2) ^ ((3 : ℕ) : ℝ)⁻¹) • coordPair p.2
    have hf : Continuous f :=
      (((hLc.comp continuous_fst).div (hLc.comp continuous_snd) fun p => (hLpos _).ne').rpow_const
        fun p => .inr (by positivity)).smul (continuous_coordPair.comp continuous_snd)
    have hf0 : f (x₀, x₀) = coordPair x₀ := by simp [f, div_self (hLpos x₀).ne']
    have hU0 : U ∈ 𝓝 (f (x₀, x₀)) := by
      rw [hf0]
      exact hU.mem_nhds hxU
    obtain ⟨V₁, hV₁, V₂, hV₂, hsub⟩ :=
      mem_nhds_prod_iff.1 (hf.continuousAt.preimage_mem_nhds hU0)
    obtain ⟨V, hVs, hV, hxV⟩ := _root_.mem_nhds_iff.1 (Filter.inter_mem (Filter.inter_mem hV₁ hV₂)
      ((hU.preimage continuous_coordPair).mem_nhds hxU))
    refine ⟨V, hV, hxV, fun x hxm y hym h => ?_⟩
    set c : ℝ := (L x / L y) ^ ((3 : ℕ) : ℝ)⁻¹
    have hc0 : 0 ≤ c := Real.rpow_nonneg (div_nonneg (hLpos x).le (hLpos y).le) _
    have hc3 : c ^ 3 = L x / L y :=
      Real.rpow_inv_natCast_pow (div_nonneg (hLpos x).le (hLpos y).le) (by norm_num)
    have hxU' : coordPair x ∈ U := (hVs hxm).2
    have hfy : (x, y) ∈ f ⁻¹' U :=
      hsub (mk_mem_prod (a := x) (b := y) (hVs hxm).1.1 (hVs hym).1.2)
    rw [mem_preimage] at hfy
    have hcy : c • coordPair y ∈ U := hfy
    have heq : cubicPair (coordPair x) = cubicPair (c • coordPair y) := by
      rw [cubicPair_smul hc0, hc3, cubicPair_coordPair x, cubicPair_coordPair y, h, smul_smul,
        div_mul_cancel₀ _ (hLpos y).ne']
    have hv := hinj hxU' hcy heq
    have hc1 : c = 1 := by
      have := pairLength_smul hc0 (coordPair y)
      rwa [← hv, pairLength_coordPair, pairLength_coordPair, mul_one, eq_comm] at this
    rw [hc1, one_smul] at hv
    exact eq_of_z₁_z₂ (congrArg Prod.fst hv) (congrArg Prod.snd hv)
  · set N : Set (ℂ × ℂ) := {v | ∃ h : v.1 ≠ 0 ∨ v.2 ≠ 0, unitPoint v.1 v.2 h ∈ S}
    have hN : N ∈ 𝓝 (coordPair x₀) := by
      obtain ⟨T, hTS, hT, hxT⟩ := _root_.mem_nhds_iff.1 hS
      set W : Set (ℂ × ℂ) := {v | v.1 ≠ 0 ∨ v.2 ≠ 0}
      have hW : IsOpen W := (isOpen_ne.preimage continuous_fst).union
        (isOpen_ne.preimage continuous_snd)
      have hcont : Continuous fun v : W => unitPoint v.1.1 v.1.2 v.2 := by
        have h1 : Continuous fun v : W => (pairLength v.1.1 v.1.2)⁻¹ :=
          ((((continuous_fst.comp continuous_subtype_val).norm.pow 2).add
            ((continuous_snd.comp continuous_subtype_val).norm.pow 2)).sqrt).inv₀
              fun v => (pairLength_pos v.2).ne'
        have h2 : Continuous fun v : W => pt v.1.1 v.1.2 :=
          continuous_pt.comp continuous_subtype_val
        exact (h1.smul h2).subtype_mk _
      have hmem : (⟨coordPair x₀, .inl ha⟩ : W) ∈
          (fun v : W => unitPoint v.1.1 v.1.2 v.2) ⁻¹' T := by
        show unitPoint (coordPair x₀).1 (coordPair x₀).2 (.inl ha) ∈ T
        have h : unitPoint (coordPair x₀).1 (coordPair x₀).2 (.inl ha) = x₀ :=
          eq_of_z₁_z₂ (by rw [z₁_unitPoint, pairLength_coordPair]; simp [coordPair])
            (by rw [z₂_unitPoint, pairLength_coordPair]; simp [coordPair])
        rw [h]
        exact hxT
      refine Filter.mem_of_superset ((hW.isOpenMap_subtype_val _ (hT.preimage hcont)).mem_nhds
        ⟨_, hmem, rfl⟩) ?_
      rintro _ ⟨⟨v, hv⟩, hvT, rfl⟩
      exact ⟨hv, hTS hvT⟩
    have hg : Continuous fun y : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) => L x₀ • coordPair y :=
      continuous_coordPair.const_smul (L x₀)
    refine Filter.mem_of_superset (hg.continuousAt.preimage_mem_nhds
      (show cubicPair '' N ∈ 𝓝 (L x₀ • coordPair (cubicCover x₀)) by
        rw [← cubicPair_coordPair x₀]; exact hopen N hN)) ?_
    rintro y ⟨v, ⟨hv, hvS⟩, hvy⟩
    refine ⟨_, hvS, ?_⟩
    set l := pairLength v.1 v.2
    have hl : 0 < l := pairLength_pos hv
    set x := unitPoint v.1 v.2 hv
    have hxv : v = l • coordPair x := by
      refine Prod.ext ?_ ?_
      · show v.1 = l • z₁ x.1
        rw [z₁_unitPoint, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
          mul_inv_cancel₀ hl.ne', Complex.ofReal_one, one_mul]
      · show v.2 = l • z₂ x.1
        rw [z₂_unitPoint, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
          mul_inv_cancel₀ hl.ne', Complex.ofReal_one, one_mul]
    rw [hxv, cubicPair_smul hl.le, cubicPair_coordPair x, smul_smul] at hvy
    have hlen := congrArg (fun w : ℂ × ℂ => pairLength w.1 w.2) hvy
    rw [pairLength_smul (mul_nonneg (pow_nonneg hl.le 3) (hLpos x).le),
      pairLength_smul (hLpos x₀).le, pairLength_coordPair, pairLength_coordPair, mul_one,
      mul_one] at hlen
    rw [hlen] at hvy
    have := smul_right_injective (ℂ × ℂ) (hLpos x₀).ne' hvy
    exact eq_of_z₁_z₂ (congrArg Prod.fst this) (congrArg Prod.snd this)

/-- Off the critical circles the covering is a local homeomorphism. -/
theorem isLocalHomeomorphOn_cubicCover :
    IsLocalHomeomorphOn cubicCover ((fun q : ℂ × ℝ => axisPoint q) '' (({1, -1} : Set ℂ) ×ˢ univ))ᶜ
    := by
  set C := (fun q : ℂ × ℝ => axisPoint q) '' (({1, -1} : Set ℂ) ×ˢ univ) with hC
  have hopen : ∀ x ∉ C, ∀ S ∈ 𝓝 x, cubicCover '' S ∈ 𝓝 (cubicCover x) := by
    intro x hx S hS
    by_cases hz : z₂ x.1 = 0
    · exact (exists_injOn_cubicCover hz).2 S hS
    obtain ⟨q, rfl⟩ := exists_axisPoint_eq hz
    obtain ⟨Φ, hΦ, heq⟩ := isLocalDiffeomorphAt_cubicCover_axisPoint (q := q) (fun h => hx
      ⟨q, ⟨sq_eq_one_iff.1 h, mem_univ _⟩, rfl⟩)
    rw [heq hΦ, show Φ (axisPoint q) = Φ.toOpenPartialHomeomorph (axisPoint q) from rfl,
      ← Φ.toOpenPartialHomeomorph.map_nhds_eq hΦ, Filter.mem_map]
    refine Filter.mem_of_superset (Filter.inter_mem hS (Φ.open_source.mem_nhds hΦ)) ?_
    rintro u ⟨huS, hu⟩
    exact ⟨u, huS, heq hu⟩
  refine IsLocalHomeomorphOn.mk _ _ fun x hx => ?_
  by_cases hz : z₂ x.1 = 0
  · obtain ⟨V, hV, hxV, hinj⟩ := (exists_injOn_cubicCover hz).1
    have hcl : IsClosed C := by
      have : C = (fun q : ℂ × ℝ => axisPoint q) '' (({1, -1} : Set ℂ) ×ˢ Icc 0 (2 * Real.pi)) := by
        refine Subset.antisymm ?_ (image_mono (prod_mono_right (subset_univ _)))
        rintro _ ⟨⟨z, θ⟩, ⟨hz1, -⟩, rfl⟩
        refine ⟨(z, toIcoMod Real.two_pi_pos 0 θ), ⟨hz1,
          Ico_subset_Icc_self (by simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 θ)⟩, ?_⟩
        refine axisPoint_eq_iff.2 ⟨rfl, toIcoDiv Real.two_pi_pos 0 θ, ?_⟩
        rw [← zsmul_eq_mul]
        exact (toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 θ).symm
      rw [this]
      exact ((finite_insert.2 (finite_singleton _)).isCompact.prod isCompact_Icc |>.image
        continuous_axisPoint).isClosed
    have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := ⟨x⟩
    refine ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict
      ((hinj.mono inter_subset_left).toPartialEquiv cubicCover (V ∩ Cᶜ))
      continuous_cubicCover.continuousOn (fun O hO => ?_) (hV.inter hcl.isOpen_compl),
      ⟨hxV, hx⟩, fun _ _ => rfl⟩
    have hO' : IsOpen (Subtype.val '' O : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
      (hV.inter hcl.isOpen_compl).isOpenMap_subtype_val _ hO
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨u, hu, rfl⟩
    refine Filter.mem_of_superset (hopen u.1 u.2.2 _ (hO'.mem_nhds ⟨u, hu, rfl⟩)) ?_
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w, hw, rfl⟩
  · obtain ⟨q, rfl⟩ := exists_axisPoint_eq hz
    obtain ⟨Φ, hΦ, heq⟩ := isLocalDiffeomorphAt_cubicCover_axisPoint (q := q) (fun h => hx
      ⟨q, ⟨sq_eq_one_iff.1 h, mem_univ _⟩, rfl⟩)
    exact ⟨Φ.toOpenPartialHomeomorph, hΦ, heq⟩

/-- The covering is a covering map off the two branch circles. -/
theorem isCoveringMapOn_cubicCover : IsCoveringMapOn cubicCover cubicBranchᶜ :=
  IsCoveringMapOn.of_isLocalHomeomorphOn continuous_cubicCover
    (isLocalHomeomorphOn_cubicCover.mono fun x hx hc => hx <| by
      obtain ⟨⟨z, θ⟩, ⟨hz, -⟩, rfl⟩ := hc
      rw [cubicCover_axisPoint]
      rcases hz with rfl | rfl
      · exact .inr ⟨θ, by simp only [cubic_special.1]⟩
      · exact .inl ⟨θ, by simp only [cubic_special.2.1]⟩)

/-! ### The branching indices -/

/-- A coordinate in which the cubic less a critical value is a power gives a branching index. -/
theorem hasBranchingIndex_cubicCover {z₀ W₀ W₁ : ℂ} {u : ℂ → ℂ} {u' : ℂ} {m : ℕ} (hm : 0 < m)
    (hu : HasStrictDerivAt u u' z₀) (hu' : u' ≠ 0) (hu0 : u z₀ = 0)
    (hpow : ∀ z, cubic z - W₀ = u z ^ m) (hW : ({W₀, W₁} : Set ℂ) = {2, -2}) (hne : W₀ ≠ W₁)
    (θ₀ : ℝ) : HasBranchingIndex ℝ cubicCover cubicBranch (axisPoint (z₀, θ₀)) m := by
  set φ := (hu.hasStrictFDerivAt_equiv hu').toOpenPartialHomeomorph u with hφ
  have hφsrc : z₀ ∈ φ.source := (hu.hasStrictFDerivAt_equiv hu').mem_toOpenPartialHomeomorph_source
  have hφcoe : ∀ z, φ z = u z := fun z => congrFun
    ((hu.hasStrictFDerivAt_equiv hu').toOpenPartialHomeomorph_coe) z
  have hcub : Continuous cubic := by unfold cubic; fun_prop
  set A := (axisCoords θ₀).toOpenPartialHomeomorph.symm
  have hsrc : ∀ x, x ∈ A.source ↔ x ∈ (axisCoords θ₀).target := fun x => Iff.rfl
  have hz0 : cubic z₀ = W₀ := sub_eq_zero.1 (by rw [hpow, hu0, zero_pow hm.ne'])
  set O : Set ℂ := cubic ⁻¹' {W₁}ᶜ
  have hO : IsOpen O := isOpen_compl_singleton.preimage hcub
  set Q := (φ.restrOpen O hO).prod (OpenPartialHomeomorph.refl ℝ)
  set Q' := (((Homeomorph.addRight (-W₀)).toOpenPartialHomeomorph.restrOpen ({W₁}ᶜ : Set ℂ)
    isOpen_compl_singleton).prod (OpenPartialHomeomorph.refl ℝ))
  have hAx : A (axisPoint (z₀, θ₀)) = (z₀, θ₀) :=
    (axisCoords θ₀).left_inv' ⟨mem_univ _, by simp [Real.pi_pos]⟩
  have hstep : ∀ y ∈ (A.trans Q).source, cubicCover y ∈ A.source ∧
      A (cubicCover y) = (cubic (A y).1, (A y).2) := by
    intro y hy
    obtain ⟨hy1, hy2⟩ := hy
    have hq := (axisCoords θ₀).map_target' hy1
    have hy' : cubicCover y = axisPoint (cubic (A y).1, (A y).2) := by
      conv_lhs => rw [← (axisCoords θ₀).right_inv' hy1]
      exact cubicCover_axisPoint _
    have hmem : ((cubic (A y).1, (A y).2) : ℂ × ℝ) ∈ (axisCoords θ₀).source :=
      ⟨mem_univ _, hq.2⟩
    exact ⟨hy' ▸ (axisCoords θ₀).map_source' hmem,
      hy' ▸ (axisCoords θ₀).left_inv' hmem⟩
  have hQv : ∀ v, Q v = (u v.1, v.2) := fun v => Prod.ext (hφcoe _) rfl
  have hQ'v : ∀ v, Q' v = (v.1 - W₀, v.2) := fun v => Prod.ext (sub_eq_add_neg _ _).symm rfl
  refine HasBranchingIndex.of_charts hm (e := A.trans Q) (e' := A.trans Q') ?_ ?_ ?_ ?_ ?_
  · refine ⟨(axisCoords θ₀).map_source' ⟨mem_univ _, by simp [Real.pi_pos]⟩, ?_⟩
    show A (axisPoint (z₀, θ₀)) ∈ Q.source
    rw [hAx]
    exact ⟨⟨hφsrc, by simpa [O, hz0] using hne⟩, mem_univ _⟩
  · rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, hAx, hQv]
    exact hu0
  · intro y hy
    obtain ⟨h1, h2⟩ := hstep y hy
    refine ⟨h1, ?_⟩
    show A (cubicCover y) ∈ Q'.source
    rw [h2]
    exact ⟨⟨mem_univ _, hy.2.1.2⟩, mem_univ _⟩
  · intro y hy
    rw [OpenPartialHomeomorph.coe_trans, OpenPartialHomeomorph.coe_trans, Function.comp_apply,
      Function.comp_apply, (hstep y hy).2, hQ'v, hQv, hpow]
  · rintro y ⟨hy1, hy2⟩
    rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, hQ'v]
    show y ∈ cubicBranch ↔ (A y).1 - W₀ = 0
    rw [sub_eq_zero]
    have hne1 : (A y).1 ≠ W₁ := hy2.1.2
    have hy' : axisPoint (A y) = y := (axisCoords θ₀).right_inv' hy1
    have h2 : (A y).1 ∈ ({2, -2} : Set ℂ) ↔ (A y).1 = W₀ := by
      rw [← hW]
      simp [hne1]
    rw [← h2]
    conv_lhs => rw [← hy']
    constructor
    · rintro (⟨φ', h⟩ | ⟨φ', h⟩) <;> rw [← (axisPoint_eq_iff.1 h).1] <;> simp
    · rintro (h | h)
      · exact .inl ⟨(A y).2, by rw [show A y = (2, (A y).2) from Prod.ext h rfl]⟩
      · exact .inr ⟨(A y).2, by rw [show A y = (-2, (A y).2) from Prod.ext h rfl]⟩

/-- Over a branch circle: the double point. -/
theorem hasBranchingIndex_two (ε : ℂ) (hε : ε = 1 ∨ ε = -1) (θ₀ : ℝ) :
    HasBranchingIndex ℝ cubicCover cubicBranch (axisPoint (ε, θ₀)) 2 := by
  obtain ⟨κ, hκ⟩ := IsAlgClosed.exists_pow_nat_eq ε two_pos
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hκ0 : κ ≠ 0 := fun h => by simp [h] at hκ; simp [← hκ] at hεε
  have h3 : ε * ε + 2 ∈ Complex.slitPlane := by
    rw [hεε]
    exact .inl (by norm_num)
  set s : ℂ → ℂ := fun z => (ε * z + 2) ^ ((2 : ℕ) : ℂ)⁻¹
  have hs : ∀ z, s z ^ 2 = ε * z + 2 := fun z => Complex.cpow_nat_inv_pow _ two_ne_zero
  have hs0 : s ε ≠ 0 := fun h => by
    have := hs ε
    rw [h, hεε] at this
    norm_num at this
  have hsd := ((((hasStrictDerivAt_id ε).const_mul ε).add_const 2).cpow_const
    (c := ((2 : ℕ) : ℂ)⁻¹) h3)
  have hA : HasStrictDerivAt (fun z : ℂ => z - ε) 1 ε := (hasStrictDerivAt_id ε).sub_const ε
  have hud := HasStrictDerivAt.mul hA (hsd.const_mul κ)
  refine hasBranchingIndex_cubicCover (W₀ := -2 * ε) (W₁ := 2 * ε) (m := 2) two_pos hud ?_
    (by simp) (fun z => ?_) ?_ ?_ θ₀
  · simp only [id, sub_self, zero_mul, add_zero, one_mul]
    exact mul_ne_zero hκ0 hs0
  · show cubic z - -2 * ε = ((z - ε) * (κ * s z)) ^ 2
    rw [mul_pow, mul_pow, hs, hκ, cubic]
    linear_combination (-(z ^ 3) + (2 * ε) * z ^ 2 - ε * ε * z + 3 * z - 2 * ε) * hεε
  · rcases hε with rfl | rfl <;> norm_num [pair_comm]
  · rcases hε with rfl | rfl <;> norm_num

/-- Over a branch circle: the simple point. -/
theorem hasBranchingIndex_one (ε : ℂ) (hε : ε = 1 ∨ ε = -1) (θ₀ : ℝ) :
    HasBranchingIndex ℝ cubicCover cubicBranch (axisPoint (-2 * ε, θ₀)) 1 := by
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hd := ((((hasStrictDerivAt_id (-2 * ε)).pow 3).sub
    ((hasStrictDerivAt_id (-2 * ε)).const_mul (3 : ℂ))).sub_const (-2 * ε))
  refine hasBranchingIndex_cubicCover (W₀ := -2 * ε) (W₁ := 2 * ε) (m := 1) one_pos hd ?_ ?_
    (fun z => by simp [cubic]) ?_ ?_ θ₀
  · simp
    intro h
    have h9 : (9 : ℂ) = 0 := by linear_combination h - 12 * hεε
    norm_num at h9
  · simp
    linear_combination (-8 * ε) * hεε
  · rcases hε with rfl | rfl <;> norm_num [pair_comm]
  · rcases hε with rfl | rfl <;> norm_num

/-- The standard covering is a three-fold model over the two circles. -/
theorem isThreeFoldModel_cubicCover : IsThreeFoldModel cubicCover cubicBranch where
  continuous := continuous_cubicCover
  isCoveringMapOn := isCoveringMapOn_cubicCover
  card_fiber _ hy := natCard_preimage_cubicCover hy
  exists_pair := by
    rintro _ (⟨θ, rfl⟩ | ⟨θ, rfl⟩)
    · refine ⟨axisPoint (-1, θ), axisPoint (2, θ), (injective_axisPoint_left θ).ne (by norm_num),
        ?_, hasBranchingIndex_two (-1) (.inr rfl) θ, ?_⟩
      · rw [preimage_cubicCover_axisPoint, show {z | cubic z = 2} = {-1, 2} from
          Set.ext fun z => cubic_eq_two_iff, image_pair]
      · simpa using hasBranchingIndex_one (-1) (.inr rfl) θ
    · refine ⟨axisPoint (1, θ), axisPoint (-2, θ), (injective_axisPoint_left θ).ne (by norm_num),
        ?_, hasBranchingIndex_two 1 (.inl rfl) θ, ?_⟩
      · rw [preimage_cubicCover_axisPoint, show {z | cubic z = -2} = {1, -2} from
          Set.ext fun z => cubic_eq_neg_two_iff, image_pair]
      · simpa using hasBranchingIndex_one 1 (.inl rfl) θ

/-! ### The branch set -/

/-- The branch circles are compact. -/
theorem isCompact_cubicBranch : IsCompact cubicBranch := by
  have h : cubicBranch = axisPoint '' (({2, -2} : Set ℂ) ×ˢ Icc 0 (2 * Real.pi)) := by
    refine Subset.antisymm ?_ ?_
    · have key : ∀ (w : ℂ) (θ : ℝ), w ∈ ({2, -2} : Set ℂ) →
          axisPoint (w, θ) ∈ axisPoint '' (({2, -2} : Set ℂ) ×ˢ Icc 0 (2 * Real.pi)) := by
        intro w θ hw
        refine ⟨(w, toIcoMod Real.two_pi_pos 0 θ), ⟨hw,
          Ico_subset_Icc_self (by simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 θ)⟩, ?_⟩
        refine axisPoint_eq_iff.2 ⟨rfl, toIcoDiv Real.two_pi_pos 0 θ, ?_⟩
        rw [← zsmul_eq_mul]
        exact (toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 θ).symm
      rintro _ (⟨θ, rfl⟩ | ⟨θ, rfl⟩) <;> exact key _ θ (by simp)
    · rintro _ ⟨⟨w, θ⟩, ⟨hw, -⟩, rfl⟩
      rcases hw with rfl | rfl
      exacts [.inl ⟨θ, rfl⟩, .inr ⟨θ, rfl⟩]
  rw [h]
  exact ((finite_insert.2 (finite_singleton _)).isCompact.prod isCompact_Icc).image
    continuous_axisPoint

/-- The branch circles form a closed set. -/
theorem isClosed_cubicBranch : IsClosed cubicBranch :=
  isCompact_cubicBranch.isClosed

/-- The branch set is not empty. -/
theorem cubicBranch_nonempty : cubicBranch.Nonempty :=
  ⟨_, .inl ⟨0, rfl⟩⟩

/-- The branch circles are smooth curves. -/
theorem isSmoothCurves_cubicBranch : IsSmoothCurves (𝓡 3) cubicBranch where
  isCompact := isCompact_cubicBranch
  exists_arc := by
    have key : ∀ (w w' : ℂ) (θ : ℝ), ({w, w'} : Set ℂ) = {2, -2} → w' ∉ ball w 1 →
        ∃ (U : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
          (γ : ℝ → (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
          IsOpen U ∧ axisPoint (w, θ) ∈ U ∧
          ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ ∧
          (∀ t ∈ Ioo (-1 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t ≠ 0) ∧
          InjOn γ (Icc (-1) 1) ∧ γ '' Ioo (-1) 1 = cubicBranch ∩ U := by
      intro w w' θ hw hw'
      have hline : ContDiff ℝ ∞ fun t : ℝ => ((w, θ + t) : ℂ × ℝ) :=
        contDiff_const.prodMk (contDiff_const.add contDiff_id)
      refine ⟨axisPoint '' (ball w 1 ×ˢ Ioo (θ - 1) (θ + 1)), fun t => axisPoint (w, θ + t),
        isLocalDiffeomorph_axisPoint.isOpenMap _ (isOpen_ball.prod isOpen_Ioo),
        ⟨(w, θ), ⟨mem_ball_self one_pos, by simp⟩, rfl⟩,
        contMDiff_axisPoint.comp hline.contMDiff, fun t _ h => ?_, ?_, ?_⟩
      · have hd : HasFDerivAt (fun t : ℝ => ((w, θ + t) : ℂ × ℝ))
            ((0 : ℝ →L[ℝ] ℂ).prod (ContinuousLinearMap.id ℝ ℝ)) t :=
          (hasFDerivAt_const w t).prodMk ((hasFDerivAt_id t).const_add θ)
        have hcomp := mfderiv_comp t (contMDiff_axisPoint.mdifferentiableAt (by simp))
          hd.differentiableAt.mdifferentiableAt
        rw [mfderiv_eq_fderiv, hd.fderiv] at hcomp
        have h1 := DFunLike.congr_fun (hcomp.symm.trans h) (1 : ℝ)
        have h2 := ((isLocalDiffeomorph_axisPoint (w, θ + t)).mfderivToContinuousLinearEquiv
          (by simp)).injective
        have h4 : mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) axisPoint (w, θ + t) ((0 : ℂ), (1 : ℝ)) = 0 := h1
        have h3 := @h2 (((0 : ℂ), (1 : ℝ)) : ℂ × ℝ) 0 (h4.trans (map_zero _).symm)
        exact one_ne_zero (congrArg Prod.snd h3 : (1 : ℝ) = 0)
      · intro t ht t' ht' h
        obtain ⟨-, k, hk⟩ := axisPoint_eq_iff.1 h
        simp only at hk
        have h2 : (k : ℝ) < 1 := by nlinarith [Real.two_le_pi, ht.1, ht.2, ht'.1, ht'.2]
        have h3 : (-1 : ℝ) < k := by nlinarith [Real.two_le_pi, ht.1, ht.2, ht'.1, ht'.2]
        norm_cast at h2 h3
        obtain rfl : k = 0 := by omega
        simpa using hk.symm
      · refine Subset.antisymm ?_ ?_
        · rintro _ ⟨t, ht, rfl⟩
          refine ⟨?_, ⟨(w, θ + t), ⟨mem_ball_self one_pos,
            ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩, rfl⟩⟩
          rcases hw.subset (mem_insert w {w'}) with rfl | rfl
          exacts [.inl ⟨θ + t, rfl⟩, .inr ⟨θ + t, rfl⟩]
        · rintro _ ⟨hK, ⟨v, φ⟩, ⟨hv, hφ⟩, rfl⟩
          have hv2 : v ∈ ({w, w'} : Set ℂ) := by
            rw [hw]
            rcases hK with ⟨ψ, h⟩ | ⟨ψ, h⟩
            · exact .inl (axisPoint_eq_iff.1 h).1.symm
            · exact .inr (axisPoint_eq_iff.1 h).1.symm
          rcases hv2 with rfl | rfl
          · exact ⟨φ - θ, ⟨by linarith [hφ.1], by linarith [hφ.2]⟩, by simp⟩
          · exact absurd hv hw'
    rintro _ (⟨θ, rfl⟩ | ⟨θ, rfl⟩)
    · exact key 2 (-2) θ rfl (by norm_num [mem_ball, Complex.dist_eq])
    · exact key (-2) 2 θ (pair_comm _ _) (by norm_num [mem_ball, Complex.dist_eq])

/-- Every slab gives a standard slice of the standard covering. -/
theorem isStandardSlice_cubicCover {θ δ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi) :
    IsStandardSlice cubicCover cubicBranch θ δ where
  pos := hδ
  lt_pi := hδπ
  branch := rfl
  exists_param := by
    set P := (fun q : ℂ × ℝ => (cubic q.1, q.2)) ⁻¹' segmentSlab θ δ
    have hP : IsOpen P := (Metric.isOpen_thickening.prod isOpen_Ioo).preimage
      (((continuous_fst.pow 3).sub (continuous_const.mul continuous_fst)).prodMk continuous_snd)
    refine ⟨fun q => axisPoint q.1, ?_, ?_, fun q => ?_⟩
    · refine IsLocalHomeomorph.isOpenEmbedding_of_injective
        (isLocalDiffeomorph_axisPoint.isLocalHomeomorph.comp
          hP.isOpenEmbedding_subtypeVal.isLocalHomeomorph) ?_
      rintro ⟨⟨z, φ⟩, hm⟩ ⟨⟨z', φ'⟩, hm'⟩ hzz
      obtain ⟨h1, k, hk⟩ := (axisPoint_eq_iff (q := (z, φ)) (q' := (z', φ'))).1 hzz
      obtain ⟨hφ1, hφ2⟩ : θ - δ < φ ∧ φ < θ + δ := hm.2
      obtain ⟨hφ1', hφ2'⟩ : θ - δ < φ' ∧ φ' < θ + δ := hm'.2
      have h2 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
      have h3 : (-1 : ℝ) < k := by nlinarith [Real.pi_pos]
      norm_cast at h2 h3
      obtain rfl : k = 0 := by omega
      exact Subtype.ext (Prod.ext h1 (by simpa using hk.symm))
    · refine Subset.antisymm ?_ ?_
      · rintro _ ⟨q, rfl⟩
        exact ⟨_, q.2, (cubicCover_axisPoint _).symm⟩
      · rintro x ⟨⟨W, φ⟩, hW, hx⟩
        obtain ⟨z, hz, rfl⟩ := (preimage_cubicCover_axisPoint W φ).subset hx.symm
        exact ⟨⟨(z, φ), by show (cubic z, φ) ∈ segmentSlab θ δ; rw [hz]; exact hW⟩, rfl⟩
    · exact cubicCover_axisPoint _

end BranchedCover
