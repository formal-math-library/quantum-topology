/-
Pairs of curves crossing once exhaust the homology of the surface.
-/
import Canon.Bridge.Proofs.Waldhausen.CrossingTurns
import Canon.Bridge.Proofs.Waldhausen.SurfaceGenus
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Pairs of curves crossing once

If `g` pairs of curves of a surface of genus `g` cross once within each pair and not otherwise,
every further curve off them separates: the pairs and a curve that does not separate would turn
independently on `2 g + 1` loops.  So such pairs that are null in the two sides form a diagonal
system.

## Main results

* `WaldhausenSphere.not_isPreconnected_diff_of_pairs`: curves off the pairs separate.
* `WaldhausenSphere.diagonalSystemOfPairs`: the diagonal system.
-/

open Set Metric Filter Function Topology Canon
open scoped Manifold ContDiff Real unitInterval

noncomputable section

namespace WaldhausenSphere

/-- A matrix with non-zero diagonal that is zero off the diagonal and off the column `i₀` has at
most as many columns as generators of a group through which it factors. -/
theorem card_le_of_diagonal {ι κ H : Type*} [Fintype ι] [Fintype κ] [AddCommGroup H]
    (e : H ≃+ (κ → ℤ)) (Φ : H →+ (ι → ℝ)) (z : ι → H) (i₀ : ι)
    (hdiag : ∀ i, Φ (z i) i ≠ 0) (hoff : ∀ i k, i ≠ k → k ≠ i₀ → Φ (z k) i = 0) :
    Fintype.card ι ≤ Fintype.card κ := by
  classical
  have hli : LinearIndependent ℝ fun k => Φ (z k) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hci : ∀ i, ∑ k, c k * Φ (z k) i = 0 := fun i => by
      simpa using congrFun hc i
    have h0 : c i₀ = 0 := by
      have h := hci i₀
      rw [Finset.sum_eq_single i₀ (fun k _ hk => by rw [hoff i₀ k hk.symm hk, mul_zero])
        (fun h => absurd (Finset.mem_univ _) h)] at h
      exact (mul_eq_zero.1 h).resolve_right (hdiag i₀)
    intro i
    have h := hci i
    rw [Finset.sum_eq_single i (fun k _ hk => by
      by_cases hk0 : k = i₀
      · rw [hk0, h0, zero_mul]
      · rw [hoff i k hk.symm hk0, mul_zero]) (fun h => absurd (Finset.mem_univ _) h)] at h
    exact (mul_eq_zero.1 h).resolve_right (hdiag i)
  set v : κ → ι → ℝ := fun j => Φ (e.symm (Pi.single j 1))
  have hspan : ∀ k, Φ (z k) ∈ Submodule.span ℝ (range v) := fun k => by
    have hz : z k = ∑ j, e (z k) j • e.symm (Pi.single j 1) := by
      apply e.injective
      funext i
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hz, map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  let S : Finset (ι → ℝ) := Finset.univ.image v
  have := linearIndependent_le_span_aux' _ hli (S : Set (ι → ℝ)) (by
    rintro _ ⟨k, rfl⟩
    simpa [S] using hspan k)
  refine this.trans (le_trans (le_of_eq ?_)
    ((Finset.card_image_le (s := Finset.univ) (f := v)).trans_eq Finset.card_univ))
  exact Fintype.card_coe S

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] {h : N → ℝ}
  (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
  (hS : IsCompact {x | h x = 0})

include hh hreg hS

/-- Near a crossing point the curve of the one band has, in the radius of the other, a non-zero
derivative. -/
theorem eventually_radius (a b : Band h) {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (heq : a.toFun z = b.toFun w) (hli : LinearIndependent ℝ ![a.velocity z, b.velocity w]) :
    ∃ sg : ℝ, (sg = 1 ∨ sg = -1) ∧
      (∀ᶠ t : ℝ in 𝓝[>] 0, ∃ v : ℂ, 1 < ‖v‖ ∧ ‖v‖ < 4 / 3 ∧
        b.toFun (w * Complex.exp (sg * t * Complex.I)) = a.toFun v) ∧
      (∀ᶠ t : ℝ in 𝓝[<] 0, ∃ v : ℂ, 2 / 3 < ‖v‖ ∧ ‖v‖ < 1 ∧
        b.toFun (w * Complex.exp (sg * t * Complex.I)) = a.toFun v) := by
  set A : Set ℂ := {v | ‖v‖ ∈ Ioo (1 / 2 : ℝ) 2}
  obtain ⟨P, hP, hPa⟩ := a.exists_leftInverse z (Band.norm_mem hz)
  have hPz : P (a.toFun z) = z := hPa.self_of_nhds
  let c : ℝ → N := fun t => b.toFun (w * Complex.exp (t * Complex.I))
  have hc0 : c 0 = a.toFun z := by simp [c, heq]
  have hnorm : ∀ t : ℝ, ‖w * Complex.exp (t * Complex.I)‖ = 1 := fun t => by
    rw [norm_mul, hw, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hcs : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ c 0 :=
    (b.contMDiffAt (Band.norm_mem (hnorm 0))).comp (0 : ℝ) ((contDiff_const.mul
      ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp)).contMDiff.contMDiffAt)
  have hPc : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (P ∘ c) 0 :=
    (show ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ P (c 0) by rw [hc0]; exact hP).comp (0 : ℝ) hcs
  -- near zero the curve is read in the band
  have hread : ∀ᶠ t in 𝓝 (0 : ℝ), a.toFun (P (c t)) = c t := by
    have hE := a.isOpenEmbedding_restrict hh hreg hS
    obtain ⟨V, hV, hVo, hzV⟩ := _root_.mem_nhds_iff.1 hPa
    have hopen := hE.isOpenMap _ (hVo.preimage (continuous_subtype_val (p := fun v => v ∈ A)))
    have hmem : ∀ t : ℝ, h (c t) = 0 := fun t => b.map_eq_zero _ (Band.norm_mem (hnorm t))
    have hcc : ContinuousAt (fun t : ℝ => (⟨c t, hmem t⟩ : {x // h x = 0})) 0 :=
      IsInducing.subtypeVal.continuousAt_iff.2 hcs.continuousAt
    filter_upwards [hcc.eventually_mem (hopen.mem_nhds
      ⟨⟨z, Band.norm_mem hz⟩, hzV, Subtype.ext hc0.symm⟩)] with t ⟨⟨v, hvA⟩, hvV, hvt⟩
    have hv : a.toFun v = c t := congrArg Subtype.val hvt
    rw [← hv, show P (a.toFun v) = v from hV hvV]
  set v := deriv (P ∘ c) 0
  have hd : HasDerivAt (P ∘ c) v 0 :=
    ((contMDiffAt_iff_contDiffAt.1 hPc).differentiableAt (by simp)).hasDerivAt
  -- the velocity of the one band is carried by the derivative in the other
  have hvel : b.velocity w = mfderiv 𝓘(ℝ, ℂ) (𝓡 3) a.toFun z v := by
    rw [← b.hasMFDerivAt_curve hw]
    have h1 : c =ᶠ[𝓝 0] a.toFun ∘ (P ∘ c) := hread.mono fun t ht => ht.symm
    have h0 : (P ∘ c) 0 = z := by simp [hc0, hPz]
    have h2 := (h0.symm ▸ ((a.contMDiffAt (Band.norm_mem hz)).mdifferentiableAt
      (by simp)).hasMFDerivAt).comp (0 : ℝ) hd.hasFDerivAt.hasMFDerivAt
    have h3 := (h2.congr_of_eventuallyEq h1).mfderiv
    have h4 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c 0 (1 : ℝ) = _ := DFunLike.congr_fun h3 (1 : ℝ)
    rw [h4]
    have key : ∀ y : ℂ, y = z → mfderiv 𝓘(ℝ, ℂ) (𝓡 3) a.toFun y
        (ContinuousLinearMap.toSpanSingleton ℝ v 1) = mfderiv 𝓘(ℝ, ℂ) (𝓡 3) a.toFun z v := by
      rintro _ rfl
      rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    exact key _ h0
  set s : ℝ := inner ℝ z v
  have hs : s ≠ 0 := fun hs => by
    have hdecomp : v = (inner ℝ (Complex.I * z) v) • (Complex.I * z) := by
      have h1 : z.re * z.re + z.im * z.im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
      have h2 : z.re * v.re + z.im * v.im = 0 := by
        simpa [s, Complex.inner, mul_comm] using hs
      apply Complex.ext <;> simp [Complex.inner]
      · linear_combination (-v.re) * h1 + z.re * h2
      · linear_combination (-v.im) * h1 + z.im * h2
    rw [hdecomp] at hvel
    rw [LinearIndependent.pair_iff] at hli
    have h5 : b.velocity w = (inner ℝ (Complex.I * z) v) • a.velocity z :=
      hvel.trans ((mfderiv 𝓘(ℝ, ℂ) (𝓡 3) a.toFun z).map_smul _ _)
    have := hli (-(inner ℝ (Complex.I * z) v)) 1 (by rw [h5, one_smul, neg_smul, neg_add_cancel])
    exact one_ne_zero this.2
  obtain ⟨sg, hsg, hsgs⟩ : ∃ sg : ℝ, (sg = 1 ∨ sg = -1) ∧ 0 < sg * s := by
    rcases hs.lt_or_gt with hneg | hpos
    · exact ⟨-1, .inr rfl, mul_pos_of_neg_of_neg (by norm_num) hneg⟩
    · exact ⟨1, .inl rfl, mul_pos zero_lt_one hpos⟩
  let g : ℝ → ℝ := fun t => ‖(P ∘ c) (sg * t)‖ ^ 2
  have hg : HasDerivAt g (2 * (sg * s)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (P ∘ c) (sg * t)) (sg • v) 0 := by
      have := hd.scomp_of_eq (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_mul sg) (by simp)
      simpa [Function.comp_def] using this
    have h2 := h1.norm_sq
    simp only [mul_zero, comp_apply, hc0, hPz, inner_smul_right] at h2
    exact h2
  have hg0 : g 0 = 1 := by simp [g, hc0, hPz, hz]
  -- the radius is close to one and the band is read back
  have hlim : ∀ᶠ t in 𝓝 (0 : ℝ), ‖(P ∘ c) (sg * t)‖ ∈ Ioo (2 / 3 : ℝ) (4 / 3) ∧
      a.toFun ((P ∘ c) (sg * t)) = c (sg * t) := by
    have hm : Tendsto (fun t : ℝ => sg * t) (𝓝 0) (𝓝 0) :=
      (continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero sg)
    refine Filter.Eventually.and ?_ (hm.eventually hread)
    have hn : Tendsto (fun t : ℝ => ‖(P ∘ c) (sg * t)‖) (𝓝 0) (𝓝 1) := by
      have := (hPc.continuousAt.tendsto.comp hm).norm
      simpa [hc0, hPz, hz] using this
    exact hn.eventually_mem (Ioo_mem_nhds (by norm_num) (by norm_num))
  have hsl := hasDerivAt_iff_tendsto_slope_zero.1 hg
  have hsign : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < t⁻¹ * (g t - 1) := by
    filter_upwards [hsl.eventually_const_lt (show (0 : ℝ) < 2 * (sg * s) by linarith)] with t ht
    simpa [hg0] using ht
  have hcexp : ∀ t : ℝ, b.toFun (w * Complex.exp (sg * t * Complex.I)) = c (sg * t) := fun t => by
    simp [c]
  refine ⟨sg, hsg, ?_, ?_⟩
  · filter_upwards [hsign.filter_mono (nhdsWithin_mono _ fun t (ht : 0 < t) => ht.ne'),
      hlim.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ⟨hn, hr⟩
        (ht0 : 0 < t)
    refine ⟨(P ∘ c) (sg * t), ?_, hn.2, (hcexp t).trans hr.symm⟩
    have h6 : 0 < g t - 1 := (pos_of_mul_pos_right ht (inv_nonneg.2 ht0.le))
    have h7 : g t = ‖(P ∘ c) (sg * t)‖ ^ 2 := rfl
    nlinarith [norm_nonneg ((P ∘ c) (sg * t))]
  · filter_upwards [hsign.filter_mono (nhdsWithin_mono _ fun t (ht : t < 0) => ht.ne),
      hlim.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ⟨hn, hr⟩
        (ht0 : t < 0)
    refine ⟨(P ∘ c) (sg * t), hn.1, ?_, (hcexp t).trans hr.symm⟩
    have h6 : g t - 1 < 0 := neg_of_mul_pos_right ht (inv_nonpos.2 ht0.le)
    have h7 : g t = ‖(P ∘ c) (sg * t)‖ ^ 2 := rfl
    nlinarith [norm_nonneg ((P ∘ c) (sg * t))]

/-- A curve crossing the core of a band once has turns under the map of the band, and none under
the maps of bands which it misses or in whose core it lies. -/
theorem exists_loop_of_crossesOnce (a b : Band h) (hab : a.CrossesOnce b ∨ b.CrossesOnce a)
    (θ : C({x // h x = 0}, Circle)) (hθ : ∀ (z : ℂ) (hz : ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2),
      θ ⟨a.toFun z, a.map_eq_zero z hz⟩ = Circle.exp (2 * π * profile ‖z‖))
    (hθ' : ∀ x, θ x = Circle.exp π ↔ (x : N) ∈ a.core) :
    ∃ (x : {x // h x = 0}) (q : Path x x), (∀ t, (q t : N) ∈ b.core) ∧
      ∀ L : C(I, ℝ), (∀ t, Circle.exp (L t) = θ (q t)) → L 1 ≠ L 0 := by
  obtain ⟨z, w, hz, hw, heq, hint, hli⟩ : ∃ z w : ℂ, ‖z‖ = 1 ∧ ‖w‖ = 1 ∧ a.toFun z = b.toFun w ∧
      a.core ∩ b.core = {a.toFun z} ∧ LinearIndependent ℝ ![a.velocity z, b.velocity w] := by
    rcases hab with hab | hab
    · exact hab
    · obtain ⟨z, w, hz, hw, heq, hint, hli⟩ := hab
      refine ⟨w, z, hw, hz, heq.symm, by rw [inter_comm, hint, heq], ?_⟩
      rw [LinearIndependent.pair_iff] at hli ⊢
      exact fun s t hst => (hli t s (by rw [add_comm]; exact hst)).symm
  obtain ⟨sg, hsg, hup, hdown⟩ := eventually_radius hh hreg hS a b hz hw heq hli
  have hsg0 : sg ≠ 0 := by rcases hsg with rfl | rfl <;> norm_num
  let u : ℝ → ℂ := fun t => w * Complex.exp (sg * (2 * π * t : ℝ) * Complex.I)
  have hu : ∀ t, ‖u t‖ = 1 := fun t => by
    rw [norm_mul, hw, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  let x : {x // h x = 0} := ⟨b.toFun w, b.map_eq_zero w (Band.norm_mem hw)⟩
  have huc : Continuous u := by fun_prop
  have hper : ∀ t, u (t + 1) = u t := fun t => by
    simp only [u]
    congr 1
    rw [Complex.exp_eq_exp_iff_exists_int]
    rcases hsg with rfl | rfl
    · exact ⟨1, by push_cast; ring⟩
    · exact ⟨-1, by push_cast; ring⟩
  have hu1 : u 1 = u 0 := by simpa using hper 0
  let γ : ℝ → {x // h x = 0} := fun t => ⟨b.toFun (u t), b.map_eq_zero _ (Band.norm_mem (hu t))⟩
  have hγc : Continuous γ := (b.contMDiffOn.continuousOn.comp_continuous huc
    fun t => Band.norm_mem (hu t)).subtype_mk _
  let q : Path x x :=
    { toFun := fun t => γ t
      continuous_toFun := hγc.comp continuous_subtype_val
      source' := Subtype.ext (by simp [γ, u, x])
      target' := Subtype.ext (show b.toFun (u 1) = b.toFun w by rw [hu1]; simp [u]) }
  have hqe : ∀ t ∈ Icc (0 : ℝ) 1, q.extend t = γ t := fun t ht => q.extend_apply ht
  have hval : ∀ (t : ℝ) (v : ℂ), ‖v‖ ∈ Ioo (1 / 2 : ℝ) 2 → b.toFun (u t) = a.toFun v →
      θ (γ t) = Circle.exp (2 * π * profile ‖v‖) := fun t v hv htv => by
    rw [← hθ v hv]
    exact congrArg θ (Subtype.ext htv)
  refine ⟨x, q, fun t => ⟨u t, mem_sphere_zero_iff_norm.2 (hu t), rfl⟩, fun L hL => ?_⟩
  have hscale : ∀ t : ℝ, b.toFun (u t) =
      b.toFun (w * Complex.exp (sg * ((2 * π * t : ℝ) : ℂ) * Complex.I)) := fun t => rfl
  refine turns_ne_zero_of_crossing q L hL ((hθ' x).2 (hint.superset
    (show (x : N) = a.toFun z from heq.symm)).1) (fun t ht0 ht1 hval' => ?_) ?_ ?_
  · have hcore : b.toFun (u t) ∈ a.core ∩ b.core :=
      ⟨(hθ' _).1 hval', mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 (hu t))⟩
    rw [hint, mem_singleton_iff, heq] at hcore
    have h1 : u t = w := b.injOn (Band.norm_mem (hu t)) (Band.norm_mem hw) hcore
    have hw0 : w ≠ 0 := fun h0 => by simp [h0] at hw
    have h2 : Complex.exp (sg * (2 * π * (t : ℝ) : ℝ) * Complex.I) = 1 :=
      mul_left_cancel₀ hw0 (h1.trans (mul_one w).symm)
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h2
    have h3 : sg * (2 * π * (t : ℝ)) = (k : ℝ) * (2 * π) := by
      have := congrArg Complex.im hk
      simpa using this
    have h4 : sg * (t : ℝ) = k := mul_right_cancel₀ Real.two_pi_pos.ne' (by linarith)
    have h5 : (t : ℝ) ∈ Ioo (0 : ℝ) 1 :=
      ⟨t.2.1.lt_of_ne fun h => ht0 (Subtype.ext h.symm),
        t.2.2.lt_of_ne fun h => ht1 (Subtype.ext h)⟩
    rcases hsg with rfl | rfl
    · have hk0 : (0 : ℤ) < k := by exact_mod_cast
        ((mul_pos zero_lt_one h5.1).trans_eq h4 : (0 : ℝ) < k)
      have hk1 : k < (1 : ℤ) := by exact_mod_cast
          (h4.symm.trans_lt (mul_lt_of_lt_one_right zero_lt_one h5.2) : (k : ℝ) < 1)
      omega
    · have hk0 : k < (0 : ℤ) := by exact_mod_cast
        (h4.symm.trans_lt (mul_neg_of_neg_of_pos (by norm_num) h5.1) : (k : ℝ) < 0)
      have hk1 : (-1 : ℤ) < k := by exact_mod_cast (by linarith [h5.2] : (-1 : ℝ) < k)
      omega
  · have hm : Tendsto (fun t : ℝ => 2 * π * t) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_const.mul continuous_id).tendsto' 0 0
        (mul_zero _)).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => mul_pos Real.two_pi_pos ht⟩
    filter_upwards [hm.eventually hup, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)]
      with t ⟨v, hv1, hv2, hv⟩ ht
    obtain ⟨h1, h2⟩ := (profile_spec ‖v‖).2.1 hv1 hv2
    refine ⟨2 * π * profile ‖v‖, ⟨?_, ?_⟩, ?_⟩
    · nlinarith [Real.pi_pos]
    · exact mul_lt_of_lt_one_right (mul_pos zero_lt_two Real.pi_pos) h2
    · rw [hqe t ⟨ht.1.le, ht.2.le⟩, hval t v ⟨lt_of_le_of_lt (by norm_num) hv1, by linarith⟩
        ((hscale t).trans hv)]
  · have hm : Tendsto (fun t : ℝ => 2 * π * (t - 1)) (𝓝[<] 1) (𝓝[<] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_const.mul (continuous_id.sub
        continuous_const)).tendsto' 1 0 (by simp)).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun t (ht : t < 1) =>
          mul_neg_of_pos_of_neg Real.two_pi_pos (sub_neg.2 ht)⟩
    filter_upwards [hm.eventually hdown, Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from one_pos)]
      with t ⟨v, hv1, hv2, hv⟩ ht
    obtain ⟨h1, h2⟩ := (profile_spec ‖v‖).2.2 hv1 hv2
    refine ⟨2 * π * profile ‖v‖, ⟨?_, ?_⟩, ?_⟩
    · exact mul_pos (mul_pos zero_lt_two Real.pi_pos) h1
    · nlinarith [Real.pi_pos]
    · rw [hqe t ⟨ht.1.le, ht.2.le⟩, hval t v
        ⟨lt_of_le_of_lt (by norm_num) hv1, hv2.trans_le one_le_two⟩ ?_]
      rw [← sub_add_cancel t 1, hper]
      exact (hscale _).trans hv

/-- A curve that does not separate the surface is crossed once by a loop. -/
theorem exists_loop_of_isPreconnected (c : Band h) (θ : C({x // h x = 0}, Circle))
    (hθ : ∀ (z : ℂ) (hz : ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2),
      θ ⟨c.toFun z, c.map_eq_zero z hz⟩ = Circle.exp (2 * π * profile ‖z‖))
    (hθ' : ∀ x, θ x = Circle.exp π ↔ (x : N) ∈ c.core)
    (hpre : IsPreconnected ({x | h x = 0} \ c.core)) :
    ∃ (x : {x // h x = 0}) (q : Path x x),
      ∀ L : C(I, ℝ), (∀ t, Circle.exp (L t) = θ (q t)) → L 1 ≠ L 0 := by
  have hXm := Canon.Chartwise.isTopologicalManifoldWithBoundary_zeros hh hreg hS
  have : LocallyPathConnectedSpace {x // h x = 0} := hXm.locallyPathConnectedSpace
  set O : Set {x // h x = 0} := Subtype.val ⁻¹' c.coreᶜ
  have hO : IsOpen O := c.isCompact_core.isClosed.isOpen_compl.preimage continuous_subtype_val
  let r : ℝ → {x // h x = 0} := fun t =>
    ⟨c.toFun ((max (2 / 3) (min (4 / 3) t) : ℝ) : ℂ), c.map_eq_zero _ (by
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (lt_max_of_lt_left (by norm_num : (0 : ℝ) < 2 / 3))]
      exact ⟨lt_max_of_lt_left (by norm_num), max_lt (by norm_num)
        ((min_le_left _ _).trans_lt (by norm_num))⟩)⟩
  have hr : Continuous r := by
    refine Continuous.subtype_mk (c.contMDiffOn.continuousOn.comp_continuous (by fun_prop)
      fun t => ?_) _
    show ‖((max (2 / 3) (min (4 / 3) t) : ℝ) : ℂ)‖ ∈ Ioo (1 / 2 : ℝ) 2
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (lt_max_of_lt_left (by norm_num : (0 : ℝ) < 2 / 3))]
    exact ⟨lt_max_of_lt_left (by norm_num), max_lt (by norm_num)
      ((min_le_left _ _).trans_lt (by norm_num))⟩
  have hrval : ∀ t ∈ Icc (2 / 3 : ℝ) (4 / 3), θ (r t) = Circle.exp (2 * π * profile t) :=
    fun t ht => by
      have hm : max (2 / 3 : ℝ) (min (4 / 3) t) = t := by
        rw [min_eq_right ht.2, max_eq_right ht.1]
      have hn : ‖(t : ℂ)‖ = t := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le (by norm_num) ht.1)]
      conv_rhs => rw [← hn]
      rw [← hθ (t : ℂ) (by rw [hn]; exact
          ⟨lt_of_lt_of_le (by norm_num) ht.1, ht.2.trans_lt (by norm_num)⟩)]
      exact congrArg θ (Subtype.ext (by simp only [r, hm]))
  have hrO : ∀ t ∈ Icc (2 / 3 : ℝ) (4 / 3), r t ∈ O ↔ t ≠ 1 := fun t ht => by
    show ((r t : N) ∉ c.core) ↔ _
    rw [← hθ', hrval t ht]
    refine not_congr ⟨fun he => ?_, fun he => ?_⟩
    · have hb : profile t ∈ Icc (0 : ℝ) 1 :=
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      have h1 := eq_of_exp_eq he (by
        rw [abs_lt]
        constructor <;> nlinarith [hb.1, hb.2, Real.pi_pos])
      refine (profile_spec t).1.1 ?_
      nlinarith [Real.pi_pos]
    · rw [(profile_spec t).1.2 he]
      congr 1
      ring
  have hOc : IsConnected O := by
    refine ⟨⟨r (4 / 3), (hrO _ (by norm_num)).2 (by norm_num)⟩,
      IsInducing.subtypeVal.isPreconnected_image.1 ?_⟩
    convert hpre using 1
    ext y
    exact ⟨fun ⟨y', hy', e⟩ => e ▸ ⟨y'.2, hy'⟩, fun ⟨h1, h2⟩ => ⟨⟨y, h1⟩, h2, rfl⟩⟩
  obtain ⟨mid, hmid⟩ := ((hO.isConnected_iff_isPathConnected).1 hOc).joinedIn (r (4 / 3))
    ((hrO _ (by norm_num)).2 (by norm_num)) (r (2 / 3)) ((hrO _ (by norm_num)).2 (by norm_num))
  let up : Path (r 1) (r (4 / 3)) :=
    { toFun := fun t => r (1 + (t : ℝ) / 3)
      continuous_toFun := hr.comp (by fun_prop)
      source' := by simp
      target' := by norm_num }
  let down : Path (r (2 / 3)) (r 1) :=
    { toFun := fun t => r (2 / 3 + (t : ℝ) / 3)
      continuous_toFun := hr.comp (by fun_prop)
      source' := by simp
      target' := by norm_num }
  refine ⟨r 1, up.trans (mid.trans down), fun L hL => ?_⟩
  refine turns_ne_zero_of_crossing _ L hL ?_ (fun t ht0 ht1 hv => ?_) ?_ ?_
  · rw [hrval 1 (by norm_num), (profile_spec 1).1.2 rfl]
    congr 1
    ring
  · have hmem : (up.trans (mid.trans down)) t ∈ O := by
      rw [Path.trans_apply]
      split_ifs with h2
      · refine (hrO _ ⟨?_, ?_⟩).2 ?_
        · dsimp only; linarith [t.2.1]
        · dsimp only; linarith
        · dsimp only
          intro h3
          exact ht0 (Subtype.ext (by simpa using (by linarith : (t : ℝ) = 0)))
      · rw [Path.trans_apply]
        split_ifs with h4
        · exact hmid _
        · refine (hrO _ ⟨?_, ?_⟩).2 ?_
          · dsimp only at h4 ⊢; linarith
          · dsimp only; linarith [t.2.2]
          · dsimp only
            intro h3
            exact ht1 (Subtype.ext (by simpa using (by linarith : (t : ℝ) = 1)))
    exact hmem ((hθ' _).1 hv)
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
    obtain ⟨h1, h2⟩ := ht
    refine ⟨2 * π * profile (1 + 2 * t / 3), ?_, ?_⟩
    · have h := (profile_spec _).2.1 (show 1 < 1 + 2 * t / 3 from lt_add_of_pos_right _
        (div_pos (mul_pos zero_lt_two h1) zero_lt_three))
        (show 1 + 2 * t / 3 < 4 / 3 by linarith)
      constructor <;> nlinarith [Real.pi_pos, h.1, h.2]
    · rw [Path.extend_apply _ ⟨h1.le, h2.le.trans (by norm_num)⟩, Path.trans_apply, dif_pos
        (by exact h2.le),
        ← hrval _ ⟨by linarith, by linarith⟩]
      rfl
  · filter_upwards [Ioo_mem_nhdsLT (show (3 / 4 : ℝ) < 1 by norm_num)] with t ht
    obtain ⟨h1, h2⟩ := ht
    refine ⟨2 * π * profile (2 / 3 + (2 * (2 * t - 1) - 1) / 3), ?_, ?_⟩
    · have h := (profile_spec _).2.2 (show 2 / 3 < 2 / 3 + (2 * (2 * t - 1) - 1) / 3 by linarith)
        (show 2 / 3 + (2 * (2 * t - 1) - 1) / 3 < 1 by linarith)
      constructor <;> nlinarith [Real.pi_pos, h.1, h.2]
    · rw [Path.extend_apply _ ⟨le_trans (by norm_num) h1.le, h2.le⟩, Path.trans_apply,
        dif_neg (by dsimp only; exact (lt_of_le_of_lt (by norm_num) h1).not_ge), Path.trans_apply,
            dif_neg (by dsimp only; linarith),
        ← hrval _ ⟨by linarith, by linarith⟩]
      rfl

/-- A curve off `g` pairs of curves crossing once separates a surface of genus `g`. -/
theorem not_isPreconnected_diff_of_pairs {g : ℕ} (hg : HasGenus h g) (a b : Fin g → Band h)
    (ha : Pairwise fun i j => Disjoint (a i).core (a j).core)
    (hb : Pairwise fun i j => Disjoint (b i).core (b j).core)
    (hab : ∀ i j, i ≠ j → Disjoint (a i).core (b j).core)
    (hcross : ∀ i, (a i).CrossesOnce (b i)) (c : Band h)
    (hc : ∀ i, Disjoint c.core (a i).core ∧ Disjoint c.core (b i).core) :
    ¬ IsPreconnected ({x | h x = 0} \ c.core) := by
  classical
  intro hpre
  have hXm := Canon.Chartwise.isTopologicalManifoldWithBoundary_zeros hh hreg hS
  have : LocallyPathConnectedSpace {x // h x = 0} := hXm.locallyPathConnectedSpace
  have := hg.isSurfaceOfType.connectedSpace
  have : PathConnectedSpace {x // h x = 0} := .of_locallyPathConnectedSpace
  let band : (Fin g ⊕ Fin g) ⊕ Unit → Band h := Sum.elim (Sum.elim a b) fun _ => c
  choose θ hθ' hθ using fun i => (band i).exists_circleMap hh hreg hS
  have hloop : ∀ k, ∃ (x : {x // h x = 0}) (q : Path x x),
      (∀ L : C(I, ℝ), (∀ t, Circle.exp (L t) = θ k (q t)) → L 1 ≠ L 0) ∧
      ∀ i, i ≠ k → k ≠ .inr () → (∀ t, θ i (q t) ≠ Circle.exp π) ∨
        ∀ t, θ i (q t) = Circle.exp π := by
    have hzero : ∀ {x : {x // h x = 0}} (q : Path x x) (p : Band h), (∀ t, (q t : N) ∈ p.core) →
        ∀ i, band i = p ∨ Disjoint (band i).core p.core →
          (∀ t, θ i (q t) ≠ Circle.exp π) ∨ ∀ t, θ i (q t) = Circle.exp π := by
      intro x q p hq i hi
      rcases hi with hi | hi
      · exact .inr fun t => (hθ' i _).2 (by rw [hi]; exact hq t)
      · exact .inl fun t ht => disjoint_left.1 hi ((hθ' i _).1 ht) (hq t)
    rintro ((j | j) | ⟨⟩)
    · obtain ⟨x, q, hq, hturn⟩ := exists_loop_of_crossesOnce hh hreg hS (a j) (b j)
        (.inl (hcross j)) (θ (.inl (.inl j))) (hθ (.inl (.inl j))) (hθ' (.inl (.inl j)))
      refine ⟨x, q, hturn, fun i hi _ => hzero q (b j) hq i ?_⟩
      rcases i with (i | i) | ⟨⟩
      · exact .inr (hab i j fun h => hi (h ▸ rfl))
      · by_cases h : i = j
        · exact .inl (h ▸ rfl)
        · exact .inr (hb h)
      · exact .inr (hc j).2
    · obtain ⟨x, q, hq, hturn⟩ := exists_loop_of_crossesOnce hh hreg hS (b j) (a j)
        (.inr (hcross j)) (θ (.inl (.inr j))) (hθ (.inl (.inr j))) (hθ' (.inl (.inr j)))
      refine ⟨x, q, hturn, fun i hi _ => hzero q (a j) hq i ?_⟩
      rcases i with (i | i) | ⟨⟩
      · by_cases h : i = j
        · exact .inl (h ▸ rfl)
        · exact .inr (ha h)
      · exact .inr (hab j i fun h => hi (h ▸ rfl)).symm
      · exact .inr (hc j).1
    · obtain ⟨x, q, hturn⟩ := exists_loop_of_isPreconnected hh hreg hS c (θ (.inr ()))
        (hθ (.inr ())) (hθ' (.inr ())) hpre
      exact ⟨x, q, hturn, fun i _ h => absurd rfl h⟩
  choose x q hturn hoff using hloop
  obtain ⟨x₀⟩ := hg.isSurfaceOfType.connectedSpace.toNonempty
  choose z hz using fun k => exists_class_turns x₀ (q k)
  choose α hα using fun i => Circle.exp_surjective (θ i x₀)
  let Φ : AbelianizedFundamentalGroup {x // h x = 0} x₀ →+ ((Fin g ⊕ Fin g) ⊕ Unit → ℝ) :=
    AddMonoidHom.pi fun i => circleTurns (θ i) x₀ (α i) (hα i)
  have hlift : ∀ i k, ∃ L : C(I, ℝ), ∀ t, Circle.exp (L t) = θ i (q k t) := fun i k => by
    obtain ⟨l, hl⟩ := Circle.exp_surjective (θ i (x k))
    obtain ⟨L, hL, -⟩ := Circle.isCoveringMap_exp.exists_path_lifts
      (γ := (θ i).comp (q k).toContinuousMap) (e := l) (by simp [hl])
    exact ⟨L, fun t => congrFun hL t⟩
  obtain ⟨e⟩ := hg.isSurfaceOfType.firstHomology x₀
  have hcard := card_le_of_diagonal e Φ z (.inr ()) (fun i => ?_) fun i k hik hk => ?_
  · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at hcard
    omega
  · obtain ⟨L, hL⟩ := hlift i i
    show circleTurns (θ i) x₀ (α i) (hα i) (z i) ≠ 0
    rw [hz i _ _ _ L hL]
    exact sub_ne_zero.2 (hturn i L hL)
  · obtain ⟨L, hL⟩ := hlift i k
    show circleTurns (θ i) x₀ (α i) (hα i) (z k) = 0
    rw [hz k _ _ _ L hL]
    exact sub_eq_zero.2 (turns_eq_zero_of_avoid (q k) L hL (hoff k i hik hk))

/-- Pairs of curves crossing once, null in the two sides, as many as the genus, form a diagonal
system. -/
def diagonalSystemOfPairs {g : ℕ} (hg : HasGenus h g) (a b : Fin g → Band h)
    (hna : ∀ i, (a i).IsNullIn {x | 0 ≤ h x}) (hnb : ∀ i, (b i).IsNullIn {x | h x ≤ 0})
    (ha : Pairwise fun i j => Disjoint (a i).core (a j).core)
    (hb : Pairwise fun i j => Disjoint (b i).core (b j).core)
    (hab : ∀ i j, i ≠ j → Disjoint (a i).core (b j).core)
    (hcross : ∀ i, (a i).CrossesOnce (b i)) : DiagonalSystem h g where
  a := a
  b := b
  isNullIn_a := hna
  isNullIn_b := hnb
  disjoint_a := ha
  disjoint_b := hb
  disjoint_ab := hab
  crossesOnce := hcross
  not_isPreconnected_diff c hc :=
    not_isPreconnected_diff_of_pairs hh hreg hS hg a b ha hb hab hcross c hc

end WaldhausenSphere
